"""Exact finite decision trees for gap guessing with up to two primality queries."""
from functools import lru_cache

import numpy as np

from pim_phase6 import sieve


MODULUS = 210
OFFSETS = np.r_[np.arange(-40, 0, 2), np.arange(2, 82, 2)]
ORIGINS = (100_000, 1_000_000)
BUDGET = 2


def bit_mask(flags):
    return int.from_bytes(np.packbits(flags, bitorder="little"), "little")


def optimal_policies(gap_masks, tests, state):
    @lru_cache(maxsize=None)
    def leaf(mask):
        return max(
            gap_masks,
            key=lambda gap: (mask & gap_masks[gap]).bit_count(),
        )

    @lru_cache(maxsize=None)
    def optimum(mask, remaining):
        best = (mask & gap_masks[leaf(mask)]).bit_count()
        chosen = -1
        if remaining:
            for i, test in enumerate(tests):
                yes = mask & test
                no = mask ^ yes
                if yes and no:
                    hits = optimum(no, remaining-1)[0] + optimum(yes, remaining-1)[0]
                    if hits > best:
                        best, chosen = hits, i
        return best, chosen

    def build(mask, remaining):
        _, chosen = optimum(mask, remaining)
        if chosen < 0:
            return leaf(mask)
        yes = mask & tests[chosen]
        return chosen, build(mask ^ yes, remaining-1), build(yes, remaining-1)

    result = [build(state, budget) for budget in range(BUDGET+1)]
    optimum.cache_clear()
    leaf.cache_clear()
    return result


def correct_guesses(policy, state, gaps, tests):
    if isinstance(policy, int):
        return state & gaps.get(policy, 0)
    selected, no, yes = policy
    positive = state & tests[selected]
    return correct_guesses(no, state ^ positive, gaps, tests) | correct_guesses(yes, positive, gaps, tests)


def null_path_pairs(policy, tests, primes, starts):
    union = 0
    while not isinstance(policy, int):
        selected, policy, _ = policy
        union |= tests[selected]
    return union | bit_mask(primes[starts + policy])


def compare(primes, starting, distances, x):
    section = (starting > x) & (starting <= 2*x)
    starts, gaps = starting[section], distances[section]
    baseline = np.zeros(BUDGET+1, dtype=int)
    empirical = np.zeros_like(baseline)
    trained = np.zeros_like(baseline)
    samples = 0
    for residue in np.unique(starts % MODULUS):
        group = starts % MODULUS == residue
        p, g = starts[group], gaps[group]
        target_masks = {int(h): bit_mask(g == h) for h in np.unique(g)}
        eligible = OFFSETS[np.gcd(residue + OFFSETS, MODULUS) == 1]
        tests = [bit_mask(primes[p + h]) for h in eligible]
        training = (1 << (len(p)//2)) - 1
        held_out = ((1 << len(p)) - 1) ^ training
        learned = optimal_policies(target_masks, tests, training)
        retrospect = optimal_policies(target_masks, tests, held_out)
        first = eligible[eligible > 0]
        samples += held_out.bit_count()
        for budget in range(BUDGET+1):
            expected = held_out & bit_mask(np.isin(g, first[:budget+1]))
            baseline[budget] += expected.bit_count()
            for result, policy in ((empirical, retrospect[budget]), (trained, learned[budget])):
                hits = correct_guesses(policy, held_out, target_masks, tests)
                assert not hits & ~null_path_pairs(policy, tests, primes, p)
                result[budget] += hits.bit_count()

    assert np.all(empirical >= baseline)
    assert np.all(empirical >= trained)
    print(f"X={x}, M={MODULUS}, held-out starts={samples}")
    for budget in range(BUDGET+1):
        print(
            f"  queries={budget}: first={baseline[budget]/samples:.6%}, "
            f"trained={trained[budget]/samples:.6%}, optimum on test={empirical[budget]/samples:.6%}"
        )


def main():
    limit = 2*max(ORIGINS) + 500
    ordered = sieve(limit)
    primes = np.zeros(limit+1, dtype=bool)
    primes[ordered] = True
    for x in ORIGINS:
        compare(primes, ordered[:-1], np.diff(ordered), x)


if __name__ == "__main__":
    main()
