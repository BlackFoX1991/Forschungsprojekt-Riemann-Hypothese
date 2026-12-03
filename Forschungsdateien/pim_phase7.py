"""Empirical prime-gap entropy and held-out residue-class prediction."""
from math import prod

import numpy as np

from pim_phase6 import sieve


BOUNDS = (1, 7, 11, 13, 17)
STARTS = (1_000_000, 5_000_000, 20_000_000)


def entropy(counts):
    counts = counts[counts > 0]
    frequencies = counts / counts.sum()
    return float(-np.dot(frequencies, np.log2(frequencies)))


def gap_counts(residues, gaps, width):
    keys, counts = np.unique(residues * width + gaps, return_counts=True)
    phases = keys // width
    return phases, keys % width, counts


def candidate_count_through(numbers, modulus, survivors):
    periods, residues = np.divmod(numbers, modulus)
    return periods * len(survivors) + np.searchsorted(survivors, residues, side="right")


def compare(primes, x):
    begin, split, end = np.searchsorted(primes, (x, 3 * x // 2, 2 * x), side="right")
    if not 0 < begin < split < end < len(primes):
        raise ValueError("The sieve must cover training and test primes and their successors.")

    starts = primes[begin:end]
    stops = primes[begin + 1:end + 1]
    gaps = stops - starts
    width = int(gaps.max()) + 1
    test = slice(split - begin, None)
    train = slice(None, split - begin)

    print(f"X={x}, prime gaps={len(gaps)}, held-out gaps={len(gaps[test])}")
    print("q  modulus  test/phase  H(G|R)  mean rank  first     trained   retrospective")
    previous_entropy = float("inf")
    for bound in BOUNDS:
        modulus = prod(int(p) for p in primes[primes <= bound])
        wheel = np.arange(modulus)
        survivors = wheel[np.gcd(wheel, modulus) == 1]
        residues = starts % modulus
        through_start = candidate_count_through(starts, modulus, survivors)
        through_stop = candidate_count_through(stops, modulus, survivors)
        ranks = through_stop - through_start
        assert np.all(ranks >= 1)
        assert ranks.sum() == through_stop[-1] - through_start[0]

        phases, offsets, counts = gap_counts(residues[train], gaps[train], width)
        most_common_first = np.lexsort((offsets, -counts, phases))
        sorted_phases = phases[most_common_first]
        first_in_phase = np.r_[True, sorted_phases[1:] != sorted_phases[:-1]]
        winners = most_common_first[first_in_phase]
        trained = np.zeros(modulus, dtype=gaps.dtype)
        trained[phases[winners]] = offsets[winners]

        test_phases, _, test_counts = gap_counts(residues[test], gaps[test], width)
        phase_boundaries = np.r_[0, np.flatnonzero(np.diff(test_phases)) + 1]
        phase_counts = np.add.reduceat(test_counts, phase_boundaries)
        conditional_entropy = entropy(test_counts) - entropy(phase_counts)
        assert conditional_entropy <= previous_entropy + 1e-10
        assert conditional_entropy <= entropy(np.bincount(ranks[test])) + 1e-10
        previous_entropy = conditional_entropy

        selected = trained[residues[test]]
        first_hit = ranks[test] == 1
        trained_hit = np.where(selected == 0, first_hit, selected == gaps[test])
        retrospective_hits = np.maximum.reduceat(test_counts, phase_boundaries).sum()
        retrospective = retrospective_hits / len(gaps[test])
        print(
            f"{bound:2} {modulus:8} {len(gaps[test]) / len(phase_counts):11.1f} "
            f"{conditional_entropy:7.4f} {ranks[test].mean():10.4f} "
            f"{first_hit.mean():9.4%} {trained_hit.mean():9.4%} {retrospective:13.4%}"
        )


if __name__ == "__main__":
    primes = sieve(2 * max(STARTS) + 500)
    for x in STARTS:
        compare(primes, x)
