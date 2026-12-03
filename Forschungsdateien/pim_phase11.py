"""Finite checks for hash-filtered prime parity and a Monte Carlo successor search.

The reference oracle enumerates arithmetic witnesses. The fast counting
network used in the running-time argument is an imported theorem.
"""
from bisect import bisect_right
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import ceil, isqrt, log
from random import Random

from pim_phase6 import sieve


@lru_cache(maxsize=None)
def chain_count(number, depth):
    if depth == 0:
        return 1
    return sum(
        chain_count(d, depth-1)
        for d in range(1, isqrt(number)+1)
        if number % (d*d) == 0
    )


def witness_counts(limit):
    depth = (limit.bit_length() - 1).bit_length()
    weights = [0]
    for number in range(1, limit+1):
        pairs = sum(
            number % d == 0 and d*d < number
            for d in range(1, isqrt(number)+1)
        )
        weights.append(pairs * chain_count(number, depth))
    return weights


def bucket(number, bits, top, multiplier, increment):
    modulus = 1 << (2*bits)
    _, remainder = divmod(multiplier*number + increment, modulus)
    return remainder >> (2*bits-top)


def filtered_parity(weights, lower, upper, bits, top, multiplier, increment):
    return sum(
        weights[m]
        for m in range(lower, upper+1)
        if bucket(m, bits, top, multiplier, increment) == 0
    ) & 1


def has_prime(weights, lower, upper, bits, repeats, rng):
    max_top = (upper-lower).bit_length() + 1
    for top in range(1, max_top+1):
        for _ in range(repeats):
            multiplier = rng.getrandbits(2*bits)
            increment = rng.getrandbits(2*bits)
            if filtered_parity(weights, lower, upper, bits, top, multiplier, increment):
                return True
    return False


def is_prime(number):
    return number >= 2 and all(number % d for d in range(2, isqrt(number)+1))


def successor_from_prefix(x, has_prefix):
    left, right = x+1, 2*x
    while left < right:
        middle = (left+right)//2
        if has_prefix(x+1, middle):
            right = middle
        else:
            left = middle+1
    return left if is_prime(left) else None


def sampled_successor(x, weights, error, rng):
    bits = (2*x).bit_length()
    repeats = ceil(log((bits+1)/error)/log(8/7))
    return successor_from_prefix(
        x,
        lambda lo, hi: has_prime(weights, lo, hi, bits, repeats, rng),
    )


def check_pairwise_and_isolation():
    bits = 3
    word = 1 << (2*bits)
    points = range(1 << bits)
    hashes = [(a, b) for a in range(word) for b in range(word)]
    minimum = 1.0
    for top in range(1, bits+2):
        values = [tuple(bucket(x, bits, top, a, b) for x in points) for a, b in hashes]
        target_pairs = 1 << (2*top)
        for x, y in combinations(points, 2):
            counts = Counter((h[x], h[y]) for h in values)
            assert len(counts) == target_pairs
            assert set(counts.values()) == {len(hashes)//target_pairs}
        masks = [sum(1 << i for i, v in enumerate(h) if v == 0) for h in values]
        for subset in range(1, 1 << len(points)):
            size = subset.bit_count()
            if top != (size-1).bit_length()+1:
                continue
            probability = sum((mask & subset).bit_count() == 1 for mask in masks) / len(masks)
            assert probability >= 1/8
            minimum = min(minimum, probability)
    print(f"Pairwise independence and all 255 nonempty sets checked; min isolation={minimum:.6%}")


def check_filtered_parity(weights, prime_set):
    limit = 48
    bits = limit.bit_length()
    rng = Random(35)
    checks = 0
    for _ in range(12):
        a, b = rng.getrandbits(2*bits), rng.getrandbits(2*bits)
        for top in range(1, bits+2):
            for left in range(1, limit+1):
                for right in range(left, limit+1):
                    expected = sum(
                        m in prime_set and bucket(m, bits, top, a, b) == 0
                        for m in range(left, right+1)
                    ) & 1
                    assert filtered_parity(weights, left, right, bits, top, a, b) == expected
                    checks += 1
    print(f"Filtered witness parity agrees with the sieve in all {checks} cases.")


def main():
    limit = 256
    primes = sieve(limit)
    prime_set = set(map(int, primes))
    weights = witness_counts(limit)
    check_pairwise_and_isolation()
    check_filtered_parity(weights, prime_set)
    rng = Random(14)
    correct = 0
    for x in range(2, limit//2+1):
        answer = sampled_successor(x, weights, 1e-2, rng)
        expected = int(primes[bisect_right(primes, x)])
        assert answer is None or (answer in prime_set and answer >= expected)
        correct += answer == expected
    print(f"Seeded successor checks: {correct}/{limit//2-1} exact.")
    assert correct == limit//2-1
    later_prime = successor_from_prefix(10, lambda lo, hi: hi >= 13)
    failure = successor_from_prefix(10, lambda lo, hi: False)
    assert later_prime == 13 and failure is None
    print("Forced false negatives produced a later prime or an explicit failure.")


if __name__ == "__main__":
    main()
