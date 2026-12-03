"""Finite checks of prime-count residues, width profiles and CRT."""

from functools import lru_cache
from collections import Counter
from math import comb, factorial, isqrt, prod

from pim_phase6 import sieve


def divisor_count(order, number):
    """Count ordered factorizations using independent prime exponents."""
    result = 1
    factor = 2
    while factor * factor <= number:
        exponent = 0
        while number % factor == 0:
            number //= factor
            exponent += 1
        result *= comb(order + exponent - 1, exponent)
        factor += 1
    if number > 1:
        result *= order
    return result


@lru_cache(maxsize=None)
def weighted_chain(modulus, depth, number):
    if depth == 0:
        return 1
    return sum(
        divisor_count(modulus - 1, divisor)
        * weighted_chain(modulus, depth - 1, divisor)
        for divisor in range(1, isqrt(number) + 1)
        if number % (divisor * divisor) == 0
    )


def prime_weight(modulus, depth, number):
    return divisor_count(modulus, number) * weighted_chain(
        modulus * modulus, depth, number
    )


def factorizations(order, number, widths=None):
    if order == 0:
        if number == 1:
            yield ()
        return
    for factor in range(1, number + 1):
        if number % factor:
            continue
        if widths is not None and factor.bit_length() != widths[0]:
            continue
        tail_widths = None if widths is None else widths[1:]
        for tail in factorizations(order - 1, number // factor, tail_widths):
            yield (factor, *tail)


def profiles(max_order, budget, min_width=2):
    yield ()
    if max_order:
        for width in range(min_width, budget + 2):
            for tail in profiles(max_order - 1, budget - width + 1, width):
                yield (width, *tail)


def check_profiles():
    checks = 0
    for number in range(1, 25):
        width = number.bit_length()
        for order in range(1, 5):
            observed = Counter(
                tuple(sorted(factor.bit_length() for factor in factors if factor > 1))
                for factors in factorizations(order, number)
            )
            expected = {}
            for widths in profiles(order, width - 1):
                distinct_lengths = Counter(widths)
                positions = comb(order, len(widths))
                multinomial = factorial(len(widths)) // prod(
                    factorial(count) for count in distinct_lengths.values()
                )
                grouped = sum(1 for _ in factorizations(len(widths), number, widths))
                if grouped:
                    expected[widths] = positions * multinomial * grouped
            assert expected == observed
            assert sum(expected.values()) == divisor_count(order, number)
            checks += 1
    return checks


def reconstruct(residues, moduli):
    modulus = prod(moduli)
    value = 0
    for residue, prime in zip(residues, moduli):
        cofactor = modulus // prime
        value += residue * cofactor * pow(cofactor, -1, prime)
    return value % modulus


def prefix_sums(values, progression, residue):
    sums = [0]
    for number, value in enumerate(values, start=1):
        if number % progression != residue:
            value = 0
        sums.append(sums[-1] + value)
    return sums


def main():
    limit = 96
    depth = (limit.bit_length() - 1).bit_length()
    primes = set(map(int, sieve(limit)))
    moduli = (2, 3, 5, 7, 11)
    crt_checked = residue_checked = 0

    weights = {}
    for prime in moduli:
        weights[prime] = [
            prime_weight(prime, depth, number) for number in range(1, limit + 1)
        ]
        for number, weight in enumerate(weights[prime], start=1):
            assert weight % prime**2 == (number == 1) + prime * (number in primes)

    indicators = [int(number in primes) for number in range(1, limit + 1)]
    for progression in (1, 2, 3, 5, 11):
        for residue in range(progression):
            expected = prefix_sums(indicators, progression, residue)
            sums = {
                prime: prefix_sums(values, progression, residue)
                for prime, values in weights.items()
            }
            for left in range(1, limit + 1):
                for right in range(left, limit + 1):
                    count = expected[right] - expected[left - 1]
                    includes_one = left == 1 and 1 % progression == residue
                    residues = []
                    for prime in moduli:
                        prefix = sums[prime]
                        difference = prefix[right] - prefix[left - 1] - includes_one
                        quotient, remainder = divmod(difference % prime**2, prime)
                        assert remainder == 0 and quotient == count % prime
                        residues.append(quotient)
                        residue_checked += 1
                    assert reconstruct(residues, moduli) == count
                    crt_checked += 1

    wrapped_limit = 113
    wrapped_moduli = (2, 3, 5)
    wrapped_residues = []
    for prime in wrapped_moduli:
        count = sum(
            prime_weight(prime, depth, number)
            for number in range(1, wrapped_limit + 1)
        )
        residue, remainder = divmod((count - 1) % prime**2, prime)
        assert remainder == 0
        wrapped_residues.append(residue)
    assert wrapped_residues == [0, 0, 0]
    assert reconstruct(wrapped_residues, wrapped_moduli) == 0
    assert len(sieve(wrapped_limit)) == prod(wrapped_moduli)
    print(f"Prime-count residues verified: {residue_checked:,}.")
    print(f"Exact CRT counts below the product of moduli: {crt_checked:,}.")
    print(f"Exact multiplicities of bit-length profiles: {check_profiles()}.")
    print("The interval [1, 113] has 30 primes and vanishing residues modulo 2, 3, 5.")


if __name__ == "__main__":
    main()
