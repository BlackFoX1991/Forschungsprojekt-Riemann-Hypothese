"""Finite checks of Ramanujan weights, prime moduli, and prime-count rounding."""

from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt, prod
from random import Random

import mpmath as mp

from pim_phase6 import sieve


ANGLE_BITS = 36
DEGREE = 34
COEFFICIENT_BITS = 1324
SCALE = 1 << (3 * COEFFICIENT_BITS)


def center(number):
    return 3 << (number.bit_length() - 2)


def scaled_polynomial(coefficients, denominator):
    return tuple(
        int(mp.nint(mp.ldexp(coeff, COEFFICIENT_BITS) / denominator**degree))
        for degree, coeff in enumerate(coefficients)
    )


@lru_cache(maxsize=None)
def cosine_polynomial():
    denominator = 1 << ANGLE_BITS
    coefficients = []
    factor = mp.mpf(1)
    for power in range(DEGREE + 1):
        coefficients.append(0 if power % 2 else (-1)**(power // 2) * factor)
        factor *= 2 * mp.pi / (power + 1)
    return scaled_polynomial(coefficients, denominator)


@lru_cache(maxsize=None)
def log_polynomial(base, reciprocal=False):
    coefficients = [mp.log(base)]
    coefficients.extend(
        mp.mpf((-1)**(power + 1)) / power
        for power in range(1, DEGREE + 1)
    )
    if reciprocal:
        inverse = [1 / coefficients[0]]
        for power in range(1, DEGREE + 1):
            numerator = sum(
                coefficients[j] * inverse[power - j]
                for j in range(1, power + 1)
            )
            inverse.append(-numerator / coefficients[0])
        coefficients = inverse
    return scaled_polynomial(coefficients, base)


def horner(coefficients, value, modulus=None):
    result = 0
    for coefficient in reversed(coefficients):
        result = result * value + coefficient
        if modulus is not None:
            result %= modulus
    return result


def weights(position, cofactor, number):
    cofactor_base = center(cofactor)
    number_base = center(number)
    return (
        (cosine_polynomial(), position),
        (log_polynomial(cofactor_base), cofactor - cofactor_base),
        (log_polynomial(number_base, reciprocal=True), number - number_base),
    )


def transform(values, root, modulus):
    length = len(values)
    first = 1 << ((length.bit_length() - 1) // 2)
    second = length // first
    intermediate = [
        [
            sum(
                values[j1 + first * j2] * pow(root, first * j2 * k2, modulus)
                for j2 in range(second)
            ) % modulus
            for k2 in range(second)
        ]
        for j1 in range(first)
    ]
    return [
        sum(
            intermediate[j1][k2] * pow(root, j1 * (k2 + second * k1), modulus)
            for j1 in range(first)
        ) % modulus
        for k1 in range(first)
        for k2 in range(second)
    ]


def transform_multiply(left, right, width):
    digit_width = 1 + isqrt(width - 1)
    digits = (width + digit_width - 1) // digit_width
    length = 1 << (2 * digits - 1).bit_length()
    minimum = 2 * digit_width + length.bit_length()
    half = length // 2
    bit_size = ((minimum + half - 1) // half) * half
    modulus = (1 << bit_size) + 1
    root = pow(2, 2 * bit_size // length, modulus)
    digit_mask = (1 << digit_width) - 1

    def split(number):
        return [
            (number >> (digit_width * position)) & digit_mask
            for position in range(length)
        ]

    left_transform = transform(split(left), root, modulus)
    right_transform = transform(split(right), root, modulus)
    pointwise = [a * b % modulus for a, b in zip(left_transform, right_transform)]
    inverse = transform(pointwise, pow(root, -1, modulus), modulus)
    inverse_length = pow(length, -1, modulus)
    carry = output = 0
    for position, coefficient in enumerate(inverse):
        coefficient = coefficient * inverse_length % modulus
        assert coefficient < 1 << bit_size
        value = coefficient + carry
        output |= (value & digit_mask) << (position * digit_width)
        carry = value >> digit_width
    assert carry == 0
    return output


def check_arithmetic_relations():
    rng = Random(20261126)
    products = 0
    for width in (1, 3, 4, 7, 9, 16, 17, 33, 64, 96, 128, 257):
        bound = 1 << width
        pairs = [(0, bound - 1), (1, bound - 1), (bound - 1, bound - 1)]
        pairs.extend((rng.randrange(bound), rng.randrange(bound)) for _ in range(25))
        for left, right in pairs:
            assert transform_multiply(left, right, width) == left * right
            products += 1

    inverse_checks = 0
    for modulus in range(1, 65):
        for value in range(1, modulus + 1):
            inverses = [
                candidate for candidate in range(1, modulus + 1)
                if (value * candidate - 1) % modulus == 0
            ]
            assert len(inverses) == int(gcd(value, modulus) == 1)
            inverse_checks += 1
    return products, inverse_checks


def witnesses(limit):
    angle_scale = 1 << ANGLE_BITS
    for d in range(1, limit // 2 + 1):
        for a in range(1, d + 1):
            if gcd(a, d) != 1:
                continue
            inverse = pow(a, -1, d) or d
            quotient, congruence = divmod(a * inverse - 1, d)
            assert quotient >= 0 and 1 <= inverse <= d and congruence == 0
            position, remainder = divmod(angle_scale * a, d)
            assert 0 <= remainder < d and position <= angle_scale
            for cofactor in range(2, limit // d + 1):
                number = d * cofactor
                yield number, weights(position, cofactor, number)


def root_floor(value, degree):
    lo, hi = 0, value + 1
    while lo + 1 < hi:
        middle = (lo + hi) // 2
        if middle**degree <= value:
            lo = middle
        else:
            hi = middle
    return lo


def mobius_sieve(limit, primes):
    values = [1] * (limit + 1)
    for p in primes:
        if p > limit:
            break
        for number in range(p, limit + 1, p):
            values[number] *= -1
        for number in range(p * p, limit + 1, p * p):
            values[number] = 0
    return values


def test_modular_recovery(weighted_witnesses):
    exact = sum(
        prod(horner(coefficients, value) for coefficients, value in witness)
        for witness in weighted_witnesses
    )
    bound = 2 * len(weighted_witnesses) * SCALE
    moduli = []
    modulus = 1
    for p in map(int, sieve(4096)):
        modulus *= p
        moduli.append(p)
        if modulus > 2 * bound:
            break
    assert modulus > 2 * bound and abs(exact) <= bound
    combined = 0
    for p in moduli:
        residue = sum(
            prod(horner(coefficients, value % p, p) for coefficients, value in witness) % p
            for witness in weighted_witnesses
        ) % p
        factor = modulus // p
        combined += residue * factor * pow(factor, -1, p)
    combined %= modulus
    if combined > modulus // 2:
        combined -= modulus
    assert combined == exact
    return len(moduli), exact


def main():
    limit = 128
    small_limit = 32
    primes = list(map(int, sieve(limit)))
    mobius = mobius_sieve(limit.bit_length(), primes)

    approximation = [0] * (limit + 1)
    small_witnesses = []
    count = 0
    with mp.workprec(COEFFICIENT_BITS + 96):
        for number, witness in witnesses(limit):
            approximation[number] += prod(
                horner(coefficients, value) for coefficients, value in witness
            )
            if number <= small_limit:
                small_witnesses.append(witness)
            count += 1

    for n in range(1, limit + 1):
        approximation[n] += approximation[n - 1]

    expected_jumps = [Fraction(0)] * (limit + 1)
    for p in primes:
        power, degree = p, 1
        while power <= limit:
            expected_jumps[power] += Fraction(1, degree)
            power *= p
            degree += 1

    max_j_error = max_pi_error = Fraction(0)
    counted_primes = [0] * (limit + 1)
    expected = Fraction(0)
    for n in range(1, limit + 1):
        expected += expected_jumps[n]
        j_error = abs(Fraction(approximation[n], SCALE) - expected)
        max_j_error = max(max_j_error, j_error)
        pi_value = sum(
            Fraction(mobius[j] * approximation[root_floor(n, j)], j * SCALE)
            for j in range(1, n.bit_length())
        )
        exact = sum(p <= n for p in primes)
        pi_error = abs(pi_value - exact)
        max_pi_error = max(max_pi_error, pi_error)
        assert j_error < Fraction(1, 10**6)
        assert pi_error < Fraction(1, 10**6)
        counted_primes[n] = round(pi_value)
        assert counted_primes[n] == exact

    successor_checks = 0
    for source in range(2, limit // 2 + 1):
        lo, hi = source, 2 * source
        target = counted_primes[source]
        while lo + 1 < hi:
            middle = (hi + lo) // 2
            if counted_primes[middle] > target:
                hi = middle
            else:
                lo = middle
        assert hi == next(p for p in primes if p > source)
        successor_checks += 1

    moduli, recovered = test_modular_recovery(small_witnesses)
    assert recovered == approximation[small_limit]
    products, inverse_checks = check_arithmetic_relations()
    print(f"Exact Fourier multiplications: {products}.")
    print(f"Inverse congruences checked by direct enumeration: {inverse_checks}.")
    print(f"Ramanujan witnesses enumerated: {count:,}.")
    print(f"Prime counts after inversion and rounding: {limit}/{limit}.")
    print(f"Exact successors after bisection: {successor_checks}/{successor_checks}.")
    print(f"Largest absolute errors in J and pi: {float(max_j_error):.3e}, "
          f"{float(max_pi_error):.3e}.")
    print(f"Signed integer sum for x={small_limit} recovered through {moduli} prime moduli.")


if __name__ == "__main__":
    main()
