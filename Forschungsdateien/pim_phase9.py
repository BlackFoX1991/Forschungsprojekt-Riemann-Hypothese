"""Numerical checks for interval counts from a finite zeta spectrum.

Pass --zero-table FILE (or - for standard input) for Odlyzko's ordinates.
Without that option, mpmath computes the first 100 positive ordinates.
"""
from argparse import ArgumentParser
from math import comb, isqrt, log, pi, sqrt
from sys import stdin

import numpy as np

from pim_phase6 import sieve


DEGREE = 24
ORDERS = np.arange(DEGREE + 1)
POWERS = np.maximum(ORDERS[:, None] - ORDERS, 0)
BINOMIAL = np.array([
    [comb(k, j) if j <= k else 0 for j in ORDERS]
    for k in ORDERS
], dtype=float)


def density(ordinates, a, b):
    # Density of two uniforms on [-a,a] and two on [-b,b].
    offset = 2*a + 2*b - np.abs(ordinates)
    result = np.zeros_like(offset)
    for j in range(3):
        for k in range(3):
            coefficient = (-1)**(j+k) * comb(2, j) * comb(2, k)
            result += coefficient * np.maximum(offset - 2*a*j - 2*b*k, 0)**3
    return result / (6 * (2*a)**2 * (2*b)**2)


def geometric_moments(length, phase):
    moments = np.zeros((DEGREE + 1, phase.size), dtype=complex)
    moments[0] = 1
    occupied = 1
    for bit in bin(length)[3:]:
        shift = occupied / length
        translate = BINOMIAL * shift**POWERS
        translated = np.einsum("kl,lj->kj", translate, moments)
        moments += np.exp(1j * phase * occupied) * translated
        occupied *= 2
        if bit == "1":
            moments += (occupied / length)**ORDERS[:, None] * np.exp(1j * phase * occupied)
            occupied += 1
    return moments


def weighted_exponential_sum(first, length, modes):
    """Sum sqrt(n) * exp(i*z*log(n)) / log(n) for each mode z."""
    center = log(first)
    scale = sqrt(first) / center * np.exp(1j * modes * center)
    if length == 1:
        return scale

    log_coeff = np.zeros(DEGREE + 1)
    log_coeff[1:] = (-1.0)**(ORDERS[1:] + 1) * (length/first)**ORDERS[1:] / ORDERS[1:]
    root_coeff = np.ones(DEGREE + 1)
    inverse_log = np.ones(DEGREE + 1)
    for k in range(1, DEGREE + 1):
        root_coeff[k] = root_coeff[k-1] * (1.5-k)/k * length/first
        inverse_log[k] = -np.dot(log_coeff[1:k+1], inverse_log[k-1::-1]) / center
    weight = np.convolve(root_coeff, inverse_log)[:DEGREE+1]

    exp_coeff = np.zeros((DEGREE + 1, modes.size), dtype=complex)
    exp_coeff[0] = 1
    differentiated_log = ORDERS * log_coeff
    for k in range(2, DEGREE+1):
        terms = np.einsum("i,ij->j", differentiated_log[2:k+1], exp_coeff[k-2::-1])
        exp_coeff[k] = 1j * modes / k * terms
    coefficients = np.empty_like(exp_coeff)
    for k in range(DEGREE+1):
        coefficients[k] = np.einsum("i,ij->j", weight[:k+1], exp_coeff[k::-1])
    moments = geometric_moments(length, modes / first)
    return scale * np.einsum("ij,ij->j", coefficients, moments)


def integer_root(value, exponent):
    lower = 0
    upper = 1 << ((value.bit_length() + exponent - 1) // exponent)
    while upper - lower > 1:
        middle = (lower + upper) // 2
        if middle**exponent <= value:
            lower = middle
        else:
            upper = middle
    return lower


def higher_prime_power_mass(first, last):
    total = 0.0
    for exponent in range(2, last.bit_length()):
        lower = integer_root(first-1, exponent) + 1
        upper = integer_root(last, exponent)
        for base in range(lower, upper+1):
            if base >= 2 and all(base % d for d in range(2, isqrt(base)+1)):
                total += 1 / exponent
    return total


class SpectralCounter:
    """Experiment using a height range with all input zeros on the critical line."""

    def __init__(self, origin, ordinates):
        self.origin = origin
        self.upper = origin + int(origin**(3/5))
        self.block_size = max(1, isqrt(origin) // 2)
        a, b = pi*origin, origin**(7/8)
        cutoff = 2*a + 2*b
        if ordinates[-1] <= cutoff:
            raise ValueError(f"Zero table does not cover the cutoff {cutoff}")
        included = ordinates[ordinates <= cutoff]
        self.zero_count = len(included)
        self.modes = np.r_[included, -0.5j, 0.5j]
        zero_weights = -4*pi*density(included, a, b)
        pole_weight = 2*pi*density(np.array([0.0]), a, b)[0]
        self.weights = np.r_[zero_weights, pole_weight, pole_weight]

    def mass(self, first, last):
        if not (self.origin < first <= last <= self.upper):
            raise ValueError("Search interval is outside the configured block")
        total = 0.0
        for anchor in range(first, last+1, self.block_size):
            block_length = min(self.block_size, last-anchor+1)
            sums = weighted_exponential_sum(anchor, block_length, self.modes)
            total += np.dot(self.weights, sums.real)
        return total

    def direct_single_scores(self):
        n = np.arange(self.origin+1, self.upper+1, dtype=float)
        values = np.exp(1j * np.log(n)[:, None] * self.modes[None, :])
        return sqrt_log_weights(n) * (values.real @ self.weights)

    def score(self, first, last):
        return self.mass(first, last) - higher_prime_power_mass(first, last)

    def successor(self):
        left, width = self.origin+1, 1
        while True:
            right = min(self.upper, left + width - 1)
            if round(self.score(left, right)) >= 1:
                break
            if right == self.upper:
                raise ValueError("The configured block contains no reconstructed prime")
            left = right + 1
            width *= 2
        while left < right:
            middle = (left + right) // 2
            if round(self.score(left, middle)) >= 1:
                right = middle
            else:
                left = middle+1
        return left


def sqrt_log_weights(n):
    return np.sqrt(n) / np.log(n)


def check_moments():
    first, count = 1_000_000, 473
    modes = np.array([0, 2*pi*first, 2*pi*first+1e-8, 3012345+0.49j, 3012345-0.49j])
    actual = weighted_exponential_sum(first, count, modes)
    n = np.arange(first, first+count)
    relative_phase = np.log1p((n-first)/first)
    expected = (
        sqrt_log_weights(n) @ np.exp(1j * relative_phase[:, None] * modes)
        * np.exp(1j * log(first) * modes)
    )
    np.testing.assert_allclose(actual, expected, rtol=2e-9, atol=2e-7)


def check_interval_counts(origins, zeros):
    for origin in origins:
        counter = SpectralCounter(origin, zeros)
        reference_primes = sieve(counter.upper)
        reference = np.isin(np.arange(origin+1, counter.upper+1), reference_primes)
        direct = counter.direct_single_scores()
        prefix = np.r_[0.0, np.cumsum(direct)]
        count_error = aggregation_error = 0.0
        comparisons = 0
        endpoints = {origin+1, counter.upper}
        endpoints.update(range(origin+1, counter.upper+1, max(1, len(reference)//8)))
        for first in sorted(endpoints):
            for last in sorted(endpoints):
                if last < first:
                    continue
                left, right = first-origin-1, last-origin
                mass = counter.mass(first, last)
                score = mass - higher_prime_power_mass(first, last)
                truth = int(reference[left:right].sum())
                assert round(score) == truth, (origin, first, last, score, truth)
                count_error = max(count_error, abs(score - truth))
                aggregation_error = max(aggregation_error, abs(mass - (prefix[right] - prefix[left])))
                comparisons += 1
        successor = counter.successor()
        expected = origin + 1 + int(np.flatnonzero(reference)[0])
        assert successor == expected, (origin, successor, expected)
        assert aggregation_error < 2e-8, (origin, aggregation_error)
        print(f"X={origin}, zeros={counter.zero_count}, intervals={comparisons}, next={successor}, "
              f"max count error={count_error:.8g}, max aggregation error={aggregation_error:.8g}")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--zero-table", help="Odlyzko plain-text ordinates or - for stdin")
    args = parser.parse_args()
    if args.zero_table:
        zeros = np.loadtxt(stdin if args.zero_table == "-" else args.zero_table)
        origins = (16, 27, 64, 128, 256, 384)
    else:
        import mpmath as mp

        zeros = np.array([float(mp.im(mp.zetazero(j))) for j in range(1, 101)])
        origins = (16, 21, 27)
    check_moments()
    check_interval_counts(origins, zeros)


if __name__ == "__main__":
    main()
