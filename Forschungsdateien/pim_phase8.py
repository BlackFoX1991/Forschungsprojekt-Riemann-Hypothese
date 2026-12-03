"""Test the PIM hazard model and finite zeta-zero reconstruction.

Requires mpmath, NumPy and SciPy.
"""
from math import inf, log, pi, prod, sqrt
import mpmath as mp
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.integrate import quad
from scipy.special import digamma

from pim_phase6 import sieve


def compare_hazards(ordinates):
    primes = sieve(10_000_000)
    q = 97
    small = primes[primes <= q]
    density = prod(1 - 1 / p for p in small)
    survivor = np.ones(10_000_001, dtype=bool)
    for p in small:
        survivor[::p] = False
    survivor[:1_000_000] = False
    candidates = np.flatnonzero(survivor)
    log_x = np.log(candidates)
    correction = np.zeros(len(candidates))
    for height in ordinates:
        correction += np.cos(height * log_x)
    correction *= -2 / np.sqrt(candidates)
    base = 1 / (density * log_x)
    varying = base * (1 + correction)
    a = 2 * len(ordinates) / np.sqrt(candidates[0])
    assert base[0] * (1 - a * a) > 2 * a
    assert base[0] * (1 + a) < 1
    print(f"q={q}, zeros={len(ordinates)}, highest={ordinates[-1]:.9f}")
    print(f"global bound origin={candidates[0]}, A(1-a^2)={base[0]*(1-a*a):.9f}, 2a={2*a:.9f}")
    for left, right in ((1_000_000, 4_999_999), (5_000_000, 10_000_000)):
        actual = primes[(left <= primes) & (primes <= right)]
        actual_indices = np.searchsorted(candidates, actual)
        ranks = np.diff(actual_indices)
        used = slice(actual_indices[0] + 1, actual_indices[-1] + 1)
        frozen = base[used] * (1 + np.repeat(correction[actual_indices[:-1]], ranks))
        steps = np.r_[0, np.cumsum(ranks)]
        event = np.zeros(steps[-1], dtype=bool)
        event[steps[1:] - 1] = True

        def loss(prob):
            return np.where(event, -np.log(prob), -np.log1p(-prob))

        losses = loss(base[used]), loss(frozen), loss(varying[used])
        local = np.add.reduceat(losses[2] - losses[1], steps[:-1])
        print(f"{left}..{right}, gaps={len(ranks)}, first accuracy={(ranks==1).mean():.8%}")
        print("  logloss", *(f"{values.sum()/len(ranks):.11f}" for values in losses))
        print(f"  frozen-base={(losses[1]-losses[0]).sum()/len(ranks):+.9g}, varying-frozen={local.mean():+.9g}, mean abs local={np.abs(local).mean():.9g}")


def triangular_cdf(values, width):
    # The sum of two independent uniforms on [-width, width].
    scaled = np.minimum(np.abs(values) / (2 * width), 1)
    half_tail = (1 - scaled)**2 / 2
    return np.where(values < 0, half_tail, 1 - half_tail)


def spectral_score(n, ordinates, nodes, weights):
    center = log(n)
    a, b = pi * n, n**(2 / 3)
    cutoff = a + 2 * b + 8 * sqrt(center)
    assert ordinates[-1] >= cutoff
    zeros = ordinates[ordinates <= cutoff]

    def kernel(u):
        return np.exp(-u*u) * np.sinc(n*u) * np.sinc(b*u/pi)**2

    def test_function(u):
        return kernel(u - center) + kernel(u + center)

    def frequency_density(values):
        return (triangular_cdf(values + a, b) - triangular_cdf(values - a, b)) / (2 * a)

    # Split the Gaussian convolution at the joins of the quadratic density.
    knots = (-a - 2*b, -a, -a + 2*b, a - 2*b, a, a + 2*b)

    def gaussian_transform(real, imaginary=0.0):
        ends = [-16, *(k - real for k in knots if abs(k - real) < 16), 16]
        total = 0.0
        for left, right in zip(ends, ends[1:]):
            half = (right - left) / 2
            u = (right + left) / 2 + half * nodes
            integrand = np.exp(-u*u/4) * np.cos(imaginary*u/2) * frequency_density(real + u)
            total += half * np.dot(weights, integrand)
        return sqrt(pi) * np.exp(imaginary**2/4) * total

    real_values = np.array([gaussian_transform(z) for z in zeros])
    zero_sum = 4 * np.dot(np.cos(zeros*center), real_values)
    pole_sum = 4 * np.cosh(center / 2) * gaussian_transform(0, 0.5)
    simple = 1 - 4*pi*sqrt(n) * np.dot(np.cos(zeros*center), frequency_density(zeros))

    at_zero = test_function(0)
    gamma_sum = (digamma(1/4) - log(pi)) * at_zero

    def gamma_integrand(u):
        return 2 * np.exp(-u/2) * (at_zero - test_function(u)) / -np.expm1(-2*u)

    bounds = (0, center - 1, center - 12/a, center, center + 12/a, center + 1, center + 8, inf)
    for left, right in zip(bounds, bounds[1:]):
        gamma_sum += quad(gamma_integrand, left, right, epsabs=1e-11, limit=300)[0]
    return sqrt(n) * (pole_sum + gamma_sum - zero_sum) / 2, simple, cutoff


def check_reconstruction(ordinates):
    # Arithmetic is used only on the reference side of the identity.
    limit = 20_000
    primes = sieve(limit)
    mangoldt = np.zeros(limit + 1)
    for p in map(int, primes):
        power = p
        while power <= limit:
            mangoldt[power] = log(p)
            power *= p
    prime_powers = np.flatnonzero(mangoldt)
    nodes, weights = leggauss(64)
    maximum_error = 0.0
    maximum_simple_error = 0.0
    simple_hits = 0
    maximum_residual = 0.0
    margin = float("inf")
    for n in range(16, 61):
        restored, simple, cutoff = spectral_score(n, ordinates, nodes, weights)
        a = n**(2 / 3) / pi
        u = np.log(prime_powers / n)
        v = np.log(prime_powers * n)

        def kernel(argument):
            return np.exp(-argument**2) * np.sinc(n*argument) * np.sinc(a*argument)**2

        direct = np.dot(
            np.sqrt(n / prime_powers) * mangoldt[prime_powers],
            kernel(u) + kernel(v),
        )
        threshold = 0.75 * log(n)
        prime = mangoldt[n] == log(n)
        assert (restored > threshold) == prime, n
        maximum_error = max(maximum_error, abs(restored - mangoldt[n]))
        maximum_simple_error = max(maximum_simple_error, abs(simple - mangoldt[n]))
        simple_hits += int((simple > threshold) == prime)
        maximum_residual = max(maximum_residual, abs(restored - direct))
        margin = min(margin, abs(restored - threshold))
    assert maximum_residual < 1e-7, maximum_residual
    assert simple_hits == 45, simple_hits
    print(f"reconstruction: n=16..60, 45/45 correct, largest Gaussian cutoff={cutoff:.6f}")
    print(f"  max error vs Mangoldt={maximum_error:.9g}, max residual vs smoothed arithmetic side={maximum_residual:.9g}, min threshold margin={margin:.9g}")
    print(f"  compact spectrum: {simple_hits}/45 correct, max error={maximum_simple_error:.9g}")


if __name__ == "__main__":
    positive_zeros = np.array([float(mp.im(mp.zetazero(j))) for j in range(1, 101)])
    compare_hazards(positive_zeros)
    check_reconstruction(positive_zeros)
