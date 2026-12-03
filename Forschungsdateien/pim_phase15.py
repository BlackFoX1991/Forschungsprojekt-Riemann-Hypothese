"""Certified reference for the Ramanujan reduction to arithmetic counts.

The reference backend enumerates witnesses. The fast rate in the accompanying
proof belongs to the imported ArithNet counting machine.
"""

from argparse import ArgumentParser
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import ceil, factorial, floor, gcd

from pim_phase6 import sieve


def ceil_div(numerator, denominator):
    return -((-numerator) // denominator)


class Dyadic:
    """Closed intervals with endpoints scaled by 2**precision."""

    def __init__(self, precision):
        self.precision = precision
        self.scale = 1 << precision

    def rational(self, numerator, denominator=1):
        scaled = numerator * self.scale
        return scaled // denominator, ceil_div(scaled, denominator)

    @staticmethod
    def add(left, right):
        return left[0] + right[0], left[1] + right[1]

    @staticmethod
    def negate(interval):
        return -interval[1], -interval[0]

    def times(self, left, right):
        endpoints = [a * b for a in left for b in right]
        return min(endpoints) // self.scale, ceil_div(max(endpoints), self.scale)

    def divide(self, numerator, denominator):
        if denominator[0] <= 0:
            raise ArithmeticError("Division requires a positive interval.")
        endpoints = [
            (value * self.scale, divisor)
            for value in numerator
            for divisor in denominator
        ]
        lower = min(a // b for a, b in endpoints)
        upper = max(ceil_div(a, b) for a, b in endpoints)
        return lower, upper

    def logarithm_ratio(self, inverse):
        """Enclose 2*atanh(1/inverse), for inverse at least three."""
        result = (0, 0)
        power = inverse
        for index in range(self.precision):
            term = self.rational(2, (2 * index + 1) * power)
            result = self.add(result, term)
            power *= inverse * inverse
        return result[0], result[1] + 1

    def arctangent(self, inverse):
        result = (0, 0)
        power = inverse
        for index in range(self.precision):
            term = self.rational((-1)**index, (2 * index + 1) * power)
            result = self.add(result, term)
            power *= inverse * inverse
        return result[0] - 1, result[1] + 1

    def rounded(self, interval, places):
        unit = 1 << (self.precision - places)
        nearest = round(Fraction(sum(interval), 2 * unit))
        if max(abs(nearest * unit - endpoint) for endpoint in interval) > unit:
            raise ArithmeticError("Coefficient enclosure needs more precision.")
        return nearest


def coefficient_exponent(numerator, upper_bound):
    return (ceil(numerator / upper_bound) - 1).bit_length()


@dataclass(frozen=True)
class Precision:
    input_bits: int
    angle_bits: int
    degree: int
    coefficient_bits: int

    @classmethod
    def for_bits(cls, bits):
        tolerance = Fraction(1, 64 * bits * (1 << (2 * bits)) * 16 * (bits + 2))
        degree = 0
        while (
            max(
                Fraction(7**(degree + 1), factorial(degree + 1)),
                max(3 * (bits + 1), 9) * Fraction(2, 3)**(degree + 1),
            )
            > tolerance / 2
        ):
            degree += 1
        angle_bits = coefficient_exponent(7, tolerance)
        coefficient_bits = coefficient_exponent(degree + 1, tolerance / 2)
        return cls(bits, angle_bits, degree, coefficient_bits)

    @property
    def denominator(self):
        exponent = (
            3 * self.coefficient_bits
            + (self.angle_bits + 2 * self.input_bits - 4) * self.degree
        )
        return (1 << exponent) * 3**(2 * self.degree)


def coefficient_intervals(context, params):
    one = context.rational(1)
    tau = context.add(
        context.times(context.rational(32), context.arctangent(5)),
        context.negate(context.times(context.rational(8), context.arctangent(239))),
    )
    cosine = []
    term = one
    for order in range(params.degree + 1):
        if order % 2:
            cosine.append((0, 0))
        elif order % 4:
            cosine.append(context.negate(term))
        else:
            cosine.append(term)
        term = context.times(term, context.times(tau, context.rational(1, order + 1)))

    log_two = context.logarithm_ratio(3)
    log_three_halves = context.logarithm_ratio(5)
    tails = [
        context.rational((-1)**(order + 1), order)
        for order in range(1, params.degree + 1)
    ]
    log_polys = {}
    inverse_polys = {}
    for width in range(2, params.input_bits + 1):
        center_log = context.add(
            context.times(context.rational(width - 1), log_two),
            log_three_halves,
        )
        log_polys[width] = [center_log, *tails]
        inverse = [context.divide(one, center_log)]
        for order in range(1, params.degree + 1):
            numerator = (0, 0)
            for index in range(order):
                summand = context.times(tails[index], inverse[order - index - 1])
                numerator = context.add(numerator, summand)
            inverse.append(context.divide(context.negate(numerator), center_log))
        inverse_polys[width] = inverse

    return cosine, log_polys, inverse_polys


def homogeneous_polynomial(coefficients, base):
    degree = len(coefficients) - 1
    return tuple(coefficient * base**(degree - order)
                 for order, coefficient in enumerate(coefficients))


def center(width):
    return 3 << (width - 2)


def horner(coefficients, value, modulus=None):
    result = 0
    for coefficient in reversed(coefficients):
        result = result * value + coefficient
        if modulus is not None:
            result %= modulus
    return result


class CertifiedWeights:
    def __init__(self, params):
        self.params = params
        precision = params.coefficient_bits + 8 * params.degree + 32
        while True:
            context = Dyadic(precision)
            cosine, logs, inverses = coefficient_intervals(context, params)

            def normalize(coefficients, base):
                rounded = [
                    context.rounded(coefficient, params.coefficient_bits)
                    for coefficient in coefficients
                ]
                return homogeneous_polynomial(rounded, base)

            try:
                self.cosine = normalize(cosine, 1 << params.angle_bits)
                self.logs = {key: normalize(value, center(key))
                             for key, value in logs.items()}
                self.inverses = {key: normalize(value, center(key))
                                 for key, value in inverses.items()}
                break
            except ArithmeticError:
                precision *= 2

    def numerator(self, group, words, modulus=None):
        v_width, m_width = group
        position, cofactor, number = words
        angle = horner(self.cosine, position, modulus)
        log_v = horner(self.logs[v_width], cofactor - center(v_width), modulus)
        inverse_log = horner(self.inverses[m_width], number - center(m_width), modulus)
        exponent = (2 * self.params.input_bits - v_width - m_width) * self.params.degree
        factor = 1 << exponent if modulus is None else pow(2, exponent, modulus)
        result = factor * angle * log_v * inverse_log
        return result if modulus is None else result % modulus


def primitive_points(limit, angle_bits):
    for divisor in range(1, limit // 2 + 1):
        for unit in range(1, divisor + 1):
            if gcd(unit, divisor) != 1:
                continue
            position = (unit << angle_bits) // divisor
            for cofactor in range(2, limit // divisor + 1):
                number = divisor * cofactor
                yield (cofactor.bit_length(), number.bit_length()), (position, cofactor, number)


def j_prefix_numerators(limit, weights):
    magnitudes = [0] * (limit + 1)
    for group, words in primitive_points(limit, weights.params.angle_bits):
        magnitudes[words[2]] += weights.numerator(group, words)
    for value in range(1, limit + 1):
        magnitudes[value] += magnitudes[value - 1]
    return magnitudes


def root_floor(number, degree):
    lower, upper = 0, number + 1
    while lower + 1 < upper:
        midpoint = (lower + upper) // 2
        if midpoint**degree <= number:
            lower = midpoint
        else:
            upper = midpoint
    return lower


def mobius_values(limit):
    values = [1] * (limit + 1)
    for prime in map(int, sieve(limit)):
        for number in range(prime, limit + 1, prime):
            values[number] = -values[number]
        for number in range(prime * prime, limit + 1, prime * prime):
            values[number] = 0
    return values


def exact_count(number, numerators, params, mobius):
    if number < 2:
        return 0
    terms = range(1, number.bit_length())
    approximation = sum(
        Fraction(mobius[j] * numerators[root_floor(number, j)], j * params.denominator)
        for j in terms
    )
    error = sum(Fraction(abs(mobius[j]), 64 * params.input_bits * j) for j in terms)
    first = ceil(approximation - error)
    last = floor(approximation + error)
    if first != last:
        raise ArithmeticError("The proved enclosure did not isolate an integer.")
    return first


@dataclass(frozen=True)
class ArithmeticDescription:
    products: tuple
    equations: tuple
    inequalities: tuple

    def accepts(self, assignment):
        values = dict(assignment)

        def get(symbol):
            return values[symbol] if isinstance(symbol, str) else symbol

        for name, left, right in self.products:
            values[name] = get(left) * get(right)
        return (
            all(sum(map(get, left)) == sum(map(get, right))
                for left, right in self.equations)
            and all(get(left) <= get(right) + margin
                    for left, right, margin in self.inequalities)
        )


def arithmetic_description(limit, angle_bits, group, modulus, residues):
    v_width, m_width = group
    r_angle, r_v, r_m = residues
    return ArithmeticDescription(
        products=(
            ("dv", "d", "v"), ("ab", "a", "b"), ("kd", "k", "d"),
            ("dR", "d", "R"), ("angle", "a", 1 << angle_bits),
            ("qQR", "QR", modulus), ("qQV", "QV", modulus), ("qQM", "QM", modulus),
        ),
        equations=(
            (("dv",), ("m",)), (("ab",), (1, "kd")), (("dR", "U"), ("angle",)),
            (("R",), ("qQR", r_angle)), (("v",), ("qQV", r_v)), (("m",), ("qQM", r_m)),
        ),
        inequalities=(
            (1, "d", 0), (2, "v", 0), ("m", limit, 0),
            (1, "a", 0), ("a", "d", 0), (1, "b", 0), ("b", "d", 0), ("U", "d", -1),
            (1 << (v_width - 1), "v", 0), ("v", (1 << v_width) - 1, 0),
            (1 << (m_width - 1), "m", 0), ("m", (1 << m_width) - 1, 0),
        ),
    )


def arithmetic_assignments(limit, angle_bits, modulus):
    """List candidates using the inverse equation and Euclidean division."""
    by_group = {}
    for d in range(1, limit // 2 + 1):
        for a in range(1, d + 1):
            for b in range(1, d + 1):
                k, remainder = divmod(a * b - 1, d)
                if remainder:
                    continue
                position, residual_angle = divmod(a << angle_bits, d)
                for v in range(2, limit // d + 1):
                    m = d * v
                    group = v.bit_length(), m.bit_length()
                    assignment = dict(
                        d=d, v=v, m=m, a=a, b=b, k=k, R=position, U=residual_angle,
                        QR=position // modulus, QV=v // modulus, QM=m // modulus,
                    )
                    by_group.setdefault(group, []).append(assignment)
    return by_group


def weighted_query_residue(limit, modulus, weights, count):
    """Execute the residue reduction against a counter for descriptions."""
    value = 0
    groups = product(range(2, limit.bit_length() + 1), repeat=2)
    for group in groups:
        for residues in product(range(modulus), repeat=3):
            description = arithmetic_description(
                limit, weights.params.angle_bits, group, modulus, residues
            )
            cardinality = count(group, residues, description)
            if cardinality:
                value += cardinality * weights.numerator(group, residues, modulus)
    return value % modulus


def modular_numerator(points, modulus, weights):
    counts = Counter((group, tuple(word % modulus for word in words))
                     for group, words in points)
    return sum(count * weights.numerator(group, residues, modulus)
               for (group, residues), count in counts.items()) % modulus


def reconstruct_numerator(points, denominator, weights):
    bound = 2 * denominator * (1 << (2 * weights.params.input_bits))
    search_limit = 32
    while True:
        moduli = []
        modulus = 1
        for prime in map(int, sieve(search_limit)):
            modulus *= prime
            moduli.append(prime)
            if modulus > 2 * bound:
                result = 0
                for q in moduli:
                    base = modulus // q
                    result += modular_numerator(points, q, weights) * base * pow(base, -1, q)
                result %= modulus
                centered = result if result <= modulus // 2 else result - modulus
                return centered, len(moduli)
        search_limit *= 2


def verify():
    limit = 128
    params = Precision.for_bits(limit.bit_length())
    weights = CertifiedWeights(params)
    numerators = j_prefix_numerators(limit, weights)
    primes = set(map(int, sieve(limit)))
    mobius = mobius_values(limit.bit_length())
    exact_jumps = Counter()
    for prime in primes:
        power = prime
        degree = 1
        while power <= limit:
            exact_jumps[power] += Fraction(1, degree)
            power *= prime
            degree += 1

    exact_j = Fraction(0)
    prime_total = 0
    greatest_error = Fraction(0)
    for n in range(limit + 1):
        exact_j += exact_jumps[n]
        prime_total += n in primes
        error = abs(Fraction(numerators[n], params.denominator) - exact_j)
        greatest_error = max(error, greatest_error)
        assert error <= Fraction(1, 64 * params.input_bits)
        assert exact_count(n, numerators, params, mobius) == prime_total

    small_limit = 24
    points = list(primitive_points(small_limit, params.angle_bits))
    arithmetic_queries = 0
    for modulus in (2, 3, 5, 7):
        assignments = arithmetic_assignments(small_limit, params.angle_bits, modulus)
        reference = Counter((group, tuple(word % modulus for word in words))
                            for group, words in points)

        def checked_count(group, residues, description):
            nonlocal arithmetic_queries
            count = sum(description.accepts(candidate)
                        for candidate in assignments.get(group, ()))
            assert count == reference[group, residues]
            arithmetic_queries += 1
            return count

        result = weighted_query_residue(small_limit, modulus, weights, checked_count)
        assert result == numerators[small_limit] % modulus

    recovered, moduli = reconstruct_numerator(points, params.denominator, weights)
    assert recovered == numerators[small_limit]
    print(f"Certified prime counts: {limit + 1}/{limit + 1}.")
    print(f"Largest checked error in J: {float(greatest_error):.3e}.")
    print(f"Fixed-residue queries checked: {arithmetic_queries:,}.")
    print(f"Exact numerator reconstructed through {moduli} prime moduli.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("number", type=int, nargs="?")
    options = parser.parse_args()
    if options.number is None:
        verify()
        return
    number = options.number
    if number < 2:
        print("Prime count: 0. Next prime: 2.")
        return
    limit = 2 * number
    params = Precision.for_bits(limit.bit_length())
    weights = CertifiedWeights(params)
    numerators = j_prefix_numerators(limit, weights)
    mobius = mobius_values(limit.bit_length())
    target = exact_count(number, numerators, params, mobius)
    lower, upper = number, limit
    while lower + 1 < upper:
        midpoint = (lower + upper) // 2
        if exact_count(midpoint, numerators, params, mobius) > target:
            upper = midpoint
        else:
            lower = midpoint
    print(f"Prime count: {target}. Next prime: {upper}.")


if __name__ == "__main__":
    main()
