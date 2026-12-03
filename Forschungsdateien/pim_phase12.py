"""Finite checks for exact sparse recovery and low bits of prime counts."""
from itertools import product

from pim_phase6 import sieve
from pim_phase11 import witness_counts


def low_count_bits(weights, left, right, bits, modulus=1, residue=0):
    """Enumerate tuple weights by a generating-polynomial recurrence."""
    first = left + (residue-left) % modulus
    selected = range(first, right+1, modulus)
    if bits == 1:
        return sum(weights[m] for m in selected) & 1

    max_order = 1 << (bits-1)
    coeff = [1] + [0]*max_order
    for part, m in enumerate(selected, start=1):
        for order in range(min(max_order, part), 0, -1):
            coeff[order] += weights[m] * coeff[order-1]
    return sum((coeff[1 << j] & 1) << j for j in range(bits))


def separating_moduli(width, bound, count_modulus):
    if bound < count_modulus or width == 1:
        return [1]

    exponent = (bound + count_modulus - 3) // (count_modulus-1)
    target = (width-1)**exponent
    limit = 2 * (target.bit_length()+1)
    while True:
        running_product = 1
        chosen = []
        for value in sieve(limit):
            q = int(value)
            chosen.append(q)
            running_product *= q
            if running_product > target:
                return chosen
        limit *= 2


def harvest(weights, left, right, bits, modulus, residue, quota):
    if not quota:
        return
    if left == right:
        assert quota == 1
        yield left
        return
    middle = (left+right)//2
    left_count = low_count_bits(weights, left, middle, bits, modulus, residue)
    take_left = min(quota, left_count)
    yield from harvest(weights, left, middle, bits, modulus, residue, take_left)
    yield from harvest(weights, middle+1, right, bits, modulus, residue, quota-take_left)


def recover_sparse_interval(weights, left, right, bound, bits):
    """Return every prime if the interval is certified to contain at most bound."""
    if bound == 0:
        return set()
    found = set()
    for modulus in separating_moduli(right-left+1, bound, 1 << bits):
        for residue in range(modulus):
            count = low_count_bits(weights, left, right, bits, modulus, residue)
            found.update(harvest(weights, left, right, bits, modulus, residue, count))
    return found


def check_parity_lower_bound():
    length = 6
    size = 1 << length
    phases = [1 - 2*((x.bit_count() >> 1) & 1) for x in range(size)]
    signs = [[(a & x).bit_count() & 1 for x in range(size)] for a in range(size)]
    for a, b in product(range(size), repeat=2):
        rank = int(a != 0) + int(b not in (0, a))
        cells = [0]*4
        correlation = [0]*4
        for x, phase in enumerate(phases):
            cell = 2*signs[a][x] + signs[b][x]
            cells[cell] += 1
            correlation[cell] += phase
        assert all(
            abs(corr)*(1 << (length//2-rank)) <= weight
            for corr, weight in zip(correlation, cells)
        )
    print(f"Quadratic correlation bound checked for all {size*size} query pairs.")


def main():
    size = 96
    weights = witness_counts(size)
    primes = set(map(int, sieve(size)))
    sparse_checks = count_checks = 0
    max_sparse_width = 0
    for left in range(1, size+1):
        expected = set()
        for right in range(left, size+1):
            if right in primes:
                expected.add(right)
            exact = len(expected)
            assert low_count_bits(weights, left, right, 5) == exact % 32
            count_checks += 1
            if exact <= 6:
                for bits in (1, 2, 3):
                    assert recover_sparse_interval(weights, left, right, 6, bits) == expected
                sparse_checks += 1
                max_sparse_width = max(max_sparse_width, right-left+1)
    assert recover_sparse_interval(weights, 1, 38, 12, 3) == primes.intersection(range(1, 39))
    assert recover_sparse_interval(weights, 2, 23, 1, 1) < primes.intersection(range(2, 24))
    print(f"Counts modulo 32: {count_checks} exact intervals.")
    print(f"Sparse recovery: {sparse_checks} exact intervals for each of 2, 4 and 8; largest width={max_sparse_width}.")
    print("The example above the promised bound returns only a subset.")
    check_parity_lower_bound()


if __name__ == "__main__":
    main()
