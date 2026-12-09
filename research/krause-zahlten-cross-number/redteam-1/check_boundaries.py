"""Independent finite checks for the cross-number proof boundaries."""

from fractions import Fraction
from functools import reduce
from itertools import combinations, combinations_with_replacement, product
from math import gcd, lcm
from operator import xor


def add(left, right, moduli):
    return tuple((a + b) % n for a, b, n in zip(left, right, moduli))


def order(element, moduli):
    return lcm(*(n // gcd(n, component) for component, n in zip(element, moduli)))


def subsets(sequence, moduli):
    for size in range(len(sequence) + 1):
        for subset in combinations(sequence, size):
            yield reduce(lambda left, right: add(left, right, moduli), subset, (0,) * len(moduli))


def weight(sequence, moduli):
    return sum(Fraction(1, order(element, moduli)) for element in sequence)


def check_rank_five():
    # In the only overweight profile, the pure sequence has maximal weight
    # and all 16 labels outside a nontrivial character kernel occur.
    odd_group = set(product(range(3), repeat=2))
    nonzero = sorted(odd_group - {(0, 0)})
    maximal_pure = 0
    for candidate in combinations_with_replacement(nonzero, 4):
        all_sums = list(subsets(candidate, (3, 3)))
        if (0, 0) in all_sums[1:]:
            continue
        maximal_pure += 1
        assert set(all_sums) == odd_group
    assert maximal_pure > 0

    for character in range(1, 32):
        labels = [label for label in range(1, 32) if (character & label).bit_count() % 2]
        assert len(labels) == 16
        assert any(reduce(xor, four) == 0 for four in combinations(labels, 4))
    print(f"Rank-five boundary: all 31 nontrivial characters and {maximal_pure} maximal pure multisets in C3^2")


def check_deficits():
    cases = 0
    for q in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        for rank in range(1, 12):
            if 2 ** (rank - 1) > rank * (q - 1):
                continue
            for t in range(1, rank + 1):
                for j in range(1, 9):
                    mixed = 2 ** (t - 1) * sum(Fraction(1, 2 * q**i) for i in range(1, j + 1))
                    assert mixed + Fraction(1, 2 * q**j) <= Fraction(t, 2)
                    cases += 1
    for q, b in product((5, 7, 11, 13, 17, 19), range(1, 9)):
        orders = sorted({3 * q**i for i in range(b + 1)} | {q**i for i in range(1, b + 1)})
        for t in (1, 2):
            for cutoff in orders:
                mixed = (2**t - 1) * sum(Fraction(1, 2 * d) for d in orders if d <= cutoff)
                assert mixed + Fraction(1, 2 * cutoff) <= Fraction(t, 2)
                cases += 1
    print(f"Largest-order deletion: {cases} exact rational deficit checks")


def check_atoms_and_examples():
    small_atoms = (
        ("one mixed term of nonmaximal order", ((1, 0), (1, 3), (0, 6))),
        ("three mixed terms and full pure 2-span", ((1, 0), (1, 3), (1, 3), (1, 3))),
        ("six mixed terms and zero pure 2-span", ((1, 3),) * 6),
    )
    for description, atom in small_atoms:
        sums = list(subsets(atom, (2, 9)))
        assert sums[0] == sums[-1] == (0, 0)
        assert (0, 0) not in sums[1:-1], description
        assert weight(atom, (2, 9)) <= Fraction(13, 9)

    cases = (
        ((2, 2, 2, 3, 3, 3), Fraction(7, 2), Fraction(11, 3)),
        ((2, 2, 3, 3, 5), Fraction(47, 15), Fraction(19, 6)),
        ((2, 2, 3, 5), Fraction(37, 15), Fraction(5, 2)),
        ((2, 2, 2, 2, 2, 3, 3), Fraction(23, 6), Fraction(4)),
    )
    for moduli, little, large in cases:
        witness = tuple(
            tuple(int(index == coordinate) for index in range(len(moduli)))
            for coordinate, modulus in enumerate(moduli)
            for _ in range(modulus - 1)
        )
        zero = (0,) * len(moduli)
        assert zero not in list(subsets(witness, moduli))[1:]
        atom_sums = list(subsets(witness + ((1,) * len(moduli),), moduli))
        assert atom_sums[0] == atom_sums[-1] == zero
        assert zero not in atom_sums[1:-1]
        assert weight(witness, moduli) == little
        assert weight(witness + ((1,) * len(moduli),), moduli) == large
    print(f"Direct indexed-subset enumeration: {len(small_atoms)} deletion examples and {len(cases)} lower-bound pairs")


if __name__ == "__main__":
    check_rank_five()
    check_deficits()
    check_atoms_and_examples()
