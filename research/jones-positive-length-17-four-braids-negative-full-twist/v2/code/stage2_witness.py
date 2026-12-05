"""Exact HOMFLYPT certificate for a knot in the target family."""
from collections import Counter
from functools import cache
import json

DELTA = "123121"
NEGATIVE_HALF = "abacba"
SIGNED = "aba" * 3 + "3ba" + "3" * 15
POSITIVE = "32112332111323" + "3" * 15


def simple_word(perm):
    """Spell a permutation by right swaps decreasing inversion number."""
    work = list(perm)
    swaps = []
    while work != sorted(work):
        i = next(i for i in range(len(work) - 1) if work[i] > work[i + 1])
        work[i], work[i + 1] = work[i + 1], work[i]
        swaps.append(i + 1)
    return swaps[::-1]


def hecke(terms, letters):
    """Right multiply in the permutation basis, with T_i - T_i^-1 = z."""
    for letter in letters:
        i = abs(letter) - 1
        output = Counter()
        for (perm, z), coefficient in terms.items():
            swapped = perm[:i] + (perm[i + 1], perm[i]) + perm[i + 2:]
            output[swapped, z] += coefficient
            if letter > 0 and perm[i] > perm[i + 1]:
                output[perm, z + 1] += coefficient
            if letter < 0 and perm[i] < perm[i + 1]:
                output[perm, z + 1] -= coefficient
        terms = {key: value for key, value in output.items() if value}
    return terms


@cache
def framed_trace(perm):
    """Return Laurent coefficients indexed by (v-degree, z-degree)."""
    n = len(perm)
    if n == 1:
        return {(0, 0): 1}
    j = perm.index(n - 1)
    smaller = perm[:j] + perm[j + 1:]
    result = Counter()
    if j == n - 1:
        # Appending an unused strand multiplies by (v^-1 - v)/z.
        for (v, z), value in framed_trace(smaller).items():
            result[v - 1, z - 1] += value
            result[v + 1, z - 1] -= value
    else:
        # Move the swaps after T_(n-1) around the trace, then destabilize.
        lower_word = list(range(n - 2, j, -1)) + simple_word(smaller)
        terms = hecke({(tuple(range(n - 1)), 0): 1}, lower_word)
        for (lower, extra_z), scalar in terms.items():
            for (v, z), value in framed_trace(lower).items():
                result[v - 1, z + extra_z] += scalar * value
    return {key: value for key, value in result.items() if value}


def letter_code(c):
    return int(c) if c in "123" else -(1 + "abc".index(c))


def polynomial(word):
    letters = [letter_code(c) for c in word]
    writhe = sum(1 if i > 0 else -1 for i in letters)
    terms = hecke({((0, 1, 2, 3), 0): 1}, letters)
    normalized = Counter()
    for (perm, extra_z), scalar in terms.items():
        for (v, z), value in framed_trace(perm).items():
            normalized[v + writhe, z + extra_z] += scalar * value
    return {key: value for key, value in normalized.items() if value}


def permutation(word):
    p = [1, 2, 3, 4]
    for c in word:
        i = abs(letter_code(c)) - 1
        p[i], p[i + 1] = p[i + 1], p[i]
    return p


def main():
    assert polynomial("123") == {(0, 0): 1}
    assert polynomial("11123") == {(2, 2): 1, (2, 0): 2, (4, 0): -1}
    assert polynomial("aaa23") == {(-2, 2): 1, (-2, 0): 2, (-4, 0): -1}
    assert len(SIGNED) == 27 and len(POSITIVE) == 29
    assert permutation(SIGNED) == [4, 3, 1, 2]
    twisted = POSITIVE + NEGATIVE_HALF * 4
    assert permutation(twisted) == permutation(SIGNED)
    poly = polynomial(SIGNED)
    assert polynomial(twisted) == poly
    v_min, v_max = min(v for v, _ in poly), max(v for v, _ in poly)
    z_max = max(z for _, z in poly)
    assert (v_min, v_max, z_max) == (2, 8, 24)
    at_one = Counter()
    for (v, _), coefficient in poly.items():
        at_one[v] += coefficient
    print(json.dumps({
        "signed_word": SIGNED, "positive_word": POSITIVE,
        "permutation": permutation(SIGNED), "v_degrees": [v_min, v_max],
        "max_z_degree": z_max, "coefficient_of_max_z": sorted(
            (v, coeff) for (v, z), coeff in poly.items() if z == z_max),
        "z_equals_one": sorted(at_one.items()),
        "polynomial": sorted((v, z, coeff) for (v, z), coeff in poly.items()),
    }, sort_keys=True))


if __name__ == "__main__":
    main()
