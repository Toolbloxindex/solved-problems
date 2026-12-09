"""Independent free-word and binomial-basis checks for CLASS-9.md."""

from collections import Counter
from itertools import combinations, product
from math import comb

P = 5
FIELD = range(P)
PAIRS = tuple(combinations(range(4), 2))


def mod(counter):
    return {word: value % P for word, value in counter.items() if value % P}


def multiply(left, right, cap):
    out = Counter()
    for first, a in left.items():
        for second, b in right.items():
            if len(first) + len(second) <= cap:
                out[first + second] += a * b
    return mod(out)


def power(base, exponent, cap):
    out = {"": 1}
    for _ in range(exponent):
        out = multiply(out, base, cap)
    return out


def norm_polynomial_class_boundary(cap):
    def fourth(a, i):
        t = power({"": 1, "B": 1}, a, cap)
        x = power({"": 1, "C": 1}, i, cap)
        operator = multiply(t, x, cap)
        del operator[""]
        return power(operator, 4, cap)

    exterior = Counter()
    interior = Counter()
    for i in FIELD:
        interior.update(fourth(0, i))
        for a in range(1, P):
            exterior.update(fourth(a, i))
    return mod({word: 4 * exterior[word] - interior[word]
                for word in exterior.keys() | interior.keys()}), mod(interior)


def quadratic_row(step, vector):
    # X = 1+N, N^4 = 0. Use the coefficient of s^2 in the ordered
    # product of 1+s*v+s^2*v^2/2; subtract (sum(v))^2/2 for the log.
    linear = [0] * 4
    degree_two = [[0] * 4 for _ in range(4)]
    for j in FIELD:
        v = [sum(comb(j * step, k) * vector[r - k] for k in range(r + 1))
             for r in range(4)]
        for r, s in product(range(4), repeat=2):
            degree_two[r][s] += (linear[r] + 3 * v[r]) * v[s]
        for r in range(4):
            linear[r] += v[r]
    tensor = [[(degree_two[r][s] - 3 * linear[r] * linear[s]) % P
               for s in range(4)] for r in range(4)]
    assert all((tensor[r][s] + tensor[s][r]) % P == 0
               for r, s in product(range(4), repeat=2))
    return tuple(tensor[r][s] for r, s in PAIRS)


def affine_relations(vector):
    zero = quadratic_row(0, vector)
    one = quadratic_row(1, vector)
    return [tuple((value - step * unit - (1 - step) * constant) % P
                  for value, unit, constant in zip(
                      quadratic_row(step, vector), one, zero, strict=True))
            for step in (2, 3, 4)]


def span_basis(rows):
    basis = {}
    for row in rows:
        reduced = reduce_row(row, basis)
        if any(reduced):
            pivot = next(j for j, value in enumerate(reduced) if value)
            inverse = pow(reduced[pivot], -1, P)
            basis[pivot] = tuple(value * inverse % P for value in reduced)
    return basis


def reduce_row(row, basis):
    for pivot in sorted(basis):
        factor = row[pivot]
        row = tuple((value - factor * b) % P
                    for value, b in zip(row, basis[pivot], strict=True))
    return row


def main():
    difference, interior = norm_polynomial_class_boundary(7)
    assert not difference and interior["CCCC"] == 4
    print("Linear: free noncommutative word check through length seven passed")
    print("Linear: interior sum =", interior)
    difference, _ = norm_polynomial_class_boundary(8)
    assert difference and all(len(w) == 8 and w.count("B") == 4 for w in difference)
    witness = min(difference)
    print(f"Class-ten boundary: {len(difference)} mixed words survive, "
          f"including {witness} with coefficient {difference[witness]}")

    # Evaluate the affine constraints on u and independently on all
    # 125 vectors u + aNu + bN^2u + cN^3u. The bracket functional on the
    # six pair coordinates must annihilate their row span.
    base = (1, 0, 0, 0)
    single = span_basis(affine_relations(base))
    all_vectors = span_basis(row for shifts in product(FIELD, repeat=3)
                             for row in affine_relations((1, *shifts)))
    outputs = [quadratic_row(i, base) for i in FIELD]
    assert len(single) == 1 and len(all_vectors) == 2
    assert any(any(reduce_row(row, single)) for row in outputs)
    assert not any(any(reduce_row(row, all_vectors)) for row in outputs)
    print("Quadratic: affine test rank is 1 on u, 2 after substitutions")
    print("Quadratic: all five binomial-basis output rows lie in the rank-2 span")


if __name__ == "__main__":
    main()
