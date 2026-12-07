"""Exact lattice counts and Sturm chains. Coefficients are in ascending order."""

from fractions import Fraction
from functools import cache
from itertools import accumulate
from math import comb, gcd, lcm

# A tree is (weight, tuple of child trees), with unordered children made canonical.
def tree(weight, *children):
    return weight, tuple(sorted(children))


@cache
def size(t):
    return t[0] + sum(map(size, t[1]))


def multiply(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return tuple(out)


def convolve_counts(a, b):
    # A carry-free digit for each coefficient, bounded by the product of sums.
    if min(len(a), len(b)) < 8:
        return multiply(a, b)
    width = ((sum(a) * sum(b)).bit_length() + 7) // 8
    packed_a = int.from_bytes(b"".join(x.to_bytes(width, "little") for x in a), "little")
    packed_b = int.from_bytes(b"".join(x.to_bytes(width, "little") for x in b), "little")
    product = (packed_a * packed_b).to_bytes(width * (len(a) + len(b) - 1), "little")
    return tuple(int.from_bytes(product[i:i + width], "little")
                 for i in range(0, len(product), width))


@cache
def heights(t, m):
    weight, children = t
    child = (1,)
    for subtree in children:
        child = convolve_counts(child, heights(subtree, m))
    cap = m * size(t)
    coefficients = child + (0,) * (cap + 1 - len(child))
    for _ in range(weight):
        coefficients = tuple(accumulate(coefficients))
    return coefficients


def lattice_count(t, m):
    weight, children = t
    child = (1,)
    for subtree in children:
        child = convolve_counts(child, heights(subtree, m))
    cap = m * size(t)
    return sum(count * comb(cap - i + weight, weight)
               for i, count in enumerate(child))


def interpolate(values):
    coeffs = [Fraction(0)] * len(values)
    basis = (Fraction(1),)
    for i in range(len(values)):
        for j, coefficient in enumerate(basis):
            coeffs[j] += values[0] * coefficient
        values = [b - a for a, b in zip(values, values[1:])]
        basis = multiply(basis, (Fraction(-i, i + 1), Fraction(1, i + 1)))
    return tuple(coeffs)


def trim(p):
    p = tuple(p)
    while p and p[-1] == 0:
        p = p[:-1]
    return p


def primitive(p):
    p = trim(p)
    if not p:
        return ()
    denominator = lcm(*(Fraction(c).denominator for c in p))
    integers = [int(c * denominator) for c in p]
    content = gcd(*integers)
    return tuple(c // content for c in integers)


def divide(a, b):
    assert b
    a = list(a)
    q = [Fraction(0)] * max(0, len(a) - len(b) + 1)
    for i in reversed(range(len(q))):
        q[i] = Fraction(a[i + len(b) - 1], b[-1])
        for j, c in enumerate(b):
            a[i + j] -= q[i] * c
    return trim(q), trim(a)


def derivative(p):
    return tuple(i * c for i, c in enumerate(p) if i)


def value(p, x):
    result = 0
    for c in reversed(p):
        result = result * x + c
    return result


def sturm(p):
    seq = [primitive(p)]
    q = primitive(derivative(p))
    while q:
        _, remainder = divide(seq[-1], q)
        seq.append(q)
        q = primitive(-c for c in remainder)
    return seq


def sign_signature(seq, x):
    if isinstance(x, int):
        return [sign(value(p, x)) for p in seq]
    # Homogeneous integer Horner evaluation for x = a/b, with b > 0.
    a, b = x.numerator, x.denominator
    signs = []
    for p in seq:
        v, power = p[-1], b
        for c in reversed(p[:-1]):
            v = v * a + c * power
            power *= b
        signs.append(sign(v))
    return signs


def sign(x):
    return (x > 0) - (x < 0)


def variations(signs):
    nonzero = [s for s in signs if s]
    return sum(a != b for a, b in zip(nonzero, nonzero[1:]))


def root_certificate(p):
    p = primitive(p)
    assert p[0] != 0
    at_minus_one = 0
    while value(p, -1) == 0:
        p, remainder = divide(p, (1, 1))
        assert not remainder
        p = primitive(p)
        at_minus_one += 1
    seq = sturm(p)
    q, remainder = divide(p, seq[-1])
    assert not remainder
    seq = sturm(q)
    left = sign_signature(seq, -1)
    right = sign_signature(seq, 0)
    distinct = variations(left) - variations(right)
    all_real = (variations(sign(s[-1]) * (-1) ** (len(s) - 1) for s in seq)
                - variations(sign(s[-1]) for s in seq))
    return dict(minus_one=at_minus_one, squarefree_degree=len(q) - 1,
                left=left, right=right, distinct=distinct,
                nonreal_pairs=(len(q) - 1 - all_real) // 2,
                deficit=len(q) - 1 - distinct)
