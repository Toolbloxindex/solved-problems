"""Exact root counts for composition polytopes."""
import argparse
from functools import cache
from itertools import accumulate
from math import comb, factorial, gcd

from arbor import derivative, divide, multiply, value, variations


def flags(parts):
    return tuple(s for s, r in zip(accumulate(parts), parts) for _ in range(r))


@cache
def binomial_row(cap, n):
    return tuple(comb(cap, j) for j in range(n + 1))


def count(bounds, dilation):
    """Count weakly increasing partial sums bounded by dilation * flags."""
    n = len(bounds)
    rows = [binomial_row(dilation * bound + 1, n) for bound in bounds]
    prefixes = [1]
    for j in range(1, n + 1):
        prefixes.append(sum(
            (-1 if (j - i) % 2 else 1) * prefixes[i - 1] * rows[i - 1][j - i + 1]
            for i in range(1, j + 1)
        ))
    return prefixes[-1]


def direct_count(bounds, dilation):
    """Count by the last partial sum, independently of the determinant."""
    distribution = [1]
    for bound in bounds:
        cap = dilation * bound
        distribution = list(accumulate(distribution + [0] * (cap + 1 - len(distribution))))
    return sum(distribution)


@cache
def interpolation_bases(n):
    falling = (1,)
    bases = []
    for i in range(n + 1):
        scale = factorial(n) // factorial(i)
        bases.append(tuple(scale * c for c in falling))
        falling = multiply(falling, (-i, 1))
    return bases


def scaled_interpolant(values):
    """Recover n! times the polynomial via Newton forward differences."""
    coeffs = [0] * len(values)
    for basis in interpolation_bases(len(values) - 1):
        for j, coefficient in enumerate(basis):
            coeffs[j] += values[0] * coefficient
        values = [b - a for a, b in zip(values, values[1:])]
    return tuple(coeffs)


def primitive(p):
    while p and not p[-1]:
        p = p[:-1]
    if not p:
        return ()
    content = gcd(*p)
    return tuple(c // content for c in p)


def negative_remainder(a, b):
    """Return a positive scalar multiple of the negative remainder."""
    lead = b[-1]
    adjusted = b if lead > 0 else tuple(-c for c in b)
    while a and len(a) >= len(b):
        top = a[-1]
        a = primitive(tuple(abs(lead) * c for c in a[:len(a) - len(b)]) + tuple(
            abs(lead) * c - top * d for c, d in zip(a[-len(b):], adjusted)
        ))
    return tuple(-c for c in a)


def sturm(p):
    chain = [p]
    q = primitive(derivative(p))
    while q:
        chain.append(q)
        q = negative_remainder(chain[-2], chain[-1])
    return chain


def sign(x):
    return (x > 0) - (x < 0)


def certificate(p):
    p = primitive(p)
    multiplicity = 0
    while value(p, -1) == 0:
        q, remainder = divide(p, (1, 1))
        assert not remainder and all(c.denominator == 1 for c in q)
        p = tuple(map(int, q))
        multiplicity += 1
    assert p[0] != 0
    chain = sturm(p)
    if len(chain[-1]) > 1:
        q, remainder = divide(p, chain[-1])
        assert not remainder and all(c.denominator == 1 for c in q)
        p = tuple(map(int, q))
        chain = sturm(p)
    left = tuple(sign(value(q, -1)) for q in chain)
    right = tuple(sign(q[0]) for q in chain)
    minus_inf = tuple(sign(q[-1]) * (-1) ** (len(q) - 1) for q in chain)
    plus_inf = tuple(sign(q[-1]) for q in chain)
    return (multiplicity, len(p) - 1, left, right, minus_inf, plus_inf)


def check(parts):
    bounds = flags(parts)
    n = len(bounds)
    values = [count(bounds, m) for m in range(n + 1)]
    p = scaled_interpolant(values)
    assert p[-1] > 0 and p[0] == factorial(n)
    return p, certificate(p)


def compositions(n):
    if n == 0:
        yield ()
    for part in range(1, n + 1):
        for suffix in compositions(n - part):
            yield (part, *suffix)


def scan(start, end):
    for n in range(start, end + 1):
        total = 0
        for parts in compositions(n):
            p, cert = check(parts)
            _, degree, left, right, _, _ = cert
            if variations(left) - variations(right) != degree:
                bounds = flags(parts)
                assert all(value(p, m) == factorial(n) * direct_count(bounds, m)
                           for m in range(n + 2))
                print(f"failure {parts=} {p=} {cert=}", flush=True)
                raise SystemExit(1)
            total += 1
        assert total == 2 ** (n - 1)
        print(f"size {n}: {total} compositions passed", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("start", type=int)
    parser.add_argument("end", type=int)
    args = parser.parse_args()
    scan(args.start, args.end)
