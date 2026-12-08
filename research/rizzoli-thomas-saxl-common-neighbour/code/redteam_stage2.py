"""Independent boundary checks and small nonabelian coset control."""
from decimal import Decimal, localcontext
from itertools import permutations, product
from math import isqrt


def check_bounds():
    with localcontext() as ctx:
        ctx.prec = 70
        minimum_n = Decimal(10**7)
        minimum_m = Decimal(2 * 10**6)
        assert minimum_n.ln() < 17
        assert minimum_n / minimum_n.ln() > 400_000
        assert minimum_m.sqrt() / 72 > (2 * minimum_m).ln()
        assert minimum_m ** Decimal("0.25") >= 24
        assert minimum_m > 144**2
        n = Decimal(16_776_960)
        r = (10 * n * n.ln()).sqrt().to_integral_value(rounding="ROUND_CEILING")
        upper = n - 4 * (n**3).sqrt().sqrt() - 3 * r
        assert n / 3 < 15_000_000 <= upper
    tested = 0
    for root in range(1415, 6000):
        for m in (root**2 - 1, root**2, root**2 + 1):
            d = isqrt(m)
            assert m // (d + 1) - (d + 1) <= 0
            tested += 1
    print(f"Threshold anchors and {tested} BGS floor-boundary cases pass.")


def check_cosets(group, mul, inv, automorphisms, expect_positive):
    identity = group[0]

    def normalise(x):
        return tuple(mul(inv(x[0]), t) for t in x)

    def rigid(x):
        values = set(x)
        if len(values) != len(x):
            return False
        for a, phi in product(group, automorphisms):
            if a == identity and phi is automorphisms[0]:
                continue
            if {mul(a, phi(t)) for t in values} == values:
                return False
        return True

    points = [(identity, a, b) for a, b in product(group, repeat=2)]
    base = {}
    coordinate_orders = tuple(permutations(range(3)))
    for point in points:
        stabilisers = [
            (phi, order)
            for phi, order in product(automorphisms, coordinate_orders)
            if normalise(tuple(phi(point[i]) for i in order)) == point
        ]
        base[point] = len(stabilisers) == 1
        assert base[point] == rigid(point)

    two_bases = 0
    for x, y in product(points, repeat=2):
        z = tuple(mul(a, inv(b)) for a, b in zip(x, y))
        assert base[normalise(z)] == rigid(z)
        assert normalise(tuple(mul(a, b) for a, b in zip(z, y))) == x
        two_bases += base[x] and base[normalise(z)]
    print(f"Coset test covered {len(points)**2} ordered cases, {two_bases} with two bases.")
    assert (two_bases > 0) == expect_positive


def check_controls():
    # S3 is centerless and all its automorphisms are inner.
    s3 = tuple(permutations(range(3)))

    def compose(a, b):
        return tuple(a[b[i]] for i in range(3))

    def invert(a):
        return tuple(a.index(i) for i in range(3))

    inner = tuple(
        lambda t, b=b: compose(compose(b, t), invert(b)) for b in s3
    )
    check_cosets(s3, compose, invert, inner, expect_positive=False)

    # The cyclic group of order 11 provides positive base controls.
    multipliers = tuple(lambda t, b=b: b * t % 11 for b in range(1, 11))
    check_cosets(tuple(range(11)), lambda a, b: (a + b) % 11,
                 lambda a: -a % 11, multipliers, expect_positive=True)


if __name__ == "__main__":
    check_bounds()
    check_controls()
