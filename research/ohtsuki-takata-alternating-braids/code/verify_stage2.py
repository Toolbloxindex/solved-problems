"""Replay the eight-crossing oriented normalization and exclude x7=2."""

from collections import Counter
import json
from itertools import zip_longest
from math import gcd
from pathlib import Path


# The clockwise rays are NW, NE, SE, SW. None represents an omitted ray.
# Label 0 here means x_0=1, not the actual label zero.
RAYS = (
    (None, 0, None, 0),
    (0, None, 1, 0),
    (1, 2, 3, 4),
    (0, 4, 5, 0),
    (0, 5, 6, 0),
    (6, 3, 7, None),
    (0, None, 0, None),
    (0, 7, 2, 0),
)
WORD = [-1, -1, 2, -1, -1, 2, -1, 2]
FLATTENING = "0100201001000020"

# Segment endpoints read from the braid and its two nested returns, with
# the first strand temporarily closed to trace the faces.
SEGMENTS = (
    "1A7D 1B8D 1C2B 1D2A 2C3A 2D4A 3B8C 3C6B "
    "3D4B 4C5B 4D5A 5C6A 5D7A 6C8B 6D7B 7C8A"
).split()
FACES = (
    "1A 8D 7C", "1B 2B 3A 8C", "1C 2A", "1D 7D 5D 4D 2D",
    "2C 4A 3D", "3B 6B 8B", "3C 4B 5B 6A", "4C 5A",
    "5C 7A 6D", "6C 7B 8A",
)
# GY §3.2: collapses at the far ends of the infinity and zero segments,
# followed by identifications along the two faces at the cut.
MERGES = (
    "C2 O1 U2 U8", "R2 R3 O2 U4", "C6 O6", "R9 R10 U6",
    "O4 U5", "O5 O8 U7",
)


def next_ray(ray):
    return ray[0] + "ABCD"[("ABCD".index(ray[1]) + 1) % 4]


def verify_edge_rows(corners, stored):
    mate = {}
    for pair in SEGMENTS:
        a, b = pair[:2], pair[2:]
        mate[a], mate[b] = b, a
    region = {}
    for i, face in enumerate(FACES, 1):
        cycle = face.split()
        assert [mate[next_ray(ray)] for ray in cycle] == cycle[1:] + cycle[:1]
        for ray in cycle:
            region[ray] = f"R{i}"
    assert len(region) == len(mate) == 32
    for ray in mate:
        assert region[ray] != region[next_ray(next_ray(ray))]

    def is_over(ray):
        return ray[1] in ("BD" if WORD[int(ray[0]) - 1] < 0 else "AC")

    def arcs(ray):
        a, b = ray, mate[ray]
        assert is_over(a) != is_over(b)
        return ("O" + a[0], "U" + b[0]) if is_over(a) else ("O" + b[0], "U" + a[0])

    classes = {name: group.split()[0] for group in MERGES for name in group.split()}
    incidences = []
    for crossing, direction, *_ in corners:
        a = str(crossing + 1) + "ABCD"[direction]
        b = next_ray(a)
        oa, ua = arcs(a)
        ob, ub = arcs(b)
        edge_pairs = (("C" + a[0], region[a]), (oa, ub), (ua, ob))
        assert not {"R1", "R4", "O7", "U1"}.intersection(e for pair in edge_pairs for e in pair)
        incidences.extend(Counter(classes.get(edge, edge) for edge in pair) for pair in edge_pairs)
    edges = set().union(*incidences)
    rows = sorted(tuple(pair[e] for pair in incidences) for e in edges)
    assert rows == sorted(tuple(row) for row in stored)
    return rows


def add_monomial(product, monomial, power=1):
    for unit, exponent in monomial.items():
        product[unit] += power * exponent


def items(product):
    return {key: value for key, value in product.items() if value}


def ratios(a, b):
    """Return x_a/x_b, 1-x_a/x_b modulo sign, and the sign of the latter."""
    ratio = Counter({("x", a): 1, ("x", b): -1})
    factor = Counter({tuple(sorted((a, b))): 1, ("x", b): -1})
    for term in (ratio, factor):
        term.pop(("x", 0), None)
    return ratio, factor, (1 if b < a else -1)


def verify_monomials():
    data = json.loads((Path(__file__).parent.parent / "data/replay.json").read_text())["8_16"]
    corners = []
    units = []
    critical = [Counter() for _ in range(7)]
    critical_sign = [1] * 7
    for j, (nw, ne, se, sw) in enumerate(RAYS):
        rays = nw, ne, se, sw
        for direction, a in enumerate(rays):
            b = rays[(direction + 1) % 4]
            if a is None or b is None or a == b:
                continue
            first_over = direction % 2 == (1 if WORD[j] < 0 else 0)
            corners.append([j, direction, a, b, -1 if first_over else 1])
            z, one_minus_z, _ = ratios(a, b)
            units.append((z, one_minus_z))
            _, factor, sign = ratios(b, a) if first_over else ratios(a, b)
            if a:
                add_monomial(critical[a - 1], factor, -1)
                critical_sign[a - 1] *= sign
            if b:
                add_monomial(critical[b - 1], factor)
                critical_sign[b - 1] *= sign
    assert corners == data["corners"]
    assert WORD == data["word"]
    assert len(FLATTENING) == len(units) == 16

    slots = [int(c) for c in FLATTENING]
    rows = verify_edge_rows(corners, data["gluing_triples"][:-1])
    for row in rows:
        assert sum(row[3 * i + slot] for i, slot in enumerate(slots)) == 2

    # Crossing factors, in diagram order. Each ratio is under/over.
    factors = [
        (2, 3, 1), (4, 1, 1), (5, 4, 1),
        (6, 5, 1), (3, 7, 1), (7, 2, 1),
        # Cap 2 and cup 2 are empty at the top and (1-1/x2)^-1 below.
        (0, 2, -1),
        # Cap 3, then cup 3.
        (2, 1, 1), (2, 3, -1), (0, 2, 1), (7, 2, -1),
    ]
    printed = Counter()
    for a, b, _ in factors[:6]:
        add_monomial(printed, ratios(a, b)[0])
    assert items(printed) == items(ratios(6, 1)[0])
    reverse = Counter()
    for a, b in ((1, 4), (4, 5), (5, 6)):
        add_monomial(reverse, ratios(a, b)[0], 2)
    assert items(reverse) == {("x", 1): 2, ("x", 6): -2}

    residual = Counter()
    for a, b, power in factors:
        add_monomial(residual, ratios(a, b)[1], power)
    for a, b in ((3, 2), (7, 3), (2, 7)):
        add_monomial(residual, ratios(a, b)[0], 2)
    for (z, one_minus_z), slot in zip(units, slots, strict=True):
        # z times the selected zeta, modulo sign.
        if slot == 1:
            add_monomial(residual, z)
        if slot != 0:
            add_monomial(residual, one_minus_z, -1)
    expected = Counter()
    add_monomial(expected, ratios(3, 7)[1])
    add_monomial(expected, ratios(7, 2)[1], -1)
    assert items(residual) == items(expected)
    add_monomial(residual, ratios(7, 0)[1])
    assert items(residual) == items(critical[6])

    expected_critical = (
        "14 01^-1 12^-1",
        "x3 12 27 x1^-1 02^-1 23^-1",
        "x7 23 36 x6^-1 34^-1 37^-1",
        "x1 04 34 x3^-1 14^-1 45^-1",
        "45 x4^-1 56^-1",
        "x6 56 x5^-1 06^-1 36^-1",
        "x2 07 37 x7^-1 27^-1",
    )
    for equation, encoding in zip(critical, expected_critical, strict=True):
        expected = {}
        for term in encoding.split():
            unit, sep, exponent = term.partition("^")
            key = ("x", int(unit[1])) if unit[0] == "x" else tuple(map(int, unit))
            expected[key] = int(exponent) if sep else 1
        assert items(equation) == expected
    assert critical_sign == [1, 1, -1, -1, -1, -1, -1]
    print("16 corners and 16 edge rows independently matched; one-hot flattening verified")
    print("Oriented normalization and seven signed critical equations verified")


# Integer polynomials in ascending order of degree.
def trim(poly):
    poly = list(poly)
    while poly and poly[-1] == 0:
        poly.pop()
    return tuple(poly)


def plus(a, b):
    return trim(x + y for x, y in zip_longest(a, b, fillvalue=0))


def scale(a, k):
    return trim(k * x for x in a)


def minus(a, b):
    return plus(a, scale(b, -1))


def times(*polys):
    product = (1,)
    for poly in polys:
        result = [0] * (len(product) + len(poly) - 1)
        for i, x in enumerate(product):
            for j, y in enumerate(poly):
                result[i + j] += x * y
        product = trim(result)
    return product


def primitive(poly):
    if not poly:
        return poly
    content = gcd(*poly)
    return tuple(x // (content if poly[-1] > 0 else -content) for x in poly)


def remainder(a, b):
    while a and len(a) >= len(b):
        shift = (0,) * (len(a) - len(b))
        a = primitive(minus(scale(a, b[-1]), shift + scale(b, a[-1])))
    return a


def polynomial_gcd(a, b):
    a, b = primitive(a), primitive(b)
    while b:
        a, b = b, remainder(a, b)
    return a


def verify_exclusion():
    # Assume (a,b,c,d,e,f,g)=(x1,...,x7) and g=2.
    # Equations 7 and 2 give c=4(b-1)/b and a=4b/(b+2).
    # Equation 1 gives d=a-(1-a)(a-b).
    b = (0, 1)
    a_num, a_den = (0, 4), (2, 1)
    c_num, c_den = (-4, 4), b
    d_num, d_den = (0, 4, 12, -3), times(a_den, a_den)
    assert times(d_num, a_den, a_den) == times(
        d_den, minus(times(a_num, a_den), times(minus(a_den, a_num), minus(a_num, times(b, a_den))))
    )

    # Equations 4 and 5 give e=d+a(1-d)(c-d)/(c(a-d)) and f=e+(d-e)/d.
    a_minus_d_num = minus(times(a_num, d_den), times(d_num, a_den))
    c_minus_d_num = minus(times(c_num, d_den), times(d_num, c_den))
    e_num = plus(
        times(d_num, c_num, a_minus_d_num),
        times(a_num, minus(d_den, d_num), c_minus_d_num),
    )
    e_den = times(c_num, d_den, a_minus_d_num)
    f_num = plus(times(e_num, d_num), minus(times(d_num, e_den), times(e_num, d_den)))
    f_den = times(e_den, d_num)

    # Q is nonzero at an admissible solution by the substitutions and exclusions.
    Q = times(c_den, d_den, e_den, f_den)
    B = times(b, Q)
    C = times(c_num, d_den, e_den, f_den)
    D = times(d_num, c_den, e_den, f_den)
    E = times(e_num, c_den, d_den, f_den)
    F = times(f_num, c_den, d_den, e_den)
    eq3 = plus(times((2,), minus(B, C), minus(C, F), Q), times(F, minus(C, D), minus(C, scale(Q, 2))))
    eq6 = plus(times(F, minus(E, F), Q), times(E, minus(Q, F), minus(C, F)))
    assert eq3 and eq6 and Q
    common = polynomial_gcd(eq3, eq6)
    # The differences b-1, b-2 and c-d occur in essential corners.
    degree = len(common) - 1
    forbidden = times(Q, (-1, 1), (-2, 1))
    denominator_power = times(*([forbidden] * degree))
    assert remainder(denominator_power, common), "negative control requires c-d"
    excluded_power = times(denominator_power, *([minus(C, D)] * degree))
    assert not remainder(excluded_power, common)
    print(f"degrees of cleared equations: {len(eq3)-1}, {len(eq6)-1}")
    print(f"gcd degree: {degree}; every gcd root is a denominator zero or c=d")
    print("x7=2 is impossible for a nondegenerate solution of the seven equations")


if __name__ == "__main__":
    verify_monomials()
    verify_exclusion()
