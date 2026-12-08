"""Check the two source complexes and small closed-fiber Koszul algebras."""
from collections import Counter
import itertools
import json

from groebner import add, groebner_quotient
from koszul import Field, Koszul, Quotient, clear_caches


def polynomial(expression, names):
    terms = {}
    for term in expression.replace("-", "+-").split("+"):
        if term in ("", "0"):
            continue
        sign = -1 if term.startswith("-") else 1
        exponent = tuple(term.count(name) for name in names)
        terms[exponent] = terms.get(exponent, 0) + sign
    return {exponent: value for exponent, value in terms.items() if value}


def matrix(rows, names, transpose=False):
    parsed = [[polynomial(entry, names) for entry in row.split()] for row in rows]
    return list(zip(*parsed, strict=True)) if transpose else parsed


def source_complex(multiplicity):
    if multiplicity == 3:
        names = "xyabcd"
        weights = (1,) * len(names)
        matrices = [
            (["aax+aby+cxy+dyy abx+bby-cxx-dxy axx+bxy xxx axy+byy xxy xyy yyy"], False),
            ([
                "-b -x 0 0 -y 0 0 0 0 0 0 0",
                "a 0 -x 0 0 -y 0 0 0 0 0 0",
                "c a b -x 0 0 -y 0 0 0 0 0",
                "0 0 -c a 0 0 0 0 -y 0 0 0",
                "d 0 0 0 a b x -x 0 -y 0 0",
                "0 c -d b 0 -c 0 a x 0 -y 0",
                "0 d 0 0 c -d 0 b 0 a x -y",
                "0 0 0 0 d 0 0 0 0 b 0 x",
            ], False),
            ([
                "x y 0 0 0 0",
                "-b 0 y 0 0 0",
                "a 0 0 y 0 0",
                "c 0 0 0 y 0",
                "0 -b -x 0 0 0",
                "0 a 0 -x 0 0",
                "0 c a b -x 0",
                "d c 0 0 -x y",
                "0 0 0 -c a 0",
                "0 d 0 0 0 -x",
                "0 0 c -d b a",
                "0 0 d 0 0 b",
            ], False),
            (["-y x -b a c d"], True),
        ]
    else:
        names = "xyabcde"
        weights = (1, 1, 2, 2, 2, 2, 2)
        matrices = [
            (["axx+bxy xxxx axy+byy xxxy xxyy xyyy yyyy aax+aby+cxxy+dxyy+eyyy abx+bby-cxxx-dxxy-exyy"], False),
            ([
                "-y 0 x 0 0 0 0 0 0",
                "0 -y 0 x 0 0 0 0 0",
                "0 0 0 -y x 0 0 0 0",
                "0 0 0 0 -y x 0 0 0",
                "0 0 0 0 0 -y x 0 0",
                "-a 0 0 -c -d -e 0 x 0",
                "-b c 0 d e 0 0 0 x",
                "-xx a 0 b 0 0 0 0 0",
                "0 0 -a 0 -c -d -e y 0",
                "0 0 -b c d e 0 0 y",
                "0 0 -xx a b 0 0 0 0",
                "0 0 -xy 0 a b 0 0 0",
                "0 0 -yy 0 0 a b 0 0",
                "cx+dy 0 ey 0 0 0 0 -b a",
            ], True),
            ([
                "a b xx 0 0 dx cx+dy",
                "0 -c -a 0 0 0 0",
                "c -d -b -a 0 0 0",
                "d -e 0 -b -a 0 0",
                "e 0 0 0 -b 0 0",
                "-y 0 0 0 0 b 0",
                "0 -y 0 0 0 -a 0",
                "0 0 -y 0 0 c 0",
                "x 0 0 0 0 0 b",
                "0 x 0 0 0 0 -a",
                "0 0 x -y 0 d c",
                "0 0 0 x -y e d",
                "0 0 0 0 x 0 e",
                "0 0 0 0 0 x y",
            ], False),
            (["-b a -c -d -e -y x"], True),
        ]
    return weights, [matrix(rows, names, transpose) for rows, transpose in matrices]


def verify_shifts(multiplicity):
    weights, matrices = source_complex(multiplicity)
    field = Field(0)
    for left, right in itertools.pairwise(matrices):
        for row in left:
            for column in zip(*right, strict=True):
                entry = {}
                for first, second in zip(row, column, strict=True):
                    for power_a, scalar_a in first.items():
                        for power_b, scalar_b in second.items():
                            field.add_scaled(entry, {add(power_a, power_b): scalar_a}, scalar_b)
                assert not entry, (multiplicity, entry)

    shifts = [[0]]
    for differential in matrices:
        source_shifts = []
        for column in zip(*differential, strict=True):
            degrees = {
                shift + sum(weight * power for weight, power in zip(weights, exponent, strict=True))
                for shift, entry in zip(shifts[-1], column, strict=True)
                for exponent in entry
            }
            assert len(degrees) == 1, (multiplicity, degrees)
            source_shifts.append(degrees.pop())
        shifts.append(source_shifts)
    excess = [degree - i for i, shifts_i in enumerate(shifts) if i for degree in shifts_i]
    assert max(excess) < 2 * min(excess)
    return dict(multiplicity=multiplicity, shifts=shifts, excess=[min(excess), max(excess)])


def subspaces(prime):
    """Enumerate row-reduced bases of subspaces of the three quadrics."""
    for rank in range(4):
        for pivots in itertools.combinations(range(3), rank):
            locations = [(i, j) for i, pivot in enumerate(pivots)
                         for j in range(pivot + 1, 3) if j not in pivots]
            for values in itertools.product(range(prime), repeat=len(locations)):
                basis = [[int(j == pivot) for j in range(3)] for pivot in pivots]
                for (i, j), value in zip(locations, values, strict=True):
                    basis[i][j] = value
                yield basis


def fiber_census(prime):
    counts = Counter()
    for basis in subspaces(prime):
        generators = [{(a, 2-a): c for a, c in enumerate(row) if c} for row in basis]
        generators += [{(a, 3-a): 1} for a in range(4)]
        quotient, _, _ = groebner_quotient(Field(prime), 2, generators)
        result = Koszul(quotient).analyze(lambda i: i+2)
        ci = sum(n for degree, n in result["betti"].items() if degree.startswith("1,")) == 2
        assert ci == bool(result["nonzero_pairs"])
        counts[f"{len(basis)} quadrics, CI {ci}"] += 1
        clear_caches()
    assert sum(counts.values()) == 2 * (prime**2 + prime + 1) + 2
    return dict(characteristic=prime, counts=dict(counts))


def excluded_embedded_case(prime):
    field = Field(prime)
    quotient, _, cap = groebner_quotient(field, 3,
        [{(2, 0, 0): 1}, {(0, 2, 0): 1}, {(1, 1, 1): 1}])
    result = Koszul(quotient).analyze(lambda _: cap)
    assert result["nonzero_pairs"]
    return dict(characteristic=prime, nonzero_pair_count=len(result["nonzero_pairs"]),
                betti=result["betti"])



def depth_one_fourfold(prime):
    field = Field(prime)
    # A=k[u,v,s,t], J=(u^2,v^2,us+vt), with x^2,xy,y^2 mapping to J's generators.
    forms = [{(2, 0, 0, 0): 1}, {(0, 2, 0, 0): 1},
             {(1, 0, 1, 0): 1, (0, 1, 0, 1): 1}]
    coefficient_quotient, _, cap = groebner_quotient(field, 4, forms)
    coefficient_koszul = Koszul(coefficient_quotient)
    expected = Counter({(1, 3): 4, (2, 4): 3})
    for i in range(2, 5):
        for degree in range(i+1, cap+1):
            count = len(coefficient_koszul.homology(i, degree))
            if count:
                for j, multiple in enumerate((1, 2, 1)):
                    expected[i-1+j, degree+j] += multiple * count

    def quotient_image(monomial):
        a, b, *coefficients = monomial
        if a+b < 2:
            return {monomial: 1}
        if a+b == 2:
            return {(2, 0) + add(coefficients, term): value
                    for term, value in forms[b].items()}
        return {}

    koszul = Koszul(Quotient(field, 6, quotient_image))
    # Scan through one internal degree beyond the largest predicted shift.
    max_degree = max(degree for _, degree in expected)
    actual = {(i, degree): len(classes)
              for i in range(1, 7) for degree in range(i+1, max_degree+2)
              if (classes := koszul.homology(i, degree))}
    assert actual == expected and max(i for i, _ in actual) == 5
    clear_caches()
    return dict(characteristic=prime, depth_one_fourfold={
        f"{i},{degree}": value for (i, degree), value in actual.items()})


def main():
    for multiplicity in (3, 4):
        print(json.dumps(verify_shifts(multiplicity), sort_keys=True))
    for prime in (2, 3):
        print(json.dumps(fiber_census(prime), sort_keys=True))
    for prime in (0, 2, 3):
        print(json.dumps(excluded_embedded_case(prime), sort_keys=True))
        print(json.dumps(depth_one_fourfold(prime), sort_keys=True))


if __name__ == "__main__":
    main()
