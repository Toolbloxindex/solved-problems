"""Replay the control arithmetic in prime cyclotomic integer rings."""
import ast
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
TERM = re.compile(r"([+-]?)(?:(\d+)\*)?E\((\d+)\)(?:\^(\d+))?|([+-]?\d+)")
EXPECTED_DEGREES = {
    "S4": [1, 3],
    "S5": [1, 4, 5],
    "PSL2(7)": [],
    "A6": [],
    "SL2(3)": [],
}


class PrimeCyclotomic:
    """Represent vectors modulo x**p - 1 and 1 + x + ... + x**(p-1)."""

    def __init__(self, expressions):
        conductors = {int(p) for expr in expressions for p in re.findall(r"E\((\d+)\)", expr)}
        if not conductors <= {3, 5, 7} or len(conductors) > 1:
            raise ValueError(f"Unexpected control conductors: {conductors}")
        self.p = next(iter(conductors), 2)
        self.zero = self.constant(0)

    def normalize(self, values):
        return tuple(value - values[-1] for value in values)

    def constant(self, value):
        return (value,) + (0,) * (self.p - 1)

    def parse(self, expr):
        expr = expr.replace(" ", "")
        values = [0] * self.p
        offset = 0
        while offset < len(expr):
            match = TERM.match(expr, offset)
            if match is None:
                raise ValueError(f"Invalid GAP value: {expr}")
            sign, factor, conductor, power, integer = match.groups()
            if conductor is None:
                values[0] += int(integer)
            else:
                assert int(conductor) == self.p
                values[int(power or "1") % self.p] += (-1 if sign == "-" else 1) * int(factor or "1")
            offset = match.end()
        return self.normalize(values)

    def scale(self, a, n):
        return tuple(n * value for value in a)

    def conjugate_product(self, a, b):
        values = [0] * self.p
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                values[(i - j) % self.p] += x * y
        return self.normalize(values)

    def inner(self, a, b, weights):
        products = (self.scale(self.conjugate_product(x, y), w) for x, y, w in zip(a, b, weights))
        return tuple(map(sum, zip(*products)))


def check_table(label, header, expressions, logged_hits):
    n, sizes, degrees = header
    k = len(sizes)
    assert sum(sizes) == n and sizes[0] == 1
    assert len(expressions) == k and all(len(row) == k for row in expressions)
    field = PrimeCyclotomic(value for row in expressions for value in row)
    rows = [[field.parse(value) for value in row] for row in expressions]
    assert [row[0] for row in rows] == [field.constant(d) for d in degrees]
    for i, a in enumerate(rows):
        for j, b in enumerate(rows):
            assert field.inner(a, b, sizes) == field.constant(n if i == j else 0)
    columns = list(zip(*rows))
    for i, a in enumerate(columns):
        for j, b in enumerate(columns):
            assert n % sizes[i] == 0
            assert field.inner(a, b, [1] * k) == field.constant(n // sizes[i] if i == j else 0)

    found = {}
    for i, j in combinations(range(k), 2):
        a, b = rows[i], rows[j]
        d, e = degrees[i], degrees[j]
        plus, minus = [], []
        for c, (x, y) in enumerate(zip(a, b)):
            if x == y == field.zero:
                continue
            if (x == field.zero) != (y == field.zero):
                break
            if field.scale(x, e) == field.scale(y, d):
                plus.append(c)
            elif field.scale(x, d) == field.scale(y, -e):
                minus.append(c)
            else:
                break
        else:
            assert plus and minus and plus[0] == 0
            weights = [sizes[c] if c in plus else 0 for c in range(k)]
            mass = Fraction(e * e, d * d + e * e)
            assert field.inner(b, b, weights) == field.constant(n * mass)
            found[(i + 1, j + 1)] = ([c + 1 for c in plus], mass)
    assert found == logged_hits, (label, found, logged_hits)
    base = label.removesuffix("-library")
    assert sorted(degrees[i - 1] for i, _ in found) == EXPECTED_DEGREES[base]
    assert all(degrees[i - 1] == degrees[j - 1] for i, j in found)
    print(f"{label}\t{k * (k - 1) // 2}\t{len(found)}")


def main():
    headers, rows, hits, counts = {}, {}, {}, {}
    for line in (ROOT / "data" / "controls.tsv").read_text().splitlines():
        kind, label, *fields = line.split("\t")
        if kind == "CONTROL":
            n, sizes, degrees = fields
            assert label not in headers
            headers[label] = (int(n), ast.literal_eval(sizes), ast.literal_eval(degrees))
            rows[label], hits[label] = [], {}
        elif kind == "ROW":
            index, values = fields
            assert int(index) == len(rows[label]) + 1
            rows[label].append([value.strip() for value in values.strip()[1:-1].split(",")])
        elif kind == "HIT":
            i, j, d, e, classes, mass = fields
            assert int(d) == headers[label][2][int(i) - 1]
            assert int(e) == headers[label][2][int(j) - 1]
            hits[label][tuple(sorted((int(i), int(j))))] = (ast.literal_eval(classes), Fraction(mass))
        elif kind == "CONTROL_TOTAL":
            k, comparisons, hit_count = map(int, fields)
            assert comparisons == k * (k - 1) // 2
            counts[label] = (k, hit_count)
    assert set(headers) == set(counts) == set(EXPECTED_DEGREES) | {
        f"{label}-library" for label in EXPECTED_DEGREES
    }
    for label, header in headers.items():
        assert counts[label] == (len(rows[label]), len(hits[label]))
        check_table(label, header, rows[label], hits[label])


if __name__ == "__main__":
    main()
