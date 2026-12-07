"""Independent exact replay from catalogue vertices and facet incidences."""
import argparse
import json
import random
import tarfile
import xml.etree.ElementTree as ET
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from math import comb, factorial, gcd, lcm, prod
from pathlib import Path


# Lorenz–Nill Table 1, restricted to 3 <= d <= 10 and d+1-r <= 5.
EXPECTED = {
    3: {1: 18, 2: 3, 4: 1}, 4: {1: 124, 2: 4, 3: 1, 5: 1},
    5: {1: 866, 2: 12, 3: 2, 6: 1}, 6: {2: 28, 3: 3, 4: 1, 7: 1},
    7: {3: 4, 4: 2, 8: 1}, 8: {4: 2, 5: 1, 9: 1},
    9: {5: 2, 10: 1}, 10: {6: 1, 11: 1},
}


def integer_row(items):
    values = list(map(Fraction, items.split()))
    common = lcm(*(x.denominator for x in values))
    integers = [int(x * common) for x in values]
    divisor = gcd(*integers[1:])
    if not divisor or integers[0] % divisor:
        raise ValueError(f"Facet has nonintegral constant after making its normal primitive: {items}")
    return tuple(x // divisor for x in integers)


def members(path, dimension, indices):
    with tarfile.open(path, "r|gz") as archive:
        for member in archive:
            if not member.isfile() or not member.name.endswith(".poly"):
                continue
            name = Path(member.name).stem
            index = int(name.split("-")[2]) if name.startswith("gor-") else 1
            if index not in indices:
                continue
            root = ET.parse(archive.extractfile(member)).getroot()
            properties = {node.attrib["name"]: node for node in root.findall("{*}property")}
            vertices = []
            for row in properties["VERTICES"].findall("{*}m/{*}v"):
                homogeneous, *point = map(Fraction, row.text.split())
                if homogeneous != 1 or len(point) != dimension or any(v.denominator != 1 for v in point):
                    raise ValueError(f"Invalid vertex for {name}")
                vertices.append(tuple(map(int, point)))
            facets = [integer_row(row.text) for row in properties["FACETS"].findall("{*}m/{*}v")]
            if len(set(facets)) != len(facets) or len(set(vertices)) != len(vertices):
                raise ValueError(f"Repeated geometry for {name}")
            center = (0,) * dimension
            if index > 1:
                raw = tuple(map(int, properties["GORENSTEIN_VECTOR"].find("{*}v").text.split()))
                if (raw[0] != 1 or len(raw) != dimension + 1
                        or int(properties["GORENSTEIN_INDEX"].attrib["value"]) != index):
                    raise ValueError(f"Wrong index or center format for {name}")
                center = raw[1:]
            if any(row[0] * index + dot(row[1:], center) != 1 for row in facets):
                raise ValueError(f"Wrong facet distances at codegree for {name}")
            yield name, index, vertices, facets


def dot(left, right):
    return sum(a * b for a, b in zip(left, right, strict=True))


def determinant(rows):
    a = [list(row) for row in rows]
    prev = sign = 1
    for i in range(len(a) - 1):
        pivot_row = next((j for j in range(i, len(a)) if a[j][i]), None)
        if pivot_row is None:
            return 0
        if pivot_row != i:
            a[i], a[pivot_row] = a[pivot_row], a[i]
            sign = -sign
        pivot = a[i][i]
        for j in range(i + 1, len(a)):
            for k in range(i + 1, len(a)):
                a[j][k] = (pivot * a[j][k] - a[j][i] * a[i][k]) // prev
        prev = pivot
    return sign * a[-1][-1]


def geometry(vertices, facets):
    dimension = len(vertices[0])
    faces = defaultdict(list)
    for i, point in enumerate(vertices):
        slacks = [row[0] + dot(row[1:], point) for row in facets]
        incident = tuple(j for j, slack in enumerate(slacks) if slack == 0)
        if min(slacks) < 0 or len(incident) != dimension:
            raise ValueError(f"Nonfeasible or nonsimple vertex: {point}")
        if abs(determinant([facets[j][1:] for j in incident])) != 1:
            raise ValueError(f"Nonunimodular vertex: {point}")
        for k in range(dimension):
            faces[incident[:k] + incident[k + 1:]].append(i)
    directions = [[] for _ in vertices]
    for endpoints in faces.values():
        if len(endpoints) != 2:
            raise ValueError(f"Expected two endpoints for an edge: {endpoints}")
        a, b = endpoints
        edge = tuple(y - x for x, y in zip(vertices[a], vertices[b], strict=True))
        length = gcd(*edge)
        step = tuple(x // length for x in edge)
        directions[a].append(step)
        directions[b].append(tuple(-x for x in step))
    return directions


@lru_cache(maxsize=None)
def todd_series(dimension):
    # Coefficients of z/(exp(z)-1), computed by formal series inversion.
    coeffs = [Fraction(1)]
    for k in range(1, dimension + 1):
        coeffs.append(-sum(coeffs[k - j] / factorial(j + 1) for j in range(1, k + 1)))
    scale = lcm(*(c.denominator for c in coeffs))
    return scale, tuple(int(c * scale) for c in coeffs)


def brion_counts(vertices, directions, count):
    dimension = len(vertices[0])
    rng = random.Random(20261207)
    for _ in range(100):
        generic = tuple(rng.randrange(-1000, 1001) for _ in range(dimension))
        weights = [[dot(generic, step) for step in row] for row in directions]
        if all(all(row) for row in weights):
            break
    else:
        raise ValueError("No specializing vector found")
    scale, todd = todd_series(dimension)
    common = scale ** dimension * factorial(dimension)
    result = [Fraction(0) for _ in range(count)]
    for vertex, row in zip(vertices, weights, strict=True):
        series = [1] + [0] * dimension
        for weight in row:
            term = [x * weight ** j for j, x in enumerate(todd)]
            series = [sum(series[i] * term[k - i] for i in range(k + 1))
                      for k in range(dimension + 1)]
        coefficients = [series[dimension - j] * (factorial(dimension) // factorial(j))
                        for j in range(dimension + 1)]
        denom = (-1) ** dimension * common * prod(row)
        linear = dot(generic, vertex)
        for k in range(count):
            numerator = 0
            for coefficient in reversed(coefficients):
                numerator = numerator * (k * linear) + coefficient
            result[k] += Fraction(numerator, denom)
    if result[0] != 1 or any(x.denominator != 1 or x <= 0 for x in result):
        raise ArithmeticError(f"Brion specialization did not give positive integers: {result}")
    return list(map(int, result))


def expected_from_counts(counts, dimension, degree):
    # Half of h* determines the rest by the checked Gorenstein condition.
    h = []
    for k, count in enumerate(counts):
        h.append(count - sum(h[j] * comb(dimension + k - j, dimension) for j in range(k)))
    tail = h if degree % 2 else h[:-1]
    hstar = h + tail[::-1]
    gamma = [1]
    if degree >= 2:
        gamma.append(h[1] - degree)
    if degree >= 4:
        gamma.append(h[2] - comb(degree, 2) - (degree - 2) * gamma[1])
    return hstar, gamma


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data-dir", type=Path, default=Path(".scratch"))
    parser.add_argument("--reference", type=Path, default=Path("data/degree5-normaliz.jsonl"))
    args = parser.parse_args()
    normaliz = {}
    for line in args.reference.read_text().splitlines():
        row = json.loads(line)
        if "name" in row:
            key = row["d"], row["index"], row["name"]
            if key in normaliz:
                raise ValueError(f"Repeated Normaliz row {key}")
            normaliz[key] = row["hstar"], row["gamma"]
    for dimension, expected in EXPECTED.items():
        catalogue_list = [(args.data_dir / f"dim{dimension:02}.tgz", set(expected) - {1})]
        if 1 in expected:
            catalogue_list.append((args.data_dir / f"fano-v{dimension}d.tgz", {1}))
        checked = Counter()
        for source, indices in catalogue_list:
            for name, index, vertices, facets in members(source, dimension, indices):
                degree = dimension + 1 - index
                directions = geometry(vertices, facets)
                counts = brion_counts(vertices, directions, 1 + degree // 2)
                hstar, gamma = expected_from_counts(counts, dimension, degree)
                if (hstar, gamma) != normaliz.pop((dimension, index, name)) or min(gamma) < 0:
                    raise ArithmeticError(f"Disagreement or negative gamma for {name}")
                print(json.dumps({"name": name, "d": dimension, "index": index,
                                  "counts": counts, "hstar": hstar, "gamma": gamma}), flush=True)
                checked[index] += 1
        if dict(checked) != expected:
            raise ValueError(f"Wrong number of catalogue rows: {checked} vs {expected}")
    if normaliz:
        raise ValueError("Unverified Normaliz rows remain")


if __name__ == "__main__":
    main()
