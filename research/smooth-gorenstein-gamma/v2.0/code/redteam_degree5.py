"""Count the degree-five catalogue by exact inequality slicing.

This review checker imports neither of the original counters. Run it from the
campaign directory after verifying the input archives with code/fetch_inputs.sh.
"""

import json
import tarfile
import xml.etree.ElementTree as ET
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb, lcm
from pathlib import Path


# Transcribed from Lorenz–Nill Table 1 for 3 <= d <= 10 and d + 1 - r <= 5.
TABLE = {
    3: (18, 3, 0, 1),
    4: (124, 4, 1, 0, 1),
    5: (866, 12, 2, 0, 0, 1),
    6: (28, 3, 1, 0, 0, 1),
    7: (4, 2, 0, 0, 0, 1),
    8: (2, 1, 0, 0, 0, 1),
    9: (2, 0, 0, 0, 0, 1),
    10: (1, 0, 0, 0, 0, 1),
}


def matrix(property_element):
    return [tuple(map(Fraction, field.text.split()))
            for field in property_element.findall("{*}m/{*}v")]


def archive_cases(path, dimension, reflexive):
    with tarfile.open(path, "r:gz") as archive:
        for member in archive:
            if not member.isfile() or not member.name.endswith(".poly"):
                continue
            document = ET.parse(archive.extractfile(member)).getroot()
            props = {field.attrib["name"]: field for field in document.findall("{*}property")}
            index = 1 if reflexive else int(props["GORENSTEIN_INDEX"].attrib["value"])
            if not 0 <= dimension + 1 - index <= 5:
                continue
            vertices = []
            for lead, *row in matrix(props["VERTICES"]):
                assert lead == 1 and len(row) == dimension
                assert all(x.denominator == 1 for x in row)
                vertices.append(tuple(map(int, row)))
            inequalities = []
            for row in matrix(props["FACETS"]):
                assert len(row) == dimension + 1
                scale = lcm(*(x.denominator for x in row))
                inequalities.append(tuple(int(x * scale) for x in row))
            yield (dimension, index, Path(member.name).stem), vertices, inequalities


def inverse(rows):
    size = len(rows)
    augmented = [[*map(Fraction, row), *(Fraction(i == j) for j in range(size))]
                 for i, row in enumerate(rows)]
    for i in range(size):
        pivot = next(j for j in range(i, size) if augmented[j][i])
        augmented[i], augmented[pivot] = augmented[pivot], augmented[i]
        divisor = augmented[i][i]
        augmented[i] = [value / divisor for value in augmented[i]]
        for j, row in enumerate(augmented):
            if j != i and row[i]:
                scale = row[i]
                augmented[j] = [a - scale * b for a, b in zip(row, augmented[i], strict=True)]
    return [row[size:] for row in augmented]


def certified_box(vertices, facets):
    """Verify each box wall as a nonnegative combination of tight inequalities."""
    dimension = len(vertices[0])
    inverse_at = {}
    boxes = []
    for axis in range(dimension):
        endpoints = []
        for direction in (-1, 1):
            vertex = max(vertices, key=lambda v: direction * v[axis])
            if vertex not in inverse_at:
                slacks = [constant + sum(a * x for a, x in zip(row, vertex, strict=True))
                          for constant, *row in facets]
                assert min(slacks) == 0
                rows = [facet[1:] for facet, slack in zip(facets, slacks, strict=True) if slack == 0]
                assert len(rows) == dimension
                inverse_at[vertex] = inverse(rows)
            # The resulting inequality is direction * (vertex[axis] - x[axis]) >= 0.
            assert all(-direction * entry >= 0 for entry in inverse_at[vertex][axis])
            endpoints.append(vertex[axis])
        boxes.append(tuple(endpoints))
    return boxes


def count_points(facets, box, dilation):
    dimension = len(box)
    axes = sorted(range(dimension), key=lambda j: box[j][1] - box[j][0])
    bounds = [(dilation * box[j][0], dilation * box[j][1]) for j in axes]
    normals = [tuple(facet[j + 1] for facet in facets) for j in axes]
    suffix_max = [None] * dimension
    tail = (0,) * len(facets)
    for j in reversed(range(dimension)):
        suffix_max[j] = tail
        low, high = bounds[j]
        tail = tuple(rest + max(a * low, a * high) for a, rest in zip(normals[j], tail, strict=True))

    def slice_count(j, slacks):
        low, high = bounds[j]
        for a, slack, tail in zip(normals[j], slacks, suffix_max[j], strict=True):
            possible = slack + tail
            if a > 0:
                low = max(low, -(possible // a))
            elif a < 0:
                high = min(high, possible // -a)
            elif possible < 0:
                return 0
        if low > high:
            return 0
        if j == dimension - 1:
            return high - low + 1
        return sum(slice_count(j + 1, tuple(slack + a * x for slack, a in
                                         zip(slacks, normals[j], strict=True)))
                   for x in range(low, high + 1))

    return slice_count(0, tuple(dilation * row[0] for row in facets))


def proof_rows(path):
    rows = {}
    with path.open() as stream:
        for line in stream:
            row = json.loads(line)
            if "name" in row:
                key = row["d"], row["index"], row["name"]
                assert key not in rows
                rows[key] = row
    return rows


def review():
    scratch = Path(".scratch")
    brion = proof_rows(Path("data/degree5-brion.jsonl"))
    normaliz = proof_rows(Path("data/degree5-normaliz.jsonl"))
    by_degree = defaultdict(list)
    positive_dilations = 0
    for dimension, table_row in TABLE.items():
        lower_index = max(1, dimension - 4)
        expected = {r: n for r, n in enumerate(table_row, lower_index) if n}
        observed = Counter()
        archives = [(scratch / f"dim{dimension:02}.tgz", False)]
        if lower_index == 1:
            archives.append((scratch / f"fano-v{dimension}d.tgz", True))
        for path, reflexive in archives:
            for key, vertices, facets in archive_cases(path, dimension, reflexive):
                _, index, _ = key
                degree = dimension + 1 - index
                observed[index] += 1
                box = certified_box(vertices, facets)
                counts = [1] + [count_points(facets, box, k) for k in range(1, 1 + degree // 2)]
                positive_dilations += len(counts) - 1
                original = brion.pop(key)
                other = normaliz.pop(key)
                assert counts == original["counts"], key
                h_low = [sum((-1) ** j * comb(dimension + 1, j) * counts[k - j]
                             for j in range(k + 1)) for k in range(len(counts))]
                gamma = []
                for i, h_i in enumerate(h_low):
                    gamma.append(h_i - sum(gamma[j] * comb(degree - 2 * j, i - j)
                                           for j in range(i)))
                hstar = [sum(gamma[j] * comb(degree - 2 * j, i - j)
                             for j in range(min(i, degree - i) + 1))
                         for i in range(degree + 1)]
                for certificate in (original, other):
                    assert (hstar, gamma) == (certificate["hstar"], certificate["gamma"]), key
                assert min(gamma) >= 0, key
                if (dimension, index) == (10, 6):
                    assert counts == [comb(5 + k, 5) ** 2 for k in range(3)]
                    assert count_points(facets, box, 3) == comb(8, 5) ** 2
                    print(f"Product boundary {key}: L(0..3)={counts + [comb(8, 5) ** 2]}, gamma={gamma}")
                by_degree[degree].append(gamma)
        assert observed == expected, (dimension, observed, expected)
        print(f"Dimension {dimension}: {dict(sorted(observed.items()))}", flush=True)
    assert not brion and not normaliz
    triangle = [(1, 0), (0, 1), (-1, -1)]
    facets = [(1, -1, -1), (1, 2, -1), (1, -1, 2)]
    assert count_points(facets, certified_box(triangle, facets), 1) == 4
    print("Nonsmooth reflexive triangle control: L(1)=4, gamma=(1,-1)")
    for degree, vectors in sorted(by_degree.items()):
        minima = tuple(map(min, zip(*vectors, strict=True)))
        print(f"Degree {degree}: {len(vectors)} cases, gamma minima {minima}")
    print(f"Matched both certificates for {sum(map(len, by_degree.values()))} cases, "
          f"with {positive_dilations} independently counted positive dilations.")


if __name__ == "__main__":
    review()
