"""Reproduce the degree-six Ehrhart certificate with two exact point counters."""

import argparse
import json
import sys
import tarfile
import xml.etree.ElementTree as ET
from collections import Counter
from math import comb, lcm
from pathlib import Path

# Resolve sibling modules when this script is run with Python's isolated flag.
sys.path.insert(0, str(Path(__file__).resolve().parent))
import brion_replay as brion
import redteam_degree5 as slicing


# Table 1 of Lorenz and Nill. Rows start at r=max(1,d-5) and end at r=d+1.
TABLE = {
    3: (18, 3, 0, 1),
    4: (124, 4, 1, 0, 1),
    5: (866, 12, 2, 0, 0, 1),
    6: (7622, 28, 3, 1, 0, 0, 1),
    7: (85, 4, 2, 0, 0, 0, 1),
    8: (13, 2, 1, 0, 0, 0, 1),
    9: (4, 2, 0, 0, 0, 0, 1),
    10: (2, 1, 0, 0, 0, 0, 1),
    11: (2, 0, 0, 0, 0, 0, 1),
    12: (1, 0, 0, 0, 0, 0, 1),
}


def brion_rows(path, dimension, indices):
    for name, index, vertices, facets in brion.members(path, dimension, indices):
        half = (dimension + 1 - index) // 2
        directions = brion.geometry(vertices, facets)
        yield name, index, brion.brion_counts(vertices, directions, half + 1)


def slice_rows(path, dimension, indices):
    reflexive = 1 in indices
    with tarfile.open(path, "r|gz") as archive:
        for member in archive:
            if not member.isfile() or not member.name.endswith(".poly"):
                continue
            name = Path(member.name).stem
            document = ET.parse(archive.extractfile(member)).getroot()
            props = {field.attrib["name"]: field for field in document.findall("{*}property")}
            index = 1 if reflexive else int(props["GORENSTEIN_INDEX"].attrib["value"])
            if not 0 <= dimension + 1 - index <= 6:
                continue
            vertices = []
            for lead, *point in slicing.matrix(props["VERTICES"]):
                if lead != 1 or len(point) != dimension or any(v.denominator != 1 for v in point):
                    raise ValueError(f"{name}: invalid vertex {point}")
                vertices.append(tuple(map(int, point)))
            facets = []
            for row in slicing.matrix(props["FACETS"]):
                scale = lcm(*(x.denominator for x in row))
                facets.append(tuple(int(x * scale) for x in row))
            half = (dimension + 1 - index) // 2
            box = slicing.certified_box(vertices, facets)
            yield name, index, [1] + [slicing.count_points(facets, box, k) for k in range(1, half + 1)]


def certificate_row(name, dimension, index, counts):
    degree = dimension + 1 - index
    h_low = [
        sum((-1) ** j * comb(dimension + 1, j) * counts[k - j] for j in range(k + 1))
        for k in range(len(counts))
    ]
    gamma = []
    for i, coefficient in enumerate(h_low):
        gamma.append(coefficient - sum(gamma[j] * comb(degree - 2 * j, i - j) for j in range(i)))
    if gamma[0] != 1 or min(gamma) < 0:
        raise ArithmeticError(f"{name}: gamma={gamma}, counts={counts}")
    mirror = h_low if degree % 2 else h_low[:-1]
    return {"name": name, "d": dimension, "index": index,
            "counts": counts, "hstar": h_low + mirror[::-1], "gamma": gamma}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("method", choices=("brion", "slicing"))
    parser.add_argument("--data-dir", type=Path, default=Path(".scratch"))
    parser.add_argument("--skip-dim-six-reflexive", action="store_true")
    args = parser.parse_args()
    rows = brion_rows if args.method == "brion" else slice_rows
    for dimension, table_row in TABLE.items():
        expected = {r: n for r, n in enumerate(table_row, max(1, dimension - 5)) if n}
        if args.skip_dim_six_reflexive and dimension == 6:
            del expected[1]
        archives = []
        if 1 in expected:
            archives.append((args.data_dir / f"fano-v{dimension}d.tgz", {1}))
        archives.append((args.data_dir / f"dim{dimension:02}.tgz", set(expected) - {1}))
        seen = set()
        observed = Counter()
        for path, indices in archives:
            for name, index, counts in rows(path, dimension, indices):
                key = dimension, index, name
                if key in seen:
                    raise ValueError(f"Repeated catalogue row {key}")
                seen.add(key)
                row = certificate_row(name, dimension, index, counts)
                print(json.dumps(row), flush=True)
                observed[index] += 1
        if observed != expected:
            raise ValueError(f"Dimension {dimension}: {observed} vs {expected}")


if __name__ == "__main__":
    main()
