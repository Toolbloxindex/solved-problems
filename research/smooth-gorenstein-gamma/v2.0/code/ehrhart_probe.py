"""Exact Normaliz adapter and deterministic catalogue screening."""
import argparse
import gzip
import json
import re
import subprocess
import tarfile
import time
import xml.etree.ElementTree as ET
from fractions import Fraction
from math import comb
from pathlib import Path
from statistics import median
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
FANO_TOTAL = {3: 18, 4: 124, 5: 866, 6: 7622, 7: 72256, 8: 749892}
XML = {"p": "http://www.math.tu-berlin.de/polymake/#3"}


def gamma_vector(hstar):
    if not hstar or hstar[0] != 1 or hstar[-1] != 1 or hstar != hstar[::-1]:
        raise ValueError(f"Expected a palindromic h* polynomial: {hstar}")
    degree = len(hstar) - 1
    remainder = hstar.copy()
    gamma = []
    for i in range(degree // 2 + 1):
        coefficient = remainder[i]
        gamma.append(coefficient)
        for j in range(degree - 2 * i + 1):
            remainder[i + j] -= coefficient * comb(degree - 2 * i, j)
    if any(remainder):
        raise ArithmeticError("Gamma coefficients failed to reconstruct h*")
    return gamma


def from_counts(counts, dimension):
    return [
        sum((-1) ** j * comb(dimension + 1, j) * counts[k - j] for j in range(k + 1))
        for k in range(len(counts))
    ]


def inequality_input(facets, dimension):
    # Polymake puts the constant first. Normaliz puts the grading last.
    lines = [f"amb_space {dimension + 1}", f"inequalities {len(facets) + 1}"]
    lines.extend(" ".join(map(str, (*row[1:], row[0]))) for row in facets)
    lines += [" ".join(["0"] * dimension + ["1"]),
              "grading " + " ".join(["0"] * dimension + ["1"]),
              "EhrhartSeries"]
    return "\n".join(lines) + "\n"


def vertex_input(vertices, dimension):
    lines = [f"amb_space {dimension + 1}", f"polytope {len(vertices)}"]
    lines.extend(" ".join(map(str, row)) for row in vertices)
    return "\n".join(lines + ["EhrhartSeries"]) + "\n"


def run_normaliz(exe, prefix, source, dimension, index):
    prefix.with_suffix(".in").write_text(source)
    output = prefix.with_suffix(".out")
    output.unlink(missing_ok=True)
    subprocess.run([exe, "-x=1", str(prefix)], check=True, timeout=180,
                   stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    raw = output.read_text()
    match = re.search(
        r"^Hilbert series:\s*\n([0-9 -]+)\s*\ndenominator with (\d+) factors?:\s*\n([^\n]+)",
        raw, re.MULTILINE,
    )
    if match is None:
        raise ValueError(f"Hilbert series missing in {output}")
    if int(match[2]) != dimension + 1 or match[3].strip() != f"1:{dimension + 1}":
        raise ValueError("Unexpected Hilbert series denominator")
    if f"rank = {dimension + 1} (maximal)" not in raw:
        raise ValueError("Input failed the full-dimensional rank check")
    hstar = list(map(int, match[1].split()))
    if len(hstar) != dimension + 2 - index:
        raise ValueError(f"Incorrect degree for d={dimension}, index={index}: {hstar}")
    return hstar, gamma_vector(hstar)


def xml_rows(member, root, name, number=int):
    rows = root.findall(f"p:property[@name='{name}']/p:m/p:v", XML)
    if not rows:
        raise ValueError(f"{member}: missing {name}")
    return [tuple(map(number, row.text.split())) for row in rows]


def tar_catalogue(path, dimension, index_at_least, index_at_most, vertices=False):
    with tarfile.open(path, "r|gz") as archive:
        for member in archive:
            if not member.isfile() or not member.name.endswith(".poly"):
                continue
            name = Path(member.name).stem
            index = int(name.split("-")[2]) if name.startswith("gor-") else 1
            if not index_at_least <= index <= index_at_most:
                continue
            root = ET.parse(archive.extractfile(member)).getroot()
            if vertices:
                rows = xml_rows(name, root, "VERTICES")
                if any(len(row) != dimension + 1 or row[0] != 1 for row in rows):
                    raise ValueError(f"{name}: nonintegral or wrong-shaped vertices")
                yield name, index, vertex_input([row[1:] for row in rows], dimension)
            else:
                rows = xml_rows(name, root, "FACETS", Fraction)
                if any(len(row) != dimension + 1 or row[0] <= 0 for row in rows):
                    raise ValueError(f"{name}: wrong-shaped facets or origin outside")
                facets = [tuple(value / row[0] for value in row) for row in rows]
                if any(value.denominator != 1 for row in facets for value in row):
                    raise ValueError(f"{name}: nonreflexive facets")
                yield name, index, inequality_input(facets, dimension)


def facets_catalogue(path, dimension, indices):
    with gzip.open(path, "rt") as source:
        number = -1
        facets = []
        for line in source:
            line = line.strip()
            if line == "FACETS":
                number += 1
                facets = []
            elif not line and facets:
                yield f"d{dimension}-{number}", 1, inequality_input(facets, dimension)
                facets = []
            elif number in indices and line:
                row = tuple(map(int, line.split()))
                if len(row) != dimension + 1 or row[0] != 1:
                    raise ValueError(f"Row {number}: wrong-shaped or nonreflexive facets")
                facets.append(row)
        if facets:
            yield f"d{dimension}-{number}", 1, inequality_input(facets, dimension)
        if number + 1 != FANO_TOTAL[dimension]:
            raise ValueError(f"Expected {FANO_TOTAL[dimension]} catalogue blocks, got {number + 1}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--normaliz", default="normaliz")
    parser.add_argument("--data-dir", type=Path, default=ROOT / ".scratch")
    parser.add_argument("--samples", type=int, default=16)
    parser.add_argument("--dimensions", nargs="+", type=int, default=[3, 4, 5, 6, 7, 8])
    parser.add_argument("--degree-cap", type=int)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="nmz-", dir=args.data_dir) as work:
        prefix = Path(work) / "polytope"
        for dimension in args.dimensions:
            if args.degree_cap is not None:
                low = max(1, dimension + 1 - args.degree_cap)
                batches = []
                if low == 1:
                    batches.append((tar_catalogue(args.data_dir / f"fano-v{dimension}d.tgz",
                                                  dimension, 1, 1), FANO_TOTAL[dimension]))
                batches.append((tar_catalogue(args.data_dir / f"dim{dimension:02}.tgz", dimension,
                                              max(2, low), dimension + 1, vertices=True), None))
            else:
                count = FANO_TOTAL[dimension]
                if not 1 <= args.samples <= count:
                    parser.error(f"--samples must be between 1 and {count} in d={dimension}")
                indices = {i * count // args.samples for i in range(args.samples)}
                if dimension < 7:
                    entries = tar_catalogue(args.data_dir / f"fano-v{dimension}d.tgz", dimension, 1, 1)
                    cases = (row for i, row in enumerate(entries) if i in indices)
                else:
                    cases = facets_catalogue(args.data_dir / f"smooth_fano_{dimension}d.gz",
                                             dimension, indices)
                batches = [(cases, args.samples)]
            for cases, expected in batches:
                times = []
                for name, index, inp in cases:
                    start = time.perf_counter()
                    hstar, gamma = run_normaliz(args.normaliz, prefix, inp, dimension, index)
                    elapsed = time.perf_counter() - start
                    times.append(elapsed)
                    print(json.dumps({"name": name, "d": dimension, "index": index,
                                      "hstar": hstar, "gamma": gamma, "seconds": elapsed}),
                          flush=True)
                if expected is not None and len(times) != expected:
                    raise ValueError(f"d={dimension}: checked {len(times)}, expected {expected}")
                if times:
                    print(json.dumps({"d": dimension, "cases": len(times), "seconds_total": sum(times),
                                      "seconds_median": median(times), "seconds_max": max(times)}),
                          flush=True)


if __name__ == "__main__":
    main()
