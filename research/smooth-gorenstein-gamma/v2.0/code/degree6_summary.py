"""Verify the degree-six sharp bounds, real roots, and published count comparison."""

import argparse
import json
import re
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb
from pathlib import Path


def dimension_six_counts(path):
    """Evaluate the exact polynomials in the pinned PARI/GP data as text."""
    identifier = re.compile(r"/\* ID = ([0-9]+) \*/ (.+?)\s*,?\s*\\")
    term = re.compile(r"([0-9]+(?:/[1-9][0-9]*)?)(?:\*t(?:\^([2-6]))?)?")
    counts = Counter()
    with path.open() as stream:
        if stream.readline().strip() != "dim6 = [\\":
            raise ValueError("Unexpected dimension-six data header")
        for expected in range(1014, 8636):
            line = stream.readline().strip()
            match = identifier.fullmatch(line)
            if not match or int(match[1]) != expected:
                raise ValueError(f"Unexpected polynomial row: {line}")
            coefficients = {}
            for token in match[2].split(" + "):
                monomial = term.fullmatch(token)
                if monomial is None:
                    raise ValueError(f"Unexpected term: {token}")
                exponent = int(monomial[2] or (1 if "*t" in token else 0))
                if exponent in coefficients:
                    raise ValueError(f"Repeated exponent: {line}")
                coefficients[exponent] = Fraction(monomial[1])
            if coefficients.get(0) != 1 or 6 not in coefficients:
                raise ValueError(f"Unexpected degree or constant: {line}")
            values = tuple(sum(c * k**j for j, c in coefficients.items()) for k in range(4))
            if any(value.denominator != 1 for value in values):
                raise ValueError(f"Noninteger Ehrhart counts: {line}")
            counts[tuple(map(int, values))] += 1
        if stream.read().strip() != "];":
            raise ValueError("Unexpected dimension-six data footer")
    return counts


def discriminant(gamma):
    if len(gamma) == 3:
        _, b, a = gamma
        return b**2 - 4*a
    _, c, b, a = gamma
    return b**2 * c**2 - 4*a * c**3 - 4*b**3 - 27*a**2 + 18*a*b*c


def keyed_rows(path):
    rows = {}
    with path.open() as stream:
        for line in stream:
            row = json.loads(line)
            if "name" not in row:
                continue
            key = row["d"], row["index"], row["name"]
            if key in rows:
                raise ValueError(f"Repeated row {key} in {path}")
            rows[key] = row
    return rows


def compare(reference, other, fields, label):
    if reference.keys() != other.keys():
        raise ValueError(f"Different key sets for {label}")
    for key, row in reference.items():
        if any(row[field] != other[key][field] for field in fields):
            raise ArithmeticError(f"Disagreement with {label} for {key}")
    print(f"{label} agrees on {len(reference)} cases.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--belmans", type=Path)
    parser.add_argument("--normaliz", type=Path)
    parser.add_argument("--slicing", type=Path)
    parser.add_argument("--carried", type=Path)
    args = parser.parse_args()
    by_degree = defaultdict(list)
    by_dimension = Counter()
    index_one_six = Counter()
    positive_dilations = 0
    certificate = keyed_rows(args.certificate)
    for (d, r, _), row in certificate.items():
        gamma = row["gamma"]
        degree = d + 1 - r
        if len(gamma) != degree // 2 + 1 or min(gamma) <= 0:
            raise ArithmeticError(f"Wrong length or nonpositive gamma coefficients: {row}")
        disc = discriminant(gamma) if len(gamma) >= 3 else None
        if disc is not None and disc <= 0:
            raise ArithmeticError(f"Nonpositive discriminant: {row}")
        if (d, r) == (6, 1):
            index_one_six[tuple(row["counts"])] += 1
        by_degree[degree].append((gamma, disc))
        by_dimension[d, r] += 1
        positive_dilations += len(row["counts"]) - 1
        if (d, r) == (12, 7):
            if row["counts"] != [comb(k + 6, 6)**2 for k in range(4)]:
                raise ArithmeticError("Disagreement with the product of unimodular simplices")
            if gamma != [1, 30, 90, 20]:
                raise ArithmeticError("Wrong boundary gamma coefficients")
            print(f"Product of two 6-simplices: L(0..3)={row['counts']}, gamma={gamma}")
    expected = {0: 10, 2: 4, 3: 25, 4: 142, 5: 903, 6: 7729}
    sizes = {degree: len(rows) for degree, rows in by_degree.items()}
    if sizes != expected or by_dimension[12, 7] != 1:
        raise ValueError(f"Unexpected coverage: {sizes}")
    for degree, rows in sorted(by_degree.items()):
        minima = tuple(map(min, zip(*(gamma for gamma, _ in rows), strict=True)))
        discs = [disc for _, disc in rows if disc is not None]
        if degree == 6 and minima != (1, 30, 90, 20):
            raise ArithmeticError("Degree-six lower bounds are missing or wrong")
        print(f"Degree {degree}: {len(rows)} cases, gamma minima {minima}"
              + (f", minimum gamma discriminant {min(discs)}" if discs else ""))
    print(f"Total: {sum(sizes.values())} cases, {positive_dilations} positive dilations.")
    if args.normaliz:
        compare(certificate, keyed_rows(args.normaliz), ("hstar", "gamma"), "Normaliz")
    if args.slicing:
        subset = {key: row for key, row in certificate.items() if key[:2] != (6, 1)}
        compare(subset, keyed_rows(args.slicing), ("counts", "hstar", "gamma"), "Inequality slicing")
    if args.carried:
        subset = {key: row for key, row in certificate.items() if key[0] <= 10 and key[0] - key[1] < 5}
        compare(subset, keyed_rows(args.carried), ("counts", "hstar", "gamma"), "2026 degree-five edition")
    if args.belmans:
        if index_one_six != dimension_six_counts(args.belmans):
            raise ArithmeticError("Count multisets differ from the published dimension-six data")
        print(f"Belmans dimension-six Ehrhart data agree for all {sum(index_one_six.values())} cases "
              "as multisets of L(0..3).")


if __name__ == "__main__":
    main()
