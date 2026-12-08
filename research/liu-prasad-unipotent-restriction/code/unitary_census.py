"""Exact twisted multiplicities for GU3 and SU3 at odd primes.

The input profiles are the unipotent columns of Orevkov (2013), Table 3.1,
Table 3.2 and §3.1. The proof in RESULT-1.md does not use this table.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
import json
from math import comb, gcd
from pathlib import Path
import sys


def profiles(p):
    n = p + 1
    split = gcd(3, n) == 3
    d = p*p - p + 1
    # (series, degree, nonidentity central value, regular value, GU count, short orbits)
    specifications = (
        (1, 1, 1, 1, n, 0),
        (2, p*(p-1), -p, 0, n, 0),
        (3, p**3, 0, 0, n, 0),
        (4, d, 1-p, 1, n*p, 0),
        (5, p*d, p, 0, n*p, 0),
        (6, (p-1)*d, 2*p-1, -1, comb(n, 3), int(split)),
        (7, p**3+1, 1, 1, n*(p*p-1-n)//2, 0),
        (8, n*(p*p-1), -p-1, -1, (p**3-p)//3, 2*int(split)),
    )
    rows = []
    for i, degree, central, regular, count, short in specifications:
        period = 3 if split else 1
        values = [degree, central] + [regular] * period
        rows.append((f"GU-X{i}", count, values))
        ordinary, remainder = divmod(count - short * (n//3), n)
        assert remainder == 0
        if ordinary:
            rows.append((f"SU-X{i}", ordinary, values))
        if short:
            assert degree % 3 == central % 3 == 0
            for j in range(3):
                values = [degree//3, central//3] + [p * (k == j) - n//3 for k in range(3)]
                rows.append((f"SU-X{i}-split-{j}", short, values))
    su_order = p**3 * (p*p-1) * (p**3+1)
    for prefix, order in [("SU", su_order), ("GU", n * su_order)]:
        assert sum(count * values[0]**2 for name, count, values in rows
                   if name.startswith(prefix)) == order
    return rows


def regular_labels(p):
    """Labels for x≠0 in Fp² grouped by the image of the SU diagonal torus."""
    nonsquare = next(i for i in range(2, p) if pow(i, (p-1)//2, p) == p-1)

    def multiply(left, right):
        a, b = left
        c, d = right
        return ((a*c+nonsquare*b*d) % p, (a*d+b*c) % p)

    nonzero = set(product(range(p), repeat=2)) - {(0, 0)}
    order = p*p - 1
    for a in sorted(nonzero):
        cycle = [(1, 0)]
        while (item := multiply(cycle[-1], a)) != (1, 0):
            cycle.append(item)
        if len(cycle) == order:
            divisor = gcd(p+1, 3)
            return {x: 2 + i % divisor for i, x in enumerate(cycle)}
    raise AssertionError("no generator")


def subgroups(p):
    """Basis in Heisenberg coordinates (Re x, Im x, central coordinate)."""
    center = (0, 0, 1)
    yield ()
    yield (center,)
    for x, y in [(1, i) for i in range(p)] + [(0, 1)]:
        for z in range(p):
            yield ((x, y, z),)
        yield ((x, y, 0), center)
    yield ((1, 0, 0), (0, 1, 0), center)


def multiplicities(p, basis, labels, rows):
    rank = len(basis)
    label_count = len(rows[0][2])
    coordinate_classes = []
    for coefficients in product(range(p), repeat=rank):
        x, y, z = (sum(c*v[j] for c, v in zip(coefficients, basis)) % p for j in range(3))
        label = labels[x, y] if (x, y) != (0, 0) else int(z != 0)
        coordinate_classes.append((coefficients, label))
    for linear in product(range(p), repeat=min(rank, 2)):
        phase_counts = [[0] * label_count for _ in range(p)]
        for coefficients, label in coordinate_classes:
            phase = sum(a*b for a, b in zip(coefficients, linear)) % p
            phase_counts[phase][label] += 1
        multiplicity = []
        for _, _, values in rows:
            bins = [sum(a*b for a, b in zip(counts, values)) for counts in phase_counts]
            # In Q(ζ_p) the unique rational relation among the p powers is their sum.
            assert len(set(bins[1:])) == 1
            quotient, remainder = divmod(bins[0] - bins[1], p**rank)
            assert not remainder and quotient >= 0
            multiplicity.append(quotient)
        yield linear, multiplicity


def run(p):
    rows = profiles(p)
    labels = regular_labels(p)
    lattice = list(subgroups(p))
    assert len(lattice) == p*p+2*p+4
    whole = lattice[-1]
    all_u = list(multiplicities(p, whole, labels, rows))
    generic = [any(any(linear) and values[i] for linear, values in all_u)
               for i in range(len(rows))]
    orbits = [([i] if "-split-" not in name else
               [j for j, (other, _, _) in enumerate(rows) if other[:-1] == name[:-1]])
              for i, (name, _, _) in enumerate(rows)]
    assert all(len(orbit) == (3 if "-split-" in rows[i][0] else 1)
               for i, orbit in enumerate(orbits))
    counts = {prefix: Counter() for prefix in ("GU", "SU")}
    evidence = []
    for basis in lattice:
        dimensions = list(multiplicities(p, basis, labels, rows))
        evidence.append({"basis": basis, "dimensions": dimensions})
        for linear, values in dimensions:
            for i, (name, count, _) in enumerate(rows):
                if not generic[i]:
                    continue
                summary = counts[name[:2]]
                summary["tested"] += count
                if values[i] == 0:
                    summary["zero_before_twist"] += count
                if all(values[j] == 0 for j in orbits[i]):
                    assert basis == whole and not any(linear)
                    summary["parabolic_exception"] += count
    assert sum(len(item["dimensions"]) for item in evidence) == 2*p**3+3*p*p+p+1
    summary = {
        "subgroups_by_order": Counter(p**len(basis) for basis in lattice),
        "subgroup_character_pairs": sum(len(item["dimensions"]) for item in evidence),
        "generic_irreps": {prefix: sum(count for i, (name, count, _) in enumerate(rows)
                                      if name.startswith(prefix) and generic[i]) for prefix in counts},
        "generic_checks": counts,
    }
    return {"prime": p, "summary": summary,
            "profiles": [{"name": name, "count": count, "values": values, "generic": generic[i],
                          "adjoint_orbit_profiles": orbits[i]}
                         for i, (name, count, values) in enumerate(rows)],
            "subgroups": evidence}


if __name__ == "__main__":
    output = Path(sys.argv[1])
    for p in (3, 5, 7):
        result = run(p)
        (output / f"unitary-{p}.json").write_text(json.dumps(result, indent=None) + "\n")
        print(json.dumps({"prime": p, **result["summary"]}))
