"""Generate deterministic coefficient, counterexample and benchmark records."""

import argparse
import csv
from fractions import Fraction
import json
from pathlib import Path
import platform
import random
import resource
import sys
import time

from coefficients import (
    PRIME,
    direct_pair,
    modular_scalar,
    partition_count,
    partitions,
    scalar_pair,
)


def sign(x):
    return (x > 0) - (x < 0)


def checked_pair(g, ell, signature):
    result = scalar_pair(g, ell, signature)
    assert result == direct_pair(g, ell, signature), (g, ell, signature)
    _, corrected = result
    assert modular_scalar(g, ell, signature) == (
        corrected.numerator * pow(corrected.denominator, -1, PRIME) % PRIME
    )
    return result


def control_rows(directory):
    counts = []
    with (directory / "coefficients.csv").open("w", newline="") as output:
        writer = csv.writer(output, lineterminator="\n")
        writer.writerow(("g", "ell", "signature", "printed", "corrected"))
        for g in range(2, 11):
            tally = {"g": g, "partitions": 0, "printed_signs": [0, 0, 0], "corrected_signs": [0, 0, 0]}
            for signature in partitions(2 * g - 2):
                printed, corrected = checked_pair(g, 1, signature)
                writer.writerow((g, 1, " ".join(map(str, signature)), printed, corrected))
                tally["partitions"] += 1
                tally["printed_signs"][sign(printed) + 1] += 1
                tally["corrected_signs"][sign(corrected) + 1] += 1
            assert tally["partitions"] == partition_count(2 * g - 2)
            counts.append(tally)
        for signature in ((60,), (1,) * 60):
            printed, corrected = checked_pair(31, 1, signature)
            writer.writerow((31, 1, " ".join(map(str, signature)), printed, corrected))
    assert sum(row["partitions"] for row in counts) == 910
    assert sum(row["printed_signs"][0] for row in counts if row["g"] >= 5) == 892
    assert all(row["corrected_signs"][1] == 0 for row in counts)
    return counts


def genus_two_search():
    """Check all simple-zero and simple-pole signatures in this finite rectangle."""
    zeros = []
    checked = 0
    for ell in range(2, 13):
        for poles in range(0, 261):
            simple_zeros = 2 * ell + poles
            n = 2 + simple_zeros + poles
            reciprocal_sum = Fraction(simple_zeros * ell, ell + 1) + Fraction(poles * ell, ell - 1)
            coefficient = -Fraction(5, 6) * (n - reciprocal_sum)
            # Formula from the relative jet discriminant after eliminating pole hyperplanes.
            discriminant = Fraction(2 * poles, ell - 1) - 2 * (2 * ell + 1)
            assert coefficient == Fraction(5, 6 * (ell + 1)) * discriminant
            assert (coefficient == 0) == (poles == (2 * ell + 1) * (ell - 1))
            checked += 1
            if coefficient == 0:
                assert checked_pair(2, ell, (1,) * simple_zeros + (-1,) * poles) == (0, 0)
                zeros.append({"ell": ell, "zeros_order_1": simple_zeros, "poles_order_1": poles,
                              "coefficient": str(coefficient), "discriminant": str(discriminant)})
    return {"signatures": checked, "exact_zeros": zeros}


def counterexample_certificate(ell, pole_orders):
    """Check that the boundary rows annihilate a functional taking eta to one."""
    poles = tuple(pole_orders)
    zeros = 2 * ell + sum(poles)
    signature = (1,) * zeros + tuple(-r for r in poles)
    functional = tuple(Fraction(1, ell - r) for r in poles)
    assert all((ell - r) * value == 1 for r, value in zip(poles, functional))
    remaining = -2 * (2 * ell + 1) - 2 * sum(poles) + sum(
        r * (2 * ell + 1 - r) * value for r, value in zip(poles, functional)
    )
    assert remaining == 0
    assert checked_pair(2, ell, signature) == (0, 0)
    return {
        "ell": ell,
        "zeros_order_1": zeros,
        "poles_by_order": dict(sorted((r, poles.count(r)) for r in set(poles))),
        "boundary_functional": str(remaining),
        "ionel_coefficient": "0",
    }


def sample_signature(rng, total):
    parts = []
    while total:
        part = rng.randint(1, min(12, total))
        parts.append(part)
        total -= part
    return tuple(parts)


def timed_scan(name, cases, count, exhaustively_positive=False):
    started = time.monotonic()
    cpu_started = time.process_time()
    zeros = []
    tested = 0
    for g, ell, signature in cases:
        tested += 1
        if modular_scalar(g, ell, signature) == 0:
            coefficient = scalar_pair(g, ell, signature)[1]
            if coefficient == 0:
                assert direct_pair(g, ell, signature)[1] == 0
            zeros.append({"g": g, "ell": ell, "signature": signature, "exact": str(coefficient)})
    assert tested == count
    return {
        "name": name,
        "tested": tested,
        "exhaustively_positive": exhaustively_positive,
        "wall_seconds": round(time.monotonic() - started, 6),
        "cpu_seconds": round(time.process_time() - cpu_started, 6),
        "modular_zeros": zeros,
    }


def benchmarks():
    runs = []
    for g in (11, 14, 17, 20):
        total = 2 * g - 2
        runs.append(timed_scan(f"positive abelian g={g}", ((g, 1, mu) for mu in partitions(total)),
                               partition_count(total), exhaustively_positive=True))

    rng = random.Random(23850)
    for ell in (1, 2, 3):
        for with_poles in (False, True):
            cases = []
            for g in range(31, 46):
                for _ in range(100):
                    poles = ()
                    if with_poles:
                        admissible = [r for r in range(1, 7) if r != ell]
                        poles = tuple(-rng.choice(admissible) for _ in range(rng.randint(1, 5)))
                    zeros = sample_signature(rng, ell * (2 * g - 2) - sum(poles))
                    cases.append((g, ell, zeros + poles))
            domain = "meromorphic" if with_poles else "positive"
            runs.append(timed_scan(f"{domain} ell={ell} g=31..45", cases, len(cases)))

    return {
        "python": platform.python_version(),
        "machine": platform.machine(),
        "prime": PRIME,
        "sample_seed": 23850,
        "partition_counts": {str(g): partition_count(2 * g - 2) for g in (20, 30, 31, 35, 40, 45, 50)},
        "runs": runs,
        "peak_rss_kib": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
    }


def store(path, payload):
    path.write_text(json.dumps(payload, indent=2) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=Path("data"))
    parser.add_argument("--benchmark", action="store_true")
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    started = time.process_time()
    store(args.out / "control-counts.json", control_rows(args.out))
    store(args.out / "genus-two-search.json", genus_two_search())
    store(args.out / "counterexample-certificates.json", {
        "simple_pole_family": [
            counterexample_certificate(ell, [1] * ((2 * ell + 1) * (ell - 1)))
            for ell in range(2, 13)
        ],
        "fixed_quadratic_family": [
            counterexample_certificate(2, [1] * (5 + 6 * j) + [3] * j)
            for j in range(11)
        ],
    })
    print(f"Exact controls and genus-two search: {time.process_time() - started:.3f} CPU s", file=sys.stderr)
    if args.benchmark:
        store(args.out / "benchmark.json", benchmarks())


if __name__ == "__main__":
    main()
