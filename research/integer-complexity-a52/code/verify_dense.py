"""Compare the dense table with the OEIS b-file and an independent table."""

import argparse
from hashlib import sha256
from pathlib import Path
from random import Random


def audit_entries(table, count):
    """Check all splits and all divisors at selected n, using the table for children."""
    indices = Random(20261204).sample(range(1, len(table)), count)
    for i in indices:
        n = i + 1
        best = min(table[x - 1] + table[n - x - 1] for x in range(1, n // 2 + 1))
        d = 2
        while d * d <= n:
            if n % d == 0:
                best = min(best, table[d - 1] + table[n // d - 1])
            d += 1
        if best != table[i]:
            raise ValueError(f"unpruned per-entry audit mismatch at {n}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", type=Path)
    parser.add_argument("oeis", type=Path)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--audit", type=int, default=8)
    args = parser.parse_args()
    table = args.table.read_bytes()
    external = args.reference.read_bytes()
    if not table or table != external:
        raise ValueError("table mismatch against independent program")
    points = 0
    for line in args.oeis.read_text().splitlines():
        content = line.partition("#")[0].strip()
        if not content:
            continue
        n, expected = map(int, content.split())
        if n != points + 1 or table[n - 1] != expected:
            raise ValueError(f"mismatch or out-of-order term at n={n}")
        points += 1
    if points != 10_000:
        raise ValueError(f"unexpected OEIS record count {points}")
    audit_entries(table, args.audit)

    smooth_points = 0
    for a in range(len(table).bit_length()):
        n, b = 2**a, 0
        while n <= len(table):
            if a or b:
                if table[n - 1] != 2 * a + 3 * b:
                    raise ValueError(f"unexpected complexity at (a,b)={(a, b)}")
                smooth_points += 1
            n *= 3
            b += 1
    print(f"reference_matches={len(table)} oeis_matches={points} unpruned_audits={args.audit}")
    print(f"smooth_points={smooth_points} table_sha256={sha256(table).hexdigest()}")


if __name__ == "__main__":
    main()
