"""Check the high-index formulas against sliced and Normaliz counts."""

import argparse
import sys
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from ehrhart_probe import ROOT, from_counts, gamma_vector, inequality_input, run_normaliz
from search_simplex_towers import facets


def cut_count(s, k):
    return sum(comb(j + s - 2, s - 2) * comb(2 * k - j + s, s) for j in range(k + 1))


def expected_cut_hstar(s):
    return [(comb(2 * s, 2 * i) + comb(s, i)**2) // 2 for i in range(s + 1)]


def expected_cut_gamma(s):
    return [comb(s, 2 * i) * (4**i + comb(2 * i, i)) // 2 for i in range(s // 2 + 1)]


def parking_hstar(s):
    # Avila, Ferroni and Morales, FPSAC 2026, Theorem 1.3.
    # Choose the lengths of i runs of twos and their gaps among the ones.
    return [1] + [
        sum(comb(2 * s - twos, i) * comb(twos - 1, i - 1) for twos in range(i, s + 1))
        for i in range(1, s + 1)
    ]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-degree", default=60, type=int)
    parser.add_argument("--normaliz", default="normaliz")
    args = parser.parse_args()
    for s in range(3, args.max_degree + 1):
        counts = [cut_count(s, k) for k in range(2 * s)]
        hstar = from_counts(counts, 2 * s - 1)
        assert hstar == expected_cut_hstar(s) + [0] * (s - 1), s
        assert gamma_vector(hstar[:s + 1]) == expected_cut_gamma(s), s
        assert parking_hstar(s) == expected_cut_hstar(s), s
    print(f"Matched sliced Ehrhart polynomials, parking-function counts and gamma formulas "
          f"for 3 <= s <= {args.max_degree}.")
    with TemporaryDirectory(prefix="high-index-", dir=ROOT / ".scratch") as directory:
        prefix = Path(directory) / "control"
        for s in (3, 4, 5, 6, 8):
            tower = ((s - 1, 1, 0, 1), (s, 2, -1, 2))
            d = 2 * s - 1
            result = run_normaliz(args.normaliz, prefix, inequality_input(facets(tower), d), d, s)
            assert result == (expected_cut_hstar(s), expected_cut_gamma(s)), s
            print(f"Normaliz matched at degree and index {s}, dimension {d}, gamma {result[1]}.")


if __name__ == "__main__":
    main()
