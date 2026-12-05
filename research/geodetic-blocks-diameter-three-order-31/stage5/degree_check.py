"""Check both archived root-degree histograms against a branch-type recurrence."""

import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'redteam4'))
from spot_test import archive_histogram, degree_counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('order', type=int)
    parser.add_argument('directory', type=Path)
    args = parser.parse_args()
    expected = degree_counts(args.order)
    for method in ('primary', 'independent'):
        histogram = archive_histogram(args.directory / f'{method}{args.order}.tar.gz')
        assert histogram == expected, (method, histogram, expected)
        print(method, dict(sorted(histogram.items())), 'total', sum(histogram.values()), flush=True)


if __name__ == '__main__':
    main()
