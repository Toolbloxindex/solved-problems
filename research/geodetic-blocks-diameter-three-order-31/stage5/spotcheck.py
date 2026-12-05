"""Check orbit-preserving search against the earlier unpruned labeled oracle."""

import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'redteam4'))
from spot_test import brute_completions, program_counts, rooted_trees


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    parser.add_argument('--mode', default='audit')
    args = parser.parse_args()
    domains = configurations = assignments = positives = 0
    for order in range(6, 11):
        trees = rooted_trees(order)
        checked = {code: brute_completions(*tree) for code, tree in trees.items()}
        domains += len(trees)
        assignments += sum(tried for _, tried in checked.values())
        for minimum, maximum in ((2, order - 1), (2, 3), (2, 4), (3, order - 1)):
            expected = {}
            for code, (depths, parents) in trees.items():
                degree = [parents.count(vertex) + (vertex != 0) for vertex in range(order)]
                if max(depths) == 3 and minimum <= degree[0] and max(degree) <= maximum:
                    accepted, _ = checked[code]
                    expected[code] = any(bound <= maximum for bound in accepted)
            result = program_counts(args.binary, args.mode, order, minimum, maximum)
            assert {code: bool(found) for code, found in result.items()} == expected
            configurations += len(expected)
            positives += sum(expected.values())
    print(f'{configurations} tree/degree configurations matched, including {positives} positive ones; '
          f'{domains} tree shapes, {assignments:,} labeled edge assignments in the oracle')


if __name__ == '__main__':
    main()
