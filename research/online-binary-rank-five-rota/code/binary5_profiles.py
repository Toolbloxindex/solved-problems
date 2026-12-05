"""Compare the game labels with ranks of sums and intersections."""
from collections import defaultdict
from itertools import permutations
from pathlib import Path
import sys


def extend(span, vector):
    return span | sum(1 << (x ^ vector) for x in range(32) if span >> x & 1)


def join(left, right):
    for x in range(1, 32):
        if (right & ~left) >> x & 1:
            left = extend(left, x)
    return left


def subset_profiles(columns):
    sums = [1]
    intersections = [(1 << 32) - 1]
    profile = [None]
    for subset in range(1, 32):
        last = (subset & -subset).bit_length() - 1
        previous = subset & (subset - 1)
        sums.append(join(sums[previous], columns[last]))
        intersections.append(intersections[previous] & columns[last])
        profile.append(tuple(s.bit_count().bit_length() - 1 for s in (sums[-1], intersections[-1])))
    return profile


def main(certificate):
    spaces = [[1]]
    for _ in range(3):
        spaces.append(sorted({extend(u, x) for u in spaces[-1] for x in range(1, 32)
                              if not (u >> x & 1)}))

    subset_actions = [
        tuple(sum(1 << order[i] for i in range(5) if subset >> i & 1) for subset in range(1, 32))
        for order in permutations(range(5))
    ]
    groups = {2: defaultdict(dict), 3: defaultdict(dict)}
    for record in certificate.read_text().splitlines()[1:]:
        level, key, tag = map(int, record.split())
        if level not in groups:
            continue
        remaining = key
        columns = []
        for _ in range(5):
            remaining, index = divmod(remaining, 155)
            columns.append(spaces[level][index])
        columns.reverse()
        profile = subset_profiles(columns)
        canonical = min(tuple(profile[subset] for subset in action) for action in subset_actions)
        groups[level][canonical].setdefault(tag == 1, key)

    for level, by_profile in groups.items():
        mixed = [labels for labels in by_profile.values() if len(labels) == 2]
        print(f"level {level}: {len(by_profile)} profiles, {len(mixed)} with both labels")
        first = mixed[0]
        print(f"  example certificate keys: winning {first[True]}, losing {first[False]}")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
