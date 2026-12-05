"""Check both archive case lists by direct cyclic-interval enumeration.

Read one decompressed archive on stdin and write the independent checker input
on stdout. Pass --all to retain every case instead of the selected probes.
"""

import argparse
from collections import Counter
from itertools import combinations
import sys


QUARTET_CASES = {"001100111112", "001102011111", "001111100112"}
PROBES = QUARTET_CASES | {"001010111112", "000101210111"}


def canonical(word):
    return min(w[i:] + w[:i] for w in (word, word[::-1]) for i in range(12))


def expected(spokes):
    counts = Counter()
    all_orders = 0
    for middle in range(12):
        for positions in combinations((i for i in range(12) if i != middle), spokes):
            all_orders += 1
            labels = [1] * 12
            labels[middle] = 2
            for position in positions:
                labels[position] = 0
            # A cycle cut of size two puts a proper cyclic interval on A's
            # side. Relative to putting all cycle vertices with B, entering a
            # zero saves a mismatch, entering a one adds it, and two is free.
            differences = [(1 if c == 1 else -1 if c == 0 else 0) for c in labels]
            admissible = True
            for start in range(12):
                mismatches = spokes
                for length in range(11):
                    mismatches += differences[(start + length) % 12]
                    if mismatches < 2:
                        admissible = False
                        break
                if not admissible:
                    break
            if admissible:
                counts[canonical("".join(map(str, labels)))] += 1
    return all_orders, counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("spokes", type=int, choices=(4, 5))
    parser.add_argument("--all", action="store_true")
    args = parser.parse_args()
    orders, counts = expected(args.spokes)
    found = {}
    quartets = set()
    word = None
    for line in sys.stdin:
        fields = line.split()
        if not fields:
            continue
        if fields[0] in {"stage7-v1", "end"}:
            word = None
            continue
        if fields[0] == "case":
            _, word, weight = fields
            if word in found:
                raise ValueError(f"duplicate case {word}")
            found[word] = int(weight)
        elif word is None:
            raise ValueError("proof rule outside a case")
        elif fields[0] == "T":
            quartets.add(word)
        if args.all or word in PROBES:
            sys.stdout.write(line)
    if found != counts:
        raise ValueError("labelled orbit weights do not match archive")
    if quartets != (QUARTET_CASES if args.spokes == 4 else set()):
        raise ValueError("unexpected set of quartet cases")
    print(f"Coverage PASS {orders} labelled, {sum(counts.values())} admissible, "
          f"{len(counts)} classes, {len(quartets)} quartet cases", file=sys.stderr)


if __name__ == "__main__":
    main()
