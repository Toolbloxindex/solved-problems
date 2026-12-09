"""Exact row transfers for Gangl's Gog and Magog pentagons."""

import argparse
from collections import defaultdict
from time import process_time


def next_rows(lower, upper, gap):
    """Generate bounded rows in lexicographic order, with consecutive gaps >= gap."""
    row = []

    def extend(column):
        if column == len(lower):
            yield tuple(row)
            return
        start = lower[column]
        if row:
            start = max(start, row[-1] + gap)
        for value in range(start, upper[column] + 1):
            row.append(value)
            yield from extend(column + 1)
            row.pop()

    return extend(0)


def magog(n, k, d, refined=False):
    """Return counts by tau (or by the single key 0), with DP work counters."""
    states = {((), n if refined else 0): 1}
    edges = 0
    peak = 1
    for i in range(1, k + 1):
        left = max(1, n - d + i)
        right = n + 1 - i
        columns = range(left, right + 1)
        if not columns:
            break
        current = defaultdict(int)
        for (previous, weight), count in states.items():
            cap = (list(columns) if i == 1
                   else previous[left - previous_left:right - previous_left + 1])
            for row in next_rows((1,) * len(columns), cap, 0):
                new_weight = 0
                if refined:
                    penultimate = row[-2] if len(row) >= 2 else 1
                    new_weight = weight + penultimate - row[-1]
                current[row, new_weight] += count
                edges += 1
        states = current
        previous_left = left
        peak = max(peak, len(states))
    result = defaultdict(int)
    for (_, weight), count in states.items():
        result[weight] += count
    return dict(result), edges, peak


def gog(n, k, ell, refined=False):
    """Return counts by the bottom singleton (or key 0), with DP work counters."""
    states = {tuple(range(1, k + 1)): 1}
    edges = 0
    peak = 1
    for i in range(2, n + 1):
        width = min(k, n + 1 - i)
        fixed = min(width, max(0, ell + 1 - i))
        current = defaultdict(int)
        for previous, count in states.items():
            lower = previous[:width]
            upper = previous[1:width + 1]
            if len(upper) < width:
                upper += (i + width - 1,)
            upper = tuple(min(j, x) if j <= fixed else x
                          for j, x in enumerate(upper, 1))
            for row in next_rows(lower, upper, 1):
                current[row] += count
                edges += 1
        states = current
        peak = max(peak, len(states))
    result = ({row[0]: count for row, count in states.items()} if refined
              else {0: sum(states.values())})
    return result, edges, peak


def triples(n):
    for ell in range(1, n - 1):
        for r in range(n - 1, 2 * n - 2):
            if ell + r < 2 * n - 2 and r - ell > n - 3:
                yield ell, r


BENCHMARKS = {
    (4, 1, 3): 9, (4, 1, 4): 28,
    (5, 1, 4): 28, (5, 1, 5): 184, (5, 1, 6): 345, (5, 2, 5): 72,
    (6, 1, 5): 90, (6, 1, 6): 1375, (6, 1, 7): 4475, (6, 1, 8): 6578,
    (6, 2, 6): 597, (6, 2, 7): 2750,
}


def check_examples():
    for n, k, d, ell, expected in ((4, 2, 2, 3, (9, 9)), (3, 2, 1, 3, (3, 1))):
        counts = sum(magog(n, k, d)[0].values()), sum(gog(n, k, ell)[0].values())
        if counts != expected:
            raise AssertionError((n, k, d, ell, counts, expected))
        print(f"control n={n} k={k} d={d} ell={ell} Magog={counts[0]} Gog={counts[1]}")


def run(min_n, max_n, timing):
    check_examples()
    columns = ["n", "l", "r", "magog", "gog", "magog_edges", "gog_edges",
               "magog_peak_states", "gog_peak_states", "tau", "gog_singleton"]
    if timing:
        columns += ["magog_cpu_s", "gog_cpu_s"]
    print("\t".join(columns))
    for n in range(min_n, max_n + 1):
        for ell, r in triples(n):
            k = r + 2 - n
            start = process_time()
            m, m_edges, m_peak = magog(n, k, r - ell, refined=True)
            after_magog = process_time()
            g, g_edges, g_peak = gog(n, k, ell + 1, refined=True)
            after_gog = process_time()
            totals = sum(m.values()), sum(g.values())
            expected = BENCHMARKS.get((n, ell, r))
            if expected is not None and totals != (expected, expected):
                raise AssertionError((n, ell, r, totals, expected))
            row = [n, ell, r, *totals, m_edges, g_edges, m_peak, g_peak,
                   ",".join(str(m.get(i, 0)) for i in range(1, n + 1)),
                   ",".join(str(g.get(i, 0)) for i in range(1, n + 1))]
            if timing:
                row += [f"{after_magog - start:.6f}", f"{after_gog - after_magog:.6f}"]
            print("\t".join(map(str, row)), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--min-n", type=int, default=4)
    parser.add_argument("--max-n", type=int, default=9)
    parser.add_argument("--timing", action="store_true")
    args = parser.parse_args()
    run(args.min_n, args.max_n, args.timing)
