"""Brute-force checks for matrix and election recognition reductions."""

import argparse
from itertools import combinations, permutations
import json
from math import factorial
from pathlib import Path
import random
from time import process_time, perf_counter

SEED = 220500474


def unit_columns(n, supports):
    return [tuple(int(row in support) for row in range(n)) for support in supports]


def random_columns(rng, n, m):
    return [tuple(rng.getrandbits(1) for _ in range(n)) for _ in range(m)]


def linear_runs(word):
    return sum(bit == 1 and (i == 0 or word[i - 1] == 0) for i, bit in enumerate(word))


def circular_runs(word):
    if all(word):
        return int(bool(word))
    return sum(bit == 1 and word[i - 1] == 0 for i, bit in enumerate(word))


def switches(word):
    return sum(a != b for a, b in zip(word, word[1:]))


def order_score(columns, order, statistic):
    return max((statistic(tuple(col[row] for row in order)) for col in columns), default=0)


def optimum(columns, n, statistic):
    return min((order_score(columns, order, statistic), order) for order in permutations(range(n)))


def paired_profile(columns, n):
    rankings = []
    for row in range(n):
        ranking = []
        for j, col in enumerate(columns):
            pair = (2 * j, 2 * j + 1)
            ranking.extend(pair if col[row] else reversed(pair))
        rankings.append(ranking)
    return rankings


def comparison_columns(profile):
    positions = [{candidate: i for i, candidate in enumerate(ranking)} for ranking in profile]
    return [
        tuple(pos[a] < pos[b] for pos in positions)
        for a, b in combinations(profile[0], 2)
    ]


def anchor_columns(n, r, anchors):
    pool = [row for row in range(n) if row not in anchors][:2 * r + 3]
    assert len(pool) == 2 * r + 3
    return unit_columns(n, [(anchor, *subset) for anchor in anchors
                           for subset in combinations(pool, r)])


def zero_anchor_reduction(columns, n, r):
    # All extra data rows have the same value as the two distinguished endpoints.
    padded = max(n, 2 * r + 3)
    anchors = (padded, padded + 1)
    data = [col + (0,) * (padded + 2 - n) for col in columns]
    return data + anchor_columns(padded + 2, r, anchors), (padded + 2, anchors)


def checks():
    rng = random.Random(SEED)
    witnesses = []
    trials = []
    for m, k in [(7, 1), (28, 2)]:
        for index in range(50):
            cols = random_columns(rng, 6, m)
            with_zero = [(0,) + col for col in cols]
            linear = optimum(cols, 6, linear_runs)[0]
            circular = optimum(cols, 6, circular_runs)[0]
            switch = optimum(cols, 6, switches)[0]
            padded = optimum(with_zero, 7, circular_runs)[0]
            assert circular == max(0, (switch + 1) // 2, int(any(all(col) for col in cols)))
            assert (circular <= k) == (switch <= 2 * k)
            assert linear == padded
            trials.append({"suite": "circular", "k": k, "index": index,
                           "minima": [linear, circular, switch, padded]})
    for index in range(50):
        cols = random_columns(rng, 6, 10)
        pair_columns = comparison_columns(paired_profile(cols, 6))
        for order in permutations(range(6)):
            assert order_score(cols, order, switches) == order_score(pair_columns, order, switches)
        switch = optimum(cols, 6, switches)[0]
        trials.append({"suite": "profile", "index": index,
                       "accepts_at_2_3_4": [switch <= k for k in (2, 3, 4)]})
    cases = [
        ("M5,10", 5, unit_columns(5, list(combinations(range(5), 3))), (3, 2, 4)),
        ("M4,6", 4, unit_columns(4, list(combinations(range(4), 2))), (2, 2, 3)),
    ]
    for name, n, cols, expected in cases:
        scores = {stat.__name__: optimum(cols, n, stat) for stat in
                  (linear_runs, circular_runs, switches)}
        assert tuple(score for score, _ in scores.values()) == expected
        scores["padded_circular"] = optimum([(0,) + col for col in cols], n + 1, circular_runs)
        assert scores["padded_circular"][0] == expected[0]
        witnesses.append({"name": name, "columns": cols, "minima_and_orders": scores})
    # Explicit checks of the guard effect use one independent set test per order:
    # singleton-bit transitions are counted directly by the matrix scorer.
    for r in (1, 2, 3):
        n = 2 * r + 5
        anchors = (n - 2, n - 1)
        cols = anchor_columns(n, r, anchors)
        if r < 3:
            orders = list(permutations(range(n)))
        else:
            orders = [tuple(rng.sample(range(n), n)) for _ in range(2500)]
            orders += [(anchors[0], *range(n - 2), anchors[1])]
        for order in orders:
            accepted = order_score(cols, order, switches) <= 2 * r + 1
            assert accepted == (set(anchors) == {order[0], order[-1]})
        trials.append({"suite": "anchors", "r": r, "orders": len(orders)})
    for index in range(12):
        # Weight-three supports on five rows yield both YES and NO at r=2.
        supports = list(combinations(range(5), 3))
        cols = unit_columns(5, rng.sample(supports, index % 10 + 1))
        reduced, (n, anchors) = zero_anchor_reduction(cols, 5, 2)
        data = reduced[:len(cols)]
        # Anchor checks above certify discarding all other orders at this size.
        observed = min(order_score(data, (anchors[0], *order, anchors[1]), switches)
                       for order in permutations(range(n - 2)))
        assert observed == 2 * optimum(cols, 5, linear_runs)[0]
        trials.append({"suite": "odd_reduction", "index": index, "target_min_data_score": observed})
    return {"seed": SEED, "trials": trials, "separators": witnesses}


def benchmark():
    rng = random.Random(SEED)
    results = []
    for n in range(6, 10):
        cols = random_columns(rng, n, 28)
        start_cpu, start_wall = process_time(), perf_counter()
        score, order = optimum(cols, n, switches)
        results.append({"n": n, "m": len(cols), "orders": factorial(n), "cpu_seconds": process_time()
                        - start_cpu, "wall_seconds": perf_counter() - start_wall,
                        "score": score, "order": order})
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("checks", "benchmark"))
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    result = checks() if args.mode == "checks" else benchmark()
    args.output.write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
