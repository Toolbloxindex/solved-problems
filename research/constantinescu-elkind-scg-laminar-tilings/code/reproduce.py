"""Reproduce the grid-tiling probe using integer arithmetic throughout."""
import hashlib
import itertools as it
import json
from functools import cache
from math import lcm
import random
from time import process_time


def profile(rng, n, p, m):
    """Add pair inversions on suffix strips, only by adjacent swaps."""
    order = list(range(m))
    rng.shuffle(order)
    rankings = [[order.copy() for _ in range(p)] for _ in range(n)]
    points = list(it.product(range(n), range(p)))
    pairs = list(it.combinations(order, 2))
    rng.shuffle(pairs)
    strips = [(0, t) for t in range(1, n)] + [(1, t) for t in range(1, p)]
    rng.shuffle(strips)
    for axis, t in strips:
        affected = [rankings[i][j] for i, j in points if (i, j)[axis] >= t]
        # Multiple swaps per strip let the generator visit more than one
        # permutation per grid row or column, without reusing any pair.
        for _ in range(rng.randrange(1, m + 1)):
            for a, b in pairs:
                positions = [ballot.index(a) for ballot in affected]
                if all(q + 1 < m and ballot[q + 1] == b
                       for q, ballot in zip(positions, affected)):
                    for q, ballot in zip(positions, affected):
                        ballot[q], ballot[q + 1] = b, a
                    pairs.remove((a, b))
                    break
            else:
                break
    return rankings


def pinwheel():
    tiles = [[0, 0, 1], [3, 4, 1], [3, 2, 2]]
    points = list(it.product(range(3), repeat=2))
    choices = {}
    for a, b in it.combinations(range(5), 2):
        cuts = []
        for axis, t, a_low in it.product(range(2), (1, 2), (False, True)):
            if all(((x[axis] < t) == a_low) == (tiles[x[0]][x[1]] == a)
                   for x in points if tiles[x[0]][x[1]] in (a, b)):
                cuts.append((axis, t, a_low))
        choices[a, b] = cuts
    witnesses = []
    for assignment in it.product(*choices.values()):
        cuts = dict(zip(choices, assignment))

        def above(x, a, b):
            if a > b:
                return not above(x, b, a)
            axis, t, a_low = cuts[a, b]
            return (x[axis] < t) == a_low

        cycle = next(((x, (a, b, c)) for x in points
                      for a, b, c in it.permutations(range(5), 3)
                      if above(x, a, b) and above(x, b, c) and above(x, c, a)), None)
        witnesses.append({"cuts": assignment, "cycle": cycle})
    assert len(witnesses) == 4 and all(w["cycle"] is not None for w in witnesses)
    return {"pairs": list(choices), "assignments": witnesses}


def cuts_for(rankings):
    """Independently recover every comparison from the submitted ballots."""
    n, p, m = len(rankings), len(rankings[0]), len(rankings[0][0])
    rank = [[[0] * m for _ in range(p)] for _ in range(n)]
    for i, j in it.product(range(n), range(p)):
        for place, a in enumerate(rankings[i][j]):
            rank[i][j][a] = place
    cuts = {}
    for a, b in it.combinations(rankings[0][0], 2):
        table = [[ballot[a] < ballot[b] for ballot in row] for row in rank]
        if all(map(all, table)):
            cuts[a, b] = None
        else:
            if all(cell == row[0] for row in table for cell in row):
                t = sum(row[0] for row in table)
                assert [row[0] for row in table] == [i < t for i in range(n)]
                cuts[a, b] = 0, t
            else:
                t = sum(table[0])
                assert 0 < t < p
                assert all(row == [j < t for j in range(p)] for row in table)
                cuts[a, b] = 1, t
    return cuts


def proof_check(rankings, committee, counts):
    n, p = len(rankings), len(rankings[0])
    grid = [[next(a for a in ballot if a in committee) for ballot in row]
            for row in rankings]
    # Check every fiber directly before using rectangle bounds in the recursion.
    for a in committee:
        points = [(i, j) for i, j in it.product(range(n), range(p)) if grid[i][j] == a]
        if points:
            i, j = zip(*points)
            assert len(points) == (max(i) - min(i) + 1) * (max(j) - min(j) + 1)

    def visit(i0, i1, j0, j1):
        active = {grid[i][j] for i, j in it.product(range(i0, i1), range(j0, j1))}
        if len(active) == 1:
            return
        local = [row[j0:j1] for row in rankings[i0:i1]]
        cuts = cuts_for(local)
        a, *middle, b = [x for x in local[0][0] if x in active]
        axis, r = cuts[a, b]
        positions = {}
        for i, j in it.product(range(i0, i1), range(j0, j1)):
            positions.setdefault(grid[i][j], []).append((i - i0, j - j0)[axis])
        assert max(positions[a]) < r <= min(positions[b])
        thresholds = {}
        for y in middle:
            axis1, t = cuts[a, y]
            axis2, s = cuts[y, b]
            offsets = positions[y]
            if axis1 != axis:
                assert axis2 == axis and s == r and max(offsets) < r
                counts["VH"] += 1
            elif axis2 != axis:
                assert t == r and min(offsets) >= r
                counts["HV"] += 1
            else:
                assert t <= r <= s and t < s
                assert all(t <= q < s for q in offsets)
                thresholds[y] = t, s
                counts["HH"] += 1
        counts["vertical_anchor" if axis else "horizontal_anchor"] += 1
        crossing = [y for y in positions if min(positions[y]) < r <= max(positions[y])]
        if crossing:
            x = crossing[0]
            t, s = thresholds[x]
            assert t < r < s
            band = [y for y in thresholds if thresholds[y] == (t, s)]
            y0 = min(band, key=lambda a: min(positions[a]))
            r = min(positions[y0])
            counts["straddling_nodes"] += 1
            counts["nonstraddlers_in_band"] += len(set(band).difference(crossing))
        assert all(not min(z) < r <= max(z) for z in positions.values())
        if axis == 0:
            visit(i0, i0 + r, j0, j1)
            visit(i0 + r, i1, j0, j1)
        else:
            visit(i0, i1, j0, j0 + r)
            visit(i0, i1, j0 + r, j1)

    visit(0, n, 0, p)


def costs(rankings, kind, rng):
    m = len(rankings[0][0])
    scale = lcm(*range(1, m + 1))

    def cost_ballot(ballot):
        values = [0] * m
        penalty = 0
        for r, a in enumerate(ballot):
            if kind == "borda":
                values[a] = r
            elif kind == "harmonic":
                values[a] = scale - scale // (r + 1)
            else:
                penalty += rng.randrange(8)
                values[a] = penalty
        return values

    return [[cost_ballot(ballot) for ballot in row] for row in rankings]


def brute_force(cost, k):
    voters = sum(cost, [])
    m = len(voters[0])
    return min(sum(min(v[a] for a in committee) for v in voters)
               for committee in it.combinations(range(m), k))


def laminar_dp(cost, k, reconstruct=False):
    n, p, m = len(cost), len(cost[0]), len(cost[0][0])
    prefix = [[[0] * (p + 1) for _ in range(n + 1)] for _ in range(m)]
    for a, i, j in it.product(range(m), range(n), range(p)):
        s = prefix[a]
        s[i+1][j+1] = cost[i][j][a] + s[i][j+1] + s[i+1][j] - s[i][j]

    def rectangle_cost(a, i, j, u, v):
        s = prefix[a]
        return s[j][v] - s[i][v] - s[j][u] + s[i][u]

    @cache
    def leaf(i, j, u, v):
        return min(rectangle_cost(a, i, j, u, v) for a in range(m))

    def splits(i, j, u, v, ell):
        for t in range(1, ell):
            for h in range(i + 1, j):
                yield (i, h, u, v, t), (h, j, u, v, ell - t)
            for z in range(u + 1, v):
                yield (i, j, u, z, t), (i, j, z, v, ell - t)

    @cache
    def dp(i, j, u, v, ell):
        val = leaf(i, j, u, v)
        for first, second in splits(i, j, u, v, ell):
            ways = dp(*first) + dp(*second)
            if ways < val:
                val = ways
        return val

    def trace(i, j, u, v, ell):
        value = dp(i, j, u, v, ell)
        if value == leaf(i, j, u, v):
            candidate = next(a for a in range(m) if rectangle_cost(a, i, j, u, v) == value)
            return [(i, j, u, v, candidate)]
        for first, second in splits(i, j, u, v, ell):
            if dp(*first) + dp(*second) == value:
                return trace(*first) + trace(*second)
        raise AssertionError("an optimal DP state has no witness")

    result = dp(0, n, 0, p, k)
    states = dp.cache_info().currsize
    if reconstruct:
        leaves = trace(0, n, 0, p, k)
        committee = {a for _, _, _, _, a in leaves}
        cells = {}
        for i, j, u, v, a in leaves:
            for x, y in it.product(range(i, j), range(u, v)):
                assert (x, y) not in cells
                cells[x, y] = a
        assert len(cells) == n * p and len(leaves) <= k
        assert sum(cost[i][j][a] for (i, j), a in cells.items()) == result
        assert sum(min(cost[i][j][a] for a in committee) for i, j in cells) == result
    dp.cache_clear()
    leaf.cache_clear()
    return result, states


def timing(fn, *args):
    start = process_time()
    result = fn(*args)
    return result, round(process_time() - start, 6)


def main():
    rng = random.Random(20261209)
    counters = dict.fromkeys(("HH", "HV", "VH", "horizontal_anchor", "vertical_anchor",
                             "straddling_nodes", "nonstraddlers_in_band"), 0)
    runs = {"seed": 20261209, "pinwheel": pinwheel(), "proof_buckets": {},
            "objectives": [], "scaling": []}
    digest = hashlib.sha256()
    for trial in range(3000):
        side = 3 + trial % 5
        n, p = side, rng.randint(3, side)
        rankings, gen_cpu = timing(profile, rng, n, p, 12)
        _, check_cpu = timing(cuts_for, rankings)
        # All 12 candidates are eligible. Also check a randomly thinned committee.
        committee = rng.sample(range(12), rng.randint(2, 11))
        _, proof_cpu = timing(proof_check, rankings, set(range(12)), counters)
        _, subset_cpu = timing(proof_check, rankings, set(committee), counters)
        digest.update((json.dumps([rankings, committee], separators=(",", ":")) + "\n").encode())
        bucket = runs["proof_buckets"].setdefault(side, [0, 0., 0.])
        bucket[0] += 1
        bucket[1] += gen_cpu
        bucket[2] += check_cpu + proof_cpu + subset_cpu
    runs["profile_digest"] = digest.hexdigest()
    runs["proof_counts"] = counters
    for trial in range(200):
        n, p, m = rng.randint(2, 6), rng.randint(2, 6), rng.randint(3, 12)
        rankings = profile(rng, n, p, m)
        cuts_for(rankings)
        k = rng.randint(1, m)
        kind = ("borda", "harmonic", "random_monotone")[trial % 3]
        cost = costs(rankings, kind, rng)
        brute, brute_cpu = timing(brute_force, cost, k)
        (dp, states), dp_cpu = timing(laminar_dp, cost, k, True)
        assert brute == dp, (trial, brute, dp)
        runs["objectives"].append([n, p, m, k, kind, brute, dp, states, brute_cpu, dp_cpu])
    for n in (4, 6, 8, 10, 12, 16, 20, 24):
        cost = costs(profile(rng, n, n, 12), "random_monotone", rng)
        (value, states), cpu = timing(laminar_dp, cost, 12)
        runs["scaling"].append([n, 12, 12, value, states, cpu])
    print(json.dumps(runs, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
