"""Check the tour census and compare it with the published Table 2."""
import csv
from collections import deque
from itertools import combinations
from math import factorial
from pathlib import Path

DATA = Path(__file__).resolve().parents[1] / "data"
COUNTS = {3: 1, 4: 1, 5: 6, 6: 35, 7: 353}
TABLE_2 = {
    3: [(6, 6)],
    4: [(8, 8), (11, 11)],
    5: [(6, 11), (8, 14), (10, 17)],
    6: [(8, 13), (10, 18), (11, 21), (13, 24)],
    7: [(8, 16), (10, 22), (11, 26), (13, 29), (15, 32)],
}


def read_rows(stem):
    with (DATA / f"{stem}.csv").open() as stream:
        return list(csv.DictReader(stream))


def raw_tuple_bfs(n, mask):
    arcs = [
        (i, j) if (mask >> b) & 1 else (j, i)
        for b, (i, j) in enumerate(combinations(range(n), 2))
    ]
    identity = tuple(range(n))
    distance = {identity: 0}
    queue = deque([identity])
    maxima = [0] * n
    while queue:
        state = queue.popleft()
        next_distance = distance[state] + 1
        for source, target in arcs:
            child = tuple(target if value == source else value for value in state)
            if child not in distance:
                distance[child] = next_distance
                queue.append(child)
                r = len(set(child))
                maxima[r] = max(maxima[r], next_distance)
    assert len(distance) == n**n - factorial(n) + 1
    alpha = (n - 1, *range(n - 2, 0, -1), n - 1)
    return maxima[1:], distance[alpha]


def profile(n, row):
    return [int(row[f"r{r}"]) for r in range(1, n)]


if __name__ == "__main__":
    for n, count in COUNTS.items():
        rows = read_rows(f"n{n}")
        assert len(rows) == count
        assert len({row["representative"] for row in rows}) == count
        assert all(int(row["reached"]) == n**n - factorial(n) + 1 for row in rows)
        profiles = [profile(n, row) for row in rows]
        extremes = [(min(col), max(col)) for col in zip(*profiles)]
        assert extremes[0] == (n - 1, n - 1)
        assert extremes[1:] == TABLE_2[n]
        pi, = (row for row in rows if row["label"] == "pi")
        for r in range(2, n):
            assert [row for row in rows if int(row[f"r{r}"]) == extremes[r - 1][1]] == [pi]
        assert int(pi["alpha"]) == max(profile(n, pi)) == (n * n + 3 * n - 6) // 2

        if n in (5, 7):
            kappa, = (row for row in rows if row["label"] == "kappa")
            assert profile(n, kappa) == [low for low, _ in extremes]

        if n <= 6:
            for row in rows:
                assert raw_tuple_bfs(n, int(row["mask"])) == (
                    profile(n, row), int(row["alpha"])
                )
        print(f"n={n} strong classes={count} pi={profile(n, pi)} extrema={extremes}")

    named, = read_rows("n8-named")
    assert named["label"] == "pi"
    assert profile(8, named) == [7, 18, 25, 31, 35, 38, 41]
    assert int(named["alpha"]) == 41
    print("Census agrees with published Table 2, covering every rank r>=2 at n=3..7.")
    print("Raw-tuple BFS agrees for every evaluated tournament at n=3..6.")
