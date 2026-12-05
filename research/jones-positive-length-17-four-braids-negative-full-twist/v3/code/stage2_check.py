"""Check the Stage 2 shards against braid-monoid inclusion-exclusion."""
from itertools import permutations
from pathlib import Path
import re
import sys

IDENTITY = (0, 1, 2, 3)
PERMS = list(permutations(IDENTITY))


def apply_word(word):
    p = list(IDENTITY)
    for c in word:
        i = int(c) - 1
        p[i], p[i + 1] = p[i + 1], p[i]
    return tuple(p)


def inverse(p):
    return tuple(p.index(i) for i in IDENTITY)


def is_four_cycle(p):
    orbit = {0, p[0], p[p[0]], p[p[p[0]]]}
    return len(orbit) == 4


def counts(n):
    # LCMs of the atom subsets, with inclusion–exclusion signs.
    divisors = [
        ("1", 1), ("2", 1), ("3", 1), ("13", -1),
        ("121", -1), ("232", -1), ("123121", 1),
    ]
    state = [{p: int(p == IDENTITY) for p in PERMS}]
    for degree in range(1, n + 1):
        next_counts = dict.fromkeys(PERMS, 0)
        for word, sign in divisors:
            if len(word) > degree:
                continue
            prefix = apply_word(word)
            for q, value in state[degree - len(word)].items():
                product = tuple(prefix[q[i]] for i in IDENTITY)
                next_counts[product] += sign * value
        assert min(next_counts.values()) >= 0
        state.append(next_counts)
    return [
        (sum(d.values()), sum(value for p, value in d.items() if is_four_cycle(p)))
        for d in state
    ]


def logs(directory, side, n, k):
    ends = {"left": "first", "right": "last"}
    specs = {"left": (2, 1000000007), "right": (3, 2147483647)}
    a, modulus = specs[side]
    w = n - 12 * k
    delta = (-a * a - pow(a, -2, modulus)) % modulus
    target = pow(-a**3, w, modulus)
    if side == "right":
        target = (delta * target - (delta**4 - 3 * delta**2 + 1) * pow(a, w, modulus)) % modulus
    rows = {}
    paths = sorted(directory.glob(f"{side}-*.txt"))
    assert [p.name for p in paths] == [f"{side}-{i:02}.txt" for i in range(1, 24)]
    for i, path in enumerate(paths, 1):
        label = f"{side} n={n} k={k} {ends[side]}={i} A={a} modulus={modulus} target={target}"
        match = re.fullmatch(label + r" forms=(\d+) knots=(\d+) hits=0\n", path.read_text())
        assert match, f"Bad shard or nonzero survivor count: {path}"
        rows[i] = tuple(map(int, match.groups()))
    return rows


def main():
    directory = Path(sys.argv[1])
    totals = counts(41)
    left = logs(directory, "left", 29, 2)
    right = logs(directory, "right", 29, 2)
    for i, p in enumerate(PERMS[1:], 1):
        j = PERMS.index(inverse(p))
        assert right[j] == left[i], (i, j, left[i], right[j])
    assert tuple(map(sum, zip(*left.values()))) == totals[29]
    print("Both independent covers: 23 shards each; all inverse-indexed shard counts agree.")
    for n in (17, 29, 41):
        print(f"n={n}: forms={totals[n][0]}, four_cycles={totals[n][1]}")
    print("n=29: both modular scans recorded zero hits.")


if __name__ == "__main__":
    main()
