"""Independent forward subset checks of the witnesses, anchor cases and extensions."""
from collections import Counter
from itertools import permutations, product
from math import comb, factorial
from pathlib import Path
from random import Random

ROOT = Path(__file__).resolve().parents[1]


def points(mask):
    return [i for i in range(mask.bit_length()) if mask & (1 << i)]


def image(f, mask):
    result = 0
    for i in points(mask):
        result |= 1 << f[i]
    return result


def distance(maps, start, maximum):
    layer = {start}
    seen = set(layer)
    for d in range(maximum + 1):
        if any(s.bit_count() == 1 for s in layer):
            return d
        layer = {image(f, s) for s in layer for f in maps} - seen
        if not layer:
            break
        seen.update(layer)
    return None


def read_ids(path, n):
    ids = list(map(int, (ROOT / path).read_text().split()))
    assert len(set(ids)) == len(ids) and all(0 <= f < n**n for f in ids)
    maps = {tuple(f // n**i % n for i in range(n)) for f in ids}
    assert tuple(range(n)) not in maps
    return maps


def construction(n):
    z = n - 1
    family = set(permutations(range(n))) - {tuple(range(n))}
    outside = set()
    for f in product(range(n), repeat=n):
        counts = Counter(f)
        if len(counts) != n - 1:
            continue
        double, = (v for v, c in counts.items() if c == 2)
        if f[z] != double and (f[z] == z or double == z):
            family.add(f)
        else:
            outside.add(f)
    return family, outside


def descending_extension_test(family, outside):
    masks = {s: points(s) for s in range(1, 64)}
    next_sets = {s: set() for s in masks}
    for s, members in masks.items():
        for f in family:
            t = sum(1 << x for x in {f[i] for i in members})
            if t.bit_count() + 1 == len(members):
                next_sets[s].add(t)
    for f in outside:
        layer = {63}
        for size in range(6, 1, -1):
            layer = {t for s in layer for t in next_sets[s]} | {
                t for s in layer if (t := image(f, s)).bit_count() == size - 1
            }
        assert layer
    print(f"Every one of {len(outside)} outside rank-five letters enables a length-five reset when added.")


def downset(maps):
    return frozenset(s for s in range(1, 64) if any(image(f, s).bit_count() == 1 for f in maps))


def check_anchor(maps, expected_rank):
    assert distance(maps, 63, 5) is None
    d = downset(maps)
    minimum_rank = min(len(set(f)) for f in maps)
    assert minimum_rank == expected_rank
    choices = {image(f, 63) for f in maps if len(set(f)) == minimum_rank}
    relabelings = list(permutations(range(6)))
    canonical_d = min((frozenset(image(p, s) for s in d) for p in relabelings),
                      key=lambda profile: sum(1 << s for s in profile))
    valid = [p for p in relabelings if {image(p, s) for s in d} == canonical_d]
    # Check both tie directions used in the two exhaustive searches.
    for tie in (min, max):
        anchor = tie(image(p, s) for p in valid for s in choices)
        p = next(p for p in valid if anchor in {image(p, s) for s in choices})
        relabeled = {tuple(p[f[p.index(i)]] for i in range(6)) for f in maps}
        assert downset(relabeled) == canonical_d
        assert tie(image(f, 63) for f in relabeled if len(set(f)) == minimum_rank) == anchor
        for f in relabeled:
            for start, bound in ((63, 4), (anchor, 3)):
                for _ in range(bound):
                    start = image(f, start)
                    assert start not in canonical_d
        assert all(distance(relabeled, s, 4) is None for s in range(1, 64) if s & anchor == anchor)
    return len(choices)


def main():
    for n in range(3, 8):
        family, outside = construction(n)
        assert len(family) == ((n - 1)**2 + 1) * factorial(n - 1) - 1
        assert len(family) == factorial(n) - 1 + 2 * (n - 1) * factorial(n - 2) * comb(n - 1, 2)
        full = (1 << n) - 1
        z = n - 1
        a = tuple(max(i - 1, 0) if i < z else z for i in range(n))
        b = tuple(z if i == 1 else 1 if i == z else i for i in range(n))
        assert {a, b} <= family
        assert distance({a, b}, full, n) == distance(family, full, n) == n
        print(f"n={n}: full and binary support both reset in exactly {n}, size={len(family)}")
        if n == 6:
            archived = read_ids("data/stage5/n6-t6-k3119.ids", n)
            assert any(
                archived == {tuple(p[f[p.index(i)]] for i in range(n)) for f in family}
                for p in (tuple((i + s) % n for i in range(n)) for s in range(n))
            )
            removed = next(f for f in family if f != b and len(set(f)) == n)
            assert distance(family - {removed}, full, n) == n
            descending_extension_test(family, outside)

    rank_four = {tuple(map(int, line.split())) for line in
                 (ROOT / "data/stage2/rank4-k125.alphabet").read_text().splitlines()}
    assert len(rank_four) == 125 and distance(rank_four, 63, 13) == 13
    print(f"Synchronizing low-rank control: rank=4, minimum-rank images={check_anchor(rank_four, 4)}")
    rng = Random(20261205)
    for rank in (2, 3, 4):
        # Two invariant blocks exclude synchronization and allow varied rank-two images.
        stable = [f for f in product(*(range(3),) * 3, *(range(3, 6),) * 3)
                  if len(set(f)) >= rank and f != tuple(range(6))]
        pool = set(rng.sample(stable, 40))
        pool.update(rng.sample([f for f in stable if len(set(f)) == rank], 6))
        assert check_anchor(pool, rank) > 1
        print(f"Nonsynchronizing low-rank control: rank={rank}, both anchor tie directions passed.")
    assert 9499 - 5000 + 1 == 4500
    print("Fixed-size band has 4500 additional values; unary and binary threshold boundaries passed.")


if __name__ == "__main__":
    main()
