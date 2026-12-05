"""Cross-check the high-degree exclusions by direct subset branching.

The pairwise/three-block filter uses sets of points. Unlike quads.py, this
search uses no graph coloring, and assigns the last case by side combinations.
"""
from functools import cache
from itertools import combinations, permutations
import json
from pathlib import Path


def check_roster(k, cases):
    triangle_list = tuple(combinations(range(k), 3))
    roster = {}
    for shape, expected_size in cases:
        images = {tuple(sorted(tuple(sorted(p[v] for v in t)) for t in shape))
                  for p in permutations(range(k))}
        assert len(images) == expected_size
        assert roster.keys().isdisjoint(images)
        roster.update(dict.fromkeys(images, tuple(map(tuple, shape))))

    found = set()

    def extend(remaining, chosen, pairs, degrees):
        if min(degrees) >= k - 6:
            found.add(chosen)
        if len(chosen) == 20 - 5*k + k*(k-1)//2:
            return
        for i, t in enumerate(remaining):
            links = frozenset(combinations(t, 2))
            if links.isdisjoint(pairs):
                extend(remaining[i+1:], (*chosen, t), pairs | links,
                       tuple(d + (v in t) for v, d in enumerate(degrees)))

    extend(triangle_list, (), frozenset(), (0,)*k)
    assert found == roster.keys(), (k, len(found), len(roster))
    return len(found)


def test(k, raw_shape, target, subset_limit, star=False):
    shape = tuple(map(frozenset, raw_shape))
    incidence = list(shape)
    incidence.extend(frozenset(pair) for pair in combinations(range(k), 2)
                     if not any(set(pair) <= triple for triple in shape))
    for side in range(k):
        incidence.extend([frozenset({side})]*(5-sum(side in p for p in incidence)))
    anchors = [frozenset(i for i, p in enumerate(incidence) if side in p) for side in range(k)]
    assert len(incidence) <= 20 and all(len(b) == 5 for b in anchors)
    anchor_unions = {j: [frozenset().union(*subset) for subset in combinations(anchors, j)]
                     for j in range(7)}

    @cache
    def allowed(union, n):
        return all(len(union | a) < 8 + 2*(j+n)
                   for j in range(7-n) for a in anchor_unions[j])

    original = [frozenset(q) for q in combinations(range(20), 4)
                if allowed(frozenset(q), 1) and all(len(b & set(q)) < 2 for b in anchors)]
    link_count = 0
    links = [set() for _ in original]
    for i, j in combinations(range(len(original)), 2):
        a, b = original[i], original[j]
        if len(a & b) < 2 and allowed(a | b, 2):
            links[i].add(j)
            links[j].add(i)
            link_count += 1
    if star:
        for anchor in anchors[1:]:
            available = [i for i, block in enumerate(original) if block.isdisjoint(anchor)]
            assert not any(j in links[i] and original[i].isdisjoint(original[j])
                           for i, j in combinations(available, 2))
    order = sorted(range(len(original)), key=lambda v: (len(links[v]), v))
    all_family_counts = 0

    def star_placement(family):
        # Put the unanchored side first, then the center, then the six other sides.
        # Each of the latter takes at most one four. Use a matching to test this.
        def match(quads, sides):
            if not quads:
                return True
            return any(quads[0].isdisjoint(anchors[side])
                       and match(quads[1:], sides - {side}) for side in sides)

        for j in (1, 2, 3):
            for placed in combinations(family, j):
                if len(frozenset().union(*placed)) != 4*j:
                    continue
                left = tuple(b for b in family if b not in placed)
                for c in range(max(0, len(left)-6), min(2, len(left))+1):
                    for center in combinations(left, c):
                        if len(frozenset().union(*center)) != 4*c or any(b & anchors[0] for b in center):
                            continue
                        if match(tuple(b for b in left if b not in center), set(range(1, 7))):
                            return True
        return False

    def visit(options, selected):
        nonlocal all_family_counts
        if len(selected) == target:
            all_family_counts += 1
            return not star or star_placement(selected)
        need = target-len(selected)
        if len(options) < need:
            return False
        for i, v in enumerate(options[:len(options)-need+1]):
            block = original[v]
            tail = [w for w in options[i+1:] if w in links[v]]
            if len(tail) < need-1:
                continue
            if any(not allowed(frozenset().union(block, *group), j+1)
                   for j in range(2, subset_limit)
                   for group in combinations(selected, j)):
                continue
            if visit(tail, (*selected, block)):
                return True
        return False

    witness = visit(order, ())
    return [len(original), link_count, all_family_counts, witness]


if __name__ == "__main__":
    roster = json.loads(Path(__file__).with_name("skeletons.json").read_text())
    for k in range(3, 9):
        print(f"k={k}, labeled roster={check_roster(k, roster[str(k)])}", flush=True)
        for shape, _ in roster[str(k)]:
            if k < 6 or (k == 6 and len(shape) != 4):
                continue
            star = k == 7 and len(shape) == 3 and all(0 in t for t in shape)
            order = 6 if star else (3 if k == 7 else 2)
            result = test(k, shape, 30-3*k, order, star)
            assert result[-1] is False
            if star:
                assert result[-2] == 576
            print(k, shape, result, flush=True)
