"""Finite cross-checks for the six degree-five vertices with distinct intersections."""
from itertools import combinations, combinations_with_replacement


def mask(indices):
    return sum(1 << i for i in indices)


def coverable(blocks, maximum):
    for count in range(1, min(len(blocks), maximum) + 1):
        for chosen in combinations(blocks, count):
            union = 0
            for block in chosen:
                union |= block
            if union.bit_count() >= 20 - 2 * (maximum - count):
                return True
    return False


def profiles(has_anchor):
    allowed = []
    target = 5 if has_anchor else 4
    for n in range(7, 21):
        for sizes in combinations_with_replacement(range(1, target + 1), n):
            if sum(sizes) != 20 or sizes.count(5) != has_anchor:
                continue
            if has_anchor and sizes.count(4) > 1:
                continue
            if any(sum(sizes[-j:]) >= 8 + 2*j for j in range(1, 7)):
                continue
            allowed.append((sum(s*(s-1)//2 for s in sizes), sizes))
    best = max(score for score, _ in allowed)
    attain = [sizes for score, sizes in allowed if score == best]
    return best, attain


def main():
    anchored = profiles(1)
    unanchored = profiles(0)
    assert anchored == (24, [(1, 2, 2, 3, 3, 4, 5)])
    assert unanchored == (23, [(1, 2, 2, 3, 4, 4, 4)])
    assert 6 * anchored[0] + 2 * unanchored[0] == 190
    print('Side pair caps and unique maximizers:', anchored, unanchored)

    edges = list(combinations(range(6), 2))
    anchors = [mask(i for i, e in enumerate(edges) if a in e) for a in range(6)]
    outside = mask(range(15, 20))
    quads = (mask(points) for points in combinations(range(20), 4))
    candidates = [block for block in quads
                  if all((block & anchor).bit_count() <= 1 for anchor in anchors)]
    too_external = [b for b in candidates if (b & outside).bit_count() > 2]
    assert all(coverable([*anchors, b], 6) for b in too_external)
    print('4-blocks meeting each anchor at most once:', len(candidates))
    print('Of these, individually excluded for at least 3 outside points:', len(too_external))

    twice = [b for b in candidates if (b & outside).bit_count() == 2]
    partners = {b: [] for b in twice}
    survivors = 0
    for b, c in combinations(twice, 2):
        if b & c & outside or (b & c).bit_count() > 1:
            continue
        # Search directly for a six-cover from the eight blocks and pairing.
        if coverable([*anchors, b, c], 6):
            continue
        assert (b & c).bit_count() == 1
        partners[b].append(c)
        partners[c].append(b)
        survivors += 1
    assert all((c & d).bit_count() > 1 for others in partners.values()
               for c, d in combinations(others, 2))
    print('2-outside 4-block candidates:', len(twice))
    print('Surviving pairs with disjoint outside pairs:', survivors)
    print('For each fixed block, any two surviving partners repeat a pair.')

    tags = [mask(p) for p in combinations(range(5), 2)]
    largest = max(len(family) for size in range(1, 11) for family in combinations(tags, size)
                  if all(sum(not (x & y) for y in family) <= 1 for x in family))
    assert largest == 6
    feasible = [q2 for q2 in range(13) if 55 - 2 * (12 + q2) <= 14 + 10 - q2]
    assert min(feasible) == 7
    print('Largest outside-pair family with disjointness degree at most 1:', largest)
    print('Minimum number required by outside incidence count:', min(feasible))


if __name__ == '__main__':
    main()
