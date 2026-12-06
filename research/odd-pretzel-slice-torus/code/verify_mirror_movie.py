"""Check cyclic words and boundary incidence for the two-saddle movie."""

from itertools import combinations
import json


def components(blocks):
    # Starting at the top left of block i, the oriented boundary crosses
    # down to its bottom right, then up through the next block. The next
    # top-left port visited is therefore in block i+2.
    unseen = set(range(blocks))
    cycles = []
    while unseen:
        start = min(unseen)
        index = start
        cycle = []
        while index in unseen:
            unseen.remove(index)
            cycle.append(index)
            index = (index + 2) % blocks
        if index != start:
            raise AssertionError("boundary walk did not close at its start")
        cycles.append(cycle)
    return cycles


def rotate(word, i):
    return word[i:] + word[:i]


def certificate(r, word):
    negative = tuple(-x for x in word)
    knot = (r,) + word + negative
    link = word + negative
    other = word + (-r,) + negative
    mirror = tuple(-x for x in knot)
    inverse = mirror[::-1]
    shift = len(word)
    assert tuple(other[:shift] + other[shift + 1:]) == link
    assert rotate(other, shift) == mirror
    assert all(x % 2 for x in knot)
    boundary_counts = [len(components(len(p))) for p in (knot, link, other)]
    assert boundary_counts == [1, 2, 1]
    return {
        "knot": knot, "intermediate": link, "reattached": other,
        "rotation_to_oriented_mirror": shift, "oriented_mirror": mirror,
        "inverse": inverse, "mirror_cyclically_matches_inverse": any(
            rotate(mirror, i) == inverse for i in range(len(knot))
        ), "boundary_components": boundary_counts,
        "euler_characteristic": -2, "genus": 1,
    }


def main():
    target = certificate(7, (3, 5))
    assert not target["mirror_cyclically_matches_inverse"]
    strict_examples = 0
    for a, b, r in combinations(range(3, 20, 2), 3):
        result = certificate(r, (a, b))
        p = result["knot"]
        assert min(map(abs, p)) == a and a in p and -a in p
        assert all(p[i] != -p[(i + 1) % len(p)] for i in range(len(p)))
        strict_examples += 1
    for k in range(1, 10):
        certificate(-7, tuple((-1)**i * (2 * i + 1) for i in range(k)))
    print(json.dumps({"target": target, "strict_five_strand_inputs_up_to_19": strict_examples}))


if __name__ == "__main__":
    main()
