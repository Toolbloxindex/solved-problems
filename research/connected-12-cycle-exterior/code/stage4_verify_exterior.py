"""Check every branch of the refutations by direct flow and cut enumeration."""

import json
import sys
from itertools import combinations, product
from pathlib import Path


FULL = (1 << 12) - 1


def side_words():
    """Test every vertex cut with the two exterior components on opposite sides."""
    cycle_cut = [(side ^ (((side << 1) | (side >> 11)) & FULL)).bit_count() for side in range(FULL + 1)]
    verified = set()
    for vertices in combinations(range(12), 6):
        side = sum(1 << i for i in vertices)
        if all(crossing + (side ^ subset).bit_count() >= 6 for subset, crossing in enumerate(cycle_cut)):
            verified.add("".join("1" if side & (1 << i) else "0" for i in range(12)))
    return verified


def orbit(word):
    swapped = word.translate(str.maketrans("01", "10"))
    return {image[i:] + image[:i] for image in (word, word[::-1], swapped, swapped[::-1]) for i in range(12)}


def closes_cycle(word, a, b):
    """Try all rescalings of the second exterior and starting cycle values."""
    for multiplier in range(1, 5):
        left = iter(a)
        right = iter(b)
        boundary = tuple(next(left) if side == "0" else multiplier * next(right) for side in word)
        for starting_flow in range(1, 5):
            flow = starting_flow
            for incoming in boundary:
                flow = (flow + incoming) % 5
                if flow == 0:
                    break
            else:
                if flow == starting_flow:
                    return True
    return False


def check_case(word, preorder, boundaries, allowed):
    bad = [set() for _ in boundaries], [set() for _ in boundaries]
    for i, a in enumerate(boundaries):
        for j, b in enumerate(boundaries):
            if not closes_cycle(word, a, b):
                bad[0][i].add(j)
                bad[1][j].add(i)

    next_node = iter(preorder)
    leaves = deepest = 0

    def check(left, right):
        nonlocal leaves, deepest
        deepest = max(deepest, len(left) + len(right))
        node = next(next_node, None)
        if type(node) is not int or not 0 <= node < 2 * len(allowed):
            raise ValueError(f"missing or invalid proof node for {word}")
        side, matching = divmod(node, len(allowed))
        chosen = left if side == 0 else right
        opposite = right if side == 0 else left
        if any(state in allowed[matching] for state in chosen):
            raise ValueError(f"already satisfied matching in {word}")
        choices = [state for state in allowed[matching] if all(other in bad[side][state] for other in opposite)]
        if not choices:
            leaves += 1
        for state in choices:
            if side == 0:
                check((*left, state), right)
            else:
                check(left, (*right, state))

    check((), ())
    end = object()
    if next(next_node, end) is not end:
        raise ValueError(f"unused proof nodes for {word}")
    return sum(map(len, bad[0])), leaves, deepest


def main(path):
    document = json.loads(Path(path).read_text())
    if document["format"] != 1:
        raise ValueError("unknown certificate format")
    words_left = side_words()
    if len(words_left) != 126:
        raise ValueError("unexpected number of cut-admissible orders")
    boundaries = [b for b in product((1, 2, 3, 4), repeat=6) if b[0] == 1 and sum(b) % 5 == 0]
    matchings = [m for m in combinations(tuple(combinations(range(6), 2)), 3) if len({v for pair in m for v in pair}) == 6]
    allowed = [tuple(i for i, b in enumerate(boundaries) if all(b[u] + b[v] == 5 for u, v in m)) for m in matchings]
    if len(boundaries) != 205 or len(matchings) != 15 or any(len(m) != 16 for m in allowed):
        raise ValueError("unexpected boundary or matching counts")
    print("balanced orders=924 cut-admissible=126 boundaries=205 matchings=15 options per matching=16")
    for case in document["cases"]:
        word, proof = case["word"], case["preorder"]
        images = orbit(word)
        if not images <= words_left:
            raise ValueError(f"overlapping or inadmissible order orbit for {word}")
        words_left -= images
        incompatible, leaves, depth = check_case(word, proof, boundaries, allowed)
        print(f"{word} orbit={len(images)} incompatible={incompatible} nodes={len(proof)} leaves={leaves} depth={depth}")
    if words_left or len(document["cases"]) != 8:
        raise ValueError("incomplete order coverage")
    print("PASS: matching-support refutations for every cut-admissible order")


if __name__ == "__main__":
    main(sys.argv[1])
