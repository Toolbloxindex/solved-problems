"""Generate the exact matching-support refutations for a 12-cycle exterior."""

import json
from itertools import accumulate, combinations, product


def matchings(vertices):
    if not vertices:
        yield ()
        return
    first, *rest = vertices
    for partner in rest:
        for tail in matchings([vertex for vertex in rest if vertex != partner]):
            yield ((first, partner), *tail)


def cyclic_images(word):
    for entries in (word, tuple(1 - value for value in word)):
        for source in (entries, entries[::-1]):
            for offset in range(12):
                yield source[offset:] + source[:offset]


def allowed_words():
    for right in combinations(range(12), 6):
        word = tuple(int(i in right) for i in range(12))
        prefix = (0, *accumulate(1 if label == 0 else -1 for label in word))
        if max(prefix) - min(prefix) <= 2:
            yield word


def prefixes(word, boundary, side):
    values = iter(boundary)
    return tuple(value % 5 for value in accumulate(next(values) if label == side else 0 for label in word))


def incompatible(left, right):
    return all(len({(x + scale * y) % 5 for x, y in zip(left, right)}) == 5 for scale in range(1, 5))


def indices(mask):
    while mask:
        lowest_bit = mask & -mask
        yield lowest_bit.bit_length() - 1
        mask ^= lowest_bit


def refutation(boundaries, obligations, neighborhoods):
    covers = tuple(
        sum(1 << m for m, obligation in enumerate(obligations) if (obligation >> i) & 1)
        for i in range(len(boundaries))
    )

    def visit(available, needed):
        options = [
            (choices.bit_count(), side, matching, choices)
            for side in range(2)
            for matching in indices(needed[side])
            for choices in (available[side] & obligations[matching],)
        ]
        if not options:
            raise ValueError("pair of incompatible supports satisfies every matching")
        count, side, matching, choices = min(options)
        opposite = 1 - side
        # Preorder. The checker recomputes the number and order of children.
        proof.append(side * len(obligations) + matching)
        if count == 0:
            return
        for chosen in indices(choices):
            new_available = list(available)
            new_needed = list(needed)
            new_available[opposite] &= neighborhoods[side][chosen]
            new_needed[side] &= ~covers[chosen]
            visit(new_available, new_needed)

    proof = []
    visit([(1 << len(boundaries)) - 1] * 2, [(1 << len(obligations)) - 1] * 2)
    return proof


def main():
    representatives = sorted({min(cyclic_images(word)) for word in allowed_words()})
    boundaries = [(1, *tail) for tail in product(range(1, 5), repeat=5) if (1 + sum(tail)) % 5 == 0]
    obligations = tuple(
        sum(1 << i for i, b in enumerate(boundaries) if all((b[u] + b[v]) % 5 == 0 for u, v in matching))
        for matching in sorted(matchings(list(range(6))))
    )
    cases = []
    for word in representatives:
        left = [prefixes(word, b, 0) for b in boundaries]
        right = [prefixes(word, b, 1) for b in boundaries]
        rows = [0] * len(boundaries), [0] * len(boundaries)
        for i, a in enumerate(left):
            for j, b in enumerate(right):
                if incompatible(a, b):
                    rows[0][i] |= 1 << j
                    rows[1][j] |= 1 << i
        proof = refutation(boundaries, obligations, rows)
        cases.append({"word": "".join(map(str, word)), "preorder": proof})
    print(json.dumps({"format": 1, "cases": cases}, separators=(",", ":")))


if __name__ == "__main__":
    main()
