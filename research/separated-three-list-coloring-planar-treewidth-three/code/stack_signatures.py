"""Generate exact transition rules for separated lists on stacked triangles."""

import itertools
import sys
from collections import defaultdict


def canonical(lists):
    """Use one color number per membership occurrence, sorted by its support."""
    supports = defaultdict(list)
    for color in sorted(set().union(*lists)):
        support = sum(1 << i for i, row in enumerate(lists) if color in row)
        supports[support].append(color)
    order = [color for support in sorted(supports) for color in supports[support]]
    rename = {color: i for i, color in enumerate(order)}
    return tuple(tuple(sorted(rename[c] for c in row)) for row in lists), rename


def boundary_types(partial):
    types = set()
    limit = 3 if partial else 1
    for common in range(limit + 1):
        for ab, ac, bc in itertools.product(range(limit + 1 - common), repeat=3):
            missing = (3 - ab - ac - common, 3 - ab - bc - common, 3 - ac - bc - common)
            if min(missing) < 0:
                continue
            rows = [[], [], []]
            color = 0
            for support, count in zip((1, 2, 4, 3, 5, 6, 7), (*missing, ab, ac, bc, common)):
                for _ in range(count):
                    for i, row in enumerate(rows):
                        if support & (1 << i):
                            row.append(color)
                    color += 1
            types.add(canonical(rows)[0])
    return sorted(types)


def word_number(indices):
    a, b, c = indices
    return 9 * a + 3 * b + c


def transitions(partial):
    """Each row maps a color on the inserted vertex and a boundary word.

    The three mapped numbers index words of the three child triangles. The
    packing into 27-bit masks uses sorted slot order in the canonical lists.
    """
    pairs = ((0, 1), (1, 2), (2, 0))
    for rows in boundary_types(partial):
        lists = tuple(map(set, rows))
        proper = [
            (i, word) for i, word in enumerate(itertools.product(*rows))
            if all(word[a] != word[b] or len(lists[a] & lists[b]) > 1 for a, b in pairs)
        ]
        variants = []
        fresh = len(set().union(*lists))
        for size in range(4):
            for used in itertools.combinations(range(fresh), size):
                inserted = used + tuple(range(fresh, fresh + 3 - size))
                edges = [len(set(inserted) & row) <= 1 for row in lists]
                if not partial and not all(edges):
                    continue
                children = []
                for i, j in pairs:
                    child, rename = canonical((rows[i], rows[j], inserted))
                    indexes = tuple({c: k for k, c in enumerate(row)} for row in child)
                    children.append((i, j, child, rename, indexes))
                mapping = []
                for index, word in proper:
                    for slot, x in enumerate(inserted):
                        if any(edge and x == color for edge, color in zip(edges, word)):
                            continue
                        subwords = []
                        for i, j, _, rename, indexes in children:
                            child_word = tuple(
                                lookup[rename[c]]
                                for lookup, c in zip(indexes, (word[i], word[j], x))
                            )
                            subwords.append(word_number(child_word))
                        mapping.append((slot, index, *subwords))
                variants.append((inserted, tuple(c[2] for c in children), mapping))
        yield rows, sum(1 << i for i, _ in proper), variants


def emit(partial):
    table = list(transitions(partial))
    index = {rows: i for i, (rows, _, _) in enumerate(table)}
    print(len(table))
    for _, proper, variants in table:
        print(proper, len(variants))
        for _, children, mapping in variants:
            print(*(index[child] for child in children), len(mapping))
            for row in mapping:
                print(*row)


if __name__ == "__main__":
    emit(sys.argv[1:] == ["--partial"])
