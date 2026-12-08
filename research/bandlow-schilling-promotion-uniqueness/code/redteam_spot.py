"""Independent finite spot test for the two-sheet promotion construction.

Uses reverse jeu de taquin and transports the proposed promotion onto the
original product by matching classical highest-weight components. Imports
no campaign checker or solver code.
"""

from collections import defaultdict
from functools import cache
from itertools import accumulate, product


VECTOR = (1,)
SQUARE = (2, 2)


@cache
def tableaux(shape, q):
    cells = tuple((r, c) for r, width in enumerate(shape) for c in range(width))
    result = []
    for entries in product(range(1, q + 1), repeat=len(cells)):
        t = dict(zip(cells, entries))
        if all(
            t.get((r, c - 1), 0) <= t[r, c] and t.get((r - 1, c), 0) < t[r, c]
            for r, c in cells
        ):
            result.append(tuple(entries))
    return tuple(result)


@cache
def signature(tableau, shape, color):
    starts = (0, *accumulate(shape))
    word = tuple(c for r in reversed(range(len(shape))) for c in range(starts[r], starts[r + 1]))
    plus, minus = [], []
    for cell in word:
        if tableau[cell] == color + 1:
            minus.append(cell)
        elif tableau[cell] == color:
            if minus:
                minus.pop()
            else:
                plus.append(cell)
    return tuple(plus), len(minus)


def lower(vertex, shapes, color):
    pending_minus = 0
    chosen = None
    for factor, (tableau, shape) in enumerate(zip(vertex, shapes)):
        plus, minus = signature(tableau, shape, color)
        if len(plus) > pending_minus:
            chosen = (factor, plus[-1])
        pending_minus = max(0, pending_minus - len(plus)) + minus
    if chosen is None:
        return None
    factor, cell = chosen
    tableau = vertex[factor]
    changed = tableau[:cell] + (color + 1,) + tableau[cell + 1:]
    return vertex[:factor] + (changed,) + vertex[factor + 1:]


@cache
def promotion(tableau, shape, q):
    cells = tuple((r, c) for r, width in enumerate(shape) for c in range(width))
    filling = dict(zip(cells, tableau))
    holes = sorted((cell for cell in cells if filling[cell] == q), key=lambda cell: cell[1])
    for cell in holes:
        del filling[cell]
    for hole in holes:
        r, c = hole
        while r or c:
            above = filling.get((r - 1, c), 0)
            left = filling.get((r, c - 1), 0)
            if not (above or left):
                break
            previous = (r - 1, c) if above >= left else (r, c - 1)
            filling[r, c] = filling.pop(previous)
            r, c = previous
        filling[r, c] = 0
    return tuple(filling[cell] + 1 for cell in cells)


def content(vertex, q):
    return tuple(sum(t.count(color) for t in vertex) for color in range(1, q + 1))


def product_graph(shapes, q):
    vertices = tuple(product(*(tableaux(shape, q) for shape in shapes)))
    return {v: tuple(lower(v, shapes, i) for i in range(1, q)) for v in vertices}


def highest_by_content(graph, weight):
    nonroots = {w for edges in graph.values() for w in edges if w is not None}
    roots = defaultdict(list)
    for v in graph.keys() - nonroots:
        roots[weight(v)].append(v)
    return {weight: sorted(vertices) for weight, vertices in roots.items()}


def identify(source, target, source_weight, target_weight):
    first = highest_by_content(source, source_weight)
    second = highest_by_content(target, target_weight)
    assert first.keys() == second.keys()
    root_pairs = [pair for weight in first for pair in zip(first[weight], second[weight], strict=True)]
    image = {}
    for v, w in root_pairs:
        if v in image:
            assert image[v] == w
            continue
        assert source_weight(v) == target_weight(w)
        image[v] = w
        for x, y in zip(source[v], target[w], strict=True):
            assert (x is None) == (y is None)
            if x is not None:
                root_pairs.append((x, y))
    assert image.keys() == source.keys() and set(image.values()) == target.keys()
    assert len(set(image.values())) == len(image)
    return image


def components(graph):
    adjacency = {v: set() for v in graph}
    for v, edges in graph.items():
        for w in edges:
            if w is not None:
                adjacency[v].add(w)
                adjacency[w].add(v)
    unseen = set(graph)
    result = []
    while unseen:
        v = unseen.pop()
        vertices = [v]
        for w in vertices:
            neighbors = adjacency[w] & unseen
            unseen.difference_update(neighbors)
            vertices.extend(neighbors)
        result.append(set(vertices))
    return result


def spot(q, factors, hook):
    vectors = (VECTOR,) * factors
    if hook:
        source_shapes = ((2, 1),) + vectors[1:]
        square_product = (SQUARE,) + vectors[2:]
        remainder = [((3,), (1, 1)) + vectors[3:], ((2,), (1, 1, 1)) + vectors[3:]]
    else:
        source_shapes = vectors
        square_product = (SQUARE,) + vectors[4:]
        remainder = [((2,), (1, 1)) + vectors[4:]] * 3 + [((4,),) + vectors[4:]]
        if q >= 4:
            remainder.append(((1, 1, 1, 1),) + vectors[4:])
    original = product_graph(source_shapes, q)
    union, candidate = {}, {}
    for tag, shapes in enumerate([square_product, square_product, *remainder]):
        for vertex, edges in product_graph(shapes, q).items():
            union[tag, vertex] = tuple(None if w is None else (tag, w) for w in edges)
            target_tag = (tag + vertex[0].count(q)) % 2 if tag < 2 else tag
            candidate[tag, vertex] = (
                target_tag,
                tuple(promotion(t, shape, q) for t, shape in zip(vertex, shapes)),
            )
    to_union = identify(original, union, lambda v: content(v, q), lambda w: content(w[1], q))
    from_union = {w: v for v, w in to_union.items()}
    p = {v: from_union[candidate[w]] for v, w in to_union.items()}
    pinv = {w: v for v, w in p.items()}
    assert pinv.keys() == original.keys()
    pinv[None] = None
    full = {}
    for v, w in p.items():
        wt = content(v, q)
        assert content(w, q) == wt[-1:] + wt[:-1]
        cycle = v
        for _ in range(q):
            cycle = p[cycle]
        assert cycle == v
        for x, y in zip(original[v][:-1], original[w][1:]):
            assert y == (None if x is None else p[x])
        full[v] = (pinv[original[w][0]], *original[v])
    p[None] = None
    for v, edges in full.items():
        assert full[p[v]] == tuple(p[w] for w in (*edges[-1:], *edges[:-1]))

    tail = len(square_product) - 1
    vectors_on_square = ((2,),) * tail
    x = from_union[0, ((2, 2, q, q), *vectors_on_square)]
    y_tuple = ((1, 2, 2, q), *vectors_on_square)
    y = from_union[0, y_tuple]
    assert full[x][0] == from_union[1, y_tuple]
    raising = {(w, i): v for v, edges in original.items()
               for i, w in enumerate(edges, 1) if w is not None}
    high_colors = tuple(range(q - 1, 2, -1))
    target = from_union[0, ((1, 1, 2, 2), *((1,),) * tail)]
    paths = (
        (x, tuple(i for i in high_colors for _ in range(2)) + (1,) * (tail + 2) + (2, 2)),
        (y, high_colors + (1,) * (tail + 1) + (2,)),
    )
    for v, colors in paths:
        for color in colors:
            v = raising[v, color]
        assert v == target
    affine = next(c for c in components(full) if x in c)
    assert affine == {from_union[w] for w in union if w[0] < 2}
    assert len(affine) < len(full)
    top = (2 + tail, 2) + (0,) * (q - 2)
    weights = [content(v, q) for v in affine]
    assert weights.count(top) == 2
    assert all(all(a >= b for a, b in zip(accumulate(top), accumulate(w))) for w in weights)
    print(f"{'hook' if hook else 'vector'} A{q - 1} ell={factors}: "
          f"{len(original)} vertices, doubled component {len(affine)}, greatest weight {top} twice")


if __name__ == '__main__':
    for size in (3, 4, 5, 6):
        spot(size, 3, hook=True)
        spot(size, 4, hook=False)
    spot(3, 5, hook=True)
    spot(3, 6, hook=False)
