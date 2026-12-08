"""Finite checks of the alphabet reduction and three-letter obstruction."""
from collections import Counter
from itertools import combinations_with_replacement, product
import json
from pathlib import Path
import sys

# Isolated Python omits the script directory from its import search path.
sys.path.insert(0, str(Path(__file__).resolve().parent))
from redteam_spot import content, lower, product_graph, promotion


def three_letter_tableaux(shape):
    row_choices = [tuple(combinations_with_replacement(range(1, 4), width))
                   for width in shape]
    for rows in product(*row_choices):
        if all(all(upper < lower for upper, lower in zip(top, bottom))
               for top, bottom in zip(rows, rows[1:])):
            yield sum(rows, ())


def obstruction(a, b, widths):
    shapes = ((a, b), *((width,) for width in widths))
    graph = tuple(product(*(tuple(three_letter_tableaux(shape)) for shape in shapes)))
    raising = ({}, {})
    for vertex in graph:
        for color in (1, 2):
            target = lower(vertex, shapes, color)
            if target is not None:
                assert target not in raising[color - 1]
                raising[color - 1][target] = vertex

    def length(vertex, inverse):
        count = 0
        while vertex in inverse:
            vertex = inverse[vertex]
            count += 1
        return count

    width = sum(widths)
    big = a - 1
    other = b + width
    weights = ((big, other, 1), (1, big, other), (other, 1, big))
    pairs = {weight: Counter() for weight in weights}
    for vertex in graph:
        weight = content(vertex, 3)
        if weight in pairs:
            pairs[weight][tuple(length(vertex, inverse) for inverse in raising)] += 1
    first, second, third = (pairs[weight] for weight in weights)
    assert first[0, 1] > 0
    assert {e1 for e1, e2 in second if e2 == 0} == {big}
    assert {e2 for e1, e2 in third if e1 == 1} == {big - 1}
    return dict(check='obstruction', shapes=shapes, vertices=len(graph),
                fiber_sizes=[sum(pairs[weight].values()) for weight in weights],
                witness_count=first[0, 1], incompatible_lengths=[big, big - 1])


def reduction(q, m, shapes):
    graph = product_graph(shapes, m)
    supports = [tuple(range(1, m + 1))]
    for j in range(1, m):
        supports.append((*range(1, j + 1), *range(q - m + j + 1, q + 1)))

    def advance(vertex, sheet):
        alphabet = supports[sheet]
        embedded = tuple(tuple(alphabet[letter - 1] for letter in factor)
                         for factor in vertex)
        power = q - m + 1 if sheet == 0 else 1
        for _ in range(power):
            embedded = tuple(promotion(factor, shape, q)
                             for factor, shape in zip(embedded, shapes, strict=True))
        next_alphabet = supports[(sheet + 1) % m]
        return tuple(tuple(next_alphabet.index(letter) + 1 for letter in factor)
                     for factor in embedded)

    transitions = []
    for sheet in range(m):
        images = {vertex: advance(vertex, sheet) for vertex in graph}
        assert set(images.values()) == graph.keys()
        for vertex, image in images.items():
            weight = content(vertex, m)
            assert content(image, m) == weight[-1:] + weight[:-1]
            for i, neighbor in enumerate(graph[vertex][:-1]):
                assert graph[image][i + 1] == (None if neighbor is None else images[neighbor])
        transitions.append(images)

    for vertex in graph:
        image = vertex
        for images in transitions:
            image = images[image]
        assert image == vertex
    return dict(check='reduction', q=q, m=m, shapes=shapes,
                vertices_per_copy=len(graph), transitions_checked=m * len(graph))


if __name__ == '__main__':
    examples = (
        (2, 1, ()), (4, 3, ()), (3, 1, (1,)), (4, 2, (1,)),
        (4, 1, (1, 1)), (5, 1, (1, 1)), (5, 2, (1, 1)), (7, 2, (2, 1)),
        (8, 2, (2, 2)), (9, 3, (3, 2)), (8, 3, (1, 1, 1, 1)),
        (9, 2, (1, 1, 1, 1, 1)),
    )
    for a, b, widths in examples:
        print(json.dumps(obstruction(a, b, widths)))
    reductions = (
        (3, 3, ((2, 2), (1,))), (4, 3, ((2, 2), (1, 1))),
        (7, 3, ((2, 2), (2,), (1, 1, 1))), (6, 4, ((2, 2), (1, 1, 1))),
        (9, 5, ((1, 1, 1), (2,))),
    )
    for q, m, shapes in reductions:
        print(json.dumps(reduction(q, m, shapes)))
