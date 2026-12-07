"""Transcribe the pinned note directly and enumerate vertex colorings."""
from itertools import combinations, product

path = ("1", "2", "3", "4")
outer = (*path, "d", "z", "a")
pentagon = ("a", "b", "c", "d", "z")
vertices = (*path, *pentagon)


def edge(u, v):
    return frozenset((u, v))


def walk(sequence):
    return {edge(u, v) for u, v in zip(sequence, sequence[1:])}


spokes = {edge(u, v) for u, v in zip(path, pentagon)}
path_edges = walk(path)
edges = path_edges | spokes | walk((*pentagon, pentagon[0]))
lists = dict(zip(vertices, [(3,), (4,), (3,), (4,),
                            (1, 2, 3), (1, 2, 4), (1, 2, 3),
                            (1, 2, 4), (1, 2)]))

assert {e for e in edges if e <= set(path)} == path_edges
assert all(lists[u] != lists[v] for u, v in path_edges)

cycles = {3: [], 4: []}
for length in cycles:
    for subset in combinations(vertices, length):
        induced = [e for e in edges if e <= set(subset)]
        if all(sum(v in e for e in induced) == 2 for v in subset):
            cycles[length].append(subset)
assert cycles[3] == []
assert cycles[4] == [('1', '2', 'a', 'b'), ('2', '3', 'b', 'c'),
                     ('3', '4', 'c', 'd')]
assert all(sum(len(lists[v]) == 1 for v in cycle) == 2
           for cycle in cycles[4])
assert {v for v in vertices if v not in outer and len(lists[v]) == 3} == {'b', 'c'}
assert edge('b', 'c') in edges
assert [v for v in vertices if len(lists[v]) == 2] == ['z']
assert {e for e in edges if 'z' in e} == {edge('z', 'a'), edge('z', 'd')}


def count(assignment, constraints):
    return sum(
        all(candidate[u] != candidate[v] for u, v in constraints)
        for colors in product(*(assignment[v] for v in vertices))
        for candidate in [dict(zip(vertices, colors))]
    )


residual = edges - path_edges
assert count(lists, residual) == 0
for constraint in residual:
    assert count(lists, residual - {constraint}) == 2
assert count({**lists, 'z': (1, 2, 5)}, residual) == 2
print("Four-cycles:", cycles[4])
print("162 candidate color selections checked, zero proper colorings.")
print("Nine single-edge removal controls and one list enlargement each give two.")
