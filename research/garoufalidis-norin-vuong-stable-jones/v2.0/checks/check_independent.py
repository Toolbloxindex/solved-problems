"""Independent checks of the low-order computation and the residual bound."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product
from math import comb
from pathlib import Path
import json

# Transcribed from GNV v2 Figures 1, 10, 11 (outer vertices first).
SQUARE = 'ab bc cd ad '
PENTAGON = 'ab bc cd de ae '
TRIANGLE = 'ab bc ac '
DRAWINGS = {
    3: [TRIANGLE],
    4: [SQUARE, TRIANGLE + 'ad bd cd'],
    5: [PENTAGON, SQUARE + 'ae ce', SQUARE + 'ae ce de',
        SQUARE + 'ae be ce de', TRIANGLE + 'ad bd cd be ce de'],
    6: [SQUARE + 'de be df bf', PENTAGON + 'ef cf',
        SQUARE + 'de be df bf ef', 'ab bc cd de ef af', PENTAGON + 'af df ef',
        PENTAGON + 'af cf df ef', SQUARE + 'ae de ef af df cf',
        PENTAGON + 'af bf cf df ef', SQUARE + 'ae af bf cf ce de',
        PENTAGON + 'bf df ef', SQUARE + 'ae de ef bf ce',
        SQUARE + 'ae af de ef ce cf', TRIANGLE + 'de ef df ad be cf',
        SQUARE + 'ae de ef bf ce af', SQUARE + 'ae de ef af bf cf df',
        SQUARE + 'ae af bf cf ce de ef', TRIANGLE + 'de ef df ad ae af be bf cf',
        TRIANGLE + 'de ef df ae af be bd cf cd', SQUARE + 'ae ce df ef'],
}
WEIGHTS = {
    4: {'3.1': 1, '4.1': -1, '4.2': 5, '5.1': 1, '5.2': -1, '5.3': -2, '5.4': -3},
    5: {'3.1': 1, '4.1': -1, '4.2': 12, '5.1': 1, '5.3': -4, '5.4': -9,
        **{f'6.{i}': c for i, c in enumerate(
            (-1, 1, -2, -1, 2, 3, 0, 4, -4, 2, 1, -3, 4, 1, 0, -5, 0, -16, 1), 1)}},
}


# Coefficients of q through q^5 from the polynomial column of GNV v2 Fig. 9.
PRINTED_TAILS = (
    (-3, 3, 5, -8, -5), (-2, 1, 1, -3, 1), (-4, 4, 7, -13, -7),
    (-1, 0, 0, 0, 1), (-3, 1, 3, -3, 3), (-4, 3, 6, -9, 0),
    (-5, 5, 10, -16, -7), (-5, 5, 10, -16, -6), (-5, 6, 10, -21, -11),
    (-3, 2, 3, -6, 1), (-4, 4, 6, -13, -3), (-5, 6, 10, -21, -11),
    (-4, 4, 5, -13, 1), (-5, 6, 9, -21, -6), (-6, 8, 14, -29, -17),
    (-6, 9, 13, -35, -17), (-7, 11, 19, -43, -33),
    (-7, 13, 16, -57, -28), (-3, 3, 4, -8, -2),
)


def mask_index(n):
    return {edge: 1 << i for i, edge in enumerate(combinations(range(n), 2))}


def edge(u, v):
    return (u, v) if u < v else (v, u)


def mask(edges, bits):
    return sum(bits[edge(u, v)] for u, v in edges)


def is_connected(vertices, edges):
    reached = {min(vertices)}
    while True:
        following = reached | {v for u, v in edges if u in reached and v in vertices}
        following |= {u for u, v in edges if v in reached and u in vertices}
        if following == reached:
            return reached == vertices
        reached = following


def is_planar(n, edges):
    # Kuratowski on at most six vertices: K3,3, K5, or K5 with one subdivided edge.
    vertices = set(range(n))
    for subset in combinations(vertices, 5):
        missing = set(combinations(subset, 2)) - edges
        if not missing:
            return False
        if n == 6 and len(missing) == 1:
            u, v = next(iter(missing))
            x, = vertices.difference(subset)
            if {edge(u, x), edge(v, x)} <= edges:
                return False
    return n < 6 or not any(
        all(edge(u, v) in edges for u in left for v in vertices.difference(left))
        for left in combinations(vertices, 3)
    )


def census():
    classes = {}
    for n, drawings in DRAWINGS.items():
        bits = mask_index(n)
        vertices = set(range(n))
        by_mask = {}
        for i, drawing in enumerate(drawings, 1):
            edges = [(ord(u) - 97, ord(v) - 97) for u, v in drawing.split()]
            orbit = {mask(((p[u], p[v]) for u, v in edges), bits)
                     for p in permutations(range(n))}
            assert not (orbit & by_mask.keys())
            by_mask.update(dict.fromkeys(orbit, f'{n}.{i}'))
        count = 0
        for m in range(1 << len(bits)):
            edges = {e for e, value in bits.items() if m & value}
            keep = (is_connected(vertices, edges)
                    and all(is_connected(vertices - {v}, edges) for v in vertices)
                    and all(is_connected(vertices - {u, v}, edges) for u, v in edges)
                    and is_planar(n, edges))
            assert keep == (m in by_mask), (n, m, keep)
            count += keep
        print(f'order {n}: {count} labeled, {len(drawings)} unlabeled', flush=True)
        classes[n] = by_mask
    return classes


def directed_walk(face):
    return list(zip(face, face[1:] + face[:1]))


def face_vectors(length, cutoff):
    # Direct box enumeration classified by the exact minimum.
    for minimum in range(-cutoff, 1):
        for vector in product(range(minimum, minimum + cutoff + 1), repeat=length - 1):
            if minimum == 0 or minimum in vector:
                yield (0, *vector)


def compositions(length, budget):
    if length == 0:
        yield ()
    else:
        for x in range(budget + 1):
            for tail in compositions(length - 1, budget - x):
                yield (x, *tail)


@cache
def expand(powers):
    degree = len(powers)
    values = [1] + [0] * degree
    for k, power in enumerate(powers, 1):
        previous = values.copy()
        for j in range(1, degree // k + 1):
            coefficient = (-1)**j * comb(power, j) if power >= 0 else comb(j - power - 1, j)
            for i in range(k * j, degree + 1):
                values[i] += coefficient * previous[i - k * j]
    return values


def normalized_tail(faces, cutoff):
    """Sum the source's corner formula by face boxes and monotone vertex increments."""
    n = 1 + max(map(max, faces))
    incident = tuple(tuple(i for i, face in enumerate(faces) if v in face) for v in range(n))
    darts = [(i, u, v) for i, f in enumerate(faces) for u, v in directed_walk(f)]
    e = len(darts) // 2
    face_weights = [len(f) - 2 for f in faces]
    result = [0] * (cutoff + 1)
    states = 0
    for a in face_vectors(len(faces), cutoff):
        minimum_b = [-min(a[i] for i in around) for around in incident]
        constant = sum(w * h for w, h in zip(face_weights, a))
        linear = constant + 2 * sum(minimum_b)
        energy = linear + sum((a[i] + minimum_b[u]) * (a[i] + minimum_b[v]) for i, u, v in darts)
        if energy > 2 * cutoff:
            continue
        for increments in compositions(n, cutoff - energy // 2):
            b = [v + s for v, s in zip(minimum_b, increments)]
            linear = constant + 2 * sum(b)
            doubled = linear + sum((a[i] + b[u]) * (a[i] + b[v]) for i, u, v in darts)
            assert doubled >= 0 and doubled % 2 == 0
            shift = doubled // 2
            if shift > cutoff:
                continue
            heights = [a[i] + b[u] for i, u, _ in darts]
            signs = 1 - 2 * (linear % 2)
            powers = tuple(e + (n - e) * (k == 1) - sum(h >= k for h in heights)
                           for k in range(1, cutoff + 1 - shift))
            for j, coefficient in enumerate(expand(powers)):
                result[shift + j] += signs * coefficient
            states += 1
    return result, states


def euler_exponents(series):
    log_derivative = [0] * len(series)
    exponents = [0] * len(series)
    for k in range(1, len(series)):
        log_derivative[k] = k * series[k] - sum(series[j] * log_derivative[k-j] for j in range(1, k))
        numerator = -log_derivative[k] - sum(j * exponents[j] for j in range(1, k) if k % j == 0)
        exponents[k], remainder = divmod(numerator, k)
        assert remainder == 0
    return exponents


def residual_orders(faces):
    """Evaluate exact lowest exponents of D_e independently, on bounded test states."""
    incidences = defaultdict(list)
    for i, face in enumerate(faces):
        for u, v in directed_walk(face):
            incidences[edge(u, v)].append(i)
    n = 1 + max(map(max, faces))
    incident = tuple(tuple(i for i, face in enumerate(faces) if v in face) for v in range(n))
    smallest = None
    count = 0
    for a in face_vectors(len(faces), 2):
        minimum_b = [-min(a[i] for i in f) for f in incident]
        constant = sum((len(f) - 2) * h for f, h in zip(faces, a))
        for s in product(range(2), repeat=n):
            b = [x + y for x, y in zip(minimum_b, s)]
            order_twice = constant + 2 * sum(b)
            for (u, v), (f, g) in incidences.items():
                x, y = a[f] + b[u], a[f] + b[v]
                if a[f] != a[g]:
                    order_twice += x * y + (a[g] + b[u]) * (a[g] + b[v])
                elif not x * y:
                    order_twice += 2 if x or y else 4
            assert order_twice >= 2 * (n - 1), (faces, a, b, order_twice)
            smallest = order_twice if smallest is None else min(smallest, order_twice)
            count += 1
    return count, smallest


def main():
    classes = census()
    count = 0
    path = Path(__file__).resolve().parents[1] / 'data/locality-stage3.jsonl'
    for line in path.read_text().splitlines():
        row = json.loads(line)
        if 'graph' not in row:
            continue
        faces = row['faces_outer_first']
        edges = {edge(u, v) for face in faces for u, v in directed_walk(face)}
        n = 1 + max(map(max, faces))
        label = classes[n][mask(edges, mask_index(n))]
        assert label == row['graph']
        counts = Counter()
        for size in range(3, n + 1):
            bits = mask_index(size)
            for verts in combinations(range(n), size):
                subset = sum(value for (u, v), value in bits.items() if (verts[u], verts[v]) in edges)
                counts[classes[size].get(subset)] += 1
        tail, states = normalized_tail(faces, 5)
        exponents = euler_exponents(tail)
        assert tail == row['root_free_normalized_tail'], (label, tail, row)
        if n == 6:
            printed = (1, *PRINTED_TAILS[int(label.split('.')[1]) - 1])
            assert list(printed) == row['rooted_tail']
            factor = expand((1 - n + len(edges), 0, 0, 0, 0))
            assert printed == tuple(sum(tail[j] * factor[k-j] for j in range(k + 1)) for k in range(6))
        assert exponents[4:] == [sum(counts[g] * c for g, c in WEIGHTS[k].items()) for k in (4, 5)]
        print(f'{label}: {states} states, C4/C5={exponents[4:]}', flush=True)
        count += 1
    assert count == 27
    # Bounded bridge, repeated vertex at a cut vertex, and one-face tree.
    bridge = [(0, 2, 1), (0, 1, 2, 0, 3, 5, 4, 3), (3, 4, 5)]
    triangle, _ = normalized_tail([(0, 2, 1), (0, 1, 2)], 5)
    expected = [sum(triangle[j] * triangle[k-j] for j in range(k + 1)) for k in range(6)]
    for i in range(len(bridge)):
        assert normalized_tail(bridge[i:] + bridge[:i], 5)[0] == expected
    print('bounded bridge: normalized product through degree five with all three outer faces')
    for faces in (
        bridge,
        [(0, 2, 1, 0, 4, 3), (0, 1, 2), (0, 3, 4)],
        [(0, 1, 4, 1, 2, 3, 2, 1)],
    ):
        states, minimum = residual_orders(faces)
        print(f'residual: {states} states, minimum doubled order {minimum}, faces {faces}', flush=True)
    print('independent census, exponent formulas and residual spot checks passed', flush=True)


if __name__ == '__main__':
    main()
