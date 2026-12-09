"""Exact truncations of GNV v2 Eq. (1) on simple 2-connected plane graphs."""
from functools import cache
from itertools import product


def multiply(left, right, degree):
    result = [0] * (degree + 1)
    for i, a in enumerate(left[:degree + 1]):
        if a:
            for j, b in enumerate(right[:degree + 1 - i]):
                result[i + j] += a * b
    return tuple(result)


def binomial_factor(series, step, exponent):
    values = list(series)
    if exponent >= 0:
        for _ in range(exponent):
            for i in range(len(values) - 1, step - 1, -1):
                values[i] -= values[i - step]
    else:
        for _ in range(-exponent):
            for i in range(step, len(values)):
                values[i] += values[i - step]
    return tuple(values)


def euler(series):
    result = []
    for k in range(1, len(series)):
        exponent = -series[k]
        result.append(exponent)
        series = binomial_factor(series, k, -exponent)
    assert series == (1,) + (0,) * len(result)
    return result


@cache
def reciprocal(degree, limits):
    """Expand a product of 1/(q)_m by geometric recurrences."""
    series = (1,) + (0,) * degree
    for step in range(1, min(degree, max(limits, default=0)) + 1):
        series = binomial_factor(series, step, -sum(m >= step for m in limits))
    return series


def face_edges(face):
    return tuple(zip(face, face[1:] + face[:1]))


def validate_faces(faces):
    n = 1 + max(max(face) for face in faces)
    directed = [edge for face in faces for edge in face_edges(face)]
    darts = set(directed)
    if (any(len(set(face)) != len(face) or len(face) < 3 for face in faces)
            or len(directed) != len(darts)
            or any((v, u) not in darts for u, v in darts)
            or n - len(darts) // 2 + len(faces) != 2):
        raise ValueError("faces must describe an orientable spherical map with simple faces")
    rotations = [{} for _ in range(n)]
    for face in faces:
        for i, v in enumerate(face):
            rotations[v][face[i - 1]] = face[(i + 1) % len(face)]
    for rotation in rotations:
        if not rotation:
            raise ValueError("the map must have consecutive nonisolated vertex labels")
        start = next(iter(rotation))
        end = rotation[start]
        count = 1
        while end != start:
            end = rotation[end]
            count += 1
        if count != len(rotation):
            raise ValueError("a vertex has a disconnected rotation")
    seen = {0}
    stack = [0]
    while stack:
        new = set(rotations[stack.pop()]) - seen
        stack.extend(new)
        seen.update(new)
    if len(seen) != n:
        raise ValueError("the map must be connected")
    return n, sorted((u, v) for u, v in darts if u < v)


def poly_shift_add(result, term, shift, sign):
    for i, c in enumerate(term):
        result[shift + i] += sign * c


def tail(faces, cutoff, root=None, boundary=()):
    """Use signed height layers for vertices and eliminate face heights locally.

    With boundary specified, also bucket terms by the heights of those
    outer-face vertices.
    """
    n, edges = validate_faces(faces)
    outer, *inner = faces
    root = outer[0] if root is None else root
    if root not in outer:
        raise ValueError("the root must lie on the outer face")
    if not set(boundary) <= set(outer):
        raise ValueError("fixed-height vertices must lie on the outer face")
    limits = 2 * cutoff
    full = (1 << n) - 1
    outer_mask = sum(1 << v for v in outer)
    pos = full ^ (1 << root)
    neg = full ^ outer_mask
    inner_masks = [(sum(1 << v for v in face), len(face) - 2) for face in inner]

    def weights(mask, negative):
        if negative:
            return -2 * mask.bit_count() + sum(d for s, d in inner_masks if s & mask)
        return 2 * mask.bit_count() - sum(d for s, d in inner_masks if s & mask == s)

    vertices = [tuple(v for v in range(n) if mask & (1 << v)) for mask in range(full + 1)]
    layer_cost = [{mask: weights(mask, negative) for mask in range(1, full + 1)
                   if mask & domain == mask} for negative, domain in [(False, pos), (True, neg)]]
    if any(w <= 0 for costs in layer_cost for w in costs.values()):
        raise ValueError("a nonempty layer needs strictly positive linear energy")

    b = [0] * n
    sums = {}
    stats = {"vertex_assignments": 0, "accepted_vertex_assignments": 0}
    outer_edges = face_edges(outer)
    inner_edges = [face_edges(face) for face in inner]

    @cache
    def face_transfer(degree, differences):
        """Sum over t=a_p+min b_p, with (A+B)/2 measured above t=0."""
        length = len(differences)
        linear = 2 * sum(differences) + length - 2
        total = [0] * (degree + 1)
        shift, t = 0, 0
        while shift <= degree:
            corners = tuple(sorted(t + value for value in differences if t + value))
            series = reciprocal(degree - shift, corners)
            poly_shift_add(total, series, shift, (-1) ** ((length - 2) * t % 2))
            t += 1
            shift = (length * t * t + linear * t) // 2
        return tuple(total)

    def evaluate(linear):
        stats["vertex_assignments"] += 1
        energy2 = linear + sum(b[u] * b[v] for u, v in outer_edges)
        differences = []
        for face, perimeter in zip(inner, inner_edges):
            minimum = min(b[v] for v in face)
            energy2 += sum((b[u] - minimum) * (b[v] - minimum) for u, v in perimeter)
            if energy2 > limits:
                return
            differences.append(tuple(sorted(b[v] - minimum for v in face)))
        if energy2 > limits:
            return
        assert energy2 % 2 == 0
        stats["accepted_vertex_assignments"] += 1
        energy = energy2 // 2
        degree = cutoff - energy
        series = reciprocal(degree, tuple(sorted(b[v] for v in outer if b[v])))
        for values in differences:
            series = multiply(series, face_transfer(degree, values), degree)
        bucket = tuple(b[v] for v in boundary)
        poly_shift_add(sums.setdefault(bucket, [0] * (cutoff + 1)),
                       series, energy, (-1) ** (linear % 2))

    def layers(domain, budget, negative, used=0):
        if negative:
            evaluate(limits - budget)
        else:
            layers(neg & ~used, budget, True)
        costs = layer_cost[negative]
        mask = domain
        delta = -1 if negative else 1
        while mask:
            cost = costs[mask]
            if cost <= budget:
                for v in vertices[mask]:
                    b[v] += delta
                layers(mask, budget - cost, negative, used | mask)
                for v in vertices[mask]:
                    b[v] -= delta
            mask = (mask - 1) & domain

    layers(pos, limits, False)
    for bucket, series in sums.items():
        for k in range(1, cutoff + 1):
            series = binomial_factor(series, k, len(edges))
        sums[bucket] = series
    return (sums if boundary else sums[()]), stats


def brute_tail(faces, cutoff, root=None):
    """Independent literal Eq. (1), with corner bounds from GV Corollary 3.2."""
    n, edges = validate_faces(faces)
    outer, *inner = faces
    root = outer[0] if root is None else root
    bound = 2 * cutoff
    dist = [n] * n
    dist[root] = 0
    for _ in range(n):
        for face in faces:
            nearest = min(dist[v] for v in face)
            for v in face:
                dist[v] = min(dist[v], nearest + 1)
    domains = [range((-dist[v] * bound if v not in outer else 0), dist[v] * bound + 1)
               for v in range(n)]
    result = [0] * (cutoff + 1)
    for b in product(*domains):
        heights = []
        for face in inner:
            low = -min(b[v] for v in face)
            high = bound - max(b[v] for v in face)
            heights.append(range(low, high + 1))
        for a in product(*heights):
            linear = 2 * sum(b) + sum((len(f) - 2) * h for f, h in zip(inner, a))
            quadratic = (2 * sum(b[u] * b[v] for u, v in edges)
                         + sum(len(f) * h * h + 2 * h * sum(b[v] for v in f)
                               for f, h in zip(inner, a)))
            assert linear >= 0 and quadratic >= 0 and (linear + quadratic) % 2 == 0
            degree = (linear + quadratic) // 2
            if degree <= cutoff:
                corners = sorted(list(b[v] for v in outer)
                                 + [h + b[v] for f, h in zip(inner, a) for v in f])
                remainder = cutoff - degree
                contribution = reciprocal(remainder, tuple(corners))
                poly_shift_add(result, contribution, degree, (-1) ** (linear % 2))
    for k in range(1, cutoff + 1):
        result = binomial_factor(result, k, len(edges))
    return result
