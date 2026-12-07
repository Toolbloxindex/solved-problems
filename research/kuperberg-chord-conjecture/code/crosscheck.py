"""Recompute controls by intersecting every line pair and taking a convex hull."""

from itertools import combinations
import json

from exact import F, area2, cross, div, dot, regular_pentagon, sub


def hull(vertices):
    order = sorted(set(vertices))

    def chain(points):
        corner = []
        for p in points:
            while len(corner) >= 2 and not 0 < cross(
                    sub(corner[-1], corner[-2]), sub(p, corner[-1])):
                corner.pop()
            corner.append(p)
        return corner[:-1]
    return chain(order) + chain(reversed(order))


def all_pair_ratio(points):
    normals = set()
    for p, q in combinations(points, 2):
        x, y = sub(q, p)
        scale = -y if y else x
        normal = (-div(y, scale), div(x, scale))
        normals.update((normal, (-normal[0], -normal[1])))
    best = None
    offsets = {n: max(dot(n, p) for p in points) for n in normals}
    pairs = {}
    for a, b in combinations(normals, 2):
        w = cross(a, b)
        if w:
            h, k = offsets[a], offsets[b]
            pairs[frozenset((a, b))] = (
                div(h*b[1] - k*a[1], w), div(k*a[0] - h*b[0], w)
            )
    for size in (3, 4):
        for chosen in combinations(normals, size):
            # A nonzero recession cone in the plane has a ray parallel to a
            # constraint boundary (unless the cone is the entire plane).
            if any(all(not 0 < dot(ray, n) for n in chosen)
                   for x, y in chosen for ray in ((y, -x), (-y, x))):
                continue
            vertices = []
            for pair in combinations(chosen, 2):
                v = pairs.get(frozenset(pair))
                if v is not None and all(dot(n, v) <= offsets[n] for n in chosen):
                    vertices.append(v)
            twice = area2(hull(vertices))
            if best is None or twice < best:
                best = twice
    if best is None:
        raise ValueError("no chord enclosure")
    return div(best, area2(points))


if __name__ == "__main__":
    with open("data/fixtures.json") as source:
        examples = {name: [tuple(p) for p in points]
                    for name, points in json.load(source).items()}
    examples["affine-regular pentagon"] = regular_pentagon()
    expected = [F(1), F(1), F(1854, 1435), F(3837653, 3183934), F(4, 3)]
    expected.append(type(examples["affine-regular pentagon"][0][0])(F(0), F(3, 5)))
    for (name, points), answer in zip(examples.items(), expected, strict=True):
        ratio = all_pair_ratio(points)
        if ratio != answer:
            raise AssertionError((name, ratio, answer))
        print(f"{name}: {ratio}")
