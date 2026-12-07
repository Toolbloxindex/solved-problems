"""Independent exact sanity checks for the written chord-enclosure argument."""

from fractions import Fraction as F
from itertools import combinations, product
from math import gcd


def sub(a, b):
    return a[0] - b[0], a[1] - b[1]


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1]


def outward(a, b):
    x, y = sub(b, a)
    return y, -x


def edges(polygon):
    return zip(polygon, polygon[1:] + polygon[:1])


def area2(polygon):
    return sum(det(a, b) for a, b in edges(polygon))


def support(points, normal):
    return max(dot(p, normal) for p in points)


def hull(points):
    def chain(ordered):
        result = []
        for p in ordered:
            while len(result) > 1 and det(sub(result[-1], result[-2]), sub(p, result[-1])) <= 0:
                result.pop()
            result.append(p)
        return result[:-1]

    points = sorted(set(points))
    return tuple(chain(points) + chain(reversed(points)))


def mixed2(x, y):
    return sum(support(y, outward(a, b)) for a, b in edges(x))


def clip(polygon, normal, offset):
    clipped = []
    for a, b in edges(polygon):
        low, high = dot(a, normal) - offset, dot(b, normal) - offset
        if low <= 0:
            clipped.append(a)
        if low * high < 0:
            t = F(low, low - high)
            clipped.append(tuple(x + t * (y - x) for x, y in zip(a, b)))
    return clipped


def enclosing_area2(points, normals):
    offsets = [support(points, n) for n in normals]
    # Each corner of a bounded intersection solves two equations. The selected
    # integer normals have determinant at least one whenever independent.
    bound = 1 + max(abs(v) for p in points for v in p) + (
        2 * max(abs(v) for n in normals for v in n) * max(map(abs, offsets))
    )
    enclosure = [(-bound, -bound), (bound, -bound), (bound, bound), (-bound, bound)]
    for normal, offset in zip(normals, offsets):
        enclosure = clip(enclosure, normal, offset)
    if any(max(map(abs, point)) == bound for point in enclosure):
        return None
    assert area2(enclosure) >= area2(points) > 0
    return area2(enclosure)


def exact_ratio(points):
    # Tests calling this routine use integer coordinates. The ratio is scale invariant.
    directions = set()
    for a, b in combinations(points, 2):
        x, y = outward(a, b)
        g = gcd(x, y)
        directions.update(((x // g, y // g), (-x // g, -y // g)))
    candidates = (
        enclosing_area2(points, normals)
        for count in (3, 4) for normals in combinations(sorted(directions), count)
    )
    return F(min(a for a in candidates if a is not None), area2(points))


def first_tilt(max_vertex, min_vertex, points, base, turn):
    # Intersect the interval inequalities for fixed maximum and minimum labels.
    differences = [sub(max_vertex, p) for p in points if p != max_vertex]
    differences += [sub(p, min_vertex) for p in points if p != min_vertex]
    assert min(dot(base, d) for d in differences) > 0
    return min(F(dot(base, d), -dot(turn, d)) for d in differences if dot(turn, d) < 0)


def audit_grid():
    grid = tuple(product(range(3), repeat=2))
    polygons = {hull(subset) for k in range(3, 10) for subset in combinations(grid, k)}
    counts = dict(hulls=0, maximum_quads=0, tied_configs=0, paired_incidence=0, tilted_configs=0)
    for p in sorted(polygons):
        if len(p) < 4:
            continue
        counts["hulls"] += 1
        quadrilaterals = list(combinations(p, 4))
        max_area2 = max(map(area2, quadrilaterals))
        for x in (quad for quad in quadrilaterals if area2(quad) == max_area2):
            counts["maximum_quads"] += 1
            normals = tuple(outward(a, b) for a, b in edges(x))
            contacts = tuple(max(p, key=lambda v: dot(v, n)) for n in normals)
            h = hull(x + contacts)
            assert mixed2(x, p) == mixed2(x, h) <= area2(h) <= area2(p)
            assert mixed2(x, p) == mixed2(p, x)
            for i, a in enumerate(x):
                b, c, d = (x[(i + j) % 4] for j in (1, 2, 3))
                # The orientation of the chord b--d may put a at either extreme.
                n = outward(b, d)
                if dot(a, n) < dot(c, n):
                    n = -n[0], -n[1]
                face = [v for v in p if dot(v, n) == support(p, n)]
                assert a in face and dot(c, n) == min(dot(v, n) for v in p)
                if len(face) == 1:
                    continue
                counts["tied_configs"] += 1
                f = next(v for v in face if v != a)
                swapped = hull((f, b, c, d))
                assert area2(swapped) == max_area2
                if mixed2(p, x) != area2(p) or mixed2(p, swapped) != area2(p):
                    continue
                counts["paired_incidence"] += 1
                if p[(p.index(a) + 1) % len(p)] == f:
                    assert p[(p.index(a) - 1) % len(p)] == d
                    assert p[(p.index(f) + 1) % len(p)] == b
                else:
                    assert p[(p.index(a) - 1) % len(p)] == f
                    assert p[(p.index(a) + 1) % len(p)] == b
                    assert p[(p.index(f) - 1) % len(p)] == d

            a, b, c, d = x
            # Diagonal coordinates put the orthogonal coordinate extrema at the
            # four labeled points without imposing a Euclidean angle condition.
            axes = outward(b, d), outward(c, a)
            axes = tuple(n if dot(hi, n) > dot(lo, n) else (-n[0], -n[1])
                         for n, hi, lo in zip(axes, (a, b), (c, d)))
            u, v = axes
            pts = {w: (F(dot(sub(w, c), u), dot(sub(a, c), u)),
                       F(dot(sub(w, d), v), dot(sub(b, d), v))) for w in p}
            if any(sum(w[axis] == value for w in pts.values()) != 1
                   for axis, value in product(range(2), range(2))):
                continue
            k = first_tilt(pts[a], pts[c], pts.values(), (1, 0), (0, -1))
            s = first_tilt(pts[b], pts[d], pts.values(), (0, 1), (1, 0))
            assert k > 0 and s > 0
            for normal in ((1, -k), (s, 1)):
                levels = [dot(w, normal) for w in pts.values()]
                assert max(levels) - min(levels) == 1
                assert levels.count(max(levels)) >= 2 or levels.count(min(levels)) >= 2
            assert F(1, 1 + k * s) < 1
            counts["tilted_configs"] += 1

    assert all(counts.values())
    print("Integer-grid audit:", counts)


def check_collapsing_labels():
    # A square with a corner split in two. Use only one of the two converging
    # labels to lift the two incident limit-side directions.
    for scale in (4, 16, 64, 256):
        a, b, c, c_other, d = (0, 0), (scale, 0), (scale, scale - 1), (scale - 1, scale), (0, scale)
        p = a, b, c, c_other, d
        q = a, b, c, d
        lifted = enclosing_area2(p, tuple(outward(x, y) for x, y in edges(q)))
        assert lifted == 2 * scale**2 + scale - 2
        assert area2(p) == 2 * scale**2 - 1
    print("Collapsing labels: exact normalized area difference (scale - 1)/(2*scale^2).")


if __name__ == "__main__":
    pentagon = ((4, 1), (4, 3), (2, 4), (0, 1), (2, 0))
    octagon = ((10, 0), (7, 7), (0, 10), (-7, 7), (-10, 0), (-7, -7), (0, -10), (7, -7))
    assert exact_ratio(pentagon) == F(6, 5)
    assert exact_ratio(octagon) == F(35, 29)
    assert exact_ratio(((0, 0), (1, 0), (0, 1))) == 1
    print("Independent clipping ratios: 6/5, 35/29, and triangle control 1.")
    audit_grid()
    check_collapsing_labels()
