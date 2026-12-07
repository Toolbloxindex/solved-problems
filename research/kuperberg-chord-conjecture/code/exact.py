"""Enumerate supporting triangles and quadrilaterals over Q or Q(sqrt(5))."""

from dataclasses import dataclass
from fractions import Fraction as F
from functools import cmp_to_key
from itertools import combinations
import json
import sys
from time import process_time


@dataclass(frozen=True)
class K:
    """The real number a + b sqrt(5), with a, b rational."""
    a: F = F(0)
    b: F = F(0)

    @staticmethod
    def from_value(value):
        return value if isinstance(value, K) else K(F(value))

    def __add__(self, value):
        other = self.from_value(value)
        return K(self.a + other.a, self.b + other.b)

    __radd__ = __add__

    def __neg__(self):
        return K(-self.a, -self.b)

    def __sub__(self, value):
        return self + (-self.from_value(value))

    def __mul__(self, value):
        other = self.from_value(value)
        return K(self.a * other.a + 5 * self.b * other.b,
                 self.a * other.b + self.b * other.a)

    __rmul__ = __mul__

    def __truediv__(self, value):
        other = self.from_value(value)
        numerator = self * K(other.a, -other.b)
        norm = other.a**2 - 5 * other.b**2
        return K(numerator.a / norm, numerator.b / norm)

    def sign(self):
        if self.a >= 0 and self.b >= 0:
            return int(bool(self.a or self.b))
        if self.a <= 0 and self.b <= 0:
            return -1
        return sign(self.a) * sign(self.a**2 - 5 * self.b**2)

    def __bool__(self):
        return bool(self.a or self.b)

    def __lt__(self, value):
        return (self - value).sign() < 0

    def __gt__(self, value):
        return (self - value).sign() > 0

    def __le__(self, value):
        return (self - value).sign() <= 0

    def __str__(self):
        return f"({self.a}) + ({self.b}) sqrt(5)"


def sign(x):
    return int(0 < x) - int(x < 0)


def sub(p, q):
    return p[0] - q[0], p[1] - q[1]


def cross(p, q):
    return p[0] * q[1] - p[1] * q[0]


def dot(p, q):
    return p[0] * q[0] + p[1] * q[1]


def area2(points):
    return sum(cross(p, q) for p, q in zip(points, points[1:] + points[:1]))


def strictly_convex(points):
    return (len(points) >= 3 and
            all(0 < cross(sub(q, p), sub(r, p))
                for p, q, r in combinations(points, 3)))


def angle_cmp(p, q):
    def lower(n):
        return n[1] < 0 or (not n[1] and n[0] < 0)
    if lower(p) != lower(q):
        return int(lower(p)) - int(lower(q))
    return -sign(cross(p, q))


def div(x, y):
    return x / y if isinstance(x, K) else F(x, y)


def supports(points):
    raw = []
    for p, q in combinations(points, 2):
        x, y = sub(q, p)
        raw.extend(((y, -x), (-y, x)))
    raw.sort(key=cmp_to_key(angle_cmp))
    normals = [v for i, v in enumerate(raw) if i == 0 or angle_cmp(raw[i-1], v)]
    return [(v, max(dot(v, p) for p in points)) for v in normals]


def homogeneous_intersection(line1, line2):
    (a, b), h = line1
    (c, d), k = line2
    return h * d - b * k, a * k - h * c, a * d - b * c


def best_support(points):
    if not strictly_convex(points):
        raise ValueError("vertices must be strictly convex and counterclockwise")
    lines = supports(points)
    count = len(lines)
    intersections = {}
    for i, first in enumerate(lines):
        for j, second in enumerate(lines):
            x, y, w = homogeneous_intersection(first, second)
            if not 0 < w:
                continue
            violations = sum(1 << k for k, ((a, b), h) in enumerate(lines)
                             if k != i and k != j and h * w < a * x + b * y)
            intersections[i, j] = ((div(x, w), div(y, w)), violations)
    optimum = None
    tested = 0
    feasible = 0
    for sides in (3, 4):
        for chosen in combinations(range(count), sides):
            tested += 1
            mask = sum(1 << j for j in chosen)
            corners = []
            for pair in zip(chosen, chosen[1:] + chosen[:1]):
                item = intersections.get(pair)
                if item is None or item[1] & mask:
                    break
                corners.append(item[0])
            else:
                feasible += 1
                twice = area2(corners)
                if optimum is None or twice < optimum[0]:
                    optimum = (twice, chosen, corners)
    if optimum is None:
        raise ValueError("no bounded chord enclosure found")
    twice, indices, corners = optimum
    return {
        "ratio": div(twice, area2(points)),
        "normals": [lines[i][0] for i in indices],
        "corners": corners,
        "supports": count,
        "tested": tested,
        "feasible": feasible,
    }


def regular_pentagon():
    # Scale the y coordinate of the unit-circle pentagon by 1/sin(72°).
    c72 = K(F(-1, 4), F(1, 4))
    c144 = K(F(-1, 4), F(-1, 4))
    s144 = K(F(-1, 2), F(1, 2))
    z, one = K(), K(F(1))
    return [(one, z), (c72, one), (c144, s144),
            (c144, -s144), (c72, -one)]


def replay(label, points):
    start = process_time()
    result = best_support(points)
    ratio = result["ratio"]
    threshold_test = sign(ratio * ratio * 5 - 9)
    result.update(label=label, threshold_sign=threshold_test,
                  cpu_s=round(process_time() - start, 6))
    print(json.dumps(result, default=str), flush=True)


if __name__ == "__main__":
    if len(sys.argv) == 1:
        replay("affine-regular pentagon", regular_pentagon())
    else:
        with open(sys.argv[1]) as source:
            for label, vertices in json.load(source).items():
                replay(label, [tuple(p) for p in vertices])
