"""Exact rational controls for the tied-support and tilted-strip arguments."""

from fractions import Fraction as F
from itertools import combinations

from crosscheck import all_pair_ratio
from exact import area2, best_support, strictly_convex


def tied_pentagon():
    a, f, b, c, d = [(F(1), F(1, 4)), (F(1), F(3, 4)), (F(1, 2), F(1)),
                     (F(0), F(1, 4)), (F(1, 2), F(0))]
    polygon = [a, f, b, c, d]
    assert strictly_convex(polygon)
    assert max(area2(list(quad)) for quad in combinations(polygon, 4)) == 1
    assert area2([a, b, c, d]) == area2([f, b, c, d]) == 1
    assert [p for p in polygon if p[0] == 1] == [a, f]
    assert {a, d}.isdisjoint({f, b})
    ratio = best_support(polygon)["ratio"]
    assert ratio == all_pair_ratio(polygon) == F(6, 5)
    print(f"Tied pentagon: maximal quadrilateral area 1/2, chord ratio {ratio}")


def tilted_octagon():
    t = F(7, 10)
    polygon = [(1, 0), (t, t), (0, 1), (-t, t), (-1, 0), (-t, -t),
               (0, -1), (t, -t)]
    assert strictly_convex(polygon)
    assert max(area2(list(quad)) for quad in combinations(polygon, 4)) == 4
    tilt = (1 - t) / t
    forms = [[x - tilt*y for x, y in polygon], [y + tilt*x for x, y in polygon]]
    assert [max(form) - min(form) for form in forms] == [2, 2]
    assert [[i for i, value in enumerate(form) if value == max(form)]
            for form in forms] == [[0, 7], [1, 2]]
    assert [[i for i, value in enumerate(form) if value == min(form)]
            for form in forms] == [[3, 4], [5, 6]]
    enclosing_area = 4 / (1 + tilt*tilt)
    assert enclosing_area == F(98, 29) < 4
    ratio = best_support(polygon)["ratio"]
    assert ratio == all_pair_ratio(polygon)
    assert ratio <= enclosing_area / (area2(polygon) / 2)
    print(f"Rational octagon: tilt endpoints {tilt}, strip enclosure area {enclosing_area}, "
          f"chord ratio {ratio}")


if __name__ == "__main__":
    tied_pentagon()
    tilted_octagon()
