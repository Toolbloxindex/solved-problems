"""Exact volume pieces and curvature certificates, with a two-disc control."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import acos, comb, pi, sqrt


def derivative(poly):
    return [i * coeff for i, coeff in enumerate(poly) if i]


def evaluate(poly, t):
    value = 0
    for coeff in reversed(poly):
        value = value * t + coeff
    return value


def multiply(a, b):
    result = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i + j] += x * y
    return result


def curvature(poly, n):
    """Sign of (V^(1/n))'' on a piece where V > 0."""
    first = derivative(poly)
    a = multiply(poly, derivative(first))
    b = multiply(first, first)
    return [n * x - (n - 1) * y for x, y in zip(a, b, strict=True)]


def nonpositive_from(poly, start):
    """Sufficient exact certificate via coefficients in powers of t - start."""
    return all(
        sum(comb(i, j) * poly[i] * start ** (i - j)
            for i in range(j, len(poly))) <= 0
        for j in range(len(poly))
    )


def box_knots(points):
    """Endpoint-order changes for translates of t[0,1]^n."""
    return sorted({
        abs(a - b) for axis in zip(*points)
        for a, b in combinations(set(axis), 2)
    })


def box_piece(points, sample):
    """Return V's coefficients on the endpoint-order chamber of sample."""
    dim = len(points[0])
    events = [
        sorted(((coordinate, slope, i)
                for i, coordinate in enumerate(axis) for slope in (0, 1)),
               key=lambda event: event[0] + event[1] * sample)
        for axis in zip(*points)
    ]

    def sweep(axis, indices):
        active = set()
        result = [0] * (dim - axis + 1)
        previous = None
        for offset, slope, point in events[axis]:
            if point not in indices:
                continue
            if active:
                left, left_slope = previous
                if (offset, slope) != previous:
                    cross = [1] if axis + 1 == dim else sweep(axis + 1, active)
                    for j, value in enumerate(cross):
                        result[j] += (offset - left) * value
                        result[j + 1] += (slope - left_slope) * value
            if slope:
                active.remove(point)
            else:
                active.add(point)
            previous = (offset, slope)
        return result

    return sweep(0, set(range(len(points))))


def simplex_shifts(points):
    """Group inclusion-exclusion by the side loss of an intersection."""
    states = {}
    for point in points:
        total = sum(point)
        changes = Counter({(point, total): 1})
        for (lower, upper), weight in states.items():
            shared = tuple(map(max, zip(lower, point)))
            changes[shared, min(upper, total)] -= weight
        for state, increment in changes.items():
            weight = states.get(state, 0) + increment
            if weight:
                states[state] = weight
            else:
                states.pop(state, None)
    shifts = Counter()
    for (lower, upper), weight in states.items():
        shifts[sum(lower) - upper] += weight
    return {shift: weight for shift, weight in shifts.items() if weight}


def triangle_piece(shifts, sample):
    """V for the simplex x,y >= 0, x+y <= 1 on a knot-free chamber."""
    poly = [0, 0, 0]
    for shift, weight in shifts.items():
        if shift < sample:
            poly[0] += Fraction(weight * shift ** 2, 2)
            poly[1] -= weight * shift
            poly[2] += Fraction(weight, 2)
    return poly


def triangle_slice_area(points, t):
    """Independent fixed-radius exact area via vertical integration."""
    cuts = {x + end for x, _ in points for end in (0, t)}
    cuts.update(t + x + y - bottom for x, y in points for _, bottom in points)
    cuts = sorted(cuts)
    area = 0
    for left, right in zip(cuts, cuts[1:]):
        mid = Fraction(left + right, 2)
        intervals = sorted((y, x + y + t - mid)
                           for x, y in points if x <= mid <= x + t)
        high = None
        for lower, upper in intervals:
            if high is None or high < lower:
                area += (right - left) * (upper - lower)
                high = upper
            elif upper > high:
                area += (right - left) * (upper - high)
                high = upper
    return area


def box_inclusion_exclusion(points, t):
    """Independent fixed-radius exact check on small box clouds."""
    result = 0
    for size in range(1, len(points) + 1):
        for group in combinations(points, size):
            volume = 1
            for axis in zip(*group):
                volume *= max(0, t - max(axis) + min(axis))
            result += (-1) ** (size + 1) * volume
    return result


def collinear_ball_piece(centres, sample):
    """V/pi for translates of the unit 3-ball along an axis."""
    poly = [0, 0, 0, Fraction(4 * len(centres), 3)]
    for left, right in zip(centres, centres[1:]):
        gap = right - left
        if gap < 2 * sample:
            # Adjacent overlap/pi = 4 t^3/3 - gap t^2 + gap^3/12.
            poly[0] -= Fraction(gap ** 3, 12)
            poly[2] += gap
            poly[3] -= Fraction(4, 3)
    return poly


def disc_control(t):
    """V, V', V'', and (sqrt V)'' for Prop. 3.3 away from tangency."""
    big, small = 1 + t, t
    value = pi * (big ** 2 + small ** 2)
    first, second = 2 * pi * (big + small), 4 * pi
    if t > 0.5:
        x = (5 + 2 * t) / 4
        chord = sqrt(3 * (2 * t - 1) * (2 * t + 3)) / 4
        theta_big = acos(x / big)
        theta_small = acos((2 - x) / small)
        value -= big ** 2 * theta_big + small ** 2 * theta_small - 2 * chord
        first -= 2 * (big * theta_big + small * theta_small)
        second -= 2 * (theta_big + theta_small + 1.5 / chord)
    return value, first, second, (2 * value * second - first ** 2) / (4 * value ** 1.5)
