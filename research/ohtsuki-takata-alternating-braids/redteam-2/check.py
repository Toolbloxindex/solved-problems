"""Independent exact spot checks and rational-polynomial exclusion for the 8_16 model."""

from fractions import Fraction as Q
from itertools import zip_longest
from math import prod


# North, east, south, west corners are the consecutive pairs in each row.
# Underscore, I, and O denote the opening, infinity, and zero respectively.
RAYS = ('_1I1', '1Ia1', 'abcd', '1de1', '1ef1', 'fcgO', '1O1_', '1gb1')
NEGATIVE = {1, 2, 4, 5, 7}
SLOTS = (0, 1, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 2, 0)


def rotate(ray, steps=1):
    crossing, direction = ray
    return crossing, (direction + steps) % 4


def is_over(ray):
    crossing, direction = ray
    return direction % 2 == (crossing in NEGATIVE)


def check_diagram():
    word = (-1, -1, 2, -1, -1, 2, -1, 2)
    # Wire each column as the word is read, then add all three right returns.
    # The first return is temporary, so its regions can be identified before cutting.
    top = [('top', column) for column in range(3)]
    bottom = top.copy()
    segments = {}
    for crossing, letter in enumerate(word, 1):
        column = abs(letter) - 1
        for side in range(2):
            position = column + side
            segments[bottom[position]] = (crossing, side)
            bottom[position] = (crossing, 3-side)
    cut = segments[top[0]]
    for start, end in zip(top, bottom, strict=True):
        segments[end] = segments.pop(start)
    mate = segments | {ending: starting for starting, ending in segments.items()}
    assert len(mate) == 32
    assert all(is_over(ray) != is_over(other) for ray, other in mate.items())

    face = {}
    for ray in sorted(mate):
        current = ray
        while current not in face:
            face[current] = ('R', ray)
            current = mate[rotate(current)]
        assert face[current] == face[ray]
    assert len(set(face.values())) == 10
    assert all(face[ray] != face[rotate(ray, 2)] for ray in mate)

    def region_sides(ray):
        return {face[ray], face[rotate(ray, -1)]}

    def arc_pair(ray):
        partner = mate[ray]
        over, under = (ray, partner) if is_over(ray) else (partner, ray)
        return ('O', over[0]), ('U', under[0])

    outside = region_sides(cut)
    assert not is_over(cut)
    zero = mate[rotate(mate[cut], 2)]
    infinity = mate[rotate(cut, 2)]
    removed = outside | set(arc_pair(cut))
    classes = {}

    def merge(edges):
        group = set(edges)
        for edge in tuple(group):
            group.update(classes.get(edge, ()))
        for edge in group:
            classes[edge] = group

    # Apply the far-end C/R identifications and the exterior O/U identifications
    # in Garoufalidis–Yoon §3.2 and Appendix A.
    for ray, edge_index in ((infinity, 1), (zero, 0)):
        merge((('C', ray[0]), arc_pair(rotate(ray))[edge_index]))
        for region in region_sides(ray) - outside:
            merge((region, arc_pair(ray)[1-edge_index]))
    for ray in mate:
        arcs = arc_pair(ray)
        if outside & region_sides(ray) and not removed.intersection(arcs):
            merge(arcs)

    terminal_segments = {frozenset((ray, mate[ray])): label for ray, label
                         in ((cut, '_'), (zero, 'O'), (infinity, 'I'))}
    segment_variables = {}
    edge_counts = {}
    corner_index = 0
    for ray in sorted(mate):
        crossing, direction = ray
        segment = frozenset((ray, mate[ray]))
        if segment in terminal_segments:
            label = terminal_segments[segment]
        elif outside & region_sides(ray):
            label = '1'
        else:
            label = segment_variables.setdefault(segment, chr(97 + len(segment_variables)))
        assert label == RAYS[crossing-1][direction]
        adjacent = rotate(ray)
        oa, ua = arc_pair(ray)
        ob, ub = arc_pair(adjacent)
        pairs = ((('C', crossing), face[ray]), (oa, ub), (ua, ob))
        keep = not removed.intersection(edge for pair in pairs for edge in pair)
        row = RAYS[crossing-1]
        left, right = row[direction], row[(direction+1) % 4]
        assert keep == (left != right and not {'_', 'O', 'I'}.intersection((left, right)))
        if keep:
            slot = SLOTS[corner_index]
            for pair_index, pair in enumerate(pairs):
                for edge in pair:
                    key = min(classes.get(edge, {edge}))
                    edge_counts[key] = edge_counts.get(key, 0) + (slot == pair_index)
            corner_index += 1
    assert corner_index == len(SLOTS) == len(edge_counts) == 16
    assert set(edge_counts.values()) == {2}
    print('Braid wiring, alternating reduced diagram, ray labels, and all 16 flattening counts verified.')


def check_factors(point):
    variables = dict(zip('abcdefg', map(Q, point), strict=True))
    values = variables | {'1': Q(1)}
    factors, shapes = {}, []
    critical = dict.fromkeys(variables, Q(1))
    for crossing, rays in enumerate(RAYS, 1):
        for side, (left, right) in enumerate(zip(rays, rays[1:] + rays[:1], strict=True)):
            if left not in values or right not in values or left == right:
                continue
            first_over = side % 2 == (crossing in NEGATIVE)
            z = values[left] / values[right]
            factor = 1 - (1 / z if first_over else z)
            assert factor
            factors[crossing, side] = factor
            shapes.append(z)
            if left in critical:
                critical[left] /= factor
            if right in critical:
                critical[right] *= factor

    def factor_at(crossing, side):
        return factors.get((crossing, side), Q(1))

    # Return 2 starts on the NE ray of crossing 1 and ends on the SW ray
    # of crossing 8. Return 3 starts on crossing 3 NE and ends on crossing 8 SE.
    caps = (factor_at(1, 0) / factor_at(1, 1), factor_at(3, 0) / factor_at(3, 1))
    cups = (factor_at(8, 3) / factor_at(8, 2), factor_at(8, 2) / factor_at(8, 1))
    crossing_part = prod(value for (_, side), value in factors.items() if side % 2)
    down = reverse = printed = Q(1)
    for (crossing, side), factor in factors.items():
        if side % 2:
            ratio = 1 - factor
            printed *= ratio
            if side == (3 if crossing in NEGATIVE else 1):
                down /= ratio**2
            else:
                reverse /= ratio**2
    a, b, c, d, e, f, g = variables.values()
    assert (down, reverse, printed) == (1, (a/f)**2, f/a)
    assert caps == (1, (1-b/a)/(1-b/c))
    assert cups == (1/(1-1/b), (1-1/b)/(1-g/b))
    zeta_with_shape = [(Q(1), z/(1-z), 1/(z-1))[slot]
                       for z, slot in zip(shapes, SLOTS, strict=True)]
    residual = crossing_part * prod(caps) * prod(cups) * down * prod(zeta_with_shape)
    assert prod(shapes[j] for j in (2, 12, 14)) == 1
    assert residual == -(1-c/g)/(1-g/b)
    # These are the seven multiplicative left sides, with the printed
    # polynomial equations recovered by clearing their nonzero denominators.
    expected = (
        (a-d)/((1-a)*(a-b)),
        c*(a-b)*(b-g)/(a*(1-b)*(b-c)),
        -g*(b-c)*(c-f)/(f*(c-d)*(c-g)),
        -a*(1-d)*(c-d)/(c*(a-d)*(d-e)),
        -(d-e)/(d*(e-f)),
        -f*(e-f)/(e*(1-f)*(c-f)),
        -b*(1-g)*(c-g)/(g*(b-g)),
    )
    assert tuple(critical.values()) == expected
    assert -residual * (1-g) == critical['g']
    # Transplanting the cap value to the cup would change this test.
    assert residual / cups[0] != residual


def trim(coefficients):
    coefficients = list(coefficients)
    while coefficients and coefficients[-1] == 0:
        coefficients.pop()
    return tuple(coefficients)


def add(left, right):
    return trim(x + y for x, y in zip_longest(left, right, fillvalue=0))


def sub(left, right):
    return add(left, tuple(-x for x in right))


def mul(*factors):
    answer = (1,)
    for factor in factors:
        result = [0] * (len(answer) + len(factor) - 1)
        for i, x in enumerate(answer):
            for j, y in enumerate(factor):
                result[i+j] += x*y
        answer = trim(result)
    return answer


def divide(numerator, divisor):
    quotient = [Q(0)] * max(0, len(numerator) - len(divisor) + 1)
    while len(numerator) >= len(divisor):
        shift = len(numerator) - len(divisor)
        coefficient = Q(numerator[-1]) / divisor[-1]
        quotient[shift] = coefficient
        numerator = sub(numerator, (0,) * shift + tuple(coefficient * x for x in divisor))
    return trim(quotient), numerator


def gcd(left, right):
    while right:
        _, remainder = divide(left, right)
        left, right = right, remainder
    return tuple(Q(x) / left[-1] for x in left)


def fraction(numerator, denominator):
    common = gcd(numerator, denominator)
    return divide(numerator, common)[0], divide(denominator, common)[0]


def minus(left, right):
    n, d = left
    m, e = right
    return fraction(sub(mul(n, e), mul(m, d)), mul(d, e))


def times(*factors):
    nums, dens = zip(*factors, strict=True)
    return fraction(mul(*nums), mul(*dens))


def over(left, right):
    return times(left, right[::-1])


def check_exclusion():
    # Work in Q(b), canceling at each operation. Compute d from equation 1.
    # At admissible g=2 the canceled denominators are nonzero by equations 7/2
    # and the exclusions b, b-1, b-2, c, a-d, and d.
    one = ((1,), (1,))
    two = ((2,), (1,))
    b = ((0, 1), (1,))
    a = ((0, 4), (2, 1))
    c = ((-4, 4), (0, 1))
    d = minus(a, times(minus(one, a), minus(a, b)))
    e_minus_d = over(times(a, minus(one, d), minus(c, d)), times(c, minus(a, d)))
    e = minus(d, (tuple(-x for x in e_minus_d[0]), e_minus_d[1]))
    f = minus(e, over(e_minus_d, d))
    p3, _ = minus(times(two, minus(b, c), minus(f, c)), times(f, minus(c, d), minus(c, two)))
    p6, _ = minus(times(f, minus(f, e)), times(e, minus(one, f), minus(c, f)))
    common = gcd(p3, p6)
    c_minus_d, _ = minus(c, d)
    print('Reduced equation numerator degrees:', len(p3)-1, len(p6)-1)
    print('Monic common divisor (ascending coefficients):', ', '.join(map(str, common)))
    print('c-d numerator (ascending coefficients):', ', '.join(map(str, c_minus_d)))
    forbidden = mul(b[0], (2, 1), (-1, 1), (-2, 1), c[0], minus(a, d)[0], d[0])
    assert gcd(common, forbidden) == (1,)
    assert not divide(c_minus_d, common)[1]
    print('Every common root forces c=d, and no other excluded factor removes it.')


if __name__ == '__main__':
    check_diagram()
    for point in ((2, 3, 5, 7, 11, 13, 17), (7, -3, 15, -4, 39, 3, -2),
                  (Q(2, 3), Q(5, 7), Q(11, 13), Q(-7, 3), 9, 15, Q(12, 5))):
        check_factors(point)
    print('Three exact rational spot checks passed for the residual, orientations, and all signed equations.')
    check_exclusion()
