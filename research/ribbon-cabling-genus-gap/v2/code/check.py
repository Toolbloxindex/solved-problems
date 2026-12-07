"""Independent checks of the winding-two grading and factor boundaries."""

from collections import Counter
from functools import cache
from itertools import product


def petkova_pair(n, t):
    """Cancel the units of Petkova §5 over F2[U], retaining the N parity."""
    # The first column is N mod 2, the second is A' before the shift by -n.
    degree = {
        'ax1': (t, -2*t), 'ax2': (t-1, 2-2*t),
        'ax3': (t, -2*t), 'ax4': (t+1, -2-2*t),
        'b1y1': (3*t-2*n-2, 1+2*n-2*t), 'b2y1': (3*t-2*n-3, 2+2*n-2*t),
        'b1y2': (t-1, 1-2*t), 'b2y2': (t-2, 2-2*t),
        'b1y3': (3*t-2*n+1, 2*n-1-2*t), 'b2y3': (3*t-2*n, 2*n-2*t),
        'b1y4': (t, -1-2*t), 'b2y4': (t-1, -2*t),
    }
    differential = {name: set() for name in degree}
    differential.update({
        'ax1': {('b2y4', 0), ('b1y2', 1), ('ax2', 2)},
        'ax2': {('b2y2', 0)}, 'ax4': {('ax3', 2)},
        **{f'b1y{j}': {(f'b2y{j}', 1)} for j in range(1, 5)},
    })
    for first, last in [('ax1', 'b2y4'), ('ax2', 'b2y2')]:
        transfer = differential.pop(first) - {(last, 0)}
        assert differential.pop(last) == set()
        for arrows in differential.values():
            into_last = {(target, power) for target, power in arrows if target == last}
            arrows.difference_update(into_last)
            for _, power in into_last:
                arrows.symmetric_difference_update({(target, power + shift) for target, shift in transfer})
            arrows.difference_update({arrow for arrow in arrows if arrow[0] == first})

    bars = {1: Counter(), 2: Counter()}
    ends = Counter()
    for start, arrows in differential.items():
        for stop, length in arrows:
            sign, alex = degree[start]
            other_sign, other_alex = degree[stop]
            assert alex == other_alex - length
            assert (sign - other_sign) % 2 == 1
            ends.update([start, stop])
            bars[length][(alex-n, sign % 2)] += 1
            bars[length][(other_alex-n, other_sign % 2)] += 1
    assert ends == Counter(differential.keys())
    return bars


def geometry_intervals(n, m):
    """Use HW's integral coordinates before changing to the Alexander origin."""
    q = 2*n+1
    intervals = {}
    for column in (0, 1):
        outer_pegs = [2*y - column*q + n for y in (m, m+1)]
        # A generator just below an integral peg h has Alexander h-1.
        # The right arcs surround one peg in the left copy and two in the right.
        intervals[column+1] = tuple(range(outer_pegs[0]-1, outer_pegs[1]+1))
    return intervals


def check_gradings():
    for n in range(1, 81):
        selected = {n+1: Counter(), **({2: Counter()} if n == 2 else {})}
        for level in range(-90, 91):
            bars = petkova_pair(n, level)
            for length, interval in geometry_intervals(n, -level).items():
                assert Counter(a for a, _ in bars[length].elements()) == Counter(interval)
                for genus, top in selected.items():
                    if interval[0] >= -genus and interval[-1] == genus:
                        top.update((length, level, parity) for a, parity in bars[length] if a == genus)
        assert selected[n+1] == {(2, -n, (1-n) % 2): 1}
        if n == 2:
            assert selected[2] == {(1, 1, 0): 1}
    print('14,480 source-table cancellations and cable support checks passed')


def multiply(left, right):
    result = [0] * (len(left) + len(right) - 1)
    for (i, a), (j, b) in product(enumerate(left), enumerate(right)):
        result[i+j] += a*b
    return tuple(result)


def divide_monic(dividend, divisor):
    remainder = list(dividend)
    quotient = [0] * (len(dividend) - len(divisor) + 1)
    for index in reversed(range(len(quotient))):
        quotient[index] = remainder[index+len(divisor)-1]
        for offset, coefficient in enumerate(divisor):
            remainder[index+offset] -= quotient[index]*coefficient
    assert not any(remainder)
    return tuple(quotient)


@cache
def cyclotomic(order):
    polynomial = (-1,) + (0,) * (order-1) + (1,)
    for divisor in range(1, order):
        if order % divisor == 0:
            polynomial = divide_monic(polynomial, cyclotomic(divisor))
    return polynomial


def check_factors():
    for q in (1, 3, 5, 9, 15, 21, 45, 105):
        for quadratic in ((1,), (2, -3, 2), (-2, 5, -2)):
            for exponent in range(5):
                companion, required = quadratic, (1,)
                dilated = [0]*(2*len(companion)-1)
                dilated[::2] = companion
                target = tuple(dilated)
                for d in range(3, q+1, 2):
                    if q % d:
                        continue
                    low, high = cyclotomic(d), cyclotomic(2*d)
                    power = exponent if sum(low) == 1 else 0
                    for _ in range(power):
                        companion = multiply(companion, low)
                        target = multiply(multiply(target, low), high)
                    target = multiply(target, high)
                    required = multiply(required, low if power % 2 else high)
                assert len(required) == q
                substitute = [0]*(2*len(companion)-1)
                substitute[::2] = companion
                # The product Phi_d Phi_2d equals Phi_d(x^2).
                torus = tuple((-1)**i for i in range(q))
                assert target == multiply(substitute, torus)
                divide_monic(target, required)
    assert cyclotomic(15) != cyclotomic(30)
    # Arbitrary integral reciprocal quadratics with unit evaluation at +1.
    for a in range(-50, 51):
        for value_one in (-1, 1):
            if a:
                b = value_one - 2*a
                assert abs(2*a-b) != 1
    print('120 factor fixtures passed, including repeated mixed-prime swaps')


if __name__ == '__main__':
    check_gradings()
    check_factors()
