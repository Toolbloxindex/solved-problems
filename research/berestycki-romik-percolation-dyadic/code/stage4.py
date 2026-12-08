"""Exact checks for the Catalan-shift proof of Conjecture 6.1."""

from fractions import Fraction
from functools import cache
from math import comb, prod
from pathlib import Path
from runpy import run_path


CODE = Path(__file__).resolve().parent
STAGE3 = run_path(str(CODE / 'stage3.py'))
PROBE = run_path(str(CODE / 'probe.py'))
add = STAGE3['add']
multiply = STAGE3['multiply']
scale = STAGE3['scale']
certificate_identity = STAGE3['certificate_identity']
x_coefficients = STAGE3['x_coefficients']
x1 = PROBE['x1']
catalan = PROBE['catalan']


def binomial(top, bottom):
    if bottom < 0:
        return 0
    if isinstance(top, int) and top >= 0:
        return comb(top, bottom)
    return prod(Fraction(top - j, j + 1) for j in range(bottom))


def polynomial_identities():
    certificate_identity()
    numerators = [[2, -1]]
    for i in range(3):
        current = numerators[-1]
        euler_numerator = multiply([1, 1], [(j-1)*c for j, c in enumerate(current)])
        numerators.append(add(euler_numerator, [0] + scale(current, Fraction(1, 2)-i)))
    pieces = [multiply(poly, [comb(3-i, j) for j in range(4-i)])
              for i, poly in enumerate(numerators)]

    # Odd Laurent powers under z -> 1/z, divided by z-1/z or z+1/z.
    odd = {1: [1], 3: [3, 1]}
    even = {1: [1], 3: [1, 1]}
    for family in (odd, even):
        for power in (5, 7, 9):
            family[power] = add(multiply([2, 1], family[power-2]), scale(family[power-4], -1))
    odd.update({-power: scale(poly, -1) for power, poly in tuple(odd.items())})
    even.update({-power: poly for power, poly in tuple(even.items())})

    def laurent_parts(family):
        return [
            add(*(scale(family[2*(k+h)-9], (-1)**(k-h)*comb(k, h)*c)
                  for k, c in enumerate(poly) for h in range(k+1)))
            for poly in pieces
        ]

    odd_parts, even_parts = laurent_parts(odd), laurent_parts(even)
    assert even_parts == [
        [2, 8, 12, 8, 2],
        [-2, Fraction(-19, 2), -15, Fraction(-19, 2), -2],
        [2, 8, Fraction(51, 4), Fraction(35, 4), 2],
        [-2, Fraction(-19, 2), Fraction(-117, 8), Fraction(-73, 8), -2],
    ]
    assert odd_parts == [
        [-8, -26, -30, -14, -2],
        [8, Fraction(49, 2), 27, Fraction(25, 2), 2],
        [-8, Fraction(-49, 2), Fraction(-111, 4), Fraction(-53, 4), -2],
        [8, Fraction(55, 2), Fraction(225, 8), Fraction(103, 8), 2],
    ]

    # Reduce z^j under z^2=z-u in the basis (1,z).
    powers = [([1], [0]), ([0], [1])]
    for j in range(2, 10):
        powers.append(tuple(add(powers[j-1][i], [0] + scale(powers[j-2][i], -1))
                            for i in range(2)))
    for index, poly in enumerate(pieces):
        constant, linear = [
            add(*(scale(powers[9-2*k+h][i], c*(-1)**h*comb(k, h))
                  for k, c in enumerate(poly) for h in range(k+1)))
            for i in range(2)
        ]
        symmetric = add(constant, scale(linear, Fraction(1, 2)))
        antisymmetric = scale(linear, Fraction(1, 2))
        assert symmetric == [Fraction(-(-1)**k, 2)*odd_parts[index][4-k]
                             for k in range(5)]
        assert antisymmetric == [Fraction((-1)**k, 2)*even_parts[index][4-k]
                                 for k in range(5)]
    print('Laurent odd/even tables and both quadratic-substitution identities agree')

    for a in range(4):
        old_certificate = [-6*(a-2)*(2*a-1), -24*a*a+48*a-21, -6*(a-1)*(2*a-1)]
        reciprocal = [(-1)**j*old_certificate[2-j] for j in range(3)]
        P = add(*(scale(poly, c) for poly, c in zip(odd_parts, x_coefficients(a))))
        P += [0]*(5-len(P))
        left = [Fraction(-(-1)**j, 2)*P[4-j] for j in range(5)]
        right = add(
            scale(multiply([1, -5, 4], reciprocal), a-2),
            multiply([0, 1], [1, -5, 4], [reciprocal[1], 2*reciprocal[2]]),
            multiply([0, Fraction(-1, 2), -4], reciprocal),
        )
        assert add(left) == right, (a, left, right)
    print('Reciprocal derivative identity agrees in every polynomial coefficient')

    for n in range(1, 9):
        positive = add(*(scale(poly, c) for poly, c in
                         zip(even_parts, x_coefficients(Fraction(2*n+1, 2)))))
        negative = add(*(scale(poly, c) for poly, c in zip(even_parts, x_coefficients(-n))))
        assert sum(c*binomial(Fraction(-5, 2), n-j) for j, c in enumerate(positive))/3 == (
            -12*n*(2*n+1)*binomial(Fraction(-1, 2), n)
        )
        assert sum(c*(-1)**n*binomial(Fraction(-5, 2), n-2+j)
                   for j, c in enumerate(negative))/6 == (
            -6*n*(2*n+1)*Fraction(comb(2*n, n), 4**n)
        )
    print('Both coefficient identities agree at eight points after degree-seven reduction')

    for a in range(4):
        for b in range(4-a):
            left = (a-b)*(a+2*b-2)*(2*a+b-2)
            right = sum(c*prod(a-j for j in range(3-i))*prod(b-j for j in range(i))
                        for i, c in enumerate((2, 3, -3, -2)))
            assert left == right
    print('Cubic falling-factorial identity agrees on the triangular interpolation grid')


def mixed_binomial(top, bottom):
    return sum(c*binomial(top, bottom-i) for i, c in enumerate((2, 3, -3, -2)))


def normalized_forward(column, pole):
    n = column - pole
    if n == 0:
        return (1 + (-1)**pole)//2
    if n == 1:
        return -3*(2*pole+1)-(-1)**pole
    return (-1)**n*4**(n-1)*mixed_binomial(3*pole+2*n-2, n)


def normalized_backward(column, pole):
    n = column - 2*pole
    result = ((-1)**(pole+1+n)*2**(2*pole-2)*4**n
              * mixed_binomial(Fraction(6*pole+4*n-5, 2), n))
    assert result.denominator == 1, (column, pole, result)
    return int(result)


def invert_residues(normalized):
    coefficients = [0]*len(normalized)
    for i in range(len(normalized)-1, -1, -1):
        coefficients[i] = normalized[i] + sum(
            2*catalan(j-i-1)*coefficients[j] for j in range(i+1, len(normalized))
        )
    return coefficients


def asymptotic_bracket(b):
    lead = 2**(b-1)
    correction = lead*(1 - sum(range(1, 2*b-1)) - sum(range(1, b+1))
                       + Fraction(sum(range(2, b+2)), 2))
    for j in range(1, b):
        coefficient = (-1)**j*2**(b-j-1)*(catalan(j)+2*catalan(j-1))
        lead += coefficient
        correction += coefficient*(
            2*j - Fraction(3, 2) - sum(range(2*j+1, 2*b-1)) - sum(range(j-1, b+1))
            + Fraction(sum(range(j+2, b+2)), 2)
        )
    assert correction.denominator == 1
    return lead, int(correction)


@cache
def column_coefficients(b):
    forward = invert_residues([normalized_forward(b, s) for s in range(1, b+1)])
    backward = invert_residues([normalized_backward(b, t) for t in range(1, b//2+1)])
    lead, correction = asymptotic_bracket(b)
    slope = (3*b-1)*3*lead
    constant = (3*b-1)*(3*correction-(3*b+1)*lead)
    constant -= sum(4**k*c for shifts in (forward, backward) for k, c in enumerate(shifts, 1))
    return slope, constant, forward, backward


def integral_kernel(a, b):
    slope, constant, forward, backward = column_coefficients(b)
    result = (slope*a+constant)*catalan(a-1)
    result += sum(c*catalan(a+k-1) for k, c in enumerate(forward, 1))
    result += sum(16**k*c*catalan(a-k-1) for k, c in enumerate(backward, 1))
    return (-1)**(a-1)*result


def common_numerator(a, b):
    leading = 3*2**(2*b-1)*a*(a+1)*prod(a-i for i in range(1, 2*b-1))
    return leading + sum(
        (-1)**(j+1)*4**(b-j-1)*(catalan(j)+2*catalan(j-1))*(x1(a, j)/2)
        * prod(a-i for i in range(2*j+1, 2*b-1))
        * prod(a+s for s in range(j-1)) * prod(2*a-m for m in range(2, j+2))
        for j in range(1, b)
    )


def pole_controls():
    count = 0
    for b in range(1, 25):
        assert common_numerator(Fraction(0), b) == 0
        for a in range(1, (b+1)//2+1):
            assert (a-b)*common_numerator(Fraction(a), b) == 0, (a, b)
        for s in range(1, b+1):
            a = Fraction(-s)
            divisor = prod(a+v for v in range(b+1) if v != s)
            divisor *= prod(2*a-m for m in range(2, b+2))
            leading = 2**s*prod(2*a+2*j-3 for j in range(1, s+1))/prod(a+j for j in range(1, s))
            residue = (3*a-1)*(3*b-1)*(a-b)*common_numerator(a, b)/(3*divisor)
            assert residue/leading == normalized_forward(b, s), (a, b)
            count += 1
        for t in range(1, b//2+1):
            a = Fraction(2*t+1, 2)
            divisor = prod(a+v for v in range(b+1))
            divisor *= prod(2*a-m for m in range(2, b+2) if m != 2*t+1)
            leading = 8**t*prod(a+1-j for j in range(1, t+1))/prod(2*a-2*j-1 for j in range(1, t))
            residue = (3*a-1)*(3*b-1)*(a-b)*common_numerator(a, b)/(3*divisor)
            assert residue/leading == normalized_backward(b, t), (a, b)
            count += 1
    print(f'{count} normalized residues match direct evaluation through column 24')


def kernel_controls():
    interpolated = run_path(str(CODE / 'verify.py'))['interpolated_limit']
    evaluated = 0
    for a in range(2, 61):
        for b in range(1, a):
            predicted = integral_kernel(a, b)
            scale = 2**(2*a+2*b-2)
            assert predicted == scale*PROBE['kernel'](a, b), (a, b, '(5.28)')
            assert predicted == scale*interpolated(a, b), (a, b, '(5.4)')
            evaluated += 1
    sharp = integral_kernel(20, 12)
    assert sharp % 2 == 1
    print(f'{evaluated} comparisons with (5.28) and {evaluated} exact interpolations from (5.4)')
    print(f'K(20,12) = {sharp} (odd)')


if __name__ == '__main__':
    polynomial_identities()
    pole_controls()
    kernel_controls()
