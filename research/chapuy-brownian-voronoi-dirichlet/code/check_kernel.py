"""Polynomial replay for the coth-form Green-kernel solutions in KERNEL.md."""

from collections import Counter


# Monomials in A,B,c,d,k, with k^2 = 2(c+d).
one = {(0, 0, 0, 0, 0): 1}
A, B, c, d, k = tuple({tuple(int(i == j) for i in range(5)): 1} for j in range(5))


def add(*terms):
    result = Counter()
    for term in terms:
        result.update(term)
    return {monomial: coefficient for monomial, coefficient in result.items() if coefficient}


def scale(coefficient, poly):
    return {monomial: coefficient * value for monomial, value in poly.items() if coefficient * value}


def product(*factors):
    result = one
    for factor in factors:
        intermediate = Counter()
        for x, left in result.items():
            for y, right in factor.items():
                i, j, m, n, power = (a + b for a, b in zip(x, y))
                coefficient = left * right
                if power == 2:
                    intermediate[i, j, m + 1, n, 0] += 2 * coefficient
                    intermediate[i, j, m, n + 1, 0] += 2 * coefficient
                else:
                    intermediate[i, j, m, n, power] += coefficient
        result = {monomial: coefficient for monomial, coefficient in intermediate.items() if coefficient}
    return result


def partial(poly, slot):
    result = {}
    for monomial, coefficient in poly.items():
        exponent = monomial[slot]
        if exponent:
            powers = list(monomial)
            powers[slot] -= 1
            result[tuple(powers)] = exponent * coefficient
    return result


def deriv(poly):
    return add(product(add(c, scale(-1, product(A, A))), partial(poly, 0)),
               product(add(d, scale(-1, product(B, B))), partial(poly, 1)))


def main():
    constant = scale(2, product(add(c, scale(-1, d)), add(c, scale(-1, d))))
    linear = scale(3, product(k, add(product(add(scale(2, c), d), A), product(add(c, scale(2, d)), B))))
    quadratic = add(scale(3, product(add(scale(2, c), scale(4, d)), A, A)),
                    scale(9, product(k, k, A, B)),
                    scale(3, product(add(scale(4, c), scale(2, d)), B, B)))
    cubic = scale(9, product(k, A, B, add(A, B)))
    p = add(constant, linear, quadratic, cubic)  # 9*k*P_k
    first = deriv(p)
    coefficient_potential = scale(6, add(product(A, A), product(B, B), scale(-1, c), scale(-1, d)))
    residual = add(deriv(first), scale(-2, product(k, first)), scale(-1, product(coefficient_potential, p)))
    assert residual == {}
    print(f'ODE identity checked over integer coefficients, {len(p)} terms before differentiation; residual has 0 terms')

    # Independently specialize c = A^2, d = B^2, k^2 = 2(A^2+B^2)
    # at infinity. Work over the same reduced polynomial ring before specialization.
    even = add(cubic, linear)  # 9*k times the k-even part of P_k
    odd = add(quadratic, constant)  # 9*k times the k-odd part of P_k
    wronskian_target = scale(4, product(add(c, scale(-1, d)), add(c, scale(-1, d)),
                                      add(scale(2, product(c, c)), scale(5, product(c, d)), scale(2, product(d, d)))))
    difference = add(product(even, even), scale(-1, product(odd, odd)), scale(-1, wronskian_target))
    specialized = Counter()
    for (i, j, m, n, power), coefficient in difference.items():
        specialized[i + 2 * m, j + 2 * n, power] += coefficient
    assert not any(specialized.values())
    print('Wronskian numerator identity checked at infinity; nonzero when c != d')


if __name__ == '__main__':
    main()
