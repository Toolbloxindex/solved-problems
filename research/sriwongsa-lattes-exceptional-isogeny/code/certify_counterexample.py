"""Replay the algebra and finite counts in the mod-10 counterexample."""
from math import gcd


def add(*polynomials):
    size = max(map(len, polynomials))
    return tuple(sum(p[i] for p in polynomials if i < len(p)) for i in range(size))


def scale(c, polynomial):
    return tuple(c * value for value in polynomial)


def product(*polynomials):
    result = (1,)
    for polynomial in polynomials:
        coefficients = [0] * (len(result) + len(polynomial) - 1)
        for i, a in enumerate(result):
            for j, b in enumerate(polynomial):
                coefficients[i+j] += a*b
        result = tuple(coefficients)
    return result


def discriminant(a, b, c, d):
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d


def verify_family_identities():
    # Coefficient order is increasing powers of t, with z^2=D.
    d = (1, 0, 1)
    t = (0, 1)
    a = scale(-1, product(d, (1, 2)))
    c = product(d, d)
    discriminant_f = add(product(d, d, a, a), scale(-4, product(a, a, a)),
                         scale(-4, product(d, d, d, c)), scale(-27, product(c, c)),
                         scale(18, product(d, a, c)))
    assert not any(add(discriminant_f, scale(4, product(d, d, d, (11, 2)))))

    # F(z)=2D(D-tz) and F'(z)=2D(1-t+z).
    f0 = add(product(d, d), c)
    f1 = add(d, a)
    assert not any(add(f0, scale(-2, product(d, d))))
    assert not any(add(f1, scale(2, product(d, t))))
    derivative0 = add(scale(3, d), a)
    derivative1 = scale(2, d)
    assert not any(add(derivative0, scale(-2, product(d, (1, -1)))))
    lhs0 = add(product(derivative0, derivative0), product(derivative1, derivative1, d))
    lhs1 = scale(2, product(derivative0, derivative1))
    rhs0 = scale(4, add(product(f0, d), product(f1, d)))
    rhs1 = scale(4, add(f0, product(f1, d)))
    assert not any(add(lhs0, scale(-1, rhs0)))
    assert not any(add(lhs1, scale(-1, rhs1)))
    print("Family: cubic discriminant and tangent identity verified over Z[t].")


def count_points(ainvs, p):
    a1, a2, a3, a4, a6 = ainvs
    return 1 + sum(
        (y*y+a1*x*y+a3*y - (x**3+a2*x*x+a4*x+a6)) % p == 0
        for x in range(p) for y in range(p)
    )


def verify_example(ainvs, curve_discriminant):
    for prime, ell, expected in ((3, 2, 1), (19, 5, -6)):
        assert curve_discriminant % prime
        order = count_points(ainvs, prime)
        trace = prime + 1 - order
        assert trace == expected
        test = (prime+1)**2-trace**2
        assert gcd(test, ell) == 1
        assert trace % prime
        print(f"p={prime}, #E={order}, a_p={trace}, A_p={test}, "
              f"Frobenius discriminant={trace*trace-4*prime}")


def verify_small_model():
    # In Q[x]/(x^2+13x+33), use the basis (1,x).
    def multiply(left, right):
        a, b = left
        c, d = right
        return (a*c-33*b*d, a*d+b*c-13*b*d)

    one = (1, 0)
    x = (0, 1)
    x2 = multiply(x, x)
    x3 = multiply(x2, x)
    x4 = multiply(x3, x)
    f = add(scale(4, x3), scale(4, x2), scale(-48, x), scale(-67, one))
    n = add(x4, scale(24, x2), scale(134, x), scale(211, one))
    assert f != (0, 0)
    assert n == multiply((-13, -1), f)
    quadratic_disc = 13**2 - 4*33
    assert quadratic_disc == 37
    assert discriminant(4, 4, -48, -67) == (4*37)**2 * quadratic_disc
    print("Small model: x(2P) exchanges the roots of x^2+13x+33, "
          "and the discriminant quotient is (4*37)^2.")
    ainvs = (0, 1, 1, -12, -17)
    verify_example(ainvs, 37**3)
    p = 11
    count = count_points(ainvs, p)
    trace = p+1-count
    assert trace == 3 and 37 % p
    count_square = (p+1)**2 - trace**2
    assert count_square == 135 and count_square % 25
    print(f"p={p}, #E={count}, #E(F_{p*p})={count_square}, "
          "Frobenius on E[5] is nonscalar with a repeated sign eigenvalue.")


if __name__ == "__main__":
    verify_family_identities()
    print("Family at u=1:")
    verify_example((0, 37, 0, 407, 1369), 64*37**3)
    verify_small_model()
    print("All counterexample assertions passed.")
