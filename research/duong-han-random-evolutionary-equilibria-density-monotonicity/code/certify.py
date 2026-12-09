"""Generate exact certificates and reproduce the density identities.

Polynomials are dictionaries from (k exponent, w exponent) to integers.
The output contains the coefficient table after removal of positive factors.
"""
import json
from collections import defaultdict
from decimal import Decimal as D, localcontext
from math import comb
from time import process_time

PI = D("3.141592653589793238462643383279502884197169399375105820974944592307816406286")


class Poly:
    def __init__(self, value=0):
        self.terms = ({(0, 0): value} if value else {}) if isinstance(value, int) else value

    def __add__(self, other):
        other = other if isinstance(other, Poly) else Poly(other)
        terms = defaultdict(int, self.terms)
        for exponent, coefficient in other.terms.items():
            terms[exponent] += coefficient
        return Poly({exponent: value for exponent, value in terms.items() if value})

    __radd__ = __add__

    def __neg__(self):
        return Poly({exponent: -value for exponent, value in self.terms.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        other = other if isinstance(other, Poly) else Poly(other)
        terms = defaultdict(int)
        for (i, j), a in self.terms.items():
            for (p, q), b in other.terms.items():
                terms[i + p, j + q] += a * b
        return Poly({exponent: value for exponent, value in terms.items() if value})

    __rmul__ = __mul__

    def __pow__(self, exponent):
        result = Poly(1)
        for _ in range(exponent):
            result *= self
        return result

    def divide_exact(self, divisor):
        """Long division in lexicographic monomial order, with zero remainder."""
        quotient = Poly()
        remainder = self
        (i, j), leading = max(divisor.terms.items())
        while remainder.terms:
            (p, q), value = max(remainder.terms.items())
            assert p >= i and q >= j and value % leading == 0
            term = Poly({(p - i, q - j): value // leading})
            quotient += term
            remainder -= term * divisor
        return quotient


def raw_certificates():
    k = Poly({(1, 0): 1})
    w = Poly({(0, 1): 1})
    d, u = k + 3, w + 1
    n = d * u**2 + d - 2
    m = (2*d - 1) * u**2 - 1
    h = 2 * (d - 1) * u
    v = (2*d + 1) * n * m - d * h**2
    b = (d + 1) * m
    e = d + 1
    induction = (
        e * (e-2) * v**2 - 2 * (e**2-3*e+1)*n*v*b
        + ((e-1)**2*h**2 - (2*e-1)*n**2)*b**2
    )
    common = (d + 1)**2
    quartic = (2*d+1)*common*m**4 - (2*d-1)*v**2 - 2*common*m**2*h**2
    first = (
        4*(2*d+1)*common*m**3 - 2*(2*d-1)*(2*d+1)*n*v - 4*common*m*h**2
    )
    second = 12*(2*d+1)*common*m**2 - 2*(2*d-1)*(2*d+1)**2*n**2 - 4*common*h**2
    return (induction, quartic, first, second), d, w


def induction_factor_identity(raw, d, w):
    return raw.terms == (
        4*(2*d-1)*(d-1)**3*(d+1)*d**2*w**2*(1+w)**2*(w+2)**2
    ).terms


def build_certificates():
    raw, d, w = raw_certificates()
    # The factors are derived by long division, then multiplied back exactly.
    factors = (d+1, Poly(1), Poly(1), Poly(1))
    assert induction_factor_identity(raw[0], d, w)
    result = {}
    for name, numerator, factor in zip(("induction", "quartic", "first", "second"), raw, factors):
        quotient = numerator.divide_exact(factor)
        assert (quotient * factor).terms == numerator.terms
        result[name] = quotient
    return result


def base_cases():
    z = Poly({(0, 1): 1})
    x = 1 + 2*z
    p0, p1 = Poly(1), x
    p2 = (3*x**2-1).divide_exact(Poly(2))
    p3 = (5*x**3-3*x).divide_exact(Poly(2))
    l1 = 3*p1**4 - p0**2*(p2**2 + 2*p1**2)
    l2 = 5*p2**4 - p1**2*(3*p3**2 + 2*p2**2)
    residual = (12*x**3-8*x)**2 - 4*(3*x**2-1)**2*(4*x**2-3) - 12*(x**2-1)**2
    assert not residual.terms
    assert all(v > 0 for p in (l1, l2) for v in p.terms.values())
    return {"L1": sorted(l1.terms.items()), "L2": sorted(l2.terms.items())}


def binomial_covariance(n, t):
    terms = [D(comb(n, k)**2) * t**(2*k) for k in range(n+1)]
    a = sum(terms)
    b = sum(k * term for k, term in enumerate(terms)) / t
    c = sum(k*k * term for k, term in enumerate(terms)) / t**2
    return (a*c-b*b) / a**2


def legendre(n, x):
    previous, current = D(1), x
    for d in range(1, n):
        previous, current = current, ((2*d+1)*x*current-d*previous)/(d+1)
    return previous, current


def equation_35(n, t):
    x = (1+t*t)/(1-t*t)
    previous, current = legendre(n, x)
    return (D(2*n)/(1-t*t))**2 - (D(n)/t*(x-previous/current))**2


def numerics():
    with localcontext() as ctx:
        ctx.prec = 70
        eq35_error, at_one_error, eq38_error = D(0), D(0), D(0)
        for n in range(1, 81):
            calculated = binomial_covariance(n, D(1)).sqrt() / PI
            at_one = D(n) / (2 * PI * D(2*n-1).sqrt())
            at_one_error = max(at_one_error, abs(calculated-at_one))
            for t in map(D, (".001", ".03", ".2", ".65", ".95", ".999", "1.001", "1.05", "2", "10", "1000")):
                direct = binomial_covariance(n, t).sqrt() / PI
                closed = equation_35(n, t).sqrt() / (2*PI)
                eq35_error = max(eq35_error, abs(direct-closed))
                if t < 1:
                    x = (1+t*t)/(1-t*t)
                    p, q = legendre(n+1, x)
                    lhs = (n+1)**2*(q*q-p*p)*(q*q+p*p-2*x*p*q) + (2*n+1)*(x*x-1)*p*p*q*q
                    rhs = t*t*p*p*q*q*(equation_35(n+1,t)-equation_35(n,t))
                    eq38_error = max(eq38_error, abs(lhs-rhs)/max(abs(lhs), D(1)))
        assert max(eq35_error, at_one_error, eq38_error) < D("1e-13")
    return {"eq35_n": 80*11, "eq35_max_abs": str(eq35_error), "at_one_n": 80,
            "at_one_max_abs": str(at_one_error), "eq38_n": 80*6, "eq38_max_scaled": str(eq38_error)}


def main():
    start = process_time()
    certificates = build_certificates()
    counts = {"induction": (35, 8), "quartic": (55, 32),
              "first": (48, 32), "second": (30, 32)}
    for name, polynomial in certificates.items():
        assert (len(polynomial.terms), min(polynomial.terms.values())) == counts[name], (
            name, len(polynomial.terms), min(polynomial.terms.values())
        )
    exact = {"bases": base_cases(), "certificates": {
        name: sorted(p.terms.items()) for name, p in certificates.items()
    }}
    exact_seconds = process_time() - start
    with open("data/certificates.json", "w", encoding="utf-8") as out:
        json.dump(exact, out, separators=(",", ":"), sort_keys=True)
        out.write("\n")
    start = process_time()
    norms = numerics()
    norms["numeric_cpu_seconds"] = process_time() - start
    norms["exact_cpu_seconds"] = exact_seconds
    norms["certificate_counts_and_minima"] = counts
    print(json.dumps(norms, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
