"""Verify the A181198 certificate by exact coefficient arithmetic over Z[m,s]."""

import json
from functools import cache
from math import comb, factorial, prod
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def times(left, right):
    result = {}
    for (i, j), a in left.items():
        for (k, l), b in right.items():
            key = i + k, j + l
            result[key] = result.get(key, 0) + a * b
    return {key: coefficient for key, coefficient in result.items() if coefficient}


def plus(left, right):
    result = left.copy()
    for key, coefficient in right.items():
        result[key] = result.get(key, 0) + coefficient
        if result[key] == 0:
            del result[key]
    return result


ONE = {(0, 0): 1}


class Rational:
    """A pair of sparse integer polynomials, with equality by cross multiplication."""

    def __init__(self, numerator, denominator=ONE):
        if isinstance(numerator, int):
            numerator = {(0, 0): numerator} if numerator else {}
        require(denominator, "zero polynomial denominator")
        self.numerator = numerator
        self.denominator = denominator

    @staticmethod
    def coerce(value):
        return value if isinstance(value, Rational) else Rational(value)

    def __add__(self, other):
        other = self.coerce(other)
        if not self.numerator:
            return other
        if not other.numerator:
            return self
        if self.denominator == other.denominator:
            return Rational(plus(self.numerator, other.numerator), self.denominator)
        return Rational(
            plus(times(self.numerator, other.denominator),
                 times(other.numerator, self.denominator)),
            times(self.denominator, other.denominator),
        )

    __radd__ = __add__

    def __neg__(self):
        return Rational({key: -c for key, c in self.numerator.items()}, self.denominator)

    def __sub__(self, other):
        return self + -self.coerce(other)

    def __rsub__(self, other):
        return self.coerce(other) + -self

    def __mul__(self, other):
        other = self.coerce(other)
        return Rational(times(self.numerator, other.numerator),
                        times(self.denominator, other.denominator))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = self.coerce(other)
        return Rational(times(self.numerator, other.denominator),
                        times(self.denominator, other.numerator))

    def __rtruediv__(self, other):
        return self.coerce(other) / self

    def __pow__(self, power):
        require(power >= 0, "negative polynomial power")
        return prod((self for _ in range(power)), start=Rational(1))

    def __eq__(self, other):
        other = self.coerce(other)
        if self.denominator == other.denominator:
            return self.numerator == other.numerator
        return times(self.numerator, other.denominator) == times(other.numerator, self.denominator)

    def at_s(self, value):
        value = self.coerce(value)
        require(value.denominator == ONE, "substitution requires a polynomial")

        def substitute(polynomial):
            powers = [(value ** j).numerator for j in range(
                1 + max((j for _, j in polynomial), default=0))]
            result = {}
            for (i, j), coeff in polynomial.items():
                result = plus(result, times({(i, 0): coeff}, powers[j]))
            return result

        return Rational(substitute(self.numerator), substitute(self.denominator))


m = Rational({(1, 0): 1})
s = Rational({(0, 1): 1})


def load_certificate():
    def read_poly(terms):
        result = {}
        for a, b, text in terms:
            require(type(a) is int and type(b) is int and min(a, b) >= 0, "invalid exponent")
            require(isinstance(text, str) and (a, b) not in result, "invalid coefficient entry")
            coefficient = int(text)
            require(coefficient != 0 and str(coefficient) == text, "invalid coefficient")
            result[a, b] = coefficient
        return result

    with Path(__file__).with_name("certificate.json").open(encoding="utf-8") as data:
        certificate = json.load(data)
    names = ("x0", "x1", "adjoint", "binomial_primitive")
    require(certificate.keys() == set(names), "unexpected certificate fields")
    x0, x1, adjoint, primitive = (
        Rational(*(read_poly(poly) for poly in certificate[name])) for name in names
    )

    for name, value in zip(names, (x0, x1, adjoint, primitive)):
        translated = {}
        for (i, j), coefficient in value.denominator.items():
            for a in range(i + 1):
                for b in range(j + 1):
                    key = a, b
                    term = coefficient * comb(i, a)*2**(i-a) * comb(j, b)*4**(j-b)
                    translated[key] = translated.get(key, 0) + term
        require(translated[0, 0] > 0 and min(translated.values()) >= 0,
                f"{name} denominator positivity on m >= 2, s >= 4")
    for value in (x0, x1):
        require(all(j == 0 for poly in (value.numerator, value.denominator) for _, j in poly),
                "width coefficient must be independent of s")
    return (x0, x1, Rational(1)), adjoint, primitive


def rising(first, length):
    if length < 0:
        return 1 / rising(first + length, -length)
    return prod((first + k for k in range(length)), start=Rational(1))


def falling_binomial(top, lower):
    if lower < 0:
        return Rational(0)
    return rising(top-lower+1, lower) / factorial(lower)


def weight_ratio(j, back):
    # w_(m+j)(s-back) / w_m(s), from its two factorials and one index factor.
    return s * rising(2*m+3+s, 2*j-back) * rising(2*m+4-s, 2*j+back) / (s-back)


def width_coefficient(j):
    return prod((-(m+k) / (2*(2*m+2*k+1)) for k in range(1, j+1)), start=Rational(1))


def adjoint_coefficient(j):
    return width_coefficient(j) * sum(
        comb(j, t) * ((s-t+2*m+2*j+2)*weight_ratio(j, t)
                      + (s-t+2*m+2*j+3)*weight_ratio(j, t+1)/2)
        for t in range(j+1)
    )


def binomial_only(j, index, choose):
    """Equation (2). choose(delta,e) represents C(2m+1+delta,index+e)."""
    @cache
    def d(width, offset):
        if width == 0:
            return Rational(0)
        delta = 2*width-1
        return (choose(delta, offset+1) + 2*choose(delta, offset)
                - (m+width)*(d(width-1, offset)+d(width-1, offset+1))) / (2*(2*m+2*width+1))

    return ((index+2*m+2*j+2)*d(j, 0)
            + (index+2*m+2*j+4)*(d(j, 1)-choose(2*j, 1)/(m+j+1))/2)


def verify_interior(x, r, z):
    require(sum(x[j]*adjoint_coefficient(j) for j in range(3))
            == (s+m+1)*(2*m+4-s)*r+s*(s+2*m+3)*r.at_s(s+1), "interior adjoint")

    def normalized_binomial(delta, e):
        ratio = rising(2*m+2, delta) / rising(s+1, e)
        if e > delta:
            # These factors may vanish when the shifted binomial leaves its support.
            return ratio*rising(2*m+2-s+delta-e, e-delta)
        return ratio/rising(2*m+2-s, delta-e)

    integrand = ((2*m+4-s)*r + sum(
        x[j]*weight_ratio(j, 0)*binomial_only(j, s, normalized_binomial) for j in range(3)
    )) * (2*m+3-s)*(2*m+2-s)/s
    require((s+2*m+3)*z.at_s(s+1)/(s+1)-z == integrand, "interior binomial difference")


def lower_weight(j, k):
    # w_(m+j)(k) divided by (2m+1)!(2m+2)!.
    return rising(2*m+3, 2*j+k)*rising(2*m+2, 2*j+2-k)/k


def verify_lower(x, r, z):
    # Direct coefficient convolution for p_1, p_2 and p_3.
    p = [sum(falling_binomial(m, i)*falling_binomial(m, k-i)/(m+i+1)
             for i in range(k+1)) for k in range(4)]
    p_term = sum(
        x[j]*width_coefficient(j)*comb(j,t)*p[k+t+offset] *
        lower_weight(j,k)*(k+2*m+2*j+2+2*offset)/(2**offset)
        for j in range(3) for k in range(1,4) for t in range(j+1) for offset in (0,1)
        if k+t+offset <= 3
    )
    binomial_term = sum(
        x[j]*lower_weight(j,k)*binomial_only(
            j,k,lambda delta,e: falling_binomial(2*m+1+delta,k+e))
        for j in range(3) for k in range(1,4)
    )
    catalan_term = sum(
        x[j]*rising(2*m+2,2*j)*rising(2*m+3,2*j)*2*(2*m+2*j+3)/((m+j+1)*(m+j+2))
        for j in range(3)
    )
    r_lower = 8*m*lower_weight(0,4)*p[3]*r.at_s(4)
    z_lower = falling_binomial(2*m+6,4)*z.at_s(4)
    require(p_term + binomial_term + catalan_term == r_lower + z_lower, "lower boundary")


def q(n):
    return rising(4*n-1,4) / ((n-1)*rising(3*n+1,3))


def source_scale_ratio(n):
    return (n+1)*n*(n-1)**2*(2*n+1)/(2*n-1)


def normalized_forcing(j):
    # V_(m+j) divided by (4m+3)!.
    n = m+2+j
    denominator = (n-1)*n**2*(n+1)*(2*n-1)**2*(2*n+1)*rising(3*n+1,3)
    return 3*(7*n**2-1)*rising(4*m+4,7+4*j)/denominator


def verify_upper(x, r, z):
    # Here k=2m+1+d. Complement the lower entry of each binomial individually.
    # When 2j=0 the tail is empty, and its last site for 2j>0 is d=2j-1.
    tail = 0
    for j in (1, 2):
        for d in range(2*j):
            k = 2*m+1+d
            weight = rising(4*m+4,2*j+d)*factorial(2+2*j-d)/k
            literal_tail = binomial_only(
                j,k,lambda delta,e: falling_binomial(2*m+1+delta,delta-d-e))
            # Independently use the top coefficients of P_(m+j) and Q_(m+j).
            width = m+j
            deficit = 2*j-1-d
            reverse_convolution = sum(
                (2*i-deficit)*falling_binomial(width,i)*falling_binomial(width,deficit-i)
                / ((2*width-i+1)*(2*width-i+2)) for i in range(deficit+1)
            )
            require(literal_tail == reverse_convolution, f"upper support j={j}, d={d}")
            tail += x[j]*weight*reverse_convolution
    upper = 2*m+1
    lambda_m = q(m+2)*source_scale_ratio(m+2)
    lambda_successor = q(m+3)*source_scale_ratio(m+3)
    require(x[0] == (x[1]-lambda_successor)*lambda_m, "first-order component")
    # p_(m,2m)=1/(2m+1), and w_m(2m+1)/(4m+3)!=2!/(2m+1).
    upper_flux = 6*r.at_s(upper)/upper + z.at_s(upper)
    require(upper_flux + tail == normalized_forcing(1) + (x[1]-lambda_successor)*normalized_forcing(0),
            "upper boundary")


def source_operator(n):
    return (
        -64*(2*n-1)**2*(2*n+1)*(4*n-1)*(4*n+1)*(4*n+3)*(4*n+5)*(7*n**2+14*n+6),
        -8*(n+1)*(2*n+1)*(4*n+3)*(4*n+5) *
        (364*n**5+84*n**4-1025*n**3-534*n**2+157*n+54),
        3*(n+1)*(2*n+3)*(3*n+4)*(3*n+5)*(7*n**2-1)*(n+2)**3,
    )


def forcing_denominator(n):
    # The remaining denominator of f_n after removing (n!)^4.
    return (n-1)*(n+1)**2*(2*n-1)**2*(2*n+1)**2*rising(3*n+1,3)


def verify_factorization():
    n = m+2
    forcing_ratio = (7*(n+1)**2-1)*rising(4*n+3,4)*forcing_denominator(n) / (
        (7*n**2-1)*(n+1)**4*forcing_denominator(n+1))
    a, b, c = source_operator(n)
    require(a == -c*q(n)*forcing_ratio and b == c*(q(n+1)-forcing_ratio), "source factorization")


def count_fillings(n):
    """Orders of cells using all four adjacent source comparisons."""
    predecessors = []
    for i in range(4):
        for j in range(n):
            mask = 0
            for row, col in ((i,j-1), (i-1,j), (i-1,j-1), (i-1,j+1)):
                if row >= 0 and 0 <= col < n:
                    mask |= 1 << (row*n+col)
            predecessors.append(mask)

    @cache
    def extend(used):
        if used == (1 << (4*n))-1:
            return 1
        return sum(extend(used | (1 << k)) for k, mask in enumerate(predecessors)
                   if not used & (1 << k) and mask & used == mask)

    return extend(0)


def verify_base():
    counts = {n: count_fillings(n) for n in range(1, 6)}
    require(counts == {1: 1, 2: 1, 3: 8, 4: 169, 5: 6392}, "source counts at the base")
    require(sum(a*counts[1+j] for j,a in enumerate(source_operator(1))) == 0, "n=1 recurrence")
    for n in (2, 3, 4):
        forcing = 3*(7*n*n-1)*factorial(4*n+2) / (factorial(n)**4*forcing_denominator(n))
        require(counts[n+1]+q(n)*counts[n] == forcing, f"first-order base n={n}")


if __name__ == "__main__":
    x, r, z = load_certificate()
    verify_interior(x, r, z)
    print("Verified both rational-function identities before summation")
    verify_lower(x, r, z)
    verify_upper(x, r, z)
    print("Verified lower cancellation and literal upper binomial tail")
    verify_factorization()
    verify_base()
    print("Verified the OEIS operator factorization and literal base fillings")
    print("PASS")
