"""Small exact rings for the winding certificate. The only divisions are by
nonzero scalars and products of affine factors."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import zip_longest
from math import prod


def trim(coefficients):
    coefficients = list(coefficients)
    while coefficients and not coefficients[-1]:
        coefficients.pop()
    return tuple(coefficients)


def add(left, right):
    return trim(a + b for a, b in zip_longest(left, right, fillvalue=0))


def multiply(left, right):
    if not left or not right:
        return ()
    coefficients = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            coefficients[i+j] += a*b
    return trim(coefficients)


def evaluate(poly, a):
    result = 0
    for coefficient in reversed(poly):
        result = result*a + coefficient
    return result


def divide_linear(poly, a):
    """Polynomial quotient and remainder on division by (variable - a)."""
    if not poly:
        return (), 0
    state = poly[-1]
    quotient = []
    for coefficient in reversed(poly[:-1]):
        quotient.append(state)
        state = coefficient + a*state
    return trim(reversed(quotient)), state


@cache
def linear_product(roots):
    result = (1,)
    for a in roots:
        result = multiply(result, (-a, 1))
    return result


class FactoredRational:
    """Numerator polynomial over the coefficient field, monic denominator."""

    def __init__(self, numerator, poles=()):
        poles = tuple(poles)
        self.record_poles(poles)
        numerator = trim(self.coefficient(c) for c in numerator)
        if not numerator:
            self.numerator, self.poles = (), ()
            return
        remaining = []
        for a in poles:
            quotient, remainder = divide_linear(numerator, a)
            if remainder:
                remaining.append(a)
            else:
                numerator = quotient
        self.numerator, self.poles = numerator, tuple(remaining)

    @staticmethod
    def record_poles(_poles):
        pass

    @classmethod
    def coerce(cls, value):
        return value if isinstance(value, cls) else cls((cls.coefficient(value),))

    def __bool__(self):
        return bool(self.numerator)

    def __hash__(self):
        return hash((self.numerator, frozenset(Counter(self.poles).items())))

    def __eq__(self, other):
        if not self.accepts(other):
            return NotImplemented
        other = self.coerce(other)
        return (self.numerator == other.numerator
                and Counter(self.poles) == Counter(other.poles))

    def __neg__(self):
        return type(self)((-a for a in self.numerator), self.poles)

    def __add__(self, other):
        if not self.accepts(other):
            return NotImplemented
        other = self.coerce(other)
        if not self or not other:
            return other if not self else self
        p, q = Counter(self.poles), Counter(other.poles)
        left = multiply(self.numerator, linear_product(tuple((q-p).elements())))
        right = multiply(other.numerator, linear_product(tuple((p-q).elements())))
        return type(self)(add(left,right), (p|q).elements())

    __radd__ = __add__

    def __sub__(self, other):
        if not self.accepts(other):
            return NotImplemented
        return self + -self.coerce(other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if not self.accepts(other):
            return NotImplemented
        other = self.coerce(other)
        return type(self)(multiply(self.numerator, other.numerator), self.poles+other.poles)

    __rmul__ = __mul__

    def __truediv__(self, other):
        if not self.accepts(other):
            return NotImplemented
        other = self.coerce(other)
        if not other:
            raise ZeroDivisionError("zero rational function")
        if len(other.numerator) > 2:
            raise ValueError("nonlinear divisor")
        poles = self.poles
        leading = other.numerator[-1]
        if len(other.numerator) == 2:
            poles += (-other.numerator[0] / leading,)
        scaled = (coefficient/leading for coefficient in self.numerator)
        return type(self)(multiply(tuple(scaled), linear_product(other.poles)), poles)

    def __rtruediv__(self, other):
        return self.coerce(other) / self

    def __pow__(self, j):
        if j < 0:
            return (1/self)**(-j)
        return prod((self for _ in range(j)), start=self.coerce(1))

    def __repr__(self):
        return f"{type(self).__name__}({self.numerator!r}, {self.poles!r})"

    def at(self, value):
        value = self.coefficient(value)
        result = self.coefficient(evaluate(self.numerator, value))
        for pole in self.poles:
            result /= value-pole
        return result

    def shift(self, offset):
        offset = self.coefficient(offset)
        variable = type(self)((offset, self.coefficient(1)))
        return type(self)(evaluate(self.numerator, variable).numerator,
                          (a-offset for a in self.poles))


class Width(FactoredRational):
    coefficient = staticmethod(Fraction)
    denominator_roots = set()

    @classmethod
    def record_poles(cls, poles):
        cls.denominator_roots.update(poles)

    @classmethod
    def accepts(cls, value):
        return isinstance(value, (int,Fraction,cls))

    def affine(self):
        if self.poles or len(self.numerator) > 2:
            raise ValueError("expected affine function of the width")
        intercept, slope = (self.numerator + (0,0))[:2]
        return slope, intercept


class Index(FactoredRational):
    coefficient = staticmethod(Width.coerce)

    @classmethod
    def accepts(cls, value):
        return Width.accepts(value) or isinstance(value,cls)

    @cache
    def partial_fractions(self):
        if len(set(self.poles)) != len(self.poles):
            raise ValueError(f"unexpected repeated pole: {self!r}")
        polynomial = self.numerator
        residues = {}
        for a in self.poles:
            polynomial, _ = divide_linear(polynomial, a)
            residue = evaluate(self.numerator,a)
            for b in self.poles:
                if b != a:
                    residue /= a-b
            residues[a] = residue
        # Replay the decomposition by exact coefficient comparison.
        reconstructed = Index(polynomial) + sum(v/(x-a) for a,v in residues.items())
        if reconstructed != self:
            raise ValueError("partial fractions failed")
        return polynomial, residues


class Formal:
    """Sparse polynomial in named moment variables over Q(width)."""

    def __init__(self, terms):
        self.terms = {m:Width.coerce(c) for m,c in terms.items() if c}

    @staticmethod
    def coerce(value):
        return value if isinstance(value,Formal) else Formal({():value})

    @staticmethod
    def variable(name):
        return Formal({(name,):1})

    def __add__(self, other):
        terms = self.terms.copy()
        for monomial, coefficient in self.coerce(other).terms.items():
            terms[monomial] = terms.get(monomial,0) + coefficient
        return Formal(terms)

    __radd__ = __add__

    def __neg__(self):
        return Formal({m:-a for m,a in self.terms.items()})

    def __sub__(self, other):
        return self + -self.coerce(other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        terms = {}
        for m,a in self.terms.items():
            for p,b in self.coerce(other).terms.items():
                key = tuple(sorted(m+p))
                terms[key] = terms.get(key,0) + a*b
        return Formal(terms)

    __rmul__ = __mul__

    def __truediv__(self, other):
        return self * (1/Width.coerce(other))

    def __pow__(self, j):
        return prod((self for _ in range(j)), start=Formal.coerce(1))

    def __repr__(self):
        return f"Formal({self.terms!r})"

    def __eq__(self, other):
        return self.terms == self.coerce(other).terms


n = Width((Fraction(0),Fraction(1)))
x = Index((Width.coerce(0),Width.coerce(1)))
