"""Small closed dyadic intervals, with endpoints stored in units of 2^(-288)."""
from fractions import Fraction as F
from math import isqrt, factorial

S = 1 << 288
assert S < 161*5**161
assert 3*S < factorial(69)
assert S*2**98 < factorial(98)
assert 4*8**131*S < factorial(131)
assert 9*81**311*S < 2**311*factorial(311)


class I:
    __slots__ = ("l", "h")

    def __init__(self, lo, hi):
        assert lo <= hi
        self.l, self.h = lo, hi

    def __add__(x, y):
        y = num(y)
        return I(x.l+y.l, x.h+y.h)

    __radd__ = __add__

    def __neg__(x):
        return I(-x.h, -x.l)

    def __sub__(x, y):
        return x + (-y)

    def __rsub__(x, y):
        return y + (-x)

    def __mul__(x, y):
        if type(y) is int:
            return I(x.l*y, x.h*y) if y >= 0 else I(x.h*y, x.l*y)
        y = num(y)
        a,b,c,d = x.l*y.l, x.l*y.h, x.h*y.l, x.h*y.h
        return I(min(a,b,c,d)//S, -(-max(a,b,c,d)//S))

    __rmul__ = __mul__

    def __truediv__(x, y):
        if type(y) is int and y > 0:
            return I(x.l//y, -(-x.h//y))
        y = num(y)
        assert y.l*y.h > 0
        return x * I(S*S//y.h, -(-S*S//y.l))

    def __rtruediv__(x, y):
        return num(y)/x

    def __pow__(x, n):
        assert type(n) is int and n >= 0
        if n == 0:
            return num(1)
        if n == 1:
            return x
        z = (x*x)**(n//2)
        return z*x if n%2 else z

    def mag(x):
        return max(x.h, -x.l)

    def root(x):
        assert x.l >= 0
        return I(isqrt(x.l*S), isqrt(x.h*S)+1)

    def scaled(x, scale):
        t = ((x.l+x.h)*scale+S)//(2*S)
        assert max(t*S-x.l*scale,x.h*scale-t*S) <= S
        return t


def num(x, den=1):
    if type(x) is I:
        assert den == 1
        return x
    if type(x) is F:
        x, den = x.numerator, x.denominator*den
    assert type(x) is int and den > 0
    return I(x*S//den, -(-x*S//den))


def atan_inv(n):
    v = sum(num((-1)**k, (2*k+1)*n**(2*k+1)) for k in range(80))
    return v+I(0,1)


PI = 16*atan_inv(5)-4*atan_inv(239)
SIG = (2/PI).root()


def exp(x):
    x = num(x)
    assert x.mag() <= 48*S
    x = x/64
    y = num(1)
    for k in range(68,0,-1):
        y = 1+x*y/k
    return (y+I(-1,1))**64


def cos(x):
    assert x.mag() <= 2*S
    v = num(1)
    for k in range(48,0,-1):
        v = 1-v*(x*x)/(2*k*(2*k-1))
    return v+I(-1,1)


def gauss(x):
    """Integral of exp(-t^2/2) from zero to x."""
    assert x.mag() <= 9*S
    u = -(x*x)/2
    v = num(0)
    n = 310 if x.mag() > 4*S else 130
    for k in range(n,-1,-1):
        v = num(1,2*k+1) + u*v/(k+1)
    return x*v+I(-1,1)
