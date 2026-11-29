"""Cross-check the two-winding formulas, the full determinant and literal row words."""

from fractions import Fraction
from itertools import combinations
from math import factorial, prod


ORDER = 5
ZERO = (0,)*(ORDER+1)
ONE = (1,)+(0,)*ORDER


def add(a,b):
    return tuple(i+j for i,j in zip(a,b))


def mul(a,b):
    return tuple(sum(a[i]*b[j-i] for i in range(j+1)) for j in range(ORDER+1))


def times(c,a):
    return tuple(c*v for v in a)


def shift(a,k):
    return (ZERO[:k]+a)[:ORDER+1]


def inverse(a):
    result = [Fraction(1,a[0])]
    for j in range(1,ORDER+1):
        result.append(-sum(a[i]*result[j-i] for i in range(1,j+1))/a[0])
    return tuple(result)


def square_root(a):
    assert a[0] == 1
    result = [Fraction(1)]
    for j in range(1,ORDER+1):
        result.append((a[j]-sum(result[i]*result[j-i] for i in range(1,j)))/2)
    return tuple(result)


def block(n):
    sign = (-1)**(n-1)
    cycle = 4*sign

    def f(d):
        return tuple(Fraction(cycle**(k//2),factorial(k*n+d)) if k%2==0 and k*n+d>=0 else Fraction(0)
                     for k in range(ORDER+1))

    matrix = [[f(j-i) if i and j else ZERO for i in range(n)] for j in range(n)]
    matrix[0][0] = add(f(0),times(1+sign,shift(f(n),1)))
    for i in range(1,n):
        matrix[i][0] = add(f(i),times(2,shift(f(n+i),1)))
        matrix[0][i] = times(sign,add(shift(f(n-i),1),times(2,shift(f(2*n-i),2))))
    determinant = ONE
    for j in range(n):
        pivot = matrix[j][j]
        assert pivot[0] == 1
        determinant = mul(determinant,pivot)
        reciprocal = inverse(pivot)
        for i in range(j+1,n):
            factor = times(-1,mul(matrix[i][j],reciprocal))
            for k in range(j+1,n):
                matrix[i][k] = add(matrix[i][k],mul(factor,matrix[j][k]))
    return square_root(determinant)


def vandermonde(rows):
    return Fraction(prod(y-x for x,y in combinations(rows,2)),prod(factorial(x) for x in rows))


def winding_coefficients(n,rows):
    base = vandermonde(rows)
    period = 2*n
    cycle = 4*(-1)**(n-1)

    def move(x,step):
        return Fraction(factorial(x),factorial(x+step))*prod(Fraction(x+step-y,x-y) for y in rows if x!=y)

    once = {x:move(x,period) for x in rows}
    twice = sum(move(x,2*period) for x in rows)+sum(once[x]*once[y]*
              Fraction((x-y)**2,(x-y)**2-period**2) for x,y in combinations(rows,2))
    return cycle*base*sum(once.values()),cycle**2*base*twice


def cut_form(n):
    basic = tuple(range(n-1))
    initial = Fraction(1,factorial(n))
    d1,d2 = winding_coefficients(n,basic)
    a1,a2 = winding_coefficients(n,tuple(range(1,n+1)))
    b1,b2 = winding_coefficients(n,basic+(2*n-1,))
    h1 = initial
    h2 = (d1+h1**2)/2
    h3 = (a1+b1-2*h1*h2)/2
    h4 = (d2+2*h1*h3-h2**2)/2
    h5 = (a2+b2-2*h1*h4-2*h2*h3)/2
    return (Fraction(1),h1,h2,h3,h4,h5)


def row_words(n,rows):
    states = {(0,)*rows: 1}
    for _ in range(n*rows):
        dest = {}
        for point,count in states.items():
            for r,v in enumerate(point):
                u = v+1
                if u>n or (r and point[r-1]<min(n,u+1)):
                    continue
                after = point[:r]+(u,)+point[r+1:]
                dest[after] = dest.get(after,0)+count
        states = dest
    return states[(n,)*rows]


if __name__ == "__main__":
    for n in range(2,21):
        values = cut_form(n)
        assert values == block(n)
        counts = tuple(values[k]*factorial(k*n) for k in range(1,6))
        assert counts == tuple(row_words(n,k) for k in range(1,6))
        if n <= 8:
            print(f"Width {n}, one to five rows:",tuple(map(int,counts)))
    print("The two-winding formula, full determinant and literal paths agree through width 20.")
    print("PASS")
