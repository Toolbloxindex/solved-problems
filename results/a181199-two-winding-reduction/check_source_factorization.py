"""Check the paper's nested sum against the exact OEIS operator."""

from fractions import Fraction
from functools import cache
import json
from math import comb, factorial, prod
from pathlib import Path
from runpy import run_path
import sys


# Coefficients ascend in degree. These two polynomials occur in Conjecture 19.
U = (-90,-939,-1522,7383,23832,11208,-14496,9888,25216)
V = (927360,13865604,62751860,36004789,-524330624,-1671661480,
     -1894061166,-24192441,2032587274,2047036856,860969696,137855872)
SHIFTED_U = (60480,353502,971955,1683047,1973632,1543976,760768,211616,25216)


def polynomial(coefficients,n):
    result = 0
    for c in reversed(coefficients):
        result = n*result+c
    return result


def translate_one(coefficients):
    return tuple(sum(coefficients[j]*comb(j,i) for j in range(i,len(coefficients)))
                 for i in range(len(coefficients)))


def printed_u(n):
    return Fraction(8*polynomial(U,n),(2*n-1)*(4*n-1)*prod(range(3*n+1,3*n+4))*prod(range(4*n+1,4*n+5)))


def ordinary_power_u(n):
    return Fraction(8*polynomial(U,n),(2*n-1)*(4*n-1)*(3*n+1)**3*(4*n+1)**4)


def v(n):
    original = polynomial(U,n)
    shifted = polynomial(U,n+1)
    return Fraction((3*n+1)*(3*n+2)*(4*n+3)*polynomial(V,n),
                    (n+1)**2*(n+2)**2*(2*n-1)*(2*n+1)*(2*n+3)*original*shifted)


def u(n):
    return Fraction(polynomial(U,n),3*(n+1)**2*(2*n-1)*(2*n+1)*(3*n+1)*(3*n+2)*
                    (4*n-1)*(4*n+1)*(4*n+3))


def next_u_ratio(n):
    return -u(n+1)/u(n)*Fraction(prod(range(5*n+1,5*n+6)),
                                  prod(range(3*n+1,3*n+4))*(n+1)**2)


def next_v_ratio(n):
    return -v(n+1)/v(n)*Fraction(prod(range(3*n+1,3*n+4)),(n+1)**3)


def exact_factorization(operator):
    assert all(c > 0 for p in (U,V) for c in translate_one(p))
    assert SHIFTED_U == translate_one(U)
    # The numerator and denominator degree bounds for the two ratios are 22 and 40.
    # After using the common denominator of both U ratios and one V ratio,
    # each cross-multiplied polynomial has degree at most 24+22+22+40=108.
    for n in range(1,110):
        assert printed_u(n) == u(n)
        r = next_u_ratio(n)
        r_next = next_u_ratio(n+1)
        b = r_next*next_v_ratio(n)
        a0,a1,a2,a3 = operator(n)
        assert a3 == (3*(n+2)**2*(2*n+3)*(2*n+5)**2*(3*n+7)*(3*n+8)*
                      (4*n+9)*(4*n+11)*(n+3)**4*polynomial(V,n))
        assert a0+a1+a2+a3 == 0, n
        assert (a0,a1,a2) == (-a3*b*r, a3*(r_next+b*(1+r)), -a3*(1+r_next+b)), n


def literal_sums(terms):
    nested = Fraction(0)
    value = Fraction(1)
    for n in range(1,101):
        assert value == terms[n], n
        value -= Fraction(27,4)*(-1)**n*u(n)*Fraction(factorial(5*n),factorial(3*n)*factorial(n)**2)*nested
        nested += (-1)**n*v(n)*Fraction(factorial(3*n),factorial(n)**3)


def literal_width_three():
    n = 3
    predecessors = []
    for i in range(5):
        for j in range(n):
            predecessors.append(sum(1 << (a*n+b) for a,b in
                                    ((i,j-1),(i-1,j),(i-1,j-1),(i-1,j+1))
                                    if 0 <= a < 5 and 0 <= b < n))

    @cache
    def count(used):
        if used == (1 << (5*n))-1:
            return 1
        return sum(count(used | (1 << cell)) for cell,required in enumerate(predecessors)
                   if not (used >> cell & 1) and required & used == required)

    return count(0)


if __name__ == "__main__":
    table = json.loads(Path(__file__).with_name("operator.json").read_text())
    assert len(table) == 4 and all(len(row) == 25 for row in table)
    assert all(type(c) is int for row in table for c in row)

    def operator(n):
        return tuple(polynomial(row,n) for row in table)

    exact_factorization(operator)
    print("109 exact evaluations certify the cross-multiplied polynomial factorization of the source sum.")
    assert printed_u(2) == Fraction(152,315) and v(1) == Fraction(5,8208)
    assert 1+Fraction(27,4)*1260*6*ordinary_power_u(2)*v(1) == Fraction(18041,441)
    assert 1+Fraction(27,4)*1260*6*printed_u(2)*v(1) == literal_width_three() == 16
    print("At width 3 the source gives 16. The ordinary-power transcription gives 18041/441.")
    if len(sys.argv) != 1:
        assert len(sys.argv) == 4
        helpers = run_path(str(Path(__file__).with_name("check_grouped.py")))
        source = helpers["source_operator"](*sys.argv[1:3])
        assert all(operator(n) == helpers["evaluate"](source,n) for n in range(25))
        data = dict((int(row[0]),int(row[1])) for line in Path(sys.argv[3]).read_text().splitlines()
                    if (row := line.split()) and row[0].isdigit())
        literal_sums(data)
        print("The table equals the source operator. Conjecture 19 matches widths 1..100 in the b-file.")
    print("PASS")
