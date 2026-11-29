"""Reduce the printed inner sum to Sun's three-row recurrence and test the mixed step."""

from fractions import Fraction
from math import factorial, prod
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).parent
SOURCE = run_path(str(HERE / "check_source_factorization.py"))
WINDING = run_path(str(HERE / "check_winding_formula.py"))
N = (126,1791,7385,-463,-58923,-126792,-131892,-107088,-55376,-12608)


def sun(n):
    """Sun's forcing after division by the three-part multinomial."""
    return Fraction(7*n+1,2*(n+1)**2*(2*n-1)*(2*n+1))


def correction(n):
    poly = SOURCE["polynomial"]
    return Fraction(poly(N,n),54*(n+1)**2*(2*n-1)*(2*n+1)*poly(SOURCE["U"],n))


def ratio(n,k):
    return Fraction(prod(range(k*n+1,k*n+k+1)),(n+1)**k)


def multinomial(n,k):
    return Fraction(factorial(k*n),factorial(n)**k)


def winding_only(n):
    basic = tuple(range(n-1))
    d2 = WINDING["winding_coefficients"](n,basic)[1]
    a2 = WINDING["winding_coefficients"](n,tuple(range(1,n+1)))[1]
    b2 = WINDING["winding_coefficients"](n,basic+(2*n-1,))[1]
    return (a2+b2-d2/factorial(n))*Fraction(factorial(n)**5,2)


if __name__ == "__main__":
    # After clearing the product (n+1)^2(n+2)^2(2n-1)(2n+1)(2n+3)P(n)P(n+1),
    # the reduction identity has degree at most 20 on both sides.
    for n in range(1,22):
        assert SOURCE["v"](n) == -Fraction(2,27)*sun(n)-ratio(n,3)*correction(n+1)-correction(n)
    assert correction(1) == -Fraction(1,81)
    print("21 evaluations certify the degree-20 identity for the inner summand.")

    a3 = {1:1}
    a5 = {1:1}
    for n in range(2,32):
        coeff = WINDING["cut_form"](n)
        a3[n],a5[n] = (coeff[k]*factorial(k*n) for k in (3,5))
    inner = Fraction(0)
    for n in range(1,31):
        chi = (-1)**n*multinomial(n,3)
        assert a3[n]+a3[n+1] == sun(n)*multinomial(n,3)
        assert inner == chi*correction(n)+Fraction(2,27)*(-1)**n*a3[n]
        inner += chi*SOURCE["v"](n)
        normalized = -SOURCE["u"](n)*(a3[n]/multinomial(n,3)/2+Fraction(27,4)*correction(n))
        assert a5[n+1]-a5[n] == normalized*multinomial(n,5)
        if n <= 5:
            print(f"n={n}: three-row count {a3[n]}, mixed step {a5[n+1]-a5[n]}")
    print("Mixed first-order formula matches the actual winding counts through base width 30.")

    s = {n:winding_only(n) for n in range(2,32)}
    for n in range(2,31):
        t3,t5 = ratio(n,3),ratio(n,5)
        d, future_d = Fraction(4*n-1,4*n-2),Fraction(4*n+3,4*n+2)
        k, future_k = Fraction(1,8*(2*n-1)**2),Fraction(1,8*(2*n+1)**2)
        u = SOURCE["u"](n)
        expected = -(d+t5*future_d/t3+u/2)*a3[n]/multinomial(n,3)
        expected += t5*future_d/t3*sun(n)-t5*future_k+k-Fraction(27,4)*u*correction(n)
        assert t5*s[n+1]-s[n] == expected
    print("The normalized two-index winding combination obeys the corresponding step through base width 30.")
    print("PASS")
