"""Independently verify certificates via bounded-degree polynomial interpolation."""
import json
from fractions import Fraction as F
from itertools import product
from math import comb
from pathlib import Path
from time import process_time


def value(table, a, b):
    return sum(c*a**i*b**j for (i, j), c in table)


def check_bivariate(tables):
    degrees = {"induction": (8, 8), "quartic": (7, 8), "first": (6, 6), "second": (5, 4)}
    for name, table in tables.items():
        assert len({tuple(pair) for pair, _ in table}) == len(table)
        assert all(type(c) is int and c > 0 for _, c in table)
        # Induction is multiplied by d+1, the sole extra factor in k.
        assert all(0 <= i <= degrees[name][0] - (name == "induction")
                   and 0 <= j <= degrees[name][1] for (i,j), _ in table)
    checked = 0
    for k, w in product(range(9), repeat=2):
        d, u = k+3, w+1
        den = 2*(d-1)*u
        x = F(d*u*u+d-2, den)
        b = F((2*d-1)*u*u-1, den)
        t = ((2*d+1)*x-d/b)/(d+1)
        f = (d+1)*(d-1)*t*t - 2*((d+1)**2-3*(d+1)+1)*x*t + d*d-(2*d+1)*x*x
        m = b*den
        actual = f*(den*(d+1)*m)**2
        expected = 4*(2*d-1)*(d-1)**3*(d+1)*d*d*u*u*(u*u-1)**2
        assert actual == expected == (d+1)*value(tables["induction"], k, w)
        # Derivative numerators are evaluated from the expanded quartic, at rational x and b.
        a4 = (2*d+1)*(d+1)**2
        a2 = -(2*d-1)*((2*d+1)*x)**2 - 2*(d+1)**2
        a1 = 2*(2*d-1)*(2*d+1)*x*d
        a0 = -(2*d-1)*d*d
        assert (a4*b**4+a2*b*b+a1*b+a0)*den**4 == value(tables["quartic"], k, w)
        assert (4*a4*b**3+2*a2*b+a1)*den**3 == value(tables["first"], k, w)
        assert (12*a4*b*b+2*a2)*den**2 == value(tables["second"], k, w)
        checked += 4
    return checked


def check_density(max_degree):
    comparisons = 0
    for t in (F(1,19), F(2,7), F(5,6), F(1), F(7,6), F(4), F(17)):
        s = t*t
        if t != 1:
            x = (1+s)/(1-s)
            p0, p1 = F(1), x
        for n in range(1, max_degree+1):
            weights = [F(comb(n,j)**2)*s**j for j in range(n+1)]
            mass = sum(weights)
            mean = sum(j*a for j,a in enumerate(weights))/mass
            second = sum(j*j*a for j,a in enumerate(weights))/mass
            result = 4*(second-mean*mean)/s
            if t == 1:
                assert result == F(n*n, 2*n-1)
            else:
                assert result == 4*n*n/(1-s)**2-n*n*(x-p0/p1)**2/s
                p2 = ((2*n+1)*x*p1-n*p0)/(n+1)
                if t < 1:
                    delta0, delta1 = p1*p1-p0*p0, p2*p2-p1*p1
                    h1 = n*n*(p1*p1+p0*p0-2*x*p0*p1)
                    h2 = (n+1)**2*(p2*p2+p1*p1-2*x*p1*p2)
                    w0 = h1*delta0+(2*n-1)*(x*x-1)*p0*p0*p1*p1
                    w1 = h2*delta1+(2*n+1)*(x*x-1)*p1*p1*p2*p2
                    quartic = (2*n+1)*p1**4-p0*p0*((2*n-1)*p2*p2+2*p1*p1)
                    assert w1 == h1*p2*p2-h2*p1*p1
                    assert w1/delta1-w0/delta0 == (x*x-1)*p1*p1*quartic/(delta0*delta1)
                p0, p1 = p1, p2
            comparisons += 1
    return comparisons


def main():
    data = json.loads(Path("data/certificates.json").read_text())
    start = process_time()
    count = check_bivariate(data["certificates"])
    print(f"Polynomial identities: {count} exact evaluations, {process_time()-start:.4f} s CPU")
    for degree in (8, 16, 32, 64):
        start = process_time()
        count = check_density(degree)
        print(f"Degree <= {degree:2}: {count:3} exact density comparisons, {process_time()-start:.4f} s CPU")


if __name__ == "__main__":
    main()
