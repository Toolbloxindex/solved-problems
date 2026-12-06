#!/usr/bin/env python3
"""Evaluate the marked 7_7 Gaussian state sums and compare independent inputs."""

import argparse
from fractions import Fraction
import json
from pathlib import Path

from exact77 import evaluate_jones


def pochhammers(u, length, reduce=lambda x: x):
    values = [1]
    power = u
    for _ in range(length):
        values.append(reduce(values[-1] * (1 - power)))
        power = reduce(power * u)
    return values


def exact_jones(color, u):
    """Use the polynomial quotient S_i*S_k/S_j at X=u^color+u^-color."""
    fac = pochhammers(u, color - 1)
    gaussian = [[Fraction(fac[i], fac[j] * fac[i-j]) for j in range(i+1)]
                for i in range(color)]
    x = u**color + u**(-color)
    s = [Fraction(1)]
    for i in range(1, color):
        s.append(s[-1] * (x - u**i - u**(-i)))
    return sum((-1)**j * u**(j*(j-1)//2 - j*(i+k)) * gaussian[i][j] *
               gaussian[k][j] * s[i] * s[k] / s[j]
               for i in range(color) for k in range(color)
               for j in range(min(i, k)+1))


def cyclotomic(h, powers, fac, reciprocal, reduce=lambda x: x):
    """Evaluate C(h) from its triple q-hypergeometric formula."""
    total = 0
    for i in range(h+1):
        for k in range(h-i, h+1):
            prefactor = reduce(fac[i] * fac[k] * fac[i+k+1] *
                               reciprocal[h-i] * reciprocal[h-k])
            for j in range(i+k-h+1):
                c = i+k-h-j
                exponent = j*(j-1)//2 - j*(i+k) - (h+1)*c
                term = reduce(powers[exponent] * reciprocal[j]**2 *
                              reciprocal[c] * reciprocal[h+j+1])
                total = reduce(total + (-1)**j * prefactor * term)
    return total


def exact_cyclotomic(maximum, bits):
    """Use Gaussian polynomials and interval products at an integer radix."""
    gaussian = [[1]]
    for i in range(1, maximum+1):
        previous = gaussian[-1]
        interior = [previous[j-1] + (previous[j] << (bits*j)) for j in range(1, i)]
        gaussian.append([1]+interior+[1])
    intervals = []
    for start in range(2*maximum+2):
        values = [1]
        for k in range(start+1, 2*maximum+2):
            prev = values[-1]
            values.append(prev - (prev << (bits*k)))
        intervals.append(values)
    results = []
    for h in range(maximum+1):
        offset = 2*h*h+h
        total = 0
        for i in range(h+1):
            for k in range(h-i, h+1):
                d = h-i
                for j in range(i+k-h+1):
                    c = i+k-h-j
                    exponent = j*(j-1)//2 - j*(i+k) - (h+1)*c
                    value = gaussian[i][j]*gaussian[k][j]*gaussian[k-j][d]
                    value *= intervals[h-k][c]*intervals[h+j+1][c]
                    total += (-1)**j * (value << (bits*(offset+exponent)))
        results.append((total, offset))
    return results


def single_sum(h, u, reduce=lambda x: x, inverse=Fraction(1).__truediv__):
    """Evaluate the one-dimensional big q-Laguerre and Gaussian convolution form."""
    v = reduce(u**h)
    u_v = reduce(u*v)
    b = reduce(u*u_v)
    powers = [reduce(u**i) for i in range(2*h+3)]
    inverse_uv = inverse(u_v)
    scale = 1
    e_previous, e_current = 0, 1
    total = 0
    for p in range(h+1):
        # W_{s,p}=[z^s](z;u)_{p+1}^{-2}.
        w_previous, w_current = 0, 1
        for s in range(1, h-p+1):
            value = (2*powers[p+s]-2)*w_current + (1-powers[2*p+s])*w_previous
            w_previous, w_current = w_current, reduce(value*inverse(reduce(powers[s]-1)))
        total = reduce(total + scale*e_current*w_current)
        x = powers[p]
        e_next = x*(-u-2*b+b*(u+1)*x)*e_current + b*x*(1-x)**2*(1-u_v*x)*e_previous
        e_previous, e_current = e_current, reduce(e_next)
        scale = reduce(scale*inverse_uv)
    return total


def check_exact(terms, windows):
    maximum = windows + 5
    height = sum(abs(c) for row in terms for _, _, c in row)
    height *= (maximum+1)**3 * 2**(5*maximum)
    bits = height.bit_length() + 1
    values = exact_cyclotomic(maximum, bits)
    for h in range(windows):
        common = max(values[h+j][1] + d + (h+1)*e
                     for j, row in enumerate(terms) for d, e, _ in row)
        residual = sum((c * values[h+j][0]) <<
                       (bits*(common-values[h+j][1]-d-(h+1)*e))
                       for j, row in enumerate(terms) for d, e, c in row)
        assert residual == 0, h
    for n in range(1, 8):
        for t in (Fraction(2), Fraction(1, 2)):
            u = t**4
            assert exact_jones(n, u) == evaluate_jones(n, t), (n, t)
    small_c = [Fraction(total, 1 << (4*offset))
               for total, offset in exact_cyclotomic(6, 4)]
    u = Fraction(16)
    for h, value in enumerate(small_c):
        assert single_sum(h, u) == value, h
    for n in range(1, 8):
        x = u**n + u**(-n)
        product = Fraction(1)
        jones = Fraction(0)
        for k in range(n):
            jones += small_c[k] * product
            product *= x - u**(k+1) - u**(-k-1)
        assert jones == exact_jones(n, u), n
    print(f"Factorial recoupling checked exactly through color 7 at t=2 and 1/2.\n"
          f"{windows} cyclotomic residuals certified over Z[u^±1] at radix 2^{bits}.",
          flush=True)


def check_modular(terms, jones_path):
    prime = 65537
    inv = lambda x: pow(x, -1, prime)
    reduce = lambda x: x % prime
    for t in (3, 27):
        actual = [int(x) for x in (jones_path / f"jones-{t}").read_text().splitlines()]
        maximum = len(actual)-1
        u = pow(t, 4, prime)
        fac = pochhammers(u, 2*maximum+1, reduce)
        reciprocal = [inv(value) for value in fac]
        powers = [pow(u, i, prime) for i in range(prime-1)]
        class Powers:
            def __getitem__(self, exponent):
                return powers[exponent % (prime-1)]
        coeffs = [cyclotomic(h, Powers(), fac, reciprocal, reduce) for h in range(maximum+1)]
        for h, expected in enumerate(coeffs):
            assert single_sum(h, u, reduce, inv) == expected, (t, h)
        for n, expected in enumerate(actual, 1):
            x = powers[n] + powers[-n]
            jones = 0
            prod = 1
            for k in range(n):
                jones = reduce(jones + coeffs[k] * prod)
                prod = reduce(prod * (x - powers[k+1] - powers[-k-1]))
            assert jones == expected, (t, n)
        for h in range(maximum-5):
            assert reduce(sum(c * Powers()[-d-(h+1)*e] * coeffs[h+j]
                              for j, row in enumerate(terms) for d, e, c in row)) == 0, (t, h)
        print(f"t={t} mod {prime}: {len(actual)} direct recoupling comparisons and "
              f"{len(coeffs)} one-sum comparisons and {maximum-5} cyclotomic windows passed.",
              flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--windows", type=int, default=20)
    parser.add_argument("--jones-path", type=Path)
    args = parser.parse_args()
    terms = json.loads(Path("data/stage3-habiro77.json").read_text())["coefficients_by_shift"]
    check_exact(terms, args.windows)
    if args.jones_path:
        check_modular(terms, args.jones_path)


if __name__ == "__main__":
    main()
