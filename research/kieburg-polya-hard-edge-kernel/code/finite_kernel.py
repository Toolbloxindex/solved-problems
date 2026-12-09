#!/usr/bin/env python3
"""Finite Ginibre congruence kernels from exact moments and numerical integrals."""

import argparse
import csv
from fractions import Fraction as Q
from math import comb, factorial, pi, sqrt
import sys
import time

import numpy as np


def moments(model, n):
    result = []
    for k in range(2*n):
        if model == 'laguerre':
            value = sum(Q((-1)**(k-j)*comb(k, j)*factorial(j), n**j)
                        for j in range(k+1))
        elif k % 2:
            value = Q(0)
        elif model == 'jacobi':
            value = Q(1, 2**k*(k+1))
        else:
            j = k//2
            ell = n-j-1
            value = Q(factorial(2*j)*factorial(2*ell),
                      4**(j+ell)*factorial(j)*factorial(ell)*factorial(n-1))
        result.append(value)
    return result


def orthogonal_basis(moment, n):
    def inner(poly, shift=0):
        return sum(a*b*moment[i+j+shift] for i, a in enumerate(poly)
                   for j, b in enumerate(poly))

    basis = []
    previous, current = [], [Q(1)]
    prior_norm = Q(1)
    for k in range(n):
        norm = inner(current)
        assert norm > 0
        basis.append((current, norm))
        if k+1 < n:
            alpha = inner(current, 1)/norm
            beta = norm/prior_norm
            following = [Q(0), *current]
            for i, c in enumerate(current):
                following[i] -= alpha*c
            for i, c in enumerate(previous):
                following[i] -= beta*c
            previous, current = current, following
            prior_norm = norm
    return basis


def polynomial(coefficients, argument):
    return np.polynomial.polynomial.polyval(argument, [float(c) for c in coefficients])


def finite_kernel(model, n, basis, a, b, order):
    nodes, weights = np.polynomial.legendre.leggauss(order)
    breaks = np.array([0, .0001, .001, .01, .05, .2, .5, .8, .96, .999, 1])
    midpoint = (breaks[:-1]+breaks[1:])/2
    halfwidth = np.diff(breaks)/2
    v = midpoint[:, None] + halfwidth[:, None]*nodes
    weights = halfwidth[:, None]*weights
    sign = np.sign(b)
    if model == 'jacobi':
        u = sign*v/2
        factor = .5
    elif model == 'laguerre' and b < 0:
        u = -v
        factor = n*np.exp(-n*(u+1))
    else:
        u = sign*v/(1-v)
        density = n*np.exp(-n*(u+1)) if model == 'laguerre' else np.exp(-n*np.log1p(u*u))/pi
        factor = density/(1-v)**2
    density_factor = weights*factor*np.exp(-abs(b)/(n*abs(u)))/(n*abs(u))
    total = 0.0
    for p, norm in basis:
        transformed = [c/factorial(j) for j, c in enumerate(p)]
        total += polynomial(transformed, a/n)*np.sum(polynomial(p, u)*density_factor)/float(norm)
    return total


def bessel_series(z):
    """Return I_0(2 sqrt(z)), K_0(2 sqrt(z)) on the principal branch."""
    term = np.ones_like(z, dtype=complex)
    first = term.copy()
    second = np.zeros_like(term)
    harmonic = 0.0
    for k in range(1, 41):
        term *= z/(k*k)
        first += term
        harmonic += 1/k
        second += harmonic*term
    return first, second - (.5*np.log(np.asarray(z, dtype=complex))+np.euler_gamma)*first


def limiting_density(y, real, imag, order=256):
    nodes, weights = np.polynomial.legendre.leggauss(order)
    s = (1+nodes)/2
    total = 0.0
    if -real*y > 0:
        # I_0(2 sqrt(-u)) = J_0(2 sqrt(u)).
        first, _ = bessel_series(-abs(real*y)*s)
        total += abs(real)*np.dot(weights/2, first.real**2)
    if imag:
        first, second = bessel_series(y*(real+1j*imag*s*s))
        total += 2*imag/pi*np.dot(weights/2, 2*s*(first*second).real)
    return total


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('sizes', nargs='+', type=int)
    args = cli.parse_args()
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(['model', 'n', 'a', 'b', 'kernel_96', 'kernel_192', 'eq130_diagonal', 'cpu_seconds'])
    greens = {'laguerre': (.5, sqrt(3)/2), 'jacobi': (0., 2.), 'cauchy': (0., 1.)}
    for model, (real, imag) in greens.items():
        limits = {y: limiting_density(y, real, imag) for y in (-1, 1)}
        for n in args.sizes:
            start = time.process_time()
            basis = orthogonal_basis(moments(model, n), n)
            for a, b in [(-1, -1), (1, 1), (-1, 1), (1, -1)]:
                low = finite_kernel(model, n, basis, a, b, 96)
                high = finite_kernel(model, n, basis, a, b, 192)
                writer.writerow([model, n, a, b, low, high, limits[b] if a == b else '',
                                 time.process_time()-start])
    print('Independent quadrature of Eq. (82) at x=0: '
          f'{2*limiting_density(1, 0, .5):.12f}', file=sys.stderr)
    print('Independent quadrature of Eq. (79) at x=0: '
          f'{limiting_density(1, 0, 1):.12f}', file=sys.stderr)


if __name__ == '__main__':
    main()
