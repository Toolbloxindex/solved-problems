"""Exact ranks for products of linear forms over prime fields."""
from functools import cache
from itertools import combinations
from math import factorial


@cache
def monomials(n, degree):
    if n == 1:
        return ((degree,),)
    return tuple(
        (first, *rest)
        for first in range(degree + 1)
        for rest in monomials(n - 1, degree - first)
    )


def multiply(factors, prime):
    polynomial = {(0,) * len(factors[0]): 1}
    for factor in factors:
        product = {}
        for exponents, coefficient in polynomial.items():
            for j, scalar in enumerate(factor):
                if scalar:
                    new = list(exponents)
                    new[j] += 1
                    key = tuple(new)
                    product[key] = (product.get(key, 0) + coefficient * scalar) % prime
        polynomial = product
    return polynomial


def matrix(polynomial, n, left, right, prime):
    weighted = {}
    for exponent, coefficient in polynomial.items():
        for power in exponent:
            coefficient = coefficient * factorial(power) % prime
        weighted[exponent] = coefficient
    return [
        [weighted.get(tuple(x + y for x, y in zip(a, b)), 0)
         for b in monomials(n, right)]
        for a in monomials(n, left)
    ]


def eliminate(rows, prime):
    """Return rank, and determinant for a square matrix (otherwise None)."""
    height, width = len(rows), len(rows[0])
    rank, determinant = 0, 1
    for j in range(width):
        pivot = next((i for i in range(rank, height) if rows[i][j] % prime), None)
        if pivot is None:
            continue
        if pivot != rank:
            rows[rank], rows[pivot] = rows[pivot], rows[rank]
            determinant = -determinant
        row = rows[rank]
        value = row[j] % prime
        determinant = determinant * value % prime
        inverse = pow(value, -1, prime)
        for other in rows[rank + 1:]:
            scalar = other[j] * inverse % prime
            if scalar:
                for k in range(j + 1, width):
                    other[k] = (other[k] - scalar * row[k]) % prime
        rank += 1
        if rank == height:
            break
    return rank, (determinant if rank == height else 0) if height == width else None


def directional(polynomial, vector, times, prime):
    for _ in range(times):
        derived = {}
        for exponent, coefficient in polynomial.items():
            for j, power in enumerate(exponent):
                if power and vector[j]:
                    new = list(exponent)
                    new[j] -= 1
                    key = tuple(new)
                    derived[key] = (derived.get(key, 0)
                                    + coefficient * power * vector[j]) % prime
        polynomial = derived
    return polynomial


def uniform(factors, prime):
    n = len(factors[0])
    return all(eliminate([list(row) for row in subset], prime)[1]
               for subset in combinations(factors, n))
