#!/usr/bin/env python3
"""Rayleigh–Ritz estimates in the standard free-group Hilbert space."""

import argparse
import csv
import sys
import time

import numpy as np

from probe import lanczos_operator, memory_admission


LETTERS = (1, -1, 2, -2)
SIGNS = ((1, 1, -1, -1), (1, -1, -1, 1))


def words(radius):
    shell = [()]
    result = []
    for _ in range(radius):
        shell = [word + (letter,) for word in shell for letter in LETTERS
                 if not word or word[-1] != -letter]
        result.extend(shell)
    return result


def shift(word, letter, left):
    if left:
        return word[1:] if word[0] == -letter else (letter,) + word
    return word[:-1] if word[-1] == -letter else word + (letter,)


def action(radius):
    # First differences of a nonempty word can hit the identity, where their
    # coefficients cancel. Boundary words of length r+1 must be included in D.
    source = words(radius)
    padded = words(radius + 1)
    index = {word: i for i, word in enumerate(padded)}
    edges = np.array([[index.get(shift(word, letter, left), len(padded)) for word in source]
                      for g in (1, 2) for left in (True, False) for letter in (g, -g)])

    def apply(vector):
        answer = np.zeros(len(source))
        for family, signs in zip((edges[:4], edges[4:]), SIGNS):
            derivative = np.zeros(len(padded) + 1)
            for neighbors, sign in zip(family, signs):
                derivative += np.bincount(neighbors, weights=sign * vector, minlength=len(derivative))
            derivative[-1] = 0
            for neighbors, sign in zip(family, signs):
                answer += sign * derivative[neighbors]
        return answer / 16

    return len(source), apply


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--radius', type=int, default=8)
    args = parser.parse_args()
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['radius', 'dimension', 'sqrt_ritz', 'residual', 'iterations', 'wall_s'])
    for r in range(1, args.radius + 1):
        memory_admission()
        size, apply = action(r)
        start = np.random.default_rng(r).standard_normal(size)
        now = time.perf_counter()
        value, residual, iterations = lanczos_operator(apply, start)
        writer.writerow([r, size, value, residual, iterations, time.perf_counter() - now])
        sys.stdout.flush()


if __name__ == '__main__':
    main()
