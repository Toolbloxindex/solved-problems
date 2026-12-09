"""Reproduce the moment comparison by exact rational generator elimination."""
from fractions import Fraction
from itertools import product
import json
from math import lcm


def stationary(alpha, beta):
    size = len(alpha)
    configs = tuple(product((0, 1), repeat=size))
    number = {state: j for j, state in enumerate(configs)}
    count = len(configs)
    augmented = [[Fraction(0) for _ in range(count + 1)] for _ in configs]
    for j, state in enumerate(configs):
        for i, current in enumerate(state):
            left = state[i - 1] if i else 0
            flip = state[:i] + (1 - current,) + state[i + 1:]
            rate = alpha[i] if left != current else beta[i]
            augmented[j][j] -= rate
            augmented[number[flip]][j] += rate
    augmented[-1] = [Fraction(1)] * (count + 1)
    for k in range(count):
        pivot = next(r for r in range(k, count) if augmented[r][k])
        augmented[pivot], augmented[k] = augmented[k], augmented[pivot]
        row = augmented[k]
        factor = row[k]
        augmented[k] = [entry / factor for entry in row]
        for j in range(k + 1, count):
            factor = augmented[j][k]
            if factor:
                for i in range(k, count + 1):
                    augmented[j][i] -= factor * augmented[k][i]
    answer = []
    for row in reversed(augmented):
        answer.insert(0, row[-1] - sum(a * b for a, b in zip(row[-1-len(answer):-1], answer)))
    assert sum(answer) == 1 and min(answer) > 0
    return configs, answer


def kernel(alpha, beta):
    s = (0,) + tuple(a + b for a, b in zip(alpha, beta))
    d = (0,) + tuple(a - b for a, b in zip(alpha, beta))
    matrix = {}
    for j in range(1, len(s)):
        for i in range(j):
            a = d[i] * matrix[i - 1, j] if i else 0
            b = d[j] * (1 if j == i + 1 else matrix[i, j - 1])
            matrix[i, j] = Fraction(a + b, s[i] + s[j])
    return matrix


def matchings_value(matrix, sites):
    if not sites:
        return Fraction(1)
    return sum((-1) ** (k + 1) * matrix[sites[0], sites[k]] *
               matchings_value(matrix, sites[1:k] + sites[k + 1:])
               for k in range(1, len(sites)))


def check(size, seed):
    alpha = tuple(1 + ((3 * i + seed) % 13) for i in range(size))
    beta = tuple(1 + ((5 * i + 2 * seed) % 11) for i in range(size))
    states, weights = stationary(alpha, beta)
    matrix = kernel(alpha, beta)
    for mask in states:
        sites = tuple(i + 1 for i, bit in enumerate(mask) if bit)
        direct = sum(weight * (-1) ** sum(a * b for a, b in zip(mask, state))
                     for state, weight in zip(states, weights))
        padded = ((0,) if len(sites) % 2 else ()) + sites
        assert direct == matchings_value(matrix, padded), (size, seed, mask)
    s = tuple(a + b for a, b in zip(alpha, beta))
    candidate = 1
    for j, value in enumerate(s):
        candidate *= value
        for other in s[:j]:
            candidate *= value + other
    denominator = lcm(*(x.denominator for x in weights))
    assert candidate % denominator == 0
    return {"size": size, "alpha": alpha, "beta": beta,
            "moments_checked": len(states), "residuals_nonzero": 0,
            "factorized_value": candidate, "specialized_reduced_lcm": denominator}


if __name__ == "__main__":
    for length in range(1, 6):
        for sample in (2, 5, 9):
            print(json.dumps(check(length, sample)))
