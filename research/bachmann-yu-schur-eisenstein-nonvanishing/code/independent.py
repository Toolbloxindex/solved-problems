"""Cross-check Fourier and transition arithmetic via Jacobi–Trudi determinants."""

import argparse
from collections import defaultdict
from functools import cache
from fractions import Fraction
from itertools import product
from math import comb, factorial
import json
from pathlib import Path


def partitions(size, cap=None):
    if size == 0:
        yield ()
        return
    for part in range(min(size, cap if cap is not None else size), 0, -1):
        for tail in partitions(size - part, part):
            yield (part, *tail)


def transpose(shape):
    return tuple(sum(r > j for r in shape) for j in range(max(shape, default=0)))


def jacobi_trudi(shape, entries, one, zero, add, multiply):
    @cache
    def minor(columns):
        if not columns:
            return one
        i = len(shape) - len(columns)
        result = zero
        for sign, j in enumerate(columns):
            a = shape[i] - i + j
            if a >= 0:
                value = multiply(entries[a], minor(tuple(k for k in columns if k != j)))
                result = add(result, value, (-1)**sign)
        return result

    return minor(tuple(range(len(shape))))


def fourier_from_variables(max_size, nterms):
    zero = (0,) * nterms
    one = (1,) + zero[1:]

    def add(a, b, sign=1):
        return tuple(x + sign * y for x, y in zip(a, b))

    def multiply(a, b):
        result = [0] * nterms
        support = [(i, x) for i, x in enumerate(a) if x]
        other = [(j, y) for j, y in enumerate(b) if y]
        for i, x in support:
            for j, y in other:
                if i + j >= nterms:
                    break
                result[i + j] += x * y
        return tuple(result)

    elementary = [one] + [[0] * nterms for _ in range(max_size)]
    for m in range(1, nterms):
        for j in range(max_size, 0, -1):
            earliest = j * (j - 1) // 2
            for k, coefficient in enumerate(elementary[j - 1][earliest:], earliest):
                if coefficient:
                    for exponent in range(1, (nterms - 1 - k) // m + 1):
                        elementary[j][k + m * exponent] += exponent * coefficient
    complete = [one]
    for j in range(1, max_size + 1):
        value = zero
        for i in range(1, j + 1):
            value = add(value, multiply(elementary[i], complete[j - i]), (-1)**(i - 1))
        complete.append(value)
    for size in range(max_size + 1):
        for shape in partitions(size):
            conjugate = transpose(shape)
            if len(conjugate) < len(shape):
                yield shape, jacobi_trudi(conjugate, elementary, one, zero, add, multiply)
            else:
                yield shape, jacobi_trudi(shape, complete, one, zero, add, multiply)


def transition_from_power_sums(maximum):
    """Use (2.14), the dual determinant, and the skew character recursion."""
    bernoulli = [Fraction(1)]
    for n in range(1, 2 * maximum + 1):
        bernoulli.append(-sum(comb(n + 1, k) * bernoulli[k] for k in range(n)) / (n + 1))
    factorial_numbers = [[1]] + [[0] * (j + 1) for j in range(1, maximum + 1)]
    for r in range(1, maximum + 1):
        for j in range(1, r + 1):
            previous = factorial_numbers[r - 1]
            factorial_numbers[r][j] = previous[j - 1] + (j*j*previous[j] if j < r else 0)

    def add(a, b, sign=1):
        result = defaultdict(Fraction, a)
        for key, value in b.items():
            result[key] += sign * value
        return dict(result)

    def multiply(a, b):
        result = defaultdict(Fraction)
        for (u, x), (v, y) in product(a.items(), b.items()):
            result[tuple(sorted(u + v, reverse=True))] += x * y
        return dict(result)

    one = {(): Fraction(1)}
    elementary = [one]
    power = [{}]
    for r in range(1, maximum + 1):
        power.append({(): -bernoulli[2*r] / (2 * factorial(2*r))} |
                     {(j,): Fraction(r * factorial(2*j - 1) * factorial_numbers[r][j],
                                     factorial(2*r) // 2)
                      for j in range(1, r + 1)})
        result = {}
        for j in range(1, r + 1):
            result = add(result, multiply(power[j], elementary[r - j]), (-1)**(j - 1))
        elementary.append({key: value / r for key, value in result.items()})

    @cache
    def character(shape, cycle):
        if not cycle:
            return int(not shape)
        answer = 0
        for remainder in partitions(sum(shape) - cycle[0]):
            if any(j >= len(shape) or r > shape[j] for j, r in enumerate(remainder)):
                continue
            boxes = {(i, j) for i, r in enumerate(shape)
                     for j in range(remainder[i] if i < len(remainder) else 0, r)}
            if any({(i + 1, j), (i, j + 1), (i + 1, j + 1)} <= boxes for i, j in boxes):
                continue
            todo = [next(iter(boxes))]
            seen = set(todo)
            for i, j in todo:
                for neighbor in ((i-1,j), (i+1,j), (i,j-1), (i,j+1)):
                    if neighbor in boxes and neighbor not in seen:
                        seen.add(neighbor)
                        todo.append(neighbor)
            if seen == boxes:
                answer += (-1)**(len({i for i, _ in boxes}) - 1) * character(remainder, cycle[1:])
        return answer

    from hashlib import sha256
    for n in range(maximum + 1):
        pairs = 0
        digest = sha256()
        for shape in partitions(n):
            expansion = jacobi_trudi(transpose(shape), elementary, one, {}, add, multiply)
            # Sort in the primary subshape order, defined by ascending first part.
            inners = [inner for m in range(n + 1) for inner in partitions(m)
                      if all(i < len(shape) and r <= shape[i] for i, r in enumerate(inner))]
            for inner in sorted(inners):
                pairs += 1
                value = sum(v * character(inner, k) for k, v in expansion.items()
                            if sum(inner) == sum(k))
                assert value
                digest.update(f"{shape}:{inner}:{value}\n".encode())
        yield {"size": n, "pairs": pairs, "sha256": digest.hexdigest()}


def modular_rank(rows):
    prime = 1_000_000_009
    basis = {}
    for original in rows:
        row = [value % prime for value in original]
        for j, value in enumerate(row):
            if not value:
                continue
            if j in basis:
                row[j:] = [(a - value * b) % prime for a, b in zip(row[j:], basis[j])]
            else:
                inverse = pow(value, -1, prime)
                basis[j] = [inverse * a % prime for a in row[j:]]
                break
    return len(basis)


def check_certificate(path, rows, checked_parents):
    from hashlib import sha256
    result = json.loads(path.read_text())
    weight = result["weight"]
    bound = result["conjectured_bound"]
    assert bound == weight // 2 + weight // 6
    terms = result["terms"]
    bigger = [row[:terms] for shape, row in rows.items() if sum(shape) <= bound + 1]
    expected_rank = sum(1 for a in range(bound + 2)
                        for b in range(bound // 2 + 2)
                        for c in range(bound // 3 + 2)
                        if a + 2*b + 3*c <= bound + 1)
    assert modular_rank(bigger) == expected_rank == result["rank_upper_plus_one"]

    def evaluate_expression(name, size, number):
        expansion = [(number(coefficient), rows[tuple(shape)])
                     for shape, coefficient in result[name] if sum(shape) <= size]
        assert len(expansion) == len(result[name])
        return [sum(c * row[i] for c, row in expansion) for i in range(terms)]

    if "parent_weight" in result:
        parent_result, parent_jet = checked_parents[result["parent_weight"]]
        assert result["parent_jet_sha256"] == parent_result["jet_sha256"]
        assert weight == parent_result["weight"] + 2
        assert bound == parent_result["conjectured_bound"] + 1
        assert terms == parent_result["terms"]
        # The one-box Pieri rule raises size by exactly one on both expressions.
        single_box = rows[(1,)]
        high = [sum(parent_jet[j] * single_box[i - j] for j in range(i + 1))
                for i in range(terms)]
    else:
        low = evaluate_expression("rational_expression", weight // 2, Fraction)
        high = evaluate_expression("integer_expression", bound + 1, int)
        assert low == high
    assert sha256(repr(high).encode()).hexdigest() == result["jet_sha256"]
    modulo = result["modulus"]
    weights = result["functional"]
    assert modulo > 1 and all(0 <= j < terms for j, _ in weights)

    def evaluate(row):
        return sum(row[j] * coefficient for j, coefficient in weights) % modulo

    checked = 0
    for shape, row in rows.items():
        if sum(shape) <= bound:
            checked += 1
            assert evaluate(row) == 0, shape
    residue = evaluate(high)
    assert residue == result["residue"] and residue
    checked_parents[weight] = result, high
    return {"weight": weight, "verified_rank": expected_rank, "checked_shapes": checked,
            "modulus": modulo, "residue": residue, "terms": terms}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["transition", "certificate"])
    parser.add_argument("terms", type=int)
    parser.add_argument("paths", type=Path, nargs="*")
    args = parser.parse_args()
    if args.mode == "transition":
        for row in transition_from_power_sums(args.terms):
            print(json.dumps(row), flush=True)
    else:
        metadata = [json.loads(path.read_text()) for path in args.paths]
        max_size = max(item["conjectured_bound"] + 1 for item in metadata)
        assert args.terms >= max(item["terms"] for item in metadata)
        rows = dict(fourier_from_variables(max_size, args.terms))
        checked_parents = {}
        for path in args.paths:
            print(json.dumps(check_certificate(path, rows, checked_parents)), flush=True)
