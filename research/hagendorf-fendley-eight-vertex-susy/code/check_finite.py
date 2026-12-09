"""Exact finite checks of XYZ reflection inclusion and the free-fermion witness."""

import argparse
from collections import Counter
import json
from time import process_time

PRIME = 1_000_003


def rotate(word, n):
    return ((word << 1) & ((1 << n) - 1)) | (word >> (n - 1))


def reflect(word, n):
    return int(f"{word:0{n}b}"[::-1], 2)


def necklaces(n):
    orbit = {}
    representatives = []
    for word in range(1 << n):
        if word in orbit:
            continue
        representatives.append(word)
        current = word
        while current not in orbit:
            orbit[current] = word
            current = rotate(current, n)
    return orbit, representatives


def reflection_bases(n, spin):
    orbit, representatives = necklaces(n)
    even, odd = [], []
    for word in representatives:
        if word.bit_count() % 2 != spin:
            continue
        mirror = orbit[reflect(word, n)]
        if word == mirror:
            even.append({word: 1})
        elif word < mirror:
            even.append({word: 1, mirror: 1})
            odd.append({word: 1, mirror: -1})
    lengths = Counter(orbit.values())
    return orbit, even, odd, lengths


def xyz(word, n, couplings):
    x, y, z = couplings
    diagonal = 0
    for j in range(n):
        k = (j + 1) % n
        unlike = ((word >> j) ^ (word >> k)) & 1
        diagonal += -z if unlike else z
        yield word ^ (1 << j) ^ (1 << k), x + y if unlike else x - y
    yield word, diagonal


def transfer(word, n, weights):
    a, b, c, d = weights
    for aux in (0, 1):
        branches = [(aux, word, 1)]
        for j in range(n):
            new_branches = []
            for current, state, val in branches:
                equal = current == ((state >> j) & 1)
                stay, flip = (a, d) if equal else (b, c)
                if stay:
                    new_branches.append((current, state, val * stay))
                if flip:
                    new_branches.append((1 - current, state ^ (1 << j), val * flip))
            branches = new_branches
        for current, state, val in branches:
            if current == aux:
                yield state, val


def restricted(n, sources, targets, orbit, lengths, operator):
    # For a source orbit sum, count outputs accounted for by its representative,
    # then multiply by source orbit length and divide by target orbit length.
    # This identity follows by summing the translated representative's images.
    rows = [{} for _ in targets]
    for col, source in enumerate(sources):
        totals = Counter()
        for word, sign in source.items():
            for state, coefficient in operator(word):
                totals[orbit[state]] += sign * lengths[word] * coefficient
        for row, target in enumerate(targets):
            representative = next(iter(target))
            value, remainder = divmod(totals[representative], lengths[representative])
            assert remainder == 0
            if value:
                rows[row][col] = value
    return rows


def charpoly(rows):
    # Faddeev-LeVerrier, using the sparse Hamiltonian on the left.
    n = len(rows)
    coefficients = [1]
    matrix = [[int(i == j) for j in range(n)] for i in range(n)]
    for k in range(1, n + 1):
        product = [[0] * n for _ in rows]
        for out, row in zip(product, rows):
            for source, value in row.items():
                source_row = matrix[source]
                for j, entry in enumerate(source_row):
                    out[j] += value * entry
        coefficient, rem = divmod(-sum(product[i][i] for i in range(n)), k)
        assert rem == 0
        coefficients.append(coefficient)
        for i in range(n):
            product[i][i] += coefficient
        matrix = product
    assert not any(any(row) for row in matrix)
    return coefficients


def quotient(dividend, divisor):
    remainder = dividend.copy()
    result = []
    for i in range(len(dividend) - len(divisor) + 1):
        leading = remainder[i]
        result.append(leading)
        for j, coefficient in enumerate(divisor):
            remainder[i + j] -= leading * coefficient
    assert not any(remainder)
    return result


def rank(rows, columns, prime=PRIME):
    matrix = [[row.get(j, 0) % prime for j in range(columns)] for row in rows]
    pivot = 0
    for j in range(columns):
        found = next((i for i in range(pivot, len(rows)) if matrix[i][j]), None)
        if found is None:
            continue
        matrix[pivot], matrix[found] = matrix[found], matrix[pivot]
        pivot_row = matrix[pivot]
        inverse = pow(pivot_row[j], -1, prime)
        for i in range(pivot + 1, len(rows)):
            row = matrix[i]
            if row[j]:
                factor = row[j] * inverse % prime
                for k in range(j, columns):
                    row[k] = (row[k] - factor * pivot_row[k]) % prime
        pivot += 1
    return pivot


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-characteristic", type=int, default=11)
    parser.add_argument("--max-witness", type=int, default=13)
    args = parser.parse_args()
    for n in range(3, max(args.max_characteristic, args.max_witness) + 1, 2):
        for spin in (0, 1):
            start = process_time()
            orbit, even, odd, lengths = reflection_bases(n, spin)
            result = {"n": n, "spin_parity": (-1)**spin,
                      "dimensions": [len(even), len(odd)]}
            if n <= args.max_characteristic:
                result["characteristic"] = []
                for couplings in [(27400, 12600, -8631), (2, 3, 5)]:
                    def operator(word):
                        return xyz(word, n, couplings)

                    plus = charpoly(restricted(n, even, even, orbit, lengths, operator))
                    minus = charpoly(restricted(n, odd, odd, orbit, lengths, operator))
                    result["characteristic"].append({
                        "couplings": couplings, "plus": plus, "minus": minus,
                        "quotient": quotient(plus, minus),
                    })
            if n <= args.max_witness:
                def free_transfer(word):
                    return transfer(word, n, (3, 4, 5, 0))

                reduced = restricted(n, odd, even, orbit, lengths, free_transfer)
                # The even coordinate of T-PTP on odd input is twice the
                # even projection of T; sum the reflected output coefficients.
                for i, support in enumerate(even):
                    if len(support) == 1:
                        reduced[i] = {j: 2 * entry for j, entry in reduced[i].items()}
                mirrors = [{next(reversed(support)): 1} for support in even]
                reflected = restricted(n, odd, mirrors, orbit, lengths, free_transfer)
                for i, support in enumerate(even):
                    if len(support) == 2:
                        for j, entry in reflected[i].items():
                            reduced[i][j] = reduced[i].get(j, 0) + entry
                witness_rank = rank(reduced, len(odd))
                assert witness_rank == len(odd)
                result["free_rank"] = witness_rank
                result["prime"] = PRIME
            result["cpu_seconds"] = round(process_time() - start, 6)
            print(json.dumps(result), flush=True)


if __name__ == "__main__":
    main()
