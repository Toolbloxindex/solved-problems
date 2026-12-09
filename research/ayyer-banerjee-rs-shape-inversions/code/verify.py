"""Check the census against its full partition domain and two independent enumerations."""

import csv
from collections import Counter
from itertools import permutations
from math import factorial, prod
from pathlib import Path
import sys


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def partitions(n, cap):
    if n == 0:
        yield ()
    for first in range(min(n, cap), 0, -1):
        for rest in partitions(n - first, first):
            yield (first, *rest)


def minimum(rows):
    return sum(index * width for index, width in enumerate(rows))


def inversions(word):
    return sum(a > b for index, a in enumerate(word) for b in word[index + 1:])


def shortest_column(rows):
    return rows.count(rows[0])


def expected(rows, max_delta):
    width = rows[0]
    heights = tuple(sum(row >= col for row in rows) for col in range(1, width + 1))
    orders = factorial(width) // prod(map(factorial, Counter(heights).values()))
    coeff = [1] + [0] * max_delta
    for _ in range(2 * (width - 1)):
        for part in range(1, max_delta + 1):
            for degree in range(part, max_delta + 1):
                coeff[degree] += coeff[degree - part]
    return [orders * c for c in coeff]


def shape(word):
    rows = []
    for value in word:
        for row in rows:
            for index, old in enumerate(row):
                if old > value:
                    row[index], value = value, old
                    break
            else:
                row.append(value)
                break
        else:
            rows.append([value])
    return tuple(map(len, rows))


def sum_components(word):
    greatest = cuts = 0
    for index, value in enumerate(word, start=1):
        greatest = max(greatest, value)
        cuts += greatest == index
    return cuts


def brute(n):
    counts = Counter()
    for word in permutations(range(1, n + 1)):
        rows = shape(word)
        delta = inversions(word) - minimum(rows)
        require(delta >= rows[0] - sum_components(word), ("component bound", word))
        if rows[0] >= 3 and 0 <= delta < shortest_column(rows):
            counts[rows, delta] += 1
    return counts


def corner_removals(rows):
    for index, width in enumerate(rows):
        if index + 1 == len(rows) or width > rows[index + 1]:
            smaller = list(rows)
            smaller[index] -= 1
            if smaller[index] == 0:
                smaller.pop()
            yield index, width - 1, tuple(smaller)


def tableaux(rows):
    if not rows:
        yield (), ()
        return
    size = sum(rows)
    for row, col, smaller in corner_removals(rows):
        for filling, corners in tableaux(smaller):
            full = list(filling)
            if row == len(full):
                full.append(())
            full[row] += (size,)
            yield tuple(full), (*corners, (row, col))


def inverse_rs(insertion, recording_corners):
    working = [list(row) for row in insertion]
    backwards = []
    for row, col in reversed(recording_corners):
        value = working[row].pop()
        require(len(working[row]) == col, "recording tableau corner")
        for upper in range(row - 1, -1, -1):
            line = working[upper]
            i = len(line) - 1
            while line[i] >= value:
                i -= 1
            line[i], value = value, line[i]
        backwards.append(value)
    return tuple(reversed(backwards))


def inverse_counts(rows):
    fillings = list(tableaux(rows))
    histogram = Counter()
    min_inv = minimum(rows)
    for insertion, _ in fillings:
        for _, recording in fillings:
            word = inverse_rs(insertion, recording)
            histogram[inversions(word) - min_inv] += 1
    return len(fillings), [histogram[i] for i in range(shortest_column(rows))]


def raw_lehmer_size(n, requested_inversions):
    coeff = [1]
    for size in range(1, n + 1):
        new = [0] * (len(coeff) + size - 1)
        for i, count in enumerate(coeff):
            for digit in range(size):
                new[i + digit] += count
        coeff = new
    return sum(coeff[i] for i in requested_inversions)


def verify(path, max_size):
    with path.open(newline="") as stream:
        counts_by_n = {n: {} for n in range(1, max_size + 1)}
        for record in csv.DictReader(stream):
            n, delta, count = (int(record[k]) for k in ("n", "delta", "count"))
            rows = tuple(map(int, record["rows"].split(".")))
            require((rows, delta) not in counts_by_n[n], ("duplicate", n, rows, delta))
            counts_by_n[n][rows, delta] = count

    discrepancies = 0
    total_cases = total_words = 0
    print("n shapes cases match words raw_lehmer_candidates")
    for n, observed in counts_by_n.items():
        prediction = {}
        shapes = 0
        for rows in partitions(n, n):
            if rows[0] >= 3:
                shapes += 1
                for delta, count in enumerate(expected(rows, shortest_column(rows) - 1)):
                    prediction[rows, delta] = count
        require(not observed.keys() - prediction.keys(), ("outside target domain", n))
        match = sum(observed.get(key, 0) == value for key, value in prediction.items())
        discrepancies += len(prediction) - match
        total_cases += len(prediction)
        total_words += sum(observed.values())
        inv_levels = {minimum(rows) + delta for rows, delta in prediction}
        print(n, shapes, len(prediction), match, sum(observed.values()),
              raw_lehmer_size(n, inv_levels))
        for key, value in prediction.items():
            if observed.get(key, 0) != value:
                print("MISMATCH", n, key, observed.get(key, 0), value)

    for n in range(1, min(8, max_size) + 1):
        require(brute(n) == counts_by_n[n], ("unpruned cross-check failed", n))
    print("Unpruned permutations and component-bound check agree through n=8.")
    print("TOTAL cases", total_cases, "words", total_words, "discrepancies", discrepancies)

    controls = {
        (2, 2, 2): [1, 2, 5],
        (3, 3, 3): [1, 4, 14],
        (2, 2, 2, 2): [1, 2, 5, 10],
        (3, 3, 3, 3): [1, 4, 14, 40],
        (3, 3, 3, 1): [3, 12, 42],
        (3, 3, 2, 2): [3, 12],
    }
    print("rows tableaux pairs inverse_RS_counts")
    for rows, want in controls.items():
        fillings, got = inverse_counts(rows)
        require(got == want, ("inverse RS controls", rows, got, want))
        if rows[0] >= 3 and sum(rows) <= max_size:
            observed = counts_by_n[sum(rows)]
            require(all(observed.get((rows, delta), 0) == count
                        for delta, count in enumerate(got)), ("census controls", rows))
        print(".".join(map(str, rows)), fillings, fillings**2, ",".join(map(str, got)))
    require(discrepancies == 0, "counterexample candidate requires independent verification")


if __name__ == "__main__":
    verify(Path(sys.argv[1]), int(sys.argv[2]))
