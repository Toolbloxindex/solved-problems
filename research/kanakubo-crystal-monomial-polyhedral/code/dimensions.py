"""Weyl dimensions and principal height distributions of dual crystals."""
import argparse
import json

from probe import MATRICES


def positive_roots(matrix):
    rank = len(matrix)
    roots = {tuple(int(i == j) for i in range(rank)) for j in range(rank)}
    todo = list(roots)
    while todo:
        root = todo.pop()
        for i, row in enumerate(matrix):
            image = list(root)
            image[i] -= sum(a * b for a, b in zip(row, root))
            image = tuple(image)
            if image not in roots:
                roots.add(image)
                todo.append(image)
    return sorted(root for root in roots if min(root) >= 0)


def height_distribution(roots, color):
    degree = sum(root[color] for root in roots)
    series = [1] + [0] * degree
    for root in roots:
        denominator = sum(root)
        numerator = denominator + root[color]
        if numerator == denominator:
            continue
        for p in range(degree, numerator - 1, -1):
            series[p] -= series[p - numerator]
        for p in range(denominator, degree + 1):
            series[p] += series[p - denominator]
    assert all(x >= 0 for x in series) and series == series[::-1]
    return series


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=("B2", "F4", "E6", "E7", "E8"))
    args = parser.parse_args()
    roots = positive_roots(MATRICES[args.case])
    for i in range(len(roots[0])):
        counts = height_distribution(roots, i)
        print(json.dumps({"case": args.case, "seed": i + 1, "dimension": sum(counts),
                          "max_height": len(counts) - 1, "max_frontier": max(counts),
                          "counts": counts}))


if __name__ == "__main__":
    main()
