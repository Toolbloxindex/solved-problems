"""Replay the source controls, explicit formulas, and selected locality tests."""
import argparse
import json
from math import comb
from time import process_time

from graphs import (FORMULAS, PATTERNS, bipartite_2, blocks, cycle_drawing, faces_of, glue_at_triangle,
                    induced_counts, pattern_index, prism, wheel)
from nahm import binomial_factor, brute_tail, euler, multiply, poly_shift_add, reciprocal, tail


FIGURE_6 = {
    "3.1": ([1, 1, 1, 1, 1], [1, -1, -1, 0, 0, 1]),
    "4.1": ([1, 0, -1, -1, -1], [1, -1, 0, 1, 0, 0]),
    "4.2": ([3, 4, 6, 9, 16], [1, -3, -1, 5, 3, 3]),
}

FIGURE_9_TAILS = [
    [1, -3, 3, 5, -8, -5], [1, -2, 1, 1, -3, 1], [1, -4, 4, 7, -13, -7],
    [1, -1, 0, 0, 0, 1], [1, -3, 1, 3, -3, 3], [1, -4, 3, 6, -9, 0],
    [1, -5, 5, 10, -16, -7], [1, -5, 5, 10, -16, -6], [1, -5, 6, 10, -21, -11],
    [1, -3, 2, 3, -6, 1], [1, -4, 4, 6, -13, -3], [1, -5, 6, 10, -21, -11],
    [1, -4, 4, 5, -13, 1], [1, -5, 6, 9, -21, -6], [1, -6, 8, 14, -29, -17],
    [1, -6, 9, 13, -35, -17], [1, -7, 11, 19, -43, -33], [1, -7, 13, 16, -57, -28],
    [1, -3, 3, 4, -8, -2],
]

TRIALS = {
    "wheel_rim_5": wheel(5),
    "wheel_rim_6": wheel(6),
    "wheel_rim_7": wheel(7),
    "wheel_rim_8": wheel(8),
    "K_2_4": bipartite_2(4),
    "K_2_5": bipartite_2(5),
    "K_2_6": bipartite_2(6),
    "K_2_7": bipartite_2(7),
    "triangular_prism": prism(3),
    "cube": prism(4),
    "octahedron": PATTERNS["6.18"],
    "cycle_9": cycle_drawing(9),
}


def induced_atom(points, edges, degree, full_exponents):
    """Vertex-subset Möbius inversion of the Euler exponents C_k (k >= 2)."""
    cache = {tuple(range(len(points))): full_exponents}
    total = [0] * (degree - 1)
    for mask in range(1 << len(points)):
        nodes = [v for v in range(len(points)) if mask & (1 << v)]
        subedges = [(u, v) for u, v in edges if u in nodes and v in nodes]
        sign = (-1) ** ((len(points) - len(nodes)) % 2)
        for block, block_edges in blocks(nodes, subedges):
            if len(block) < 3:
                continue
            key = tuple(block)
            if key not in cache:
                labels = {v: i for i, v in enumerate(block)}
                p = {i: points[v] for v, i in labels.items()}
                e = [(labels[u], labels[v]) for u, v in block_edges]
                series, _ = tail(faces_of(p, e), degree)
                cache[key] = euler(series)
            for i, c in enumerate(cache[key][1:]):
                total[i] += sign * c
    return total, len(cache)


def inspect(label, points, edges, degree, index, mobius, check):
    faces = faces_of(dict(enumerate(points)), edges)
    tick = process_time()
    series, stats = tail(faces, degree)
    cpu = process_time() - tick
    counts = induced_counts(len(points), edges, index)
    expected = [1 - len(points) + len(edges)]
    expected.extend(sum(counts[key] * coeff for key, coeff in rule.items())
                    for rule in FORMULAS.values())
    exponents = euler(series)
    row = {
        "graph": label, "vertices": len(points), "edges": sorted(sorted(e) for e in edges),
        "faces_outer_first": faces, "degree": degree, "tail": series, "euler": exponents,
        "formula_C1_to_C5": expected,
        "residual_C1_to_C5": [a - b for a, b in zip(exponents, expected)],
        "induced_counts": {k: v for k, v in counts.items() if v},
        "cpu_s": round(cpu, 6), **stats,
    }
    if check:
        rerooted = faces[1:] + faces[:1]
        assert tail(rerooted, degree, root=rerooted[0][-1])[0] == series
        row["second_outer_face_and_root_match"] = True
        if label in FIGURE_6:
            assert brute_tail(faces, degree) == series
            vectors, coefficients = FIGURE_6[label]
            assert exponents == vectors and list(series) == coefficients
            row["literal_and_Figure_6_match"] = True
        if label in PATTERNS and label.startswith("6."):
            assert list(series) == FIGURE_9_TAILS[int(label.split(".")[1]) - 1]
            row["Figure_9_tail_match"] = True
    if mobius:
        tick = process_time()
        atom, distinct = induced_atom(points, edges, degree, exponents)
        row["atom_euler_C2_onward"] = atom
        row["low_order_atom_vanishes"] = not any(atom[:len(points) - 3])
        row["atom_cpu_s"] = round(process_time() - tick, 6)
        row["atom_block_count"] = distinct
    return row


def verify_edge_slices(faces, degree):
    series, _ = tail(faces, degree)
    slices, _ = tail(faces, degree, boundary=(faces[0][1],))
    for x in range(degree + 1):
        actual = slices.get((x,), (0,) * (degree + 1))
        expected = tuple([0] * x + list(series[:degree + 1 - x]))
        for k in range(x + 1, degree + 1):
            expected = binomial_factor(expected, k, 1)
        assert actual == expected, (faces, x, actual, expected)


def question_1_6(degree):
    rows = []
    for label in ("4.2", "5.5", "3.1"):
        points, edges = PATTERNS[label]
        faces = faces_of(dict(enumerate(points)), edges)
        series, stats = tail(faces, degree)
        rows.append({"graph": label, "tail": series, "faces_outer_first": faces, **stats})
    left = multiply(rows[0]["tail"], rows[0]["tail"], degree)
    right = multiply(rows[1]["tail"], rows[2]["tail"], degree)
    return {"question": "GNV Question 1.6", "degree": degree, "graphs": rows,
            "first_nonzero_residual": next(((i, a - b) for i, (a, b) in
                                            enumerate(zip(left, right)) if a != b), None)}


def pretzel_tail(r, degree):
    """Elhamdadi–Hajij Proposition 6.2 in the normalization of Eq. (1)."""
    result = [0] * (degree + 1)
    for i in range(degree + 1):
        poly_shift_add(result, reciprocal(degree - i, (i,) * r), i, 1)
    for k in range(1, degree + 1):
        result = binomial_factor(result, k, r)
    return result


def bipartite_checks(degree):
    formula_exponents = [euler(pretzel_tail(r, degree)) for r in range(degree)]
    for r in range(2, degree):
        points, edges = bipartite_2(r)
        faces = faces_of(dict(enumerate(points)), edges)
        series, _ = tail(faces, degree)
        assert series == pretzel_tail(r, degree)
        coefficients = [
            sum((-1) ** (r - j) * comb(r, j) * formula_exponents[j][k - 1]
                for j in range(r + 1))
            for k in range(2, degree + 1)
        ]
        assert coefficients[:r] == [0] * (r - 1) + [-1]
        yield {"part_sizes": [2, r], "degree": degree, "tail": series,
               "published_tail_matches": True, "atom_euler_C2_onward": coefficients}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", choices=["controls", "trials", "benchmark", "question", "triangle-sums", "bipartite"])
    parser.add_argument("--degree", type=int)
    args = parser.parse_args()
    idx = pattern_index()
    def emit(row):
        print(json.dumps(row, sort_keys=True), flush=True)

    if args.suite == "question":
        emit(question_1_6(args.degree or 30))
    elif args.suite == "bipartite":
        for row in bipartite_checks(args.degree or 8):
            emit(row)
    elif args.suite == "triangle-sums":
        degree = args.degree or 8
        triangle = tail(faces_of(dict(enumerate(PATTERNS["3.1"][0])), PATTERNS["3.1"][1]), degree)[0]
        for left, right in [("4.2", "4.2"), ("4.2", "6.18"), ("6.18", "6.18")]:
            base, insert = PATTERNS[left], PATTERNS[right]
            points, edges = glue_at_triangle(base, insert)
            row = inspect(f"{left}+{right}", points, edges, degree, idx, True, True)
            factors = [tail(faces_of(dict(enumerate(p)), e), degree)[0] for p, e in (base, insert)]
            assert multiply(triangle, row["tail"], degree) == multiply(*factors, degree)
            assert not any(row["atom_euler_C2_onward"])
            row["triangle_sum_identity"] = True
            emit(row)
    elif args.suite == "controls":
        for label, (points, edges) in PATTERNS.items():
            row = inspect(label, points, edges, 5, idx, False, True)
            if label in FIGURE_6:
                verify_edge_slices(row["faces_outer_first"], 5)
                row["normalized_edge_slices_match"] = True
            emit(row)
    elif args.suite == "trials":
        for label, (points, edges) in TRIALS.items():
            row = inspect(label, points, edges, 8, idx, True, True)
            verify_edge_slices(row["faces_outer_first"], 8)
            row["normalized_edge_slices_match"] = True
            emit(row)
    else:
        for label in ["wheel_rim_6", "wheel_rim_8", "cube", "K_2_7", "octahedron"]:
            points, edges = TRIALS[label]
            for degree in (5, 8, 10, 12):
                emit(inspect(label, points, edges, degree, idx, False, False))


if __name__ == "__main__":
    main()
