#!/usr/bin/env python3
"""Compare finite mesh-quotient dimension vectors with two unit-orbit searches."""

from itertools import combinations, permutations, product


def basis(vectors):
    rows = {}
    for vector in vectors:
        while vector:
            pivot = vector.bit_length() - 1
            if pivot not in rows:
                rows[pivot] = vector
                break
            vector ^= rows[pivot]
    return rows


def annihilator(rows, dimension):
    vectors = []
    for free in range(dimension):
        if free in rows:
            continue
        vector = 1 << free
        for pivot, row in sorted(rows.items()):
            if (row & vector).bit_count() % 2:
                vector |= 1 << pivot
        vectors.append(vector)
    return vectors


def subspaces(generators, max_dimension):
    # The rows have distinct highest pivots, with a zero at every other pivot.
    for size in range(min(len(generators), max_dimension) + 1):
        for pivots in combinations(range(len(generators)), size):
            choices = []
            for pivot in pivots:
                rows = [generators[pivot]]
                for free in range(pivot):
                    if free not in pivots:
                        rows += [row ^ generators[free] for row in rows]
                choices.append(rows)
            yield from product(*choices)


def arrow_data(matrix, word):
    successors = []
    incoming = [[] for _ in word]
    outgoing = [[] for _ in word]
    vertices = {color: [] for color in range(len(matrix))}
    for position, color in enumerate(word):
        vertices[color].append(position)
    for vertex, color in enumerate(word):
        next_same = next((p for p in vertices[color] if p > vertex), None)
        successors.append(next_same)
        for neighbor, coefficient in enumerate(matrix[color]):
            if coefficient >= 0:
                continue
            next_neighbor = next((p for p in vertices[neighbor] if p > vertex), None)
            if next_neighbor is not None and (next_same is None or next_neighbor < next_same):
                for label in range(-coefficient):
                    arrow = vertex, next_neighbor, label
                    outgoing[vertex].append(arrow)
                    incoming[next_neighbor].append(arrow)
    return successors, incoming, outgoing


def quotient_counts(matrix, word, seed, cutoff, height):
    successors, incoming, outgoing = arrow_data(matrix, word[:cutoff])
    predecessors = {v: p for p, v in enumerate(successors) if v is not None}
    paths = [[] for _ in incoming]
    if seed < cutoff:
        paths[seed].append(())
    path_index = []
    for vertex, arrows in enumerate(outgoing):
        path_index.append({path: i for i, path in enumerate(paths[vertex])})
        for arrow in arrows:
            paths[arrow[1]].extend(path + (arrow,) for path in paths[vertex])
    append_masks = {
        arrow: [1 << path_index[arrow[1]][path + (arrow,)] for path in paths[arrow[0]]]
        for arrows in outgoing for arrow in arrows
    }

    def append(vector, arrow):
        return sum(mask for i, mask in enumerate(append_masks[arrow]) if (vector >> i) & 1)

    relations = []
    for vertex, arrows in enumerate(incoming):
        vectors = [append(row, arrow) for arrow in arrows for row in relations[arrow[0]].values()]
        if vertex in predecessors:
            previous = predecessors[vertex]
            for prefix in paths[previous]:
                terms = []
                for last in arrows:
                    middle, _, label = last
                    path = prefix + ((previous, middle, label), last)
                    terms.append(1 << path_index[vertex][path])
                vectors.append(sum(terms))
        relations.append(basis(vectors))

    counts = set()
    kernels = []
    dimensions = []
    leaves = 0

    def visit(vertex, remaining):
        nonlocal leaves
        if vertex == cutoff:
            counts.add(tuple(dimensions))
            leaves += 1
            return
        raw_dimension = len(paths[vertex])
        required = basis([
            *relations[vertex].values(),
            *(append(row, arrow) for arrow in incoming[vertex] for row in kernels[arrow[0]]),
        ])
        # Enumerate quotient duals inside the annihilator of the required kernel.
        for dual in subspaces(annihilator(required, raw_dimension), remaining):
            kernels.append(annihilator(basis(dual), raw_dimension))
            dimensions.append(len(dual))
            visit(vertex + 1, remaining - len(dual))
            dimensions.pop()
            kernels.pop()

    visit(0, height)
    return counts, leaves


def interval_betas(matrix, word, cutoff):
    # Use the interval definition (7) on the literal word, independently of
    # the quiver arrows and path-space relations.
    betas = []
    for r, color in enumerate(word[:cutoff]):
        end = word.index(color, r + 1)
        beta = [0] * len(word)
        beta[r] = beta[end] = 1
        for p in range(r + 1, end):
            beta[p] = matrix[color][word[p]]
        betas.append(beta)
    return betas


def orbit_counts(matrix, word, seed, cutoff, height, canonical):
    betas = interval_betas(matrix, word, cutoff)
    initial = (0,) * cutoff
    frontier = {initial}
    visited = set(frontier)
    negative_checks = 0
    for level in range(height + 1):
        next_frontier = set()
        for counts in frontier:
            form = [int(p == seed) for p in range(len(word))]
            for count, beta in zip(counts, betas):
                if count:
                    form = [c - count * b for c, b in zip(form, beta)]
            if canonical:
                maxima = [0] * len(matrix)
                prefixes = [0] * len(matrix)
                positions = {}
                for p, (color, value) in enumerate(zip(word, form)):
                    prefixes[color] += value
                    if prefixes[color] > maxima[color]:
                        maxima[color] = prefixes[color]
                        positions[color] = p
                moves = positions.values()
            else:
                moves = [p for p in range(cutoff) if form[p] > 0]
                for r, beta in enumerate(betas):
                    end = max(p for p, b in enumerate(beta) if b)
                    if form[end] < 0:
                        assert counts[r] > 0
                        target = counts[:r] + (counts[r] - 1,) + counts[r + 1:]
                        assert target in visited
                        negative_checks += 1
            if level < height:
                for r in moves:
                    if r < cutoff:
                        next_frontier.add(counts[:r] + (counts[r] + 1,) + counts[r + 1:])
        visited.update(next_frontier)
        frontier = next_frontier
    return visited, negative_checks


def test(name, matrix, word, seeds, cutoff, height):
    for seed in seeds:
        quotients, leaves = quotient_counts(matrix, word, seed, cutoff, height)
        positive, negative_checks = orbit_counts(matrix, word, seed, cutoff, height, False)
        canonical, _ = orbit_counts(matrix, word, seed, cutoff, height, True)
        assert quotients == positive == canonical, (name, seed)
        print(f"{name} seed={seed} cutoff={cutoff} height={height} "
              f"quotients={leaves} forms={len(quotients)} negative={negative_checks}", flush=True)


def symmetric_matrix(rank, edges):
    matrix = [[2 * (i == j) for j in range(rank)] for i in range(rank)]
    for i, j, weight in edges:
        matrix[i][j] = matrix[j][i] = -weight
    return matrix


def test_folding():
    folded = ((2, -2, -1), (-1, 2, -1), (-1, -2, 2))
    blocks = ((0,), (1, 2), (3,))
    ambient = symmetric_matrix(4, [(0, 1, 1), (0, 2, 1), (0, 3, 1), (1, 3, 1), (2, 3, 1)])
    checked_factors = checked_forms = checked_runs = 0
    for order in permutations(range(3)):
        word = order * 5
        expanded = tuple(clone for color in word for clone in blocks[color])
        parent = tuple(p for p, color in enumerate(word) for _ in blocks[color])

        def project(values, width):
            result = [0] * width
            for value, position in zip(values, parent):
                result[position] += value
            return tuple(result)

        folded_betas = interval_betas(folded, word, 12)
        for r, beta in enumerate(interval_betas(ambient, expanded, 16)):
            assert project(beta, len(word)) == tuple(folded_betas[parent[r]])
            checked_factors += 1
        for seed in range(3):
            upstairs, _ = orbit_counts(ambient, expanded, parent.index(seed), 16, 7, False)
            downstairs, _ = orbit_counts(folded, word, seed, 12, 7, False)
            assert {project(counts, 12) for counts in upstairs} == downstairs
            checked_forms += len(downstairs)
            checked_runs += 1
    print(f"asymmetric-hyperbolic folding runs={checked_runs} factors={checked_factors} forms={checked_forms}")


def main():
    test("A2", symmetric_matrix(2, [(0, 1, 1)]), (0, 1) * 5, (0, 1, 2), 7, 5)
    test("affine-A2", symmetric_matrix(3, [(0, 1, 1), (0, 2, 1), (1, 2, 1)]),
         (0, 1, 2) * 4, (0, 1, 2), 8, 6)
    test("parallel-hyperbolic", symmetric_matrix(3, [(0, 1, 2), (0, 2, 1), (1, 2, 1)]),
         (0, 1, 2) * 4, (0, 1, 2), 7, 5)
    e6 = [(0, 1, 1), (0, 3, 1), (0, 5, 1), (1, 2, 1), (3, 4, 1), (5, 6, 1)]
    nonperiodic = (0, 1, 2, 3, 4, 5, 6, 0, 5, 6, 1, 2, 3, 4) + tuple(range(7)) * 3
    test("affine-E6", symmetric_matrix(7, e6), nonperiodic, (0, 1, 2, 7), 21, 8)
    e7 = [(0, 1, 1), (1, 2, 1), (2, 7, 1), (0, 3, 1), (3, 4, 1), (4, 6, 1), (0, 5, 1)]
    test("affine-E7", symmetric_matrix(8, e7), tuple(range(8)) * 4, (0, 2, 5), 19, 7)
    e8 = [(0, 1, 1), (0, 5, 1), (5, 8, 1), (0, 3, 1), (3, 4, 1), (4, 6, 1), (6, 2, 1), (2, 7, 1)]
    test("affine-E8", symmetric_matrix(9, e8), tuple(range(9)) * 4, (0, 2, 5), 21, 7)
    test_folding()


if __name__ == "__main__":
    main()
