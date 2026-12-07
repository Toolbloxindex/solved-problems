"""Enumerate exact extension tables of selected one-face Gallai-tree patches."""

import argparse
import json
import random
from itertools import combinations
from time import perf_counter, process_time

from coloring import adjacency, connectivity_checks, direct_color, edge, face_edges, plane_embedding


def gallai_blocks(vertices, edges):
    """Split at cut vertices, then verify every resulting block."""
    if len(vertices) == 1:
        return [tuple(vertices)]
    for cut in sorted(vertices):
        remaining = set(vertices) - {cut}
        pieces = []
        while remaining:
            piece = {remaining.pop()}
            frontier = list(piece)
            while frontier:
                v = frontier.pop()
                neighbors = {w for w in remaining if edge(v, w) in edges}
                remaining.difference_update(neighbors)
                piece.update(neighbors)
                frontier.extend(neighbors)
            pieces.append(piece)
        if len(pieces) > 1:
            blocks = []
            for piece in pieces:
                sub = gallai_blocks(piece | {cut}, edges)
                if sub is None:
                    return None
                blocks.extend(sub)
            return sorted(blocks)
    degrees = [sum(edge(v, w) in edges for w in vertices if v != w) for v in vertices]
    n = len(vertices)
    if min(degrees) == n - 1 or (n % 2 == 1 and set(degrees) == {2}):
        return [tuple(sorted(vertices))]
    return None


def patches(b):
    rim = tuple(range(b))
    seed = tuple((v, rim[(v + 1) % b], b) for v in rim)
    states = {seed}
    samples = {}
    counts = {}
    for q_size in range(1, 5):
        low = set(range(b, b + q_size))
        for faces in sorted(states):
            all_edges = face_edges(faces)
            blocks = gallai_blocks(low, all_edges)
            if blocks is not None and len(blocks) <= 3:
                kind = (len(blocks), tuple(sorted(map(len, blocks))))
                counts[kind] = counts.get(kind, 0) + 1
                samples.setdefault(kind, (faces, blocks))
        expanded = set()
        for faces in states:
            for i, face in enumerate(faces):
                v, w, z = face
                new = b + q_size
                pieces = [(v, w, new), (w, z, new), (z, v, new)]
                replace = list(faces[:i] + faces[i + 1:]) + pieces
                normalized = [min(f[i:] + f[:i] for i in range(len(f))) for f in replace]
                expanded.add(tuple(sorted(normalized)))
        states = expanded
    return counts, samples


def odd_ring(b, length):
    """Triangulate the annulus between two cycles, preserving the odd inner face."""
    faces, i = [], 0
    for v in range(b):
        for _ in range(length // b + (v < length % b)):
            faces.append((v, b + (i + 1) % length, b + i % length))
            i += 1
        faces.append((v, (v + 1) % b, b + i % length))
    low = tuple(range(b, b + length))
    faces.append(low)
    return tuple(faces), [low]


def peel_order(blocks, graph):
    remaining = set(blocks)
    order = []
    while remaining:
        for block in sorted(remaining):
            shared = set(block).intersection(v for other in remaining - {block} for v in other)
            if len(shared) <= 1:
                cut = next(iter(shared), None)
                private = tuple(v for v in block if v != cut)
                order.append((private, cut, len(graph[private[0]].intersection(block))))
                remaining.remove(block)
                break
        else:
            raise ValueError("Block-cut graph must be a tree")
    return order


def bad_residual(residual, order):
    """Leaf peeling for the block palettes in Lemma 2."""
    for private, cut, rank in order:
        palette = residual[private[0]]
        if palette.bit_count() != rank or any(residual[v] != palette for v in private[1:]):
            return False
        if cut is not None:
            if residual[cut] & palette != palette:
                return False
            residual[cut] ^= palette
    return True


def proper_cycle(domains):
    options = tuple(tuple(d) for d in domains)
    size = len(options)
    assignment = [None] * size

    def visit(i):
        if i == size:
            yield tuple(assignment)
            return
        for a in options[i]:
            if (i == 0 or a != assignment[i - 1]) and (i < size - 1 or a != assignment[0]):
                assignment[i] = a
                yield from visit(i + 1)

    yield from visit(0)


def deletions(relation, k, bound):
    """Minimum total unary deletion budget, with at most bound per protector."""
    rows = {a: {b for x, b in relation if x == a} for a in range(k)}
    active = [a for a, row in rows.items() if row]
    best = None
    for count in range(min(bound, len(active)) + 1):
        for left in combinations(active, count):
            right = set().union(*(row for a, row in rows.items() if a not in left))
            if len(right) <= bound:
                proposal = (len(left) + len(right), left, tuple(sorted(right)))
                best = min(best, proposal) if best is not None else proposal
    return best


def signature(b, faces, blocks, k, profile):
    edges = face_edges(faces)
    graph = adjacency(range(max(v for pair in edges for v in pair) + 1), edges)
    plane_embedding(graph, list(faces) + [tuple(reversed(range(b)))])
    connectivity_checks(graph)
    interior = {v: graph[v] - set(range(b)) for v in graph if v >= b}
    assert sorted(gallai_blocks(set(interior), edges)) == sorted(blocks)
    assert all(len(graph[v]) <= 10 for v in interior)
    neighbors = {v: sorted(graph[v] - interior[v]) for v in interior}
    original = {}
    rng = random.Random(261006216 + b)
    for v in interior:
        size = len(graph[v])
        if profile == "target":
            original[v] = set(neighbors[v])
        elif profile == "uniform":
            original[v] = set(range(size))
        else:
            original[v] = set(rng.sample(range(max(k, size) + 2), size))
    if profile == "target":
        next_color = b
        for block in blocks:
            rank = len(interior[block[0]].intersection(block))
            for v in block:
                original[v].update(range(next_color, next_color + rank))
            next_color += rank
    assert all(len(original[v]) == len(graph[v]) for v in interior)
    order = peel_order(blocks, interior)
    original_masks = {v: sum(1 << a for a in original[v]) for v in interior}
    # A bad residual requires every boundary neighbor to remove a distinct
    # list color at every incident interior vertex. Test that before peeling.
    rows = []
    proper = rechecks = p1_rows = p2_rows = 0
    noncuts = {v for v in interior if sum(v in block for block in blocks) == 1}
    pair = (0, 2 if b >= 4 else 1)
    start, cpu = perf_counter(), process_time()
    for assignment in proper_cycle([range(k)] * b):
        proper += 1
        residual = {}
        for v, adjacent in neighbors.items():
            mask = original_masks[v]
            for w in adjacent:
                mask &= ~(1 << assignment[w])
            if mask.bit_count() > len(interior[v]):
                break
            residual[v] = mask
        else:
            if any(len({residual[v] for v in block if v in noncuts}) > 1 for block in blocks):
                p2_rows += 1
            elif bad_residual(residual.copy(), order):
                rows.append(assignment)
        if len(residual) < len(interior):
            p1_rows += 1
        if proper <= 128 or (rows and assignment == rows[-1]):
            actual = direct_color(interior, {v: original[v] - {assignment[w] for w in neighbors[v]}
                                             for v in interior})
            assert actual == (not rows or assignment != rows[-1])
            rechecks += 1
    elapsed, cpu_seconds = perf_counter() - start, process_time() - cpu
    assert proper == (k - 1) ** b + (-1) ** b * (k - 1)
    if profile == "target":
        assert tuple(range(b)) in rows
    relation = {(row[pair[0]], row[pair[1]]) for row in rows}
    return {
        "edges": sorted(edges), "faces": faces, "blocks": blocks, "boundary_size": b,
        "interior_lists": {v: sorted(values) for v, values in original.items()},
        "boundary_palette_size": k, "profile": profile, "proper": proper,
        "direct_search_rechecks": rechecks, "suffices_by_slack": p1_rows,
        "suffices_by_noncuts": p2_rows, "forbidden": rows, "protector_pair": pair,
        "forbidden_pairs": sorted(relation), "budget2_cover": deletions(relation, k, 2),
        "budget3_cover": deletions(relation, k, 3), "cpu_seconds": round(cpu_seconds, 6),
        "wall_seconds": round(elapsed, 6),
    }


def run():
    output = {"counts": {}, "tables": [], "benchmark": []}
    for b in range(3, 7):
        counts, examples = patches(b)
        output["counts"][b] = {str(kind): count for kind, count in sorted(counts.items())}
        # One representative per block-size profile, plus a chordless pentagon.
        selected = list(sorted(examples.items())) + [((1, (5,)), odd_ring(b, 5))]
        for _, (faces, blocks) in selected:
            for profile in ("target", "uniform", "skew"):
                output["tables"].append(signature(b, faces, blocks, 6, profile))
        for k in (4, 6, 8, 10):
            # One-vertex wheels, with the largest profile as a separate sample.
            faces, blocks = examples[(1, (1,))]
            output["benchmark"].append(signature(b, faces, blocks, k, "uniform"))
        faces, blocks = examples[max(examples)]
        output["benchmark"].append(signature(b, faces, blocks, 10, "target"))
    return output


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", default="data/boundary.json")
    args = parser.parse_args()
    with open(args.out, "w", encoding="utf-8") as file:
        json.dump(run(), file, sort_keys=True, separators=(",", ":"))
        file.write("\n")
