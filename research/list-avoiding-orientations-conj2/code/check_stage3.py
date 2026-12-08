"""Exact minimum-obstruction checks on graph6 inputs using orientation bitsets."""

import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path


def decode_graph6(line):
    order = line[0] - 63
    assert 0 < order < 63
    bits = [(ch - 63) >> bit & 1 for ch in line[1:] for bit in range(5, -1, -1)]
    pairs = [(u, v) for v in range(order) for u in range(v)]
    assert len(pairs) <= len(bits) < len(pairs) + 6
    assert not any(bits[len(pairs):])
    return order, tuple(edge for edge, bit in zip(pairs, bits) if bit)


def degrees(order, edges):
    result = [0] * order
    for u, v in edges:
        result[u] += 1
        result[v] += 1
    return result


def orientation_masks(order, edges, target):
    """Enumerate all full orientations of the given labelled score vector."""
    incident = [[] for _ in range(order)]
    for index, (u, v) in enumerate(edges):
        incident[u].append((index, v))
        incident[v].append((index, u))

    # Process a smallest remaining degree first, with fixed ties.
    pending = set(range(order))
    schedule = []
    while pending:
        v = min(pending, key=lambda x: (sum(w in pending for _, w in incident[x]), x))
        pending.remove(v)
        schedule.append((v, [(i, w) for i, w in incident[v] if w in pending]))

    capacity = [len(row) for row in incident]
    need = list(target)

    def visit(step, mask):
        if step == order:
            yield mask
            return
        v, remaining = schedule[step]
        if not 0 <= need[v] <= len(remaining):
            return
        for _, w in remaining:
            capacity[w] -= 1
        for outgoing in combinations(range(len(remaining)), need[v]):
            outgoing = set(outgoing)
            contribution = 0
            valid = True
            for j, (i, w) in enumerate(remaining):
                if j not in outgoing:
                    need[w] -= 1
                tail = v if j in outgoing else w
                if tail != edges[i][0]:
                    contribution |= 1 << i
                valid &= 0 <= need[w] <= capacity[w]
            if valid:
                yield from visit(step + 1, mask | contribution)
            for j, (_, w) in enumerate(remaining):
                if j not in outgoing:
                    need[w] += 1
        for _, w in remaining:
            capacity[w] += 1

    return list(visit(0, 0))


def signed_bitsets(masks, edge_count):
    width = (len(masks) + 7) // 8
    negative = bytearray(width)
    flips = [bytearray(width) for _ in range(edge_count)]
    for position, mask in enumerate(masks):
        flags = mask ^ masks[0]
        offset, bit = divmod(position, 8)
        if flags.bit_count() % 2:
            negative[offset] |= 1 << bit
        while flags:
            lowest = flags & -flags
            flips[lowest.bit_length() - 1][offset] |= 1 << bit
            flags ^= lowest
    all_orientations = (1 << len(masks)) - 1
    negative = int.from_bytes(negative, 'little')
    no_flip = [all_orientations ^ int.from_bytes(row, 'little') for row in flips]
    return all_orientations, negative, no_flip


def forest_and_separation(order, edges, deleted, low):
    root = list(range(order))

    def representative(v):
        while root[v] != v:
            v = root[v]
        return v

    for i in deleted:
        u, v = edges[i]
        a, b = representative(u), representative(v)
        if a == b:
            return False, False
        root[a] = b
    u, v = low
    return True, representative(u) != representative(v)


def scan_pair(order, edges, target, low):
    masks = orientation_masks(order, edges, target)
    if not masks:
        return None
    all_orientations, negative, no_flip = signed_bitsets(masks, len(edges))
    result = None
    for k in range(order):
        witnesses = Counter()
        for deleted in combinations(range(len(edges)), k):
            compatible = all_orientations
            for i in deleted:
                compatible &= no_flip[i]
            diff = compatible.bit_count() - 2 * (compatible & negative).bit_count()
            if not diff:
                continue
            witnesses['minimum sets'] += 1
            endpoints = {v for i in deleted for v in edges[i]}
            for v in low:
                witnesses[f'avoids {v}'] += v not in endpoints
            forest, separated = forest_and_separation(order, edges, deleted, low)
            witnesses['forests'] += forest
            witnesses['separating forests'] += separated
            for v in low:
                witnesses[f'forest avoids {v}'] += forest and v not in endpoints
        if witnesses:
            result = k, witnesses
            break
    assert result is not None, (order, edges, target)
    return result


def run_graphs(path, min_edges, max_edges):
    summary = Counter()
    for line in path.read_bytes().splitlines():
        order, edges = decode_graph6(line)
        if not min_edges <= len(edges) <= max_edges:
            continue
        deg = degrees(order, edges)
        odd = [v for v, d in enumerate(deg) if d % 2]
        if len(odd) != 4:
            continue
        summary['graphs'] += 1
        for low in combinations(odd, 2):
            target = tuple(d // 2 + int(d % 2 and v not in low) for v, d in enumerate(deg))
            result = scan_pair(order, edges, target, low)
            if result is None:
                summary['infeasible pairs'] += 1
                continue
            k, witnesses = result
            summary['feasible pairs'] += 1
            summary[f'k={k}'] += 1
            assert witnesses['forests'] > 0
            assert all(witnesses[f'avoids {v}'] for v in low)
            if not witnesses['separating forests']:
                summary['pairs without separating forest'] += 1
                print(line.decode(), low, 'no separating forest', k, witnesses, flush=True)
            for v in low:
                if not witnesses[f'forest avoids {v}']:
                    summary['low roots without isolating forest'] += 1
                    print(line.decode(), low, 'no isolating forest at', v, k, witnesses, flush=True)
    print(path.name, min_edges, max_edges, dict(sorted(summary.items())), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('file', type=Path)
    parser.add_argument('--min-edges', type=int, default=0)
    parser.add_argument('--max-edges', type=int, default=100)
    args = parser.parse_args()
    run_graphs(args.file, args.min_edges, args.max_edges)
