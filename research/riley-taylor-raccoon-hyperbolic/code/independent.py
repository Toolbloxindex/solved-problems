"""Small-range reference check of the C++ scan using the full diagram axioms."""

import argparse
from itertools import combinations
import json
import sys

from diagram import Shadow, graph_bracket, span


def rotations(stream):
    if stream.read(15) != b">>planar_code<<":
        raise ValueError("unexpected planar_code header")
    while raw := stream.read(1):
        rotation = {}
        for v in range(1, raw[0] + 1):
            order = []
            while (neighbor := stream.read(1)) != b"\0":
                if not neighbor:
                    raise ValueError("truncated planar_code")
                order.append(neighbor[0])
            rotation[v] = order
        yield rotation


def dual_shadow(rotation):
    darts = {(a, b): None for a, neighbors in rotation.items() for b in neighbors}
    successors = {(a, b): (b, neighbors[(i + 1) % len(neighbors)])
                  for b, neighbors in rotation.items() for i, a in enumerate(neighbors)}
    order = []
    for edge in darts:
        if darts[edge] is not None:
            continue
        d = edge
        start = len(order)
        while darts[d] is None:
            darts[d] = len(order)
            order.append(d)
            d = successors[d]
        if len(order) != start + 4 or d != edge:
            raise ValueError("input is not a quadrangulation")
    return Shadow(tuple(darts[b, a] for a, b in order))


def read_witnesses(path):
    with open(path) as source:
        for line in source:
            left, right = line.split("|")
            identifier, *mate = map(int, left.split())
            for token in right.split():
                bits, mirror = map(int, token.split(":"))
                yield identifier, tuple(mate), bits, mirror


def scan(stream, max_patches, stride):
    for identifier, rotation in enumerate(rotations(stream), 1):
        if identifier % stride:
            continue
        shadow = dual_shadow(rotation)
        alternating = shadow.alternating()
        for count in range(1, max_patches + 1):
            for positions in combinations(range(shadow.n), count):
                bits = sum(1 << i for i in positions)
                for mirror in (0, 1):
                    over = [o ^ int(i in positions) ^ mirror for i, o in enumerate(alternating)]
                    audit = shadow.audit(over)
                    if accepts(audit, count):
                        yield identifier, shadow.mate, bits, mirror


def accepts(audit, count):
    return (audit["prime"] and audit["square"] and audit["patches"] == count
            and audit["region_sizes"] == [4] * count
            and all(audit[f"R{i}"] for i in range(1, 5)))


def known_ring(stream, want_adequate):
    for identifier, rotation in enumerate(rotations(stream), 1):
        shadow = dual_shadow(rotation)
        alternating = shadow.alternating()
        for flip in range(1, 1 << (shadow.n - 1)):
            for mirror in (0, 1):
                baseline = [o ^ mirror for o in alternating]
                over = [o ^ ((flip >> i) & 1) for i, o in enumerate(baseline)]
                audit = shadow.audit(over)
                if (audit["square"] and audit["R1"] and audit["prime"]
                        and audit["region_shapes"] == ["annulus"]):
                    bracket = shadow.bracket(over)
                    assert graph_bracket(*shadow.tait(baseline), flip) == bracket
                    extremes = [shadow.state(over, bits) for bits in (0, (1 << shadow.n) - 1)]
                    adequate = all(loops == 0 for circles, loops in extremes)
                    if adequate != want_adequate:
                        continue
                    return dict(map=identifier, mate=shadow.mate, over=over, audit=audit,
                                crossings=shadow.n, adequate=adequate, bracket=bracket, span=span(bracket),
                                extreme_states=extremes)
    return None


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--ring", choices=("adequate", "nonadequate"))
    parser.add_argument("--expect")
    parser.add_argument("--max-patches", type=int, default=3)
    parser.add_argument("--stride", type=int, default=1)
    args = parser.parse_args()
    if args.ring:
        print(json.dumps(known_ring(sys.stdin.buffer, args.ring == "adequate"), sort_keys=True, indent=2))
    else:
        results = set(scan(sys.stdin.buffer, args.max_patches, args.stride))
        if args.expect:
            expected = {r for r in read_witnesses(args.expect) if r[0] % args.stride == 0}
            if results != expected:
                raise RuntimeError(f"mismatch: Python-only {results - expected}, C++-only {expected - results}")
        print(json.dumps(dict(stride=args.stride, max_patches=args.max_patches,
                              diagram_assignments=len(results)), sort_keys=True))


if __name__ == "__main__":
    main()
