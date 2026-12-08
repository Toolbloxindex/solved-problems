"""Exact invariant screens for supplied patch witnesses and ordinary torus links."""

import argparse
from collections import Counter
import json
from itertools import combinations
from math import gcd
from time import process_time

from diagram import Shadow, braid, determinant, graph_bracket, span
from independent import accepts, read_witnesses


def unit_key(poly):
    # Multiplication by a Laurent unit permits shifting the least degree to zero
    # and making its coefficient positive. Reflect as well for mirrors.
    first, last = min(poly), max(poly)
    forward = tuple(sorted((i - first, c * (1 if poly[first] > 0 else -1))
                           for i, c in poly.items()))
    reverse = tuple(sorted((last - i, c * (1 if poly[last] > 0 else -1))
                           for i, c in poly.items()))
    return min(forward, reverse)


def linking_numbers(shadow, over):
    strands = shadow.components()
    orientation = {d: i for i, comp in enumerate(strands) for d in comp}
    counts = Counter()
    for v, o in enumerate(over):
        over_darts = (4 * v + o, 4 * v + o + 2)
        under_darts = (4 * v + (o ^ 1), 4 * v + (o ^ 1) + 2)
        a = next(d for d in over_darts if d in orientation)
        b = next(d for d in under_darts if d in orientation)
        u, w = sorted((orientation[a], orientation[b]))
        if u != w:
            counts[u, w] += 1 if (a - b) % 4 == 1 else -1
    assert all(value % 2 == 0 for value in counts.values())
    return sorted(abs(counts[i, j]) // 2 for i, j in combinations(range(len(strands)), 2))


def component_diagrams(shadow, over):
    for strand in shadow.components():
        darts = set(strand) | {shadow.mate[d] for d in strand}
        kept = [v for v in range(shadow.n) if all(4*v + j in darts for j in range(4))]
        if not kept:
            yield None, ()
            continue
        new_darts = [4*v + j for v in kept for j in range(4)]
        new_index = {dart: i for i, dart in enumerate(new_darts)}
        mate = []
        for dart in new_darts:
            next_dart = shadow.mate[dart]
            while next_dart not in new_index:
                next_dart = shadow.mate[next_dart ^ 2]
            mate.append(new_index[next_dart])
        yield Shadow(mate), tuple(over[v] for v in kept)


def compare(shadow, over, centers, bracket_limit=18):
    colors = tuple(o ^ (v in centers) for v, o in enumerate(over))
    assert colors in (shadow.alternating(), tuple(o ^ 1 for o in shadow.alternating()))
    mask = sum(1 << v for v in centers)
    vertices, edges = shadow.tait(colors)
    det = determinant(vertices, edges, mask)
    components = len(shadow.components())
    links = linking_numbers(shadow, over)
    bracket = None
    cpu = {}
    if shadow.n <= bracket_limit:
        start = process_time()
        bracket = shadow.bracket(over)
        cpu["dart_bracket"] = process_time() - start
        start = process_time()
        assert graph_bracket(vertices, edges, mask) == bracket
        cpu["tait_bracket"] = process_time() - start
        least = min(bracket)
        assert det == abs(sum((-1) ** ((e - least) // 4) * c for e, c in bracket.items()))
    possible = []
    compared = []
    if components == 1 and det == 1:
        possible.append("unknot")
    for p in range(2, shadow.n + 1):
        for q in range(p, shadow.n // (p - 1) + 1):
            components_expected = gcd(p, q)
            if components != components_expected:
                continue
            if components > 1 and any(x != p*q // components**2 for x in links):
                continue
            candidate = Shadow(braid(p, list(range(1, p)) * q)[0])
            over_torus = [0] * candidate.n
            alt = candidate.alternating()
            flips = sum(o << v for v, o in enumerate(alt))
            if determinant(*candidate.tait(alt), flips) != det:
                continue
            label = f"T({p},{q})"
            if bracket:
                compared.append(label)
                if unit_key(bracket) != unit_key(candidate.bracket(over_torus)):
                    continue
            possible.append(label)
    if "unknot" in possible and bracket and span(bracket) != 0:
        possible.remove("unknot")
    return dict(crossings=shadow.n, patches=len(centers), components=components,
                absolute_linking_numbers=links, determinant=det, bracket=bracket,
                span=span(bracket) if bracket else None, exact_cpu_seconds=cpu,
                torus_bracket_comparisons=compared, ordinary_torus_or_unknot_matches=possible)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--scan")
    parser.add_argument("--bracket-limit", type=int, default=18)
    args = parser.parse_args()
    if args.scan:
        for index, mate, mask, mirror in read_witnesses(args.scan):
            diagram = Shadow(mate)
            centers = [v for v in range(diagram.n) if mask & (1 << v)]
            over = tuple(o ^ mirror ^ (v in centers) for v, o in enumerate(diagram.alternating()))
            assert accepts(diagram.audit(over), len(centers))
            result = compare(diagram, over, centers, args.bracket_limit)
            print(json.dumps(dict(map=index, mask=mask, mirror=mirror, **result),
                             sort_keys=True), flush=True)
    else:
        with open("data/patch-examples.jsonl") as stream:
            for record in map(json.loads, stream):
                if record["score"]:
                    continue
                diagram = Shadow(record["mate"])
                assert accepts(diagram.audit(record["over"]), len(record["centers"]))
                result = compare(diagram, record["over"], record["centers"], args.bracket_limit)
                print(json.dumps(result, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
