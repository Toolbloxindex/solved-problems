#!/usr/bin/env python3
"""Measure finite disk completion subproblems for the h+t <= 10 route."""
import argparse
from collections import Counter
from functools import lru_cache
import itertools
import json
from math import prod
from pathlib import Path
import random
import resource
import runpy
import time

feasible_vectors = runpy.run_path(str(Path(__file__).with_name("ports.py")))["feasible_vectors"]


def placements(vertices, boundary_sets, needed):
    """Place one label-pair's ports in internal faces or outside."""
    if not vertices:
        if not any(needed):
            yield ()
        return
    vertex, *rest = vertices
    if vertex in boundary_sets[0]:
        for placements_rest in placements(rest, boundary_sets, needed):
            yield ((vertex, 0), *placements_rest)
    for face, count in enumerate(needed, 1):
        if count and vertex in boundary_sets[face]:
            left = list(needed)
            left[face - 1] -= 1
            for placements_rest in placements(rest, boundary_sets, left):
                yield ((vertex, face), *placements_rest)


def face_choices(labels, boundaries, needed):
    """Project full port assignments onto each face, by label pair."""
    boundary_sets = tuple(map(frozenset, boundaries))
    by_label = {}
    for label in (0, -1, -2, -3):
        vertices = [v for v, value in enumerate(labels) if value == label]
        by_label[label] = tuple(placements(vertices, boundary_sets, needed))
        assert by_label[label]
    for face, count in enumerate(needed, 1):
        choices_by_label = {}
        for label, rows in by_label.items():
            vertex_lists = {tuple(v for v, f in row if f == face) for row in rows}
            choices_by_label[label] = sorted({order for row in vertex_lists
                                              for order in itertools.permutations(row)})
        # Each positive vertex has an apex neighbor and two opposite-side
        # neighbors, with labels different from its own absolute label.
        choices = [(positive, choices_by_label[label])
                   for positive in (1, 2, 3) for label in (0, -1, -2, -3)
                   if label != -positive]
        yield face, count, choices


def shifts(word):
    return {word[i:] + word[:i] for i in range(len(word))}


@lru_cache(maxsize=2)
def cyclic_words(triangles):
    """All compatible cyclic endpoint words for one or two triangles."""
    words = []
    for group in range(triangles):
        labels = (1 << (3 * group + i) for i in range(3))
        orders = set()
        for order in itertools.permutations(labels):
            orders.update(shifts(tuple(label for label in order for _ in range(3))))
        words.append(orders)
    return sorted({shift for blocks in itertools.product(*words)
                   for shift in shifts(sum(blocks, ()))})


@lru_cache(maxsize=1024)
def compatible_groups(sizes):
    """All boundary incidence signatures with these nonzero group sizes."""
    triangles, remainder = divmod(sum(sizes), 9)
    if remainder or triangles not in (1, 2):
        raise ValueError("the disk checker supports one or two triangles")
    signatures = set()
    for word in cyclic_words(triangles):
        offset = 0
        signature = []
        for size in sizes:
            group = word[offset:offset + size]
            if len(set(group)) != size:
                break
            signature.append(sum(group))
            offset += size
        else:
            signatures.add(tuple(signature))
    return signatures


def boundary_masks(boundary, choices):
    masks = {vertex: 0 for vertex in boundary}
    for positive, vertices in choices:
        for triangle, vertex in enumerate(vertices):
            bit = 1 << (3 * triangle + positive - 1)
            assert not masks[vertex] & bit
            masks[vertex] |= bit
    return tuple(masks.values())


def word_matches(signature):
    signature = tuple(mask for mask in signature if mask)
    sizes = tuple(mask.bit_count() for mask in signature)
    return signature in compatible_groups(sizes)


def separated(first, second, width):
    """All second endpoints lie in one closed gap between first endpoints."""
    for lower, upper in zip(first, first[1:] + [first[0] + width]):
        if all((vertex - lower) % width <= upper - lower for vertex in second):
            return True
    return False


def planar_disk(boundary, choices):
    """Test whether all spokes and facial positive triangles fit in the disk."""
    masks = boundary_masks(boundary, choices)
    a = tuple(mask & 7 for mask in masks)
    b = tuple(mask >> 3 for mask in masks)
    if any(b):
        support_a = [index for index, mask in enumerate(a) if mask]
        support_b = [index for index, mask in enumerate(b) if mask]
        if not separated(support_a, support_b, len(boundary)) or not word_matches(b):
            return False
    return word_matches(a)


def join_possible(face_masks, required):
    occupied = 0
    for mask in face_masks:
        if occupied & mask:
            return False
        occupied |= mask
    return occupied & required == required


def controls():
    # One triangle with three consecutive spokes from each positive vertex.
    boundary = tuple(range(9))
    grouped = [(1 + i // 3, (v,)) for i, v in enumerate(boundary)]
    alternating = [(1 + i % 3, (v,)) for i, v in enumerate(boundary)]
    assert planar_disk(boundary, grouped)
    assert planar_disk(boundary, reversed(grouped))
    assert not planar_disk(boundary, alternating)
    # Two components, each with a legal local cyclic order. The second
    # sits in a gap between the first positive vertex's spokes.
    boundary = tuple(range(18))
    layout = (0, 9, 10, 11, 12, 13, 14, 15, 16, 17, 1, 2, 3, 4, 5, 6, 7, 8)
    position = {leaf: vertex for vertex, leaf in enumerate(layout)}
    disjoint = [(1 + i, (position[3 * i + p], position[9 + 3 * i + p]))
                for i in range(3) for p in range(3)]
    assert planar_disk(boundary, disjoint)
    interleaved = [(1 + i, (2 * (3 * i + p), 2 * (3 * i + p) + 1))
                   for i in range(3) for p in range(3)]
    assert not planar_disk(boundary, interleaved)
    assert join_possible((0b001, 0b010, 0b100), 0b101)
    assert not join_possible((0b001, 0b011, 0b100), 0b101)
    assert not join_possible((0b001, 0b010), 0b101)
    compatible_groups.cache_clear()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cores")
    parser.add_argument("--samples-per-face", type=int, default=128)
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    if args.samples_per_face < 1:
        parser.error("--samples-per-face must be positive")
    controls()
    rng_seed = 20261204
    random_source = random.Random(rng_seed)
    with open(args.cores, encoding="utf-8") as file:
        folds = json.load(file)["folds"]
    if folds[-1]["h"] < 7:
        parser.error("core enumeration must include h = 7")
    work = []
    replay_checks = []
    start = time.process_time()
    for fold in folds:
        for index, row in enumerate(fold["survivors"]):
            if max(row["inner_lengths"]) < 12:
                continue
            if fold["h"] + row["min_positive_triangles"] > 10:
                continue
            for vector, (labels, boundaries, needed, _) in enumerate(
                    feasible_vectors(row, 10, Counter())):
                for face, triangles, choices in face_choices(labels, boundaries, needed):
                    assert triangles in (1, 2)
                    count = prod(len(group) for _, group in choices)
                    accepted = 0
                    test_start = time.process_time()
                    for attempt in range(args.samples_per_face):
                        candidate = [(pos, random_source.choice(group)) for pos, group in choices]
                        outcome = planar_disk(boundaries[face], candidate)
                        accepted += outcome
                        if attempt < 8:
                            replay_checks.append((boundary_masks(boundaries[face], candidate),
                                                  outcome))
                    work.append({"h": fold["h"], "core_index": index, "vector": vector,
                                 "face": face, "triangles": triangles,
                                 "local_patterns": count, "samples": args.samples_per_face,
                                 "accepted": accepted,
                                 "cpu_seconds": time.process_time() - test_start})
    sample_cpu = time.process_time() - start
    for signature, outcome in replay_checks:
        assert word_matches(signature) == outcome
    join_source = random.Random(rng_seed)
    join_cases = []
    # Include disjoint cases so the hot loop measures full scans as well
    # as early collisions.
    for _ in range(512):
        overlapping = tuple(join_source.getrandbits(84) for _ in range(3))
        disjoint = tuple(join_source.getrandbits(28) << shift for shift in (0, 28, 56))
        join_cases.append((overlapping, join_source.getrandbits(84)))
        join_cases.append((disjoint, disjoint[0] | disjoint[1] | disjoint[2]))
    join_start = time.process_time()
    join_accepted = sum(join_possible(masks, required) for _ in range(1024)
                        for masks, required in join_cases)
    result = {
        "seed": rng_seed,
        "work": work,
        "total_sample_cpu_seconds": sample_cpu,
        "template_cross_checks": len(replay_checks),
        "join_benchmark": {"samples": 1024 * len(join_cases), "accepted": join_accepted,
                           "cpu_seconds": time.process_time() - join_start},
        "peak_rss_kib": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
    }
    with open(args.output, "w", encoding="utf-8") as file:
        json.dump(result, file, indent=2, sort_keys=True)
        file.write("\n")
    for t in (1, 2):
        jobs = [row for row in work if row["triangles"] == t]
        sizes = sum(row["local_patterns"] for row in jobs)
        duration = sum(row["cpu_seconds"] for row in jobs)
        samples = sum(row["samples"] for row in jobs)
        print(f"t={t} jobs={len(jobs)} patterns={sizes} samples={samples} "
              f"accepted={sum(r['accepted'] for r in jobs)} cpu={duration:.6f}s "
              f"by-average={sizes * duration / samples:.3f}s "
              f"by-slowest-batch={sizes * max(r['cpu_seconds'] / r['samples'] for r in jobs):.3f}s")
    print(f"Peak RSS {result['peak_rss_kib']} KiB.")
    print("Join benchmark", result["join_benchmark"])


if __name__ == "__main__":
    main()
