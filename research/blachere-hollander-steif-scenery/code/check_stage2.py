"""Exact finite diagnostics for the cut insertion proof."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import cache
from itertools import accumulate, product


@cache
def unfold(path):
    minimum = min(path)
    if minimum == 0:
        return path, ()
    turn = path.index(minimum)
    backward = tuple(site - minimum for site in reversed(path[: turn + 1]))
    spans = []
    reflected = [0]
    start = 0
    direction = 1
    while start < turn:
        extremum = (max if direction == 1 else min)(backward[start:])
        end = max(i for i in range(start, turn + 1) if backward[i] == extremum)
        offset = reflected[-1]
        reflected.extend(
            offset + direction * (backward[i] - backward[start])
            for i in range(start + 1, end + 1)
        )
        spans.append(reflected[-1] - offset)
        start = end
        direction = -direction
    length = reflected[-1]
    result = tuple(length - level for level in reversed(reflected))
    result += tuple(length + level - minimum for level in path[turn + 1 :])
    return result, tuple(spans)


def undo(path, spans):
    if not spans:
        return path
    level = sum(spans)
    turn = path.index(level)
    bridge = tuple(level - site for site in reversed(path[: turn + 1]))
    times = [0]
    for boundary in accumulate(spans):
        times.append(max(i for i, site in enumerate(bridge) if site == boundary))
    reversed_steps = []
    for segment, (left, right) in enumerate(zip(times, times[1:])):
        increments = (
            bridge[j + 1] - bridge[j] for j in range(left, right)
        )
        reversed_steps.extend((-1) ** segment * step for step in increments)
    original_steps = [-step for step in reversed(reversed_steps)]
    original_steps.extend(
        path[j + 1] - path[j] for j in range(turn, len(path) - 1)
    )
    return tuple(accumulate(original_steps, initial=0))


def insert(path, time):
    prefix = tuple(path[time] - path[i] for i in range(time, -1, -1))
    suffix = tuple(site - path[time + 1] for site in path[time + 1 :])
    left, left_spans = unfold(prefix)
    right, right_spans = unfold(suffix)
    repaired = tuple(left[-1] - site for site in reversed(left))
    repaired += tuple(left[-1] + 1 + site for site in right)
    return repaired, left_spans, right_spans


def cuts(path):
    """Use disjoint site sets and the direction of the intervening edge."""
    return {
        k for k in range(len(path) - 1)
        if path[k + 1] > path[k] and set(path[: k + 1]).isdisjoint(path[k + 1 :])
    }


def check_refinement(path, image):
    original_sites = {}
    for original, transformed in zip(path, image, strict=True):
        assert original_sites.setdefault(transformed, original) == original


def check_paths(depth):
    path_checks = edge_checks = max_new_cuts = 0
    for n in range(depth + 1):
        for steps in product((-1, 0, 1), repeat=n):
            path = tuple(accumulate(steps, initial=0))
            image, spans = unfold(path)
            check_refinement(path, image)
            assert all(a > b > 0 for a, b in zip(spans, spans[1:]))
            assert not spans or spans[-1] > 0
            assert undo(image, spans) == path
            assert min(image) == 0
            assert max(image) <= max(path) - min(path) + sum(spans)
            assert image[-1] - path[-1] == sum(spans) - min(path)
            assert all(abs(a - b) <= 1 for a, b in zip(image, image[1:]))
            assert sum(a == b for a, b in zip(image, image[1:])) == steps.count(0)
            path_checks += 1
            old_cuts = cuts(path)
            for k, step in enumerate(steps):
                image, left, right = insert(path, k)
                left_image = tuple(image[k] - site for site in reversed(image[: k + 1]))
                right_image = tuple(site - image[k + 1] for site in image[k + 1 :])
                prefix = undo(left_image, left)
                suffix = undo(right_image, right)
                reconstructed = tuple(prefix[-1] - site for site in reversed(prefix))
                reconstructed += tuple(prefix[-1] + step + site for site in suffix)
                assert reconstructed == path
                check_refinement(path, image)
                new_cuts = cuts(image)
                assert k in new_cuts
                new_count = len(new_cuts - old_cuts)
                length = sum(left) + sum(right)
                deficit = max(path[: k + 1]) - path[k] + path[k + 1] - min(path[k + 1 :])
                range_increase = len(set(image[1:])) - len(set(path[1:]))
                assert range_increase <= length + deficit + 3
                assert deficit <= length
                assert new_count <= 3 * (length + 1)
                new_steps = tuple(b - a for a, b in zip(image, image[1:]))
                assert all(move in (-1, 0, 1) for move in new_steps)
                assert new_steps[k] == 1
                assert new_steps.count(0) == steps.count(0) - (step == 0)
                assert 2 * (new_steps.count(1) - steps.count(1) - (step != 1)) == length + deficit
                max_new_cuts = max(max_new_cuts, new_count)
                edge_checks += 1
    print(f"Path depth {depth}: {path_checks} unfoldings, {edge_checks} insertions, "
          f"{max_new_cuts} maximum new cuts.")
    unfold.cache_clear()


def exact_joint(n, numerators):
    """Tabulate full-color assignments with a common integer weight denominator."""
    joint = defaultdict(Counter)
    for steps in product(range(-1, 2), repeat=n):
        weight = 1
        for step in steps:
            weight *= numerators[step + 1]
        if weight == 0:
            continue
        path = tuple(accumulate(steps, initial=0))
        cut_mask = sum(1 << k for k in cuts(path))
        sites = sorted(set(path))
        scale = weight << (n + 1 - len(sites))
        for colors in product((0, 1), repeat=len(sites)):
            scenery = dict(zip(sites, colors))
            word = tuple(scenery[site] for site in path[1:])
            joint[word][cut_mask, scenery[0]] += scale
    return joint


def check_cylinders(depth):
    factor_checks = comparisons = 0
    for weights in ((19, 0, 81), (19, 100, 81), (19, 300, 81), (0, 9, 1)):
        for n in range(1, depth + 1):
            joint = exact_joint(n, weights)
            assert len(joint) == 2**n
            assert sum(sum(row.values()) for row in joint.values()) == (
                sum(weights)**n * 2**(n + 1)
            )
            totals = {}
            references = {}
            for word, row in joint.items():
                total = sum(row.values())
                one = sum(weight for (_, color), weight in row.items() if color == 1)
                if weights[0] == 0:
                    assert 20 * one == (18 * word[0] + 1) * total
                probabilities = []
                for k in range(n):
                    local = Counter()
                    for (mask, color), weight in row.items():
                        if mask & (1 << k):
                            local[mask & ((1 << k) - 1), color] += weight
                    denominator = sum(local.values())
                    assert denominator > 0
                    probabilities.append(denominator)
                    reference, base = references.setdefault(
                        (k, word[:k]), (local, denominator)
                    )
                    assert all(
                        local[key] * base == reference[key] * denominator
                        for key in local.keys() | reference.keys()
                    )
                    factor_checks += 1
                totals[word] = total, one, probabilities

            for word, left in totals.items():
                for other, right in totals.items():
                    common = 0
                    while common < n and word[common] == other[common]:
                        common += 1
                    if not common or word >= other:
                        continue
                    a = sum(1 << k for k in range(common)
                            if left[2][k] * right[0] >= right[2][k] * left[0])
                    if 2 * a.bit_count() >= common:
                        missing_word = other
                        missing_total = right[0]
                    else:
                        a ^= (1 << common) - 1
                        missing_word = word
                        missing_total = left[0]
                    missed = sum(weight for (mask, _), weight in joint[missing_word].items()
                                 if not mask & a)
                    gap_numerator = abs(left[1] * right[0] - right[1] * left[0])
                    assert gap_numerator * missing_total <= missed * left[0] * right[0]
                    comparisons += 1
    print(f"Cylinder depth {depth}: {factor_checks} prefix-factor checks, "
          f"{comparisons} exact word-pair comparisons across four step laws.")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--paths", type=int, default=9)
    parser.add_argument("--cylinders", type=int, default=6)
    arguments = parser.parse_args()
    check_paths(arguments.paths)
    check_cylinders(arguments.cylinders)
