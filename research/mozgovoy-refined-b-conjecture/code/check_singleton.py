"""Replay the singleton-marked recursion and the Jack down-residue conversion.

The rooted recurrence below adapts the campaign's check_recursions.py.
The Jack input uses the independent Laplace–Beltrami solver in probe.py.
"""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import permutations
import json
from math import prod
from pathlib import Path

from check_recursions import merge
from probe import jack_table, partitions, z


def rooted_tables(maximum):
    """Apply the lifted recursion before substituting for the root face."""
    rooted = {}
    for n in range(1, maximum + 1):
        for root_degree in range(1, n + 1):
            states = {(root_degree, 0, (), (), 0, 0, 0): 1}
            for _ in range(root_degree):
                next_states = Counter()
                for (total, d, p, q, length, br, es), count in states.items():
                    next_states[total, d + 1, p, q, length + 1, br, es] += count
                    if d:
                        next_states[total, d + 1, p, q, length, br + 1, es] += d * count
                    for j in range(1, d + 1):
                        next_states[total, d - j + 1, merge(p, (j,)), q, length, br, es] += count
                    for j, multiplicity in Counter(p).items():
                        pos = p.index(j)
                        rest = p[:pos] + p[pos + 1:]
                        next_states[total, d + j + 1, rest, q, length, br, es + 1] += (
                            j * multiplicity * count
                        )
                    for size in range(1, n - total + 1):
                        for i in range(1, size + 1):
                            for (a, v, w, ell, s, t), child in rooted[size, i].items():
                                next_states[total + size, d + i + 1, merge(p, w),
                                            merge(q, (a,) + v), length + ell,
                                            br + s, es + t] += count * child
                states = next_states
            rooted[n, root_degree] = {
                (d, p, q, length, br, es): count
                for (total, d, p, q, length, br, es), count in states.items()
                if total == n
            }
    return rooted


def check_marking(maximum, data):
    rooted = rooted_tables(maximum - 1)
    totals = Counter()
    mixed = None
    previous_connected = {}
    for n in range(1, maximum + 1):
        predicted = Counter()
        if n == 1:
            predicted[(1,), (1,), 0, 0, 0] = 1
        symmetry_states = 0
        for m in range(1, n):
            for (d, p, q, length, br, es), count in rooted[n - 1, m].items():
                assert rooted[n - 1, d].get((m, q, p, length, br, es)) == count
                assert d + sum(p) == m + sum(q) == n - 1
                assert br + 2 * es == n - len(p) - len(q) - 1 - length
                symmetry_states += 1
                predicted[merge(p, (d + 1,)), merge(q, (m + 1,)), length, br, es] += count

        expected = Counter()
        hook = (n - 1, 1) if n >= 2 else ()
        divisor = hook.count(1)
        cup = {}
        connected = {}
        fixed_profile = {}
        for (p, q, length, br, es), count in predicted.items():
            if length == 1:
                fixed_profile.setdefault((p, q), {})[br, es] = count
        example_at_size = {}
        with (data / f"n{n}.jsonl").open() as source:
            next(source)
            for line in source:
                family, profiles, terms = json.loads(line)
                profiles = tuple(map(tuple, profiles))
                if family == "cup":
                    if hook in profiles:
                        cup[profiles] = {(br, es): c for br, es, c in terms}
                    continue
                connected[tuple(sorted(profiles))] = terms
                for p, q, r in set(permutations(profiles)):
                    if r == hook and min(len(p), len(q)) > 1 and len(terms) > 1:
                        example_at_size[p, q, r] = terms
                    if not r.count(1):
                        continue
                    for br, es, coefficient in terms:
                        expected[p, q, len(r) - 1, br, es] += Fraction(r.count(1) * coefficient, n)
        assert predicted == expected, n
        if example_at_size:
            mixed = min(example_at_size), example_at_size[min(example_at_size)]

        for profiles, expected_cup in cup.items():
            out = profiles[-1]
            parts = list(profiles)
            parts.remove(hook)
            cup_polynomial = Counter()
            for (br, es), count in fixed_profile.get(tuple(parts), {}).items():
                cup_polynomial[br, es + len(out) - 1] = Fraction(z(out) * count, divisor)
            if all(p[-1] == 1 for p in profiles):
                smaller = tuple(sorted(p[:-1] for p in profiles))
                prefactor = Fraction(z(out), (n - 1) * (2 if n == 2 else 1))
                for br, es, count in previous_connected[smaller]:
                    cup_polynomial[br, es + len(out) - 2] += prefactor * count
            assert cup_polynomial == expected_cup, (profiles, cup_polynomial, expected_cup)
        previous_connected = connected

        ordered_marginals = len(partitions(n)) ** 2 * n
        fixed_pairs = len(partitions(n)) ** 2 if divisor else 0
        totals.update(marginals=ordered_marginals, fixed_pairs=fixed_pairs,
                      root_states=symmetry_states, cups=len(cup))
        print(f"n={n}: {ordered_marginals} singleton marginals, {fixed_pairs} fixed-profile pairs, "
              f"{len(cup)} cup entries, {symmetry_states} root-degree symmetry states")
    assert mixed is not None, "expected a non-full-cycle test with both weights"
    print(f"Mixed-weight control {mixed[0]}: {mixed[1]}")
    print(f"PASS: {dict(totals)}")


def corners(shape, alpha):
    """Addable contents and pairs (smaller shape, shifted removable content)."""
    addable = [-len(shape)]
    removable = {}
    for row, width in enumerate(shape):
        if row == 0 or shape[row - 1] > width:
            addable.append(alpha * width - row)
        if row + 1 == len(shape) or width > shape[row + 1]:
            smaller = shape[:row] + ((width - 1,) if width > 1 else ()) + shape[row + 1:]
            removable[smaller] = alpha * width - row - 1
    return addable, removable


def check_residues(maximum):
    total = 0
    for alpha in (Fraction(1), Fraction(2), Fraction(5, 2), Fraction(4), Fraction(7)):
        previous = {(): ((Fraction(1),), Fraction(1))}
        for n in range(1, maximum + 1):
            small_parts = tuple(previous)
            basis = partitions(n)
            index = {p: i for i, p in enumerate(basis)}
            current = dict(zip(basis, jack_table(n, alpha)))
            for shape, (row, _) in current.items():
                addable, removable = corners(shape, alpha)
                residues = []
                for smaller, (small_row, inverse_norm) in previous.items():
                    direct = alpha * inverse_norm * sum(
                        row[index[p + (1,)]] * (p.count(1) + 1) * entry * z(p) * alpha ** len(p)
                        for p, entry in zip(small_parts, small_row)
                    )
                    predicted = 0
                    if smaller in removable:
                        content = removable[smaller]
                        predicted = -prod(content - a for a in addable) / prod(
                            content - c for s, c in removable.items() if s != smaller
                        )
                    assert direct == predicted, (alpha, shape, smaller, direct, predicted)
                    residues.append(predicted)
                    total += 1
                assert sum(residues) == alpha * n
            previous = current
    print(f"PASS: {total} direct one-box coefficients match rational residues at five Jack parameters")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, default=Path("data"))
    args = parser.parse_args()
    check_marking(8, args.data)
    check_residues(8)


if __name__ == "__main__":
    main()
