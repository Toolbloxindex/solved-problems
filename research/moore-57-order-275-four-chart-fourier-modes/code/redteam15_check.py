#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Rebuild the four-cubic leaf join from absolute endpoint coordinates."""

from collections import Counter, defaultdict
from itertools import product
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
FULL = (1 << 11) - 1
SQUARES = {u * u % 11 for u in range(1, 11)}
MULTIPLIERS = [u for u in range(2, 11) if pow(u, 5, 11) == 1]


def jsonlines(path):
    with (ROOT / path).open() as source:
        return [json.loads(line) for line in source]


def leaf_endpoints(chart, powers):
    # Translate each row's phase-0 neighbor back to y_0 and follow its h edge.
    return tuple(
        tuple((chart[(s + h) % 5] - chart[s]) * powers[-s % 5] % 11
              for s in range(5))
        for h in (1, 2)
    )


def singleton_covers(powers):
    """Index the six occupied residues including the stabilized endpoint."""
    covers = defaultdict(Counter)
    for tail in product(range(11), repeat=4):
        chart = (0, *tail)
        endpoints = tuple(set(row) for row in leaf_endpoints(chart, powers))
        if any(len(row) != 5 for row in endpoints):
            continue
        fourier = tuple(
            9 * sum(chart[s] * powers[-e * s % 5] for s in range(5)) % 11
            for e in range(1, 5)
        )
        masks = tuple(sum(1 << x for x in row) for row in endpoints)
        for anchor in range(11):
            anchor_endpoints = tuple((powers[h] - 1) * anchor % 11 for h in (1, 2))
            if all(x not in row for x, row in zip(anchor_endpoints, endpoints)):
                key = tuple(m | (1 << x) for m, x in zip(masks, anchor_endpoints))
                covers[key][(anchor, (fourier[0] - anchor) % 11, *fourier[1:])] += 1
    return covers


def cubic_columns(a, powers):
    columns = []
    amplitudes = [1] if a == 1 else range(1, 11)
    linear_terms = [0] if a == 1 else range(11)
    for e, amplitude, linear in product((2, 3, 4), amplitudes, linear_terms):
        chart = tuple(amplitude * powers[e * s % 5] + linear * powers[s]
                      for s in range(5))
        mask = 0
        for h, row in enumerate(leaf_endpoints(chart, powers), 1):
            for s, u in enumerate(row):
                center = a * ((s + h)**3 - s**3) * pow(h, -1, 5) % 5
                assert center
                mask |= 1 << (11 * (4 * (h - 1) + center - 1) + u)
        assert mask.bit_count() == 10
        columns.append(((e, amplitude, linear), mask))
    return columns


def disjoint_indices(mask, columns):
    return sum(1 << j for j, (_, column) in enumerate(columns) if not mask & column)


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def leaf_join(mu):
    powers = tuple(pow(mu, s, 11) for s in range(5))
    covers = singleton_covers(powers)
    zero_anchor = {
        key: [coeffs[1:] for coeffs in options.elements() if coeffs[0] == 0]
        for key, options in covers.items() if any(coeffs[0] == 0 for coeffs in options)
    }
    compatible = {
        key: zero_anchor[complement]
        for key in zero_anchor
        if (complement := tuple((FULL ^ m) | 1 for m in key)) in zero_anchor
    }
    assert len(zero_anchor) == 54 and sum(map(len, zero_anchor.values())) == 280
    doubled_charts = [coeffs for key in compatible for coeffs in zero_anchor[key]]
    assert len(doubled_charts) == 30
    assert sum(len(zero_anchor[key]) * len(other) for key, other in compatible.items()) == 250
    assert all(beta == 0 and sum(x != 0 for x in higher) == 1 for beta, *higher in doubled_charts)
    print(f"mu={mu}: 250 ordered doubled pairs; all doubled first coefficients vanish")

    first, second, third, fourth = [cubic_columns(a, powers) for a in range(1, 5)]
    allowed_24 = [disjoint_indices(mask, fourth) for _, mask in second]
    allowed_34 = [disjoint_indices(mask, fourth) for _, mask in third]
    pairs = [(i, j, m2 | m3) for i, (_, m2) in enumerate(second)
             for j, (_, m3) in enumerate(third) if not m2 & m3]
    results = {}
    disjoint = 0
    for cube1, m1 in first:
        allowed_14 = disjoint_indices(m1, fourth)
        for i, j, m23 in pairs:
            if m1 & m23:
                continue
            for k in indices(allowed_14 & allowed_24[i] & allowed_34[j]):
                cube4, m4 = fourth[k]
                disjoint += 1
                occupied = m1 | m23 | m4
                complement = tuple(FULL ^ ((occupied >> (11 * p)) & FULL)
                                   for p in range(8))
                singleton_keys = list(zip(complement[:4], complement[4:]))
                if all(key in covers for key in singleton_keys):
                    cubic = (cube1, second[i][0], third[j][0], cube4)
                    results[cubic] = tuple(covers[key] for key in singleton_keys)
    print(f"mu={mu}: {len(covers)} singleton cover pairs, {disjoint} disjoint cubic tuples,"
          f" {len(results)} complete profiles")
    return results


def square_counts():
    counts = defaultdict(set)
    for mode, amplitude, u in product((2, 3, 4), range(1, 11), range(11)):
        coords = [(q * u + amplitude * pow(q, 1 - mode, 11)) % 11 for q in SQUARES]
        if 0 not in coords:
            counts[(amplitude in SQUARES, u == 0)].add(sum(x in SQUARES for x in coords))
    assert counts == {(True, True): {5}, (True, False): {2},
                      (False, True): {0}, (False, False): {3}}
    # Exactly 25 squares using 5p slots of square-amplitude labels.
    return {p for p in range(11) if any(
        5 * plus + 2 * (p - plus) + 3 * (10 - p - minus) == 25
        for plus in range(p + 1) for minus in range(10 - p + 1)
    )}


def matrix_join(profiles):
    matrices = []
    for line in (ROOT / "data/stage13/all-0.txt").read_text().splitlines():
        matching, key, *flat = line.split()
        assert matching == "0"
        v = tuple(tuple(map(int, key[j:j+10])) for j in range(0, 40, 10))
        c = tuple(tuple(map(int, flat[j:j+10])) for j in range(0, 100, 10))
        matrices.append((v, c))
    square_eligible = square_counts()
    assert square_eligible == {2, 5, 8}
    marker = {}
    kept_placements = 0
    outcomes = defaultdict(Counter)
    for line, row_indices, d, cubic, doubled, single, own in jsonlines("data/stage15/cases.jsonl"):
        v, c = matrices[line - 1]
        assert d == own == 0 and doubled == [0, 1]
        assert not any(vrow[j] for vrow in v for j in doubled)
        assert c[0] == (2, 10, *([5] * 8)) and c[1] == (10, 2, *([5] * 8))
        if line not in marker:
            slots = [{j for j in range(10) if c[j][j] == 2 and
                      not (v[i][j] or v[i+2][j])} for i in range(2)]
            assert any(eligible == set(doubled) for eligible in slots)
            counts = {int(a in doubled) + int(b in doubled)
                      for a, b in product(*slots) if a != b}
            assert counts and 0 not in counts
            marker[line] = 1 in counts
        kept_placements += marker[line]
        for mu, families in profiles.items():
            for cubes, covers in families.items():
                anchors = [next(iter(options))[0] for options in covers]
                assert all(k == anchor and relative == 0 and sum(x != 0 for x in coeffs) == 1
                           for anchor, options in zip(anchors, covers)
                           for k, relative, *coeffs in options)
                phases = tuple(pow(mu, s, 11) for s in range(5))
                rho = 1 + phases[2] + phases[3]
                start = [col[2] for col in cubes] + anchors
                symmetric = len(set(cubes)) == 1
                for shift in range(11):
                    beta = [0] * 10
                    for j, value in zip(cubic + single, start):
                        beta[j] = (value + shift) % 11
                    k = [(anchors[i - 1] + shift) % 11 for i in row_indices]
                    moving = [sum(x * y for x, y in zip(row, beta))
                              + rho * beta[j] + sum(v[i][j] * k[i] for i in range(4))
                              for j, row in enumerate(c)]
                    if any(moving[j] % 11 for j in doubled):
                        continue
                    assert shift == (0 if symmetric else 6)
                    if symmetric:
                        for plus in product((False, True), repeat=4):
                            positive = cubic + [j for j, sign in zip(single, plus) if sign]
                            assert any(sum(row[j] for j in positive) not in square_eligible
                                       for row in v)
                    else:
                        outcomes[mu]["shift"] += 1
                        stabilized = [(2 + rho) * k[i] + 5 * sum(x*y for x, y in zip(row, beta))
                                      for i, row in enumerate(v)]
                        if all(x % 11 == 0 for x in stabilized):
                            outcomes[mu]["stabilized"] += 1
                            assert any(x % 11 for x in moving)
    assert len(marker) == 28 and sum(marker.values()) == 13
    print("compatible marker matrices:", *(line for line, possible in sorted(marker.items()) if possible))
    print("compatible indexed placements:", kept_placements)
    print("symmetric: no placement admits a four-row square-count solution")
    for mu, counts in outcomes.items():
        assert counts["shift"] == 2936 and counts["stabilized"] == (64 if mu in (5, 9) else 0)
        print(f"asymmetric mu={mu}: {counts['shift']} shifts, {counts['stabilized']} stabilized, 0 moving")


def main():
    expected = defaultdict(dict)
    for record in jsonlines("data/stage15/leaf-replay.jsonl"):
        cubic = tuple(tuple(column) for column in record["cubic"])
        expected[record["mu"]][cubic] = tuple(
            Counter({tuple(entry): count for entry, count in options})
            for options in record["singletons"]
        )
    actual = {mu: leaf_join(mu) for mu in MULTIPLIERS}
    assert actual == expected
    print("full cubic profiles and singleton coefficients match")
    matrix_join(actual)


if __name__ == "__main__":
    main()
