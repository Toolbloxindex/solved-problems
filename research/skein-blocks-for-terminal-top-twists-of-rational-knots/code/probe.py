"""Exact worldsheet-skein controls and colour-two completion (Python 3.14).

Run with nice -n 10 python3 -I code/probe.py from the campaign directory.
"""
from collections import Counter, defaultdict, deque
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import combinations
import hashlib
import json
import random
from time import process_time


@dataclass(frozen=True)
class Quiver:
    matrix: tuple
    # (a exponent, q exponent, x weight), all node monomials unsigned.
    nodes: tuple

    def restrict(self, indices):
        return Quiver(
            tuple(tuple(self.matrix[i][j] for j in indices) for i in indices),
            tuple(self.nodes[i] for i in indices),
        )

    def shift(self, framing, a_shift):
        return Quiver(
            tuple(tuple(entry + framing for entry in row) for row in self.matrix),
            tuple((a + a_shift, q - framing, w) for a, q, w in self.nodes),
        )


def assemble(diagonals, upper, nodes):
    matrix = [[0] * len(nodes) for _ in nodes]
    offsets = [0]
    for block in diagonals:
        offsets.append(offsets[-1] + len(block))
    blocks = dict(upper)
    blocks.update({(i, i): block for i, block in enumerate(diagonals)})
    for (i, j), block in blocks.items():
        for u, row in enumerate(block):
            for v, entry in enumerate(row):
                x, y = offsets[i] + u, offsets[j] + v
                matrix[x][y] = matrix[y][x] = entry
    return Quiver(tuple(map(tuple, matrix)), tuple(nodes))


def odd_torus(p):
    """Equations (90)–(91), zero framing."""
    diagonals = [((0,),)]
    upper = {}
    nodes = [(2 * p, -2 * p, 1)]
    for k in range(1, p + 1):
        m = 2 * k
        diagonals.append(((m, m), (m, m + 1)))
        upper[0, k] = ((m - 1, m - 1),)
        for i in range(1, k):
            upper[i, k] = ((m - 1, m - 1), (m, m))
        nodes.extend(((2 * p, m - 2 * p, 1), (2 * p + 2, m - 2 * p - 3, 1)))
    return assemble(diagonals, upper, nodes)


def even_torus(p):
    """Equations (92)–(93), zero framing."""
    diagonals = [((0, 0), (0, 1))]
    upper = {}
    a = 2 * p - 1
    nodes = [(a, -2 * p, 1), (a, 1 - 2 * p, 1)]
    for k in range(1, p):
        m = 2 * k
        frame_row = (m - 1, m - 1, m, m)
        mixed_row = (m, m, m + 1, m + 1)
        diagonals.append(((m, m, m, m + 1), (m, m + 1, m, m + 1),
                          (m, m, m + 1, m + 1), (m + 1, m + 1, m + 1, m + 2)))
        upper[0, k] = (frame_row, frame_row)
        for i in range(1, k):
            upper[i, k] = (frame_row, mixed_row, frame_row, mixed_row)
        nodes.extend(((a, m - 2 * p, 1), (a + 2, m - 2 * p - 3, 1),
                      (a, m - 2 * p + 1, 1), (a + 2, m - 2 * p - 2, 1)))
    m = 2 * p
    diagonals.append(((m, m), (m, m + 1)))
    frame_row = (m - 1, m - 1)
    upper[0, p] = (frame_row, frame_row)
    for i in range(1, p):
        upper[i, p] = (frame_row, (m, m), frame_row, (m, m))
    nodes.extend(((a, 0, 1), (a + 2, -3, 1)))
    return assemble(diagonals, upper, nodes)


def torus_partition(p):
    small = (1,) + tuple(i for k in range(1, p) for i in (4 * k, 4 * k + 1))
    large = tuple(i for i in range(4 * p) if i not in small)
    return large, small


def block_sum(left, right):
    left_zeros, right_zeros = (0,) * len(left.nodes), (0,) * len(right.nodes)
    return Quiver(
        tuple(row + right_zeros for row in left.matrix)
        + tuple(left_zeros + row for row in right.matrix),
        left.nodes + right.nodes,
    )


@cache
def gaussian(n, k):
    """Coefficients of the Gaussian binomial in t=q^2."""
    if k in (0, n):
        return (1,)
    low, high = gaussian(n - 1, k), gaussian(n - 1, k - 1)
    shift = n - k
    terms = [0] * max(len(low), shift + len(high))
    for i, c in enumerate(low):
        terms[i] += c
    for i, c in enumerate(high):
        terms[i + shift] += c
    return tuple(terms)


@cache
def denominator_ratio(r, multiplicities):
    """(q^2;q^2)_r / product_i (q^2;q^2)_{d_i}, in t=q^2."""
    result = (1,)
    remaining = r
    for d in multiplicities:
        factor = gaussian(remaining, d)
        multiplied = [0] * (len(result) + len(factor) - 1)
        for i, u in enumerate(result):
            for j, v in enumerate(factor):
                multiplied[i + j] += u * v
        result = tuple(multiplied)
        remaining -= d
    for k in range(1, remaining + 1):
        result = tuple(
            (result[i] if i < len(result) else 0) - (result[i - k] if i >= k else 0)
            for i in range(len(result) + k)
        )
    return result


def supports(nodes, remaining, start=0):
    """Sparse dimension vectors of prescribed x-degree."""
    if not remaining:
        yield ()
        return
    for i in range(start, len(nodes)):
        weight = nodes[i][2]
        for d in range(1, remaining // weight + 1):
            for tail in supports(nodes, remaining - weight * d, i + 1):
                yield ((i, d),) + tail


def coefficient(quiver, r):
    """[x^r] of equation (14) multiplied by (q^2;q^2)_r."""
    result = Counter()
    for support in supports(quiver.nodes, r):
        a = sum(quiver.nodes[i][0] * d for i, d in support)
        quadratic = sum(quiver.matrix[i][j] * d * e for i, d in support for j, e in support)
        q = quadratic + sum(quiver.nodes[i][1] * d for i, d in support)
        sign = (-1) if quadratic % 2 else 1
        for k, c in enumerate(denominator_ratio(r, tuple(d for _, d in support))):
            result[a, q + 2 * k] += sign * c
    return {key: c for key, c in result.items() if c}


def divide_by_one_plus_q_squared(polynomial):
    groups = defaultdict(dict)
    for (a, q), value in polynomial.items():
        groups[a, q % 2][q] = value
    quotient = {}
    for (a, _), group in groups.items():
        carry = 0
        for q in range(min(group), max(group), 2):
            carry = group.get(q, 0) - carry
            if carry:
                quotient[a, q] = carry
        if group[max(group)] != carry:
            raise ValueError("the Laurent polynomial is not divisible by 1+q^2")
    return quotient


def zero_pair(a, q):
    """Equation (22) with zero links to all other vertices and a0=0."""
    return Quiver(((0, 0), (0, 1)), ((a, q, 1), (a, q - 1, 1)))


def complete_two(target, left, right):
    """Preserve both block series exactly and match target through x^2."""
    baseline = block_sum(left, right)
    if coefficient(target, 1) != coefficient(baseline, 1):
        raise ValueError("colour one is not additive")
    residual = Counter(coefficient(target, 2))
    residual.subtract(coefficient(baseline, 2))
    terms = divide_by_one_plus_q_squared({key: c for key, c in residual.items() if c})
    positive, negative = defaultdict(list), defaultdict(list)
    for (a, q), value in sorted(terms.items()):
        group = (a, q % 2)
        (positive if value > 0 else negative)[group].extend([q] * abs(value))
    links = []
    left_size = len(left.nodes)
    if terms:
        left = block_sum(left, zero_pair(0, 0))
    for a, parity in sorted(set(positive) | set(negative)):
        for plus, minus in zip(positive[a, parity], negative[a, parity], strict=True):
            right_size = len(right.nodes)
            right = block_sum(right, zero_pair(a, min(plus, minus)))
            links.append((left_size + (plus < minus), right_size, abs(plus - minus) // 2))
    combined = block_sum(left, right)
    matrix = list(map(list, combined.matrix))
    for i, j, entry in links:
        j += len(left.nodes)
        matrix[i][j] = matrix[j][i] = entry
    return Quiver(tuple(map(tuple, matrix)), combined.nodes), len(left.nodes), len(links)


def transposition_orbit(quiver, cap):
    """Closure under the sufficient rule (3.25)–(3.27) at t=-1."""
    n = len(quiver.nodes)
    groups = defaultdict(list)
    for i, j in combinations(range(n), 2):
        groups[tuple(x + y for x, y in zip(quiver.nodes[i], quiver.nodes[j]))].append((i, j))
    candidates = [
        (a, b, c, d) for group in groups.values()
        for (a, b), (c, d) in combinations(group, 2) if len({a, b, c, d}) == 4
    ]
    seen = {quiver.matrix}
    pending = deque(seen)
    complete = True
    while pending and complete:
        matrix = pending.popleft()
        for a, b, c, d in candidates:
            first, second = matrix[a][b], matrix[c][d]
            if first == second + 1:
                a, b, c, d = c, d, a, b
                first, second = second, first
            if first + 1 != second or any(
                matrix[a][i] + matrix[b][i] != matrix[c][i] + matrix[d][i] - (i in (c, d))
                for i in range(n)
            ):
                continue
            changed = list(matrix)
            for i, j, value in ((a, b, second), (b, a, second), (c, d, first), (d, c, first)):
                row = list(changed[i])
                row[j] = value
                changed[i] = tuple(row)
            changed = tuple(changed)
            if changed not in seen:
                if len(seen) == cap:
                    complete = False
                    break
                seen.add(changed)
                pending.append(changed)
    checksum = hashlib.sha256(json.dumps(sorted(seen), separators=(",", ":")).encode()).hexdigest()
    return seen, complete, len(candidates), checksum


def pack(quiver):
    return {"matrix": quiver.matrix, "node_exponents_a_q_x": quiver.nodes}


def serial_polynomial(poly):
    return [[a, q, value] for (a, q), value in sorted(poly.items())]


def known_control():
    """Compare the formula, a literal transcription, and independent evaluations."""
    link = even_torus(2)
    assert link.matrix == (
        (0, 0, 1, 1, 2, 2, 3, 3),
        (0, 1, 1, 1, 2, 2, 3, 3),
        (1, 1, 2, 2, 2, 3, 3, 3),
        (1, 1, 2, 3, 2, 3, 4, 4),
        (2, 2, 2, 2, 3, 3, 3, 3),
        (2, 2, 3, 3, 3, 4, 4, 4),
        (3, 3, 3, 4, 3, 4, 4, 4),
        (3, 3, 3, 4, 3, 4, 4, 5),
    )
    large, small = torus_partition(2)
    assert link.restrict(large) == odd_torus(2).shift(0, -1)
    assert link.restrict(small) == odd_torus(1).shift(1, 1)
    assert link.restrict(small).matrix[0][0] == 1
    assert link.restrict(large).matrix[0][0] == 0
    return link, large, small


def fraction_check(quiver, r, a, q):
    """Direct rational specialization: ordinary compositions and no Gaussian binomials."""
    def compositions(total, size):
        if size == 1:
            yield (total,)
        else:
            for d in range(total + 1):
                for tail in compositions(total - d, size - 1):
                    yield (d,) + tail

    assert all(weight == 1 for _, _, weight in quiver.nodes)
    pochhammer = [1]
    for k in range(1, r + 1):
        pochhammer.append(pochhammer[-1] * (1 - q ** (2 * k)))
    total = Fraction()
    for dimensions in compositions(r, len(quiver.nodes)):
        linear = Fraction(1)
        quadratic = 0
        for i, (a_power, q_power, _) in enumerate(quiver.nodes):
            d = dimensions[i]
            linear *= (a ** a_power * q ** q_power) ** d / pochhammer[d]
            quadratic += d * sum(entry * e for entry, e in zip(quiver.matrix[i], dimensions))
        total += linear * (-q) ** quadratic
    cleared = sum(c * a ** i * q ** j for (i, j), c in coefficient(quiver, r).items())
    assert total * pochhammer[r] == cleared
    return total


def synthetic_trials():
    generator = random.Random(20261208)
    for trial in range(64):
        nodes = tuple((generator.randrange(-3, 4), generator.randrange(-6, 7),
                       generator.choice((1, 1, 1, 2, 3))) for _ in range(4))
        matrix = [[0] * 4 for _ in range(4)]
        for i in range(4):
            for j in range(i, 4):
                matrix[i][j] = matrix[j][i] = generator.randrange(-4, 5)
        target = Quiver(tuple(map(tuple, matrix)), nodes)
        left = target.restrict((0, 1))
        right = target.restrict((2, 3))
        # Change both block series at colour two only via weight-two vertices.
        weight_two = Quiver(((trial % 2,),), ((trial % 5, -trial % 7, 2),))
        right = block_sum(right, weight_two)
        result, cut, _ = complete_two(target, left, right)
        for r in range(3):
            assert coefficient(result, r) == coefficient(target, r)
        for r in range(5):
            assert coefficient(result.restrict(range(cut)), r) == coefficient(left, r)
            assert coefficient(result.restrict(range(cut, len(result.nodes))), r) == coefficient(right, r)
    return trial + 1


def main():
    timings = {}
    start = process_time()
    link, large, small = known_control()
    left = odd_torus(2).shift(0, -1)
    right = odd_torus(1).shift(1, 1)
    result, cut, links = complete_two(link, left, right)
    assert all(coefficient(result, r) == coefficient(link, r) for r in range(3))
    assert coefficient(result, 3) != coefficient(link, 3)
    assert all(coefficient(result.restrict(range(cut)), r) == coefficient(left, r) for r in range(5))
    assert all(coefficient(result.restrict(range(cut, len(result.nodes))), r) == coefficient(right, r)
               for r in range(5))
    timings["control_and_completion_cpu_s"] = process_time() - start
    rational_checks = []
    for a, q in ((Fraction(2), Fraction(2, 3)), (Fraction(3, 2), Fraction(-2, 3))):
        for r in range(1, 5):
            rational_checks.append([str(a), str(q), r, str(fraction_check(link, r, a, q))])
    assert fraction_check(link, 2, Fraction(2), Fraction(2, 3)) == fraction_check(
        result, 2, Fraction(2), Fraction(2, 3)
    )
    trials = synthetic_trials()
    growth = []
    for p in (1, 2, 3, 4, 5, 6, 8, 10):
        quiver = even_torus(p)
        first, second = torus_partition(p)
        assert quiver.restrict(first) == odd_torus(p).shift(0, -1)
        assert quiver.restrict(second) == odd_torus(p - 1).shift(1, 1)
        before = process_time()
        poly = coefficient(quiver, 4)
        after = process_time()
        growth.append({"nodes": len(quiver.nodes), "coefficient4_cpu_s": after - before,
                       "coefficient4_terms": len(poly)})
    orbit = []
    for p in (1, 2, 3, 4, 5, 6):
        quiver = even_torus(p)
        start = process_time()
        states, complete, candidates, checksum = transposition_orbit(quiver, cap=1500)
        orbit.append({"nodes": len(quiver.nodes), "states": len(states),
                      "complete_for_listed_moves": complete, "candidate_swaps": candidates,
                      "cpu_s": process_time() - start, "sha256": checksum})
        # Verify sample neighbours in colours two to four with a distinct calculation.
        for matrix in sorted(states)[:4]:
            state = Quiver(matrix, quiver.nodes)
            for r in range(2, 5):
                assert coefficient(state, r) == coefficient(quiver, r)

    certificate = {
        "source": "https://arxiv.org/pdf/2611.07455v2#page=25",
        "control": pack(link), "node_labels_large": [i + 1 for i in large],
        "node_labels_small": [i + 1 for i in small],
        "large_block": pack(left), "small_block": pack(right),
        "alternative_completion": pack(result), "alternative_first_block_nodes": cut,
        "controlled_cross_edges": links, "synthetic_trials": trials,
        "direct_rational_checks": rational_checks,
        "control_numerators": [serial_polynomial(coefficient(link, r)) for r in range(1, 5)],
        "alternative_colour3": serial_polynomial(coefficient(result, 3)),
    }
    print(json.dumps({"certificate": certificate,
                      "measurement": {"timings": timings, "coefficients": growth, "orbits": orbit}}))


if __name__ == "__main__":
    main()
