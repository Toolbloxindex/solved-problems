"""Exact principal-minor controls and cancellation search, Python stdlib only."""

import argparse
from collections import Counter
from dataclasses import dataclass
from functools import cache
from hashlib import sha256
from itertools import combinations, permutations
import json
from math import inf
from pathlib import Path
import random
from time import process_time, time

ZERO = (0, 0)
ONE = (1, 0)
METER = Path("/var/lib/conjecture-bridge-send/meter.json")


def meter():
    return json.loads(METER.read_text())["windows"][0]["remaining"]


def check_budget(started, starting_meter):
    if time() - started >= 10_740:
        raise SystemExit("Campaign wall-time budget reached before completion")
    if starting_meter is not None and meter() <= starting_meter - 3:
        raise SystemExit("Campaign meter budget reached before completion")


def xor_product(a, b):
    product = 0
    while b:
        if b & 1:
            product ^= a
        a <<= 1
        b >>= 1
    return product


def order(value, prime):
    if not value:
        return inf
    if prime == 2:
        return (value & -value).bit_length() - 1
    result = 0
    while value % prime == 0:
        value //= prime
        result += 1
    return result


@dataclass(frozen=True)
class Quadratic:
    # s^2 = linear*s + constant, with conjugate linear-s.
    prime: int
    linear: int
    constant: int
    poly: bool = False
    trivial: bool = False

    def add(self, x, y):
        if self.poly:
            return x[0] ^ y[0], x[1] ^ y[1]
        return x[0] + y[0], x[1] + y[1]

    def neg(self, x):
        return x if self.poly else (-x[0], -x[1])

    def sub(self, x, y):
        return self.add(x, self.neg(y))

    def conj(self, x):
        a, b = x
        if self.poly:
            return a ^ xor_product(self.linear, b), b
        return a + self.linear * b, -b

    def mul(self, x, y):
        a, b = x
        c, d = y
        if self.poly:
            bd = xor_product(b, d)
            return (
                xor_product(a, c) ^ xor_product(self.constant, bd),
                xor_product(a, d) ^ xor_product(b, c) ^ xor_product(self.linear, bd),
            )
        bd = b * d
        return a * c + self.constant * bd, a * d + b * c + self.linear * bd

    def val(self, x):
        # Integer normalization throughout. For quadratic number fields the
        # result is v_p(norm), twice the extension normalized by v(p)=1.
        if x == ZERO:
            return inf
        if self.trivial:
            return 0
        if self.poly:
            if self.linear == self.constant == 2:
                return min(2 * order(x[0], 2), 1 + 2 * order(x[1], 2))
            return min(order(x[0], 2), order(x[1], 2))
        norm, zero = self.mul(x, self.conj(x))
        assert zero == 0 and norm != 0
        return order(norm, self.prime)


FIELDS = {
    "q3i": Quadratic(3, 0, -1),
    "f4": Quadratic(2, 1, 1, poly=True, trivial=True),
    "q2i": Quadratic(2, 0, -1),
    "q2sqrt2": Quadratic(2, 0, 2),
    "q2sqrt-3": Quadratic(2, -1, -1),
    "f4t": Quadratic(2, 1, 1, poly=True),
    "f2t-ram": Quadratic(2, 2, 2, poly=True),
}


def entries(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def principal_minors(ring, matrix):
    """Expand the bottom row and share subdeterminants across minors."""
    @cache
    def det(rows, cols):
        if not rows:
            return ONE
        row = rows.bit_length() - 1
        rows ^= 1 << row
        result = ZERO
        for position, col in enumerate(entries(cols)):
            term = ring.mul(matrix[row][col], det(rows, cols ^ (1 << col)))
            if (rows.bit_count() + position) % 2:
                term = ring.neg(term)
            result = ring.add(result, term)
        return result

    return [det(mask, mask) for mask in range(1 << len(matrix))]


def permutation_determinant(ring, matrix, indices):
    """Independent Leibniz calculation for auditing the shared expansion."""
    result = ZERO
    for cols in permutations(indices):
        term = ONE
        for i, j in zip(indices, cols):
            term = ring.mul(term, matrix[i][j])
        inversions = sum(a > b for a, b in combinations(cols, 2))
        result = ring.add(result, ring.neg(term) if inversions % 2 else term)
    return result


@cache
def four_cube_circuits():
    # Weight tuples from CCLV Prop. 2.2, multiplied by 12.
    representatives = (
        ((0, 6), (15, 6)),
        ((0, 3), (9, 3), (7, 3), (14, 3)),
        ((0, 4), (7, 2), (11, 2), (13, 2), (14, 2)),
    )
    circuits = set()
    for permutation in permutations(range(4)):
        moved = [sum(1 << permutation[i] for i in entries(s)) for s in range(16)]
        for toggle in range(16):
            for circuit in representatives:
                circuits.add(tuple(sorted((moved[s] ^ toggle, w) for s, w in circuit)))
    return sorted(circuits)


def on_faces(heights, n, size):
    for movable in combinations(range(n), size):
        free = sum(1 << i for i in movable)
        offsets = [sum(1 << movable[i] for i in entries(s)) for s in range(1 << size)]
        for base in range(1 << n):
            if not base & free:
                yield [heights[base | offset] for offset in offsets]


def three_cube_ok(face):
    pairs = [2 * (face[s] + face[s ^ 7]) for s in range(4)]
    values = pairs + [sum(face[s] for s in (0, 3, 5, 6)), sum(face[s] for s in (1, 2, 4, 7))]
    best = min(values)
    return best in values[4:] or values.count(best) > 1


def four_cube_ok(face):
    values = [sum(face[s] * w for s, w in circuit) for circuit in four_cube_circuits()]
    return min(values) == inf or values.count(min(values)) > 1


def exchange_ok(feasible):
    for left in feasible:
        for right in feasible:
            difference = left ^ right
            for i in entries(difference):
                step = left ^ (1 << i)
                if step not in feasible and not any(
                    step ^ (1 << j) in feasible for j in entries(difference ^ (1 << i))
                ):
                    return False
    return True


def random_case(name, n, rng, targeted):
    ring = FIELDS[name]

    def scalar():
        bound = 16 if targeted else 8
        if ring.poly:
            return rng.randrange(2 if ring.trivial else bound)
        return rng.randrange(-bound, bound + 1)

    def element():
        return scalar(), scalar()

    alpha = scalar() or 1
    vector = [element() for _ in range(n)]
    if not any(x != ZERO for x in vector):
        vector[0] = ONE
    c = [[ring.mul((alpha, 0), ring.mul(x, ring.conj(y))) for y in vector] for x in vector]
    b = [[ZERO] * n for _ in range(n)]
    omega = (0, 1)
    if name == "f2t-ram":
        # Generator omega'=1+u/t+1/t satisfies omega'+conj(omega')=1.
        # Scale the matrix by t, so the two summands are B=tH+C and
        # (t+u+1)*C = omega'*(t*C), all entries polynomial.
        omega = (3, 1)
    if not ring.poly:
        omega = ONE

    for i in range(n):
        diag = ((scalar(), 0) if ring.poly else (0, scalar()) if not ring.linear
                else (lambda a: (a, 2 * a))(scalar()))
        if name == "f2t-ram":
            diag = ring.add(ring.mul((2, 0), diag), c[i][i])
        elif targeted and name == "q2i" and c[i][i][0] % 2:
            diag = (0, c[i][i][0] + rng.choice((-8, -4, 0, 4, 8)))
        b[i][i] = diag
        for j in range(i + 1, n):
            upper = element()
            if targeted and not ring.poly:
                scale = (1 << rng.randrange(1, 6), 0)
                upper = ring.sub(ring.mul(scale, upper), c[i][j])
            if name == "f2t-ram":
                upper = ring.add(ring.mul((2, 0), upper), c[i][j])
            b[i][j] = upper
            b[j][i] = ring.conj(upper) if ring.poly else ring.neg(ring.conj(upper))

    a = [[ring.add(x, ring.mul(omega, y)) for x, y in zip(rb, rc)] for rb, rc in zip(b, c)]
    return a, b


def scan(name, n, trials, seed, targeted, started, baseline):
    ring = FIELDS[name]
    rng = random.Random(seed)
    digest = sha256()
    counts = Counter()
    histogram = Counter()
    max_gain = 0
    cpu_start = process_time()
    for trial in range(trials):
        if trial % 128 == 0:
            check_budget(started, baseline)
        a, b = random_case(name, n, rng, targeted)
        minors = principal_minors(ring, a)
        heights = list(map(ring.val, minors))
        base_minors = principal_minors(ring, b)
        cancellations = 0
        for val, total, base in zip(heights, minors, base_minors):
            part = ring.val(base)
            if val > part and part == ring.val(ring.sub(total, base)):
                counts["cancelled_minors"] += 1
                cancellations += 1
                if val == inf:
                    counts["exact_zero_cancellations"] += 1
                else:
                    histogram[val - part] += 1
                    max_gain = max(max_gain, val - part)
        counts["cases_with_cancellation"] += bool(cancellations)
        if trial < 8:
            for mask, value in enumerate(minors):
                assert value == permutation_determinant(ring, a, tuple(entries(mask)))
                counts["leibniz_cross_checks"] += 1
        checks3 = [three_cube_ok(face) for face in on_faces(heights, n, 3)]
        checks4 = [four_cube_ok(face) for face in on_faces(heights, n, 4)]
        support = {s for s, w in enumerate(heights) if w != inf}
        if not (all(checks3) and all(checks4) and exchange_ok(support)):
            witness = {"name": name, "a": a, "b": b, "trial": trial, "minors": minors}
            raise AssertionError(json.dumps(witness))
        counts["three_cube_checks"] += len(checks3)
        counts["four_cube_checks"] += len(checks4)
        counts["singular_minor_cases"] += any(w == inf for w in heights)
        digest.update((json.dumps([a, b, minors], separators=(",", ":")) + "\n").encode())
    return {
        "field": name, "n": n, "trials": trials, "seed": seed, "targeted": targeted,
        "max_finite_cancellation_gain": max_gain, "digest": digest.hexdigest(),
        "finite_gain_histogram": dict(sorted(histogram.items())), **dict(sorted(counts.items())),
        "cpu_seconds": round(process_time() - cpu_start, 6),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--probe", choices=("controls", "targeted"), required=True)
    parser.add_argument("--start", type=float, default=time())
    parser.add_argument("--starting-meter", type=float)
    parser.add_argument("--trials", type=int, default=1000)
    args = parser.parse_args()
    assert not three_cube_ok([0, 100, 100, 100, 100, 100, 100, 0])
    assert not four_cube_ok([0] + [100] * 14 + [0])
    assert not exchange_ok({0, 7})
    assert three_cube_ok([inf] * 8) and four_cube_ok([inf] * 16)
    if args.probe == "controls":
        cases = [
            ("q3i", 4, 100), ("f4", 4, 100), ("q2i", 4, 100), ("f4t", 4, 100),
        ]
    else:
        cases = [
            (field, n, args.trials)
            for field in ("q2i", "q2sqrt2", "q2sqrt-3", "f4t", "f2t-ram")
            for n in (3, 4, 5)
        ]
    for number, (name, n, trials) in enumerate(cases):
        result = scan(name, n, trials, 61316 + number, args.probe == "targeted", args.start, args.starting_meter)
        print(json.dumps(result, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
