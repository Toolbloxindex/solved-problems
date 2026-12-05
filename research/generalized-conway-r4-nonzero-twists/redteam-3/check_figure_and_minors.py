"""Independent Figure 2, Temperley–Lieb bracket and finite rank checks."""

import hashlib
from itertools import permutations, product
import json
from pathlib import Path


CAMPAIGN = Path(__file__).resolve().parents[1]
# Figure 2 left, ports in clockwise order NW, NE, SE, SW.
BOXES = "ABCDT"
WIRES = (
    ("A0", "T0"), ("A1", "B0"), ("A2", "B3"), ("A3", "D2"),
    ("B1", "T3"), ("B2", "C3"), ("C0", "T2"), ("C1", "D0"),
    ("C2", "D3"), ("D1", "T1"),
)
THROUGH = ((0, 3), (1, 2))
TURNBACK = ((0, 1), (2, 3))
LOOP = {-2: -1, 2: -1}


def box_twists(n):
    mirror = 1 if n < 0 else -1
    return [mirror * x for x in (5, -4, -5, 4, 2*n)]


def diagram(n):
    twists = box_twists(n)
    pairs = {}
    boxes = []
    endpoints = {}

    def join(first, second):
        assert first not in pairs and second not in pairs
        pairs[first] = second
        pairs[second] = first

    for name, twist in zip(BOXES, twists, strict=True):
        first = len(boxes)
        for t in range(abs(twist)):
            c = len(boxes)
            boxes.append((name, int(twist > 0)))
            if t:
                join((c - 1, 3), (c, 0))
                join((c - 1, 2), (c, 1))
        endpoints.update({name + str(p): (first if p < 2 else c, p) for p in range(4)})
    for a, b in WIRES:
        join(endpoints[a], endpoints[b])
    current = endpoints["A0"]
    labels = {}
    arrivals = [{} for _ in boxes]
    for i in range(2 * len(boxes)):
        assert current not in labels
        labels[current] = labels[pairs[current]] = i
        c, p = current
        key = "over" if p % 2 == boxes[c][1] else "under"
        assert key not in arrivals[c]
        arrivals[c][key] = p
        current = pairs[c, p ^ 2]
    assert current == endpoints["A0"] and len(labels) == len(pairs)
    pd = []
    signs = []
    for c, ports in enumerate(arrivals):
        under, over = ports["under"], ports["over"]
        pd.append([labels[c, (under - i) % 4] for i in range(4)])
        signs.append(1 if (under - over) % 4 == 3 else -1)
        if boxes[c][0] == "T":
            assert (under < 2) != (over < 2)
    return pd, signs


def gauss_code(pd):
    """Signed, marked Gauss code, minimized over all starts and orientations."""
    edge_ends = {}
    for c, row in enumerate(pd):
        for slot, edge in enumerate(row):
            edge_ends.setdefault(edge, []).append((c, slot))
    partners = {}
    for first, second in edge_ends.values():
        partners[first] = second
        partners[second] = first

    codes = []
    for start in partners:
        current = start
        order = {}
        over_slot = {}
        under_slot = {}
        visits = []
        for _ in range(2 * len(pd)):
            c, p = current
            rank = order.setdefault(c, len(order))
            visits.append((c, rank, p % 2, c >= 18))
            table = over_slot if p % 2 else under_slot
            assert c not in table
            table[c] = p
            current = partners[c, p ^ 2]
        assert current == start
        codes.append(tuple((rank, over, marked, (over_slot[c] - under_slot[c]) % 4)
                           for c, rank, over, marked in visits))
    return min(codes)


def saddle_pairs(pd):
    """Coefficients of chi_a chi_b (a < b) in Sano's ordered sum."""
    occurrences = []
    size = 2 * len(pd)
    for c, row in enumerate(pd):
        assert (row[0] + 1) % size == row[2]
        over_enter, over_exit = row[1], row[3]
        if (over_exit + 1) % size == over_enter:
            over_enter, over_exit = over_exit, over_enter
        assert (over_enter + 1) % size == over_exit
        occurrences.extend(((row[0], c), (over_enter, c)))
    occurrence_order = sorted(occurrences)
    assert [i for i, _ in occurrence_order] == list(range(size))
    coefficients = {}
    for j, b in occurrence_order:
        for i, a in occurrence_order[:j]:
            if a == b:
                continue
            sign = (-1) ** (i + j)
            lo, hi = sorted((a, b))
            coefficients[lo, hi] = coefficients.get((lo, hi), 0) + (sign if a < b else -sign)
    return coefficients


def check_traversal_coefficients(sign):
    def lifted(c):
        return c + 2 if c >= 18 else c

    for k in (6, 7):
        old = saddle_pairs(diagram(sign*k)[0])
        longer = saddle_pairs(diagram(sign*(k+1))[0])
        assert all(coefficient == longer[lifted(a), lifted(b)]
                   for (a, b), coefficient in old.items())
        print(f"ray {sign:+}: all {len(old)} old two-saddle coefficients agree for {k} to {k+1}")


def add(terms):
    out = {}
    for poly in terms:
        for i, a in poly.items():
            out[i] = out.get(i, 0) + a
    return {i: a for i, a in out.items() if a}


def multiply(a, b):
    return add(({i+j: x*y for j, y in b.items()} for i, x in a.items()))


def twist_poly(n):
    """Compute I and U coefficients by multiplying one TL crossing at a time."""
    i, u = {0: 1}, {}
    hand = 1 if n > 0 else -1
    for _ in range(abs(n)):
        i, u = (
            multiply(i, {hand: 1}),
            add([multiply(i, {-hand: 1}), multiply(u, {-3*hand: -1})]),
        )
    return i, u


def closed_loops(bits):
    neighbors = {}
    pairs = list(WIRES)
    for name, turnback in zip(BOXES, bits, strict=True):
        pairing = TURNBACK if turnback else THROUGH
        pairs.extend((name+str(i), name+str(j)) for i, j in pairing)
    for a, b in pairs:
        neighbors.setdefault(a, []).append(b)
        neighbors.setdefault(b, []).append(a)
    remaining = set(neighbors)
    loops = 0
    while remaining:
        loops += 1
        stack = [remaining.pop()]
        while stack:
            for neighbor in neighbors[stack.pop()]:
                if neighbor in remaining:
                    remaining.remove(neighbor)
                    stack.append(neighbor)
    return loops


def bracket(twists):
    powers = [{0: 1}]
    for _ in range(10):
        powers.append(multiply(powers[-1], LOOP))
    coeffs = [twist_poly(twist) for twist in twists]
    terms = []
    for choice in product((0, 1), repeat=len(BOXES)):
        poly = powers[closed_loops(choice)]
        for row, index in zip(coeffs, choice, strict=True):
            poly = multiply(poly, row[index])
        terms.append(poly)
    return add(terms)


PERMUTATIONS = [
    (p, (-1) ** sum(p[i] > p[j] for i in range(4) for j in range(i+1, 4)))
    for p in permutations(range(4))
]


def determinant(matrix):
    total = 0
    for permutation, sign in PERMUTATIONS:
        entry = sign
        for i, j in enumerate(permutation):
            entry *= matrix[i][j]
        total += entry
    return total


def check_minors(diagrams, verification):
    for p, pd_key in ((3, "independent_pd"), (5, "pd")):
        path = CAMPAIGN / "data" / f"stage3-f{p}.jsonl"
        rows = [json.loads(line) for line in path.read_text().splitlines()]
        assert {rec["id"] for rec in rows} == set(diagrams) and len(rows) == 16
        for rec in rows:
            name = rec["id"]
            pd = diagrams[name][pd_key]
            encoded = json.dumps(pd, separators=(",", ":")).encode()
            assert rec["field"] == p and rec["crossings"] == len(pd)
            assert rec["pd_sha256"] == hashlib.sha256(encoded).hexdigest()
            _, source, target, _ = rec["dims"]
            assert target == 4
            matrix = [[0] * source for _ in range(target)]
            for action, i, j, value in rec["entries"]:
                if action == 2:
                    assert 0 < value < p and matrix[i][j] == 0
                    matrix[i][j] = value
            witness = verification["surjectivity_minors"][name][str(p)]
            columns = witness["columns_zero_based"]
            assert columns == sorted(set(columns)) and len(columns) == 4
            minor = [[row[j] for j in columns] for row in matrix]
            residue = determinant(minor) % p
            assert minor == witness["minor"] and residue == witness["determinant_mod_p"] != 0
            print(f"{name} F{p} dims {rec['dims']} minor {columns} determinant {residue}")


def main():
    diagrams = {row["id"]: row for row in json.loads(
        (CAMPAIGN / "data/stage3-diagrams.json").read_text())}
    verification = json.loads((CAMPAIGN / "data/stage3-verification.json").read_text())
    assert len(diagrams) == 16
    codes = {}
    brackets = {}
    for name, row in diagrams.items():
        n = row["n"]
        pd, signs = diagram(n)
        assert signs[:18] == ([1]*5 + [-1]*4 + [-1]*5 + [1]*4 if n < 0
                             else [-1]*5 + [1]*4 + [1]*5 + [-1]*4)
        assert signs[18:] == [1] * (2 * abs(n))
        code = gauss_code(pd)
        assert code == gauss_code(row["pd"]) == gauss_code(row["independent_pd"])
        codes[n] = code
        b = bracket(box_twists(n))
        archived = dict(verification["jones_rays"][str(1 if n > 0 else -1)]
                        ["brackets"][abs(n)-1])
        assert b == archived
        brackets[n] = b
        print(f"{name} Figure 2 and both PDs agree; Jones breadth {(max(b)-min(b)-4)//4}")

    for n in range(1, 9):
        assert codes[n] == codes[-n]

    for sign in (-1, 1):
        check_traversal_coefficients(sign)
        b1, b2 = brackets[sign], brackets[2*sign]
        fall = add([b2, multiply(b1, {6: -1})])
        rise = add([multiply(b1, {-2: 1}), multiply(b2, {0: -1})])
        extrema = ((min(fall), max(fall)), (min(rise), max(rise)))
        assert extrema == ((-38, 38), (-30, 46))
        print(f"ray {sign:+}: P and Q extrema {extrema}")

    check_minors(diagrams, verification)


if __name__ == "__main__":
    main()
