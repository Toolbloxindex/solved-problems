#!/usr/bin/env python3
"""Exact finite proof for four additive agents. Python 3 standard library.

All variables are nonnegative. Forms are sparse integer coefficient maps.
A row (form, bound) means form <= bound. The last variable is minimized.
The search routine is untrusted. Only check() can certify a linear system.
"""

from itertools import combinations, permutations, product


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


class Form(dict):
    def __add__(self, other):
        result = Form(self)
        for key, value in other.items():
            result[key] = result.get(key, 0) + value
        return result

    def __rmul__(self, scalar):
        return Form((k, scalar * v) for k, v in self.items())

    def __sub__(self, other):
        return self + (-1) * other


def total(forms):
    return sum(forms, Form())


def variables(n):
    return [Form({i: 1}) for i in range(n)]


def equality(form, value=0):
    return [(form, value), ((-1) * form, -value)]


def check(rows, n, target, weights, scale):
    """Prove z >= target (scale positive) or infeasibility (scale zero)."""
    require(len(weights) == len(rows) and type(scale) is int and scale >= 0,
            "invalid certificate dimensions or scale")
    lhs = [0] * n
    rhs = 0
    for (form, bound), weight in zip(rows, weights):
        require(type(weight) is int and weight >= 0, "invalid multiplier")
        if weight:
            for j, a in form.items():
                lhs[j] += weight * a
            rhs += weight * bound
    lhs[-1] += scale
    require(min(lhs) >= 0, "negative combined coefficient")
    require(rhs <= -target * scale if scale else rhs < 0, "insufficient bound")


def search(rows, n, target):
    """Integer tableau for maximizing -b*y subject to -A^T*y <= e_last.

    Each tableau row and the objective are scaled by the same denominator.
    The objective's last entry is minus the accumulated objective value.
    A failed search only permits further subdivision of the proof.
    """
    m = len(rows)
    width = m + n
    tab = [[0] * (width + 1) for _ in range(n)]
    basis = list(range(m, width))
    for j in range(n):
        tab[j][m + j] = 1
    tab[-1][-1] = 1
    for i, (form, _) in enumerate(rows):
        for j, a in form.items():
            tab[j][i] = -a
    cost = [-b for _, b in rows] + [0] * (n + 1)
    den = 1
    for step in range(512):
        if -cost[-1] >= target * den:
            y = [0] * width
            for col, row in zip(basis, tab):
                y[col] = row[-1]
            return y[:m], den
        if step < 60:
            col = max(range(width), key=cost.__getitem__)
        else:
            col = next((i for i in range(width) if cost[i] > 0), 0)
        if cost[col] <= 0:
            return None
        leave = None
        for i, row in enumerate(tab):
            if row[col] <= 0:
                continue
            if leave is not None:
                old = tab[leave]
                diff = row[-1] * old[col] - old[-1] * row[col]
                if diff > 0 or (diff == 0 and basis[i] > basis[leave]):
                    continue
            leave = i
        if leave is None:
            y = [0] * width
            y[col] = den
            for basic, row in zip(basis, tab):
                y[basic] = -row[col]
            return y[:m], 0
        pivot = tab[leave]
        p = pivot[col]
        nz = [(j, x) for j, x in enumerate(pivot) if x]
        for row in tab + [cost]:
            if row is pivot:
                continue
            h = row[col]
            if h == 0 and den == p:
                continue
            if p != 1:
                row[:] = [p * x for x in row]
            if h:
                for j, x in nz:
                    row[j] -= h * x
            if den != 1:
                row[:] = [x // den for x in row]
        den = p
        basis[leave] = col
    raise RuntimeError("pivot limit reached")


def closed(rows, n, target):
    for form, bound in rows:
        require(type(bound) is int and all(0 <= j < n and type(x) is int
                                           for j, x in form.items()), "bad row")
    witness = search(rows, n, target)
    if witness is None:
        return False
    check(rows, n, target, *witness)
    return True


def subsets(items, start=0):
    for k in range(start, len(items) + 1):
        yield from combinations(items, k)


def three_agents():
    """Enumerate possible low sides for the column owner, then transpose."""
    cells = tuple(range(9))
    grid = [cells[j:j + 3] for j in (0, 3, 6)]
    *v, t = variables(10)

    def value(indices):
        return total(v[j] for j in indices)

    def low(indices):
        return value(indices) - t, 10

    base = [low(row) for row in grid[1:]]
    for column in zip(*grid):
        base.extend(equality(value(column), 12))
    splits = []
    for k in range(4):
        for i in grid[0]:
            for row in grid[1:]:
                both = frozenset(grid[0] + row)
                for extra in combinations(row, k):
                    side = frozenset((i,) + extra)
                    splits.append((side, both - side))
    require(len(splits) == 48, "missing grid split")
    patterns = []
    cuts = 0

    def visit(depth, rows, choices):
        nonlocal cuts
        if depth == len(splits):
            patterns.append(choices)
            return
        for side in splits[depth]:
            child = rows + [low(side)]
            if closed(child, 10, 1):
                cuts += 1
            else:
                visit(depth + 1, child, choices + [side])

    visit(0, base, [])
    require((cuts, len(patterns)) == (518, 6), "unexpected grid counts")
    for p, q in product(patterns, repeat=2):
        transposed = [frozenset(3 * (i % 3) + i // 3 for i in s) for s in q]
        small = set(p + transposed)
        require(any(a | b | c == set(cells) for a, b, c in combinations(small, 3)),
                "no three-set cover")
    print("Three agents | 48 splits,", cuts, "certificates, 6 patterns, 36 covers")


# Main proof in units of one twenty-seventh of the original MMS.
A, UNIT, TARGET = 22, 27, 24
RULES = tuple(tuple(range(3 * k - 2, 4 * k - 2)) for k in range(1, 5))
V = [None] + variables(13)


def val(indices):
    return total(V[i] for i in indices)


def common(exclusions):
    order = [(V[i + 1] - V[i], 0) for i in range(1, 13)]
    return order + [(val(s), A) for s in RULES + exclusions]


def water(loads, pool, cap, z):
    """One disjunction containing all possible greedy lower bounds."""
    return [(total(group) + pool - (len(group) - 1) * cap - len(group) * z, 0)
            for group in subsets(loads, 1)]


def certify(rows, groups, z, try_root=False):
    """Conjunction of rows and disjunctions. Count certified prefixes."""
    n = next(iter(z)) + 1
    if try_root and closed(rows, n, TARGET):
        return 1
    require(groups and all(groups), "unproved branch or empty disjunction")
    leaves = 0
    for row in groups[0]:
        child = rows + [row]
        if closed(child, n, TARGET):
            leaves += 1
        else:
            leaves += certify(child, groups[1:], z)
    return leaves


def loads(head, bins):
    require(len(bins) == 3 and sorted(i for bag in bins for i in bag) == sorted(head),
            "bins do not partition head")
    return [val(bag) for bag in bins]


def pairs():
    leaves = 0
    for j, ell in product(range(5, 10), range(1, 4)):
        if ell == 3 and j in (7, 8):
            continue  # Analytical cases.
        prefix = range(1, j + 1)
        head = sorted(set(prefix) - {ell, j})
        start = common(((1, j + 1), (ell + 1, j)))
        if (ell, j) == (2, 8):
            *r, z = variables(18)[13:]
            init = loads(head, ((1,), (3, 6, 7), (4, 5)))
            for fourth in combinations(range(3, 8), 3):
                second = sorted(set(range(3, 8)) - set(fourth))
                bins = ((2,), (8, *second), (1,), fourth)
                require(sorted(sum(bins, ())) == list(prefix), "bad pair placement")
                rows = start + [(Form() - val(s) - x, -UNIT) for s, x in zip(bins, r)]
                pool = total(r)
                rows.append((val(range(9, 14)) - pool, 0))
                damaged = val(second) + r[1]
                for repair in (damaged + r[0], damaged + r[2],
                               val(fourth[:-1]) + r[3] + r[0]):
                    rows.append((repair - z, 0))
                leaves += certify(rows, [water(init, pool, V[9], z)], z, True)
            continue
        pool, z = variables(15)[13:]
        rows = start + [(Form() - val(prefix) - pool, -4 * UNIT),
                        (val(range(j + 1, 14)) - pool, 0),
                        (Form() - V[ell] - V[j] - z, -2 * UNIT)]
        bins = [[i] for i in head[:3]]
        for k, i in enumerate(head[3:]):
            bins[2 - k % 3].append(i)
        init = loads(head, bins)
        leaves += certify(rows, [water(init, pool, V[j + 1], z)], z)
    require(leaves == 154, "pair count")
    print("Step 2 |", leaves, "certificates")
    return leaves


def global_tests(a, b, c, pool, z):
    # The integer 13 denotes the entire range c >= 13.
    # Templates use one-based positions in the sorted head. A means ten.
    head = sorted(set(range(1, 13)) - {a, b, c})
    if c < 13:
        templates = (("167", "258", "349"), ("147", "258", "369"),
                     ("12", "345", "6789"))
    else:
        templates = (("16A", "259", "3478"), ("12A", "345", "6789"),
                     ("147", "258", "369A"))
    wet, dry = [], []
    for template in templates:
        bins = [[head[int(i, 16) - 1] for i in block] for block in template]
        init = loads(head, bins)
        wet.append(water(init, pool, V[13], z))
        dry.append([(x - z, 0) for x in init])
    return wet + dry


def triple_rows(a, b, c, vc, pool):
    rows = common(((1, 5),))
    if c < 13:
        rows.extend([(V[1] + V[5] + V[c + 1], A), (V[13] - pool, 0)])
    else:
        rows.append((vc - V[13], 0))
    if b < 8:
        rows.append((V[1] + V[b + 1] + vc, A))
    if a < 4:
        rows.append((V[a + 1] + V[b] + vc, A))
    return rows


def compositions(size, parts=4):
    if parts == 1:
        yield (size,)
    else:
        for first in range(size + 1):
            for rest in compositions(size - first, parts - 1):
                yield (first,) + rest


def blocks_for(a, b):
    cuts = [(1, a), (a + 1, b), (b + 1, 9)]
    if a in (1, 2) and b == 8:
        cuts[1:2] = [(a + 1, 5), (5, b)]
    blocks = [tuple(range(i, j)) for i, j in cuts if i < j]
    require(sum(blocks, ()) == tuple(i for i in range(1, 9) if i not in (a, b)),
            "block partition")
    return blocks


def repairs(blocks, counts, w, r, residual, missing, z):
    """Emit only necessary conditions. d, i, j index original bundles."""
    groups = []
    for d in range(3):
        i, j = (t for t in range(3) if t != d)
        occupied = [s for s in range(len(blocks)) if counts[s][d]]
        if not occupied:
            groups.append(water([residual[i], residual[j]], residual[d], V[9], z))
            continue
        for to, other in ((i, j), (j, i)):
            eligible = [s for s in occupied if blocks[s][-1] < missing[to]]
            if eligible:
                s = eligible[-1]
                k = counts[s][d]
                expr = residual[other] + residual[d] - z
                groups.append([(k * expr - w[s][d], 0)])
        h = occupied[0]
        if (d == 2 and len(occupied) == 1 and counts[h][d] == 1
                and blocks[h][0] > missing[1]):
            groups.append([(residual[i] + residual[d] - w[h][d] - z, 0),
                           (residual[j] + w[h][d] - z, 0)])
        if len(occupied) >= 2:
            init = [residual[i] + w[h][d],
                    residual[j] + residual[d] - r[d] - w[h][d]]
            groups.append(water(init, r[d], V[9], z))

    # Drop the intact fourth bundle and replace b, then c.
    left = [col[3] for col in counts]
    donors = []
    for rank in missing[1:]:
        eligible = [s for s, k in enumerate(left) if k and blocks[s][-1] < rank]
        if not eligible:
            break
        s = eligible[-1]
        donors.append(s)
        left[s] -= 1
    if len(donors) == 2:
        s, h = donors
        k, l = counts[s][3], counts[h][3]
        expr = residual[0] + residual[3] - z
        groups.append([(k * l * expr - l * w[s][3] - k * w[h][3], 0)])
    return groups


def can_replace(blocks, counts, missing):
    # For each possible donor, test nested eligibility by prefix counts.
    for d in range(4):
        need = [x for t, x in enumerate(missing) if t != d]
        if all(sum(col[d] for block, col in zip(blocks, counts) if block[-1] < x) >= k
               for k, x in enumerate(need, 1)):
            return True
    return False


def check_placements(blocks, missing):
    """Cross-check the count reduction against all labelled placements."""
    seen = set()
    for owners in product(range(4), repeat=6):
        parts = [[] for _ in range(4)]
        for g, owner in zip(sum(blocks, ()), owners):
            parts[owner].append(g)
        counts = tuple(tuple(sum(g in block for g in part) for part in parts)
                       for block in blocks)
        seen.add(counts)
        possible = False
        for d, gifts in enumerate(parts):
            need = [g for t, g in enumerate(missing) if t != d]
            if any(all(x < y for x, y in zip(order, need))
                   for order in permutations(gifts, len(need))):
                possible = True
                break
        require(possible == can_replace(blocks, counts, missing), "replacement test")
    return seen


def witness_case(a, b, c):
    blocks = blocks_for(a, b)
    missing = (a, b, c)
    # First 13 values, optional v_c, four tails, pool, four sums per block, z.
    extra = variables(19 + int(c == 13) + 4 * len(blocks))[13:]
    vc = extra.pop(0) if c == 13 else V[c]
    r, pool, z = extra[:4], extra[4], extra[-1]
    w = [extra[i:i + 4] for i in range(5, len(extra) - 1, 4)]
    require(len(w) == len(blocks) and all(len(col) == 4 for col in w), "block sums")
    base = triple_rows(a, b, c, vc, pool)
    base += equality(total(r) - pool - val(i for i in range(9, 13) if i != c))
    for block, column in zip(blocks, w):
        base += equality(total(column) - val(block))
    residual = [r[t] + total(column[t] for column in w) for t in range(4)]
    for x, lost in zip(residual, (V[a], V[b], vc, Form())):
        base.append((Form() - x - lost, -UNIT))
    tests = global_tests(a, b, c, pool, z)
    examined = kept = leaves = 0
    unseen = check_placements(blocks, missing)
    for counts in product(*(compositions(len(block)) for block in blocks)):
        require(counts in unseen, "unexpected or repeated count tuple")
        unseen.remove(counts)
        examined += 1
        if can_replace(blocks, counts, missing):
            continue
        kept += 1
        rows = base.copy()
        for block, column, nums in zip(blocks, w, counts):
            for x, k in zip(column, nums):
                rows.append((x - val(block[:k]), 0))
                if k:
                    rows.append((val(block[-k:]) - x, 0))
        choices = []
        for group in repairs(blocks, counts, w, r, residual, missing, z):
            if len(group) == 1:
                rows.extend(group)
            else:
                choices.append(group)
        leaves += certify(rows, choices + tests, z, True)
    require(not unseen, "missing count tuple")
    return examined, kept, leaves


def triples():
    simple = cases = examined = kept = hard = 0
    breakdown = []
    for c, a, b in product(range(9, 14), range(1, 5), range(5, 9)):
        if c == 13 or (a, b, c) in ((4, 8, 11), (3, 8, 12)):
            count, survive, leaves = witness_case(a, b, c)
            examined += count
            kept += survive
            breakdown.append(leaves)
            hard += leaves
        else:
            pool, z = variables(15)[13:]
            rows = triple_rows(a, b, c, V[c], pool)
            rows.append((Form() - val(range(1, 13)) - pool, -4 * UNIT))
            simple += certify(rows, global_tests(a, b, c, pool, z), z)
            cases += 1
    require((cases, simple) == (62, 446), "simple triple counts")
    require(breakdown == [13, 38, 498, 380, 233, 288, 467, 344, 203, 258,
                          232, 170, 108, 38, 48, 69, 80, 13], "witness counts")
    require((examined, kept, hard) == (10434, 2235, 3480), "witness totals")
    print("Step 3A |", cases, "cases,", simple, "certificates")
    print("Step 3B |", examined, "count tuples,", kept, "survive,", hard, "certificates")
    return simple + hard


def main():
    require(RULES == ((1,), (4, 5), (7, 8, 9), (10, 11, 12, 13)), "reductions")
    for k, rule in enumerate(RULES, 1):
        for early, lost in product(compositions(rule[0] - 1), compositions(k)):
            require(any(a >= k - b for a, b in zip(early, lost)), "no donor")
    require(11 * TARGET == 12 * A and 5 * A > 4 * UNIT, "ratio")
    require(6 * UNIT - 4 * A > 3 * TARGET and 7 * UNIT - 4 * A > 4 * TARGET,
            "analytical merge bounds")
    require(19 * A < 16 * UNIT, "bag bounds")
    three_agents()
    count = pairs() + triples()
    require(count == 4080, "total")
    print("Verified 22 of 27 with", count, "four-agent certificates.")


if __name__ == "__main__":
    main()
