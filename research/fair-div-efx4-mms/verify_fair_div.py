#!/usr/bin/env python3
"""Exact finite checks for EFX and maximin shares. Run with Python 3.10+."""
import resource
import json
import argparse

# Bound the whole address space, in bytes. Respect a tighter inherited limit.
def impose_limit():
    soft, hard = resource.getrlimit(resource.RLIMIT_AS)
    cap = min([240_000_000] + [n for n in (soft, hard) if n != resource.RLIM_INFINITY])
    resource.setrlimit(resource.RLIMIT_AS, (cap, cap))

impose_limit()
from itertools import combinations, permutations, product
from collections import Counter
from random import Random


def check(ok, *info):
    if not ok:
        raise AssertionError(info)


# T = 1 (dangerous tie), S = 2 (strict envy), 0 = neither.
def order(values, rng):
    seq = sorted(values)
    if rng is not None:
        rng.shuffle(seq)
    return seq


def finish(z, needed, rng=None):
    """Find a permutation and a set of recipients for each requested size."""
    n = len(z)
    people = range(n)
    out = {}
    for p in order(permutations(people), rng):
        if any(i != x and not z[i][x] for i, x in enumerate(p)):
            continue
        # An improved viewer no longer constrains the recipient set.
        edges = [0 if z[i][p[i]] == 2 else
                 sum(1 << j for j in people if z[i][p[j]]) for i in people]
        for r in needed:
            if r in out:
                continue
            for outside in order(combinations(people, n-r), rng):
                mask = sum(1 << j for j in outside)
                if all((edges[i] & ~mask) == 0 for i in outside):
                    out[r] = (p, tuple(j for j in people if not mask >> j & 1))
                    break
        if len(out) == len(needed):
            return out
    return out


def verify_finish():
    count = 0
    by_size = []
    for n in range(1, 5):
        cases = 0
        for k in range(n+1):
            options = []
            for i in range(n):
                for j in range(n):
                    if i == j or (i < k and j < i):
                        options.append((0,))
                    elif i < k:
                        options.append((0, 1, 2))
                    else:
                        options.append((0, 2))
            for flat in product(*options):
                z = [flat[n*i:n*i+n] for i in range(n)]
                cases += 1
                ans = finish(z, range(1, n))
                for r in range(1, n):
                    check(r in ans, z, r)
                    p, take = ans[r]
                    check(sorted(p) == list(range(n)) and len(set(take)) == r)
                    for i in range(n):
                        check(i == p[i] or z[i][p[i]] in (1, 2))
                        if i not in take and z[i][p[i]] != 2:
                            check(all(z[i][p[j]] == 0 for j in take))
                    count += 1
        by_size.append(cases)
    bad = [(0, 0, 1, 1, 1)]*2 + [(2, 2, 0, 0, 0)]*3
    check(not finish(bad, [1]))
    print('Terminal graphs by size', by_size, 'size checks', count,
          'five-vertex obstruction checked')


def value(row, bundle):
    return sum(row[g] for g in bundle)


def efx(v, bundles):
    for i, row in enumerate(v):
        own = value(row, bundles[i])
        for b in bundles:
            if b and own < value(row, b) - min(row[x] for x in b):
                return False
    return True


def match(v, group, pool, rng=None):
    """Dynamic programming for a matching with lexicographic objective."""
    dp = {0: (0, ())}
    for g in order(pool, rng):
        for mask, (highs, links) in list(dp.items()):
            for k, i in enumerate(group):
                if mask >> k & 1 or v[i][g] == 1:
                    continue
                new = mask | 1 << k
                score = highs + (v[i][g] == 3)
                if new not in dp or score > dp[new][0] or (
                        rng is not None and score == dp[new][0] and rng.randrange(2)):
                    dp[new] = (score, links + ((i, g),))
    mask = max(list(dp) if rng is None else order(dp, rng), key=lambda x: (x.bit_count(), dp[x][0]))
    picks = dict(dp[mask][1])
    unused = iter(order(pool.difference(picks.values()), rng))
    for i in group:
        if i not in picks:
            picks[i] = next(unused)
    return picks


def construct(v, stats, rng=None):
    """Constructive implementation of Theorem 1 with invariant checks."""
    n, m = len(v), len(v[0])
    check(1 <= n <= 4 and all(len(row) == m and set(row) <= {1, 2, 3} for row in v))
    agents = tuple(range(n))
    pool = set(range(m))
    bundles = [() for i in agents]
    skip = set()
    t = [0]*n
    step = 0

    def gap(i, j):
        return value(v[i], bundles[j]) - value(v[i], bundles[i])

    def highest(i):
        return max((v[i][g] for g in pool), default=0)

    def transfer(group, p):
        old = bundles.copy()
        for i, j in zip(group, p):
            bundles[i] = old[j]

    def layer(group):
        # Rotate a cycle containing a strict arc, then use source components.
        high = {i for i in group if highest(i) == 3}
        while True:
            arc = {(i, j) for i in group for j in group if i != j and
                   (gap(i, j) > 0 or (i in high and gap(i, j) == 0))}
            cycles = (c for size in range(2, len(group)+1) for c in permutations(group, size))
            def improving(c):
                pairs = list(zip(c, c[1:]+c[:1]))
                return all(e in arc for e in pairs) and any(gap(*e) > 0 for e in pairs)
            c = next((c for c in order(cycles, rng) if improving(c)), None)
            if c is None:
                break
            stats['rotations'] += 1
            transfer(c, c[1:]+c[:1])
        reach = arc | {(i, i) for i in group}
        for k in group:
            reach |= {(i, j) for i in group for j in group
                      if (i, k) in reach and (k, j) in reach}
        todo = set(group)
        old = bundles.copy()
        while todo:
            root = next(j for j in order(todo, rng) if all(
                (i, j) not in reach or (j, i) in reach for i in todo))
            block = tuple(i for i in order(todo, rng) if (i, root) in reach)
            picks = match(v, block, pool, rng)
            for i, g in picks.items():
                bundles[i] += (g,)
                pool.remove(g)
            todo.difference_update(block)
        newskip = {j for j in group if any(gap(i, j) > 1 for i in group)}
        for j in newskip:
            check(highest(j) <= 1 and all(gap(j, i) <= 0 for i in group))
            check(v[j][bundles[j][-1]] == 3)
        for i in group:
            check(v[i][bundles[i][-1]] >= highest(i))
            check(value(v[i], bundles[i]) > value(v[i], old[i]))
        return newskip

    while pool:
        ordinary = tuple(i for i in agents if i not in skip)
        check(ordinary)
        if len(pool) < len(ordinary):
            r = len(pool)
            z = []
            critical = {i for i in ordinary if highest(i) == 2
                        and value(v[i], bundles[i]) == 2*step + t[i]}
            for i in ordinary:
                row = []
                for j in ordinary:
                    danger = (highest(i) == 2 and gap(i, j) == 0
                              and any(v[i][g] == 1 for g in bundles[j]))
                    if danger:
                        check(i != j and i in critical)
                    entry = 2 if gap(i, j) > 0 else int(danger)
                    if entry and i in critical and j in critical:
                        check(t[i] < t[j], i, j, v, bundles, t)
                    row.append(entry)
                z.append(row)
            p, recipients = finish(z, [r], rng)[r]
            transfer(ordinary, [ordinary[x] for x in p])
            # Check every possible extra item for every outside viewer.
            take = tuple(ordinary[x] for x in recipients)
            for i in agents:
                if i not in take:
                    for j in take:
                        for g in pool:
                            b = bundles[j] + (g,)
                            check(value(v[i], bundles[i]) >= value(v[i], b)-min(v[i][x] for x in b))
            layer(take)
            check(not pool)
            stats['partial'] += 1
        else:
            skip = layer(ordinary)
            for i in ordinary:
                t[i] += highest(i) == 3
            step += 1
            stats['full'] += 1
            stats['skips'] += len(skip)
            for i in agents:
                check(len(bundles[i]) <= step)
                if highest(i) == 3:
                    check(value(v[i], bundles[i]) == 3*step)
                if highest(i) >= 2:
                    check(i not in skip and value(v[i], bundles[i]) >= 2*step+t[i])
                for j in agents:
                    if i in skip:
                        check(gap(i, j) <= 0)
                    else:
                        check(gap(i, j) <= 1 + (j in skip))
        check(efx(v, bundles), v, bundles)
    check(sorted(g for b in bundles for g in b) == list(range(m)))
    return bundles


def targeted_checks():
    stats = Counter()
    construct([[3]+[1]*7 for _ in range(4)], stats)
    check(stats['skips'] > 0)
    # This profile exercises a rotation even in a short default run.
    v = [[1,3,3,3,2,2,1,1,3,2,2],
         [3,3,1,1,1,3,1,3,2,1,2],
         [2,2,3,3,2,1,1,1,1,1,1],
         [3,2,3,3,3,1,3,1,1,1,3]]
    construct(v, stats)
    check(stats['rotations'] > 0)
    for n in range(1, 5):
        for m in range(0, 13):
            construct([row[:m] for row in v[:n]], stats)
    print('Targeted construction checks passed')


def examples(trials, ties=None):
    stats = Counter()
    rng = Random(82411)
    for num in range(trials):
        m = rng.randrange(6, 25)
        base = [rng.randrange(1, 4) for _ in range(m)]
        v = []
        for i in range(4):
            row = []
            for g in range(m):
                x = rng.randrange(1, 4)
                if num % 3 == 0 and rng.randrange(5):
                    x = base[g]
                if num % 3 == 1 and rng.randrange(7):
                    x = min(x, 2)
                row.append(x)
            v.append(row)
        construct(v, stats, ties)
    print('Construction tests', trials, dict(stats))


# Exact two-type MMS certificate. Ranks start at 0.
ITEMS = tuple(range(11))
ALL = (1 << len(ITEMS)) - 1
BITS = [tuple(j for j in ITEMS if mask >> j & 1) for mask in range(ALL+1)]


def encode(bundle):
    return sum(1 << x for x in bundle)


def sums(v):
    a = [0]
    for x in v:
        a.extend([b+x for b in a])
    return a


def dominates(a, b):
    return len(a) >= len(b) and all(x <= y for x, y in zip(a, b))


def triples(rest):
    if not rest:
        yield ()
        return
    for extra in combinations(rest[1:], 2):
        a = rest[:1] + extra
        for others in triples(tuple(x for x in rest if x not in a)):
            if not any(dominates(a, b) for b in others):
                yield (a,) + others


def candidates():
    groups = {}
    for pair in combinations(ITEMS, 2):
        free = tuple(i for i in ITEMS if i not in pair)
        groups[pair] = [t for t in triples(free) if not any(dominates(x, pair) for x in t)]
    check(sum(map(len, groups.values())) == 880)
    for p, q in permutations(groups, 2):
        if not (p[0] < q[0] < q[1] < p[1]):
            continue
        left = [a for a in groups[p] if not any(dominates(x, q) for x in a)]
        right = [b for b in groups[q] if not any(dominates(x, p) for x in b)]
        for a, b in product(left, right):
            if all(not dominates(x, y) and not dominates(y, x) for x in a for y in b):
                yield (p,)+a, (q,)+b


def exact_div(x, y):
    q, rem = divmod(x, y)
    check(rem == 0)
    return q


def check_farkas(rows, multipliers):
    """Independent check using the original affine rows only.
    Columns are seven variables, the constant, and the epsilon coefficient.
    The leading identity rows assert nonnegativity of the free coordinates.
    """
    check(len(rows) == len(multipliers) and len(rows) > 7)
    check(all(type(x) is int and x >= 0 for x in multipliers))
    check(all(len(row) == 9 and all(type(x) is int for x in row) for row in rows))
    check(all(list(row) == [int(i == j) for j in range(9)]
              for i, row in enumerate(rows[:7])))
    check(all(row[-1] == -1 for row in rows[7:]))
    total = tuple(sum(w*x for w, x in zip(multipliers, col)) for col in zip(*rows))
    check(total[:7] == (0,)*7 and total[7:] < (0, 0), total)
    return total[7:]


export_file = None


def feasible(inequalities, stats, origin):
    """Integer dictionary. Rows denote nonnegative slacks. Last entries are
    the constant and the coefficient of a positive infinitesimal.
    Only a row contradiction may return None.
    """
    tab = list(inequalities)
    n = len(tab[0])-2
    basic = list(range(n, n+len(tab)))
    free = list(range(n))
    scale = 1
    stats['systems'] += 1
    while True:
        r = min((i for i, a in enumerate(tab) if a[-2:] < (0, 0)),
                key=basic.__getitem__, default=None)
        if r is None:
            sol = [(0, 0)]*n
            for i, x in enumerate(basic):
                if x < n:
                    sol[x] = tab[i][-2:]
            # Choose epsilon small enough to preserve all dictionary signs.
            h = 1 + max(abs(a[-1]) for a in tab)
            vec = [h*c+e for c, e in sol]
            check(min(vec) >= 0)
            for a in inequalities:
                check(sum(b*w for b, w in zip(a, vec)) + scale*(a[-2]*h+a[-1]) >= 0)
            return vec, scale*h
        a = tab[r]
        j = min((k for k in range(n) if a[k] > 0),
                key=free.__getitem__, default=None)
        if j is None:
            check(a[-2:] < (0, 0) and max(a[:n]) <= 0)
            # scale*basic[r] - a.free equals the negative constant pair.
            # Variable IDs refer to the unpivoted identity and slack rows.
            rows = [tuple(int(i == k) for k in range(n+2)) for i in range(n)]
            rows.extend(inequalities)
            weights = [0]*len(rows)
            weights[basic[r]] = scale
            for k, var in enumerate(free):
                weights[var] -= a[k]
            check(check_farkas(rows, weights) == a[-2:])
            stats['contradictions'] += 1
            if export_file is not None:
                obj = dict(system=stats['systems'], root=stats['roots'],
                           origin=origin[:3], path=origin[3], rows=rows,
                           multipliers=weights)
                print(json.dumps(obj, separators=(',', ':')), file=export_file)
            return None
        p = a[j]
        stats['pivots'] += 1
        check(p > 0 and scale > 0)
        basic[r], free[j] = free[j], basic[r]
        for i, b in enumerate(tab):
            if i == r:
                tab[i] = tuple(-s if k != j else scale for k, s in enumerate(a))
            else:
                t = b[j]
                tab[i] = tuple(exact_div(p*u-t*v, scale) if k != j else t
                               for k, (u, v) in enumerate(zip(b, a)))
        scale = p


def bisect_unions(part):
    """Two bundles stay with their type. Repartition the other two."""
    for s, t in combinations(part, 2):
        u = sorted(s+t)
        for k in range(1, len(u)):
            for extra in combinations(u[1:], k-1):
                x = (u[0],)+extra
                y = tuple(i for i in u if i not in x)
                yield x, y, tuple(b for b in part if b != s and b != t)


class Type:
    def __init__(self, own, other):
        self.own = own
        self.other = other
        check(sorted(x for b in own for x in b) == list(ITEMS))
        # Substitute the last item in each bundle by 21 minus the rest.
        self.form = [None]*11
        j = 0
        for b in own:
            for i in b[:-1]:
                self.form[i] = tuple(int(k == j) for k in range(8))
                j += 1
            self.form[b[-1]] = tuple(-sum(self.form[x][k] for x in b[:-1])
                                     for k in range(7)) + (21,)
        check(j == 7)
        self.rows = [self.row((i,), (i+1,) if i < 10 else ()) for i in ITEMS]
        self.rows += [self.row((), s, 20) for s in other[1:]]
        self.rows.append(self.row(other[0], (), -22))
        guaranteed = own + (other[0],)
        self.solid = {m for m, x in enumerate(BITS) if any(dominates(x, b) for b in guaranteed)}
        self.splits = []
        bad = set()
        for x, y, remaining in bisect_unions(other):
            u, w = encode(x), encode(y)
            self.splits.append(((u, w), tuple(map(encode, remaining))))
            if u in self.solid:
                bad.add(y)
            if w in self.solid:
                bad.add(x)
        # Keep only rank-maximal forced failures.
        self.rows.extend(self.row((), x, 20) for x in sorted(bad)
                         if not any(y != x and dominates(y, x) for y in bad))

    def row(self, plus, minus, c=0):
        # v(plus) - v(minus) + c > 0
        return tuple(sum(self.form[x][k] for x in plus)
                     - sum(self.form[x][k] for x in minus)
                     + (c if k == 7 else 0) for k in range(8)) + (-1,)

    def sample(self, forbidden, stats, path=()):
        result = feasible(self.rows+[self.row((), BITS[x], 20) for x in forbidden], stats,
                          (self.own, self.other, forbidden, path))
        if result is None:
            return None
        vec, unit = result
        w = [sum(x*y for x, y in zip(a, vec+[unit])) for a in self.form]
        check(all(x > y for x, y in zip(w, w[1:]+[0])))
        s = sums(w)
        check(all(s[encode(b)] == 21*unit for b in self.own))
        check(s[encode(self.other[0])] > 22*unit)
        check(all(s[encode(b)] < 20*unit for b in self.other[1:]))
        check(all(s[x] < 20*unit for x in forbidden))
        return s, 20*unit


def mixed_allocation(types, samples):
    # This is just a heuristic to select a valid four-bundle branching rule.
    # A missed allocation causes failure, never an infeasibility verdict.
    for i, (s, threshold) in enumerate(samples):
        for pair, rest in types[i].splits:
            if all(s[x] >= threshold for x in pair):
                return (pair, rest) if i == 0 else (rest, pair)
    good = []
    for i, (s, threshold) in enumerate(samples):
        a = [x for x in range(1, ALL) if s[x] >= threshold and s[x & (x-1)] < threshold]
        a.sort(key=lambda x: (x not in types[i].solid, -s[x]))
        good.append(a)
    best, cost = None, 5
    for i in (0, 1):
        j = 1-i
        s, threshold = samples[j]
        for a, b in combinations(good[i], 2):
            if a & b:
                continue
            rem = ALL ^ a ^ b
            if s[rem] < 2*threshold:
                continue
            for c in good[j]:
                if c & ~rem:
                    continue
                d = rem ^ c
                if s[d] < threshold:
                    continue
                proposal = ((a, b), (c, d)) if i == 0 else ((c, d), (a, b))
                price = sum(x not in typ.solid for typ, pair in zip(types, proposal) for x in pair)
                if price < cost:
                    cost, best = price, proposal
                    if cost <= 1:
                        return best
    check(best is not None, 'Unclosed node')
    return best


def certify_pair(P, Q, stats):
    types = (Type(P, Q), Type(Q, P))
    start = [typ.sample((), stats) for typ in types]
    if None in start:
        return
    stats['live roots'] += 1

    def visit(forbidden, samples, path):
        depth = len(path)
        stats['nodes'] += 1
        stats['depth'] = max(stats['depth'], depth)
        allocation = mixed_allocation(types, samples)
        covered = 0
        children = []
        for i, pair in enumerate(allocation):
            s, threshold = samples[i]
            check(len(pair) == 2)
            for x in pair:
                check(not (covered & x) and s[x] >= threshold)
                covered |= x
                if x not in types[i].solid:
                    check(x not in forbidden[i])
                    children.append((i, x))
        check(covered == ALL)
        stats['arity '+str(len(children))] += 1
        for i, x in children:
            new = forbidden.copy()
            new[i] += (x,)
            other = samples.copy()
            branch = path + ((allocation, i, x),)
            other[i] = types[i].sample(new[i], stats, branch)
            if other[i] is not None:
                visit(new, other, branch)

    visit([(), ()], start, ())


def check_export(filename):
    """Check a complete tree using no feasible points or pivoting routines.

    Every record carries one root-to-contradiction path. A common prefix
    must specify the same allocation in every extension. A non-guaranteed
    assigned bundle gives a mandatory child, with that mask forbidden.
    """
    from itertools import groupby
    ids = set()
    nodes = 0
    with open(filename, encoding='utf-8') as stream:
        groups = groupby(map(json.loads, stream), key=lambda r: r['root'])
        for root, (P, Q) in enumerate(candidates(), 1):
            number, records = next(groups)
            check(root == number)
            types = (Type(P, Q), Type(Q, P))
            branches, leaves = {}, set()
            for item in records:
                check(item['system'] not in ids and 1 <= item['system'] <= 2991)
                ids.add(item['system'])
                prefix = ()
                for allocation, side, mask in item['path']:
                    check(branches.setdefault(prefix, allocation) == allocation)
                    prefix += ((side, mask),)
                own, other, forbidden = item['origin']
                side = int(tuple(map(tuple, own)) == Q)
                typ = types[side]
                check(tuple(map(tuple, own)) == typ.own)
                check(tuple(map(tuple, other)) == typ.other)
                check(not prefix or prefix[-1][0] == side)
                check(forbidden == [x for i, x in prefix if i == side])
                check(all(type(x) is int and 0 < x <= ALL for x in forbidden))
                rows = typ.rows + [typ.row((), BITS[x], 20) for x in forbidden]
                check(list(map(tuple, item['rows'][7:])) == rows)
                check_farkas(item['rows'], item['multipliers'])
                check((prefix, side) not in leaves)
                leaves.add((prefix, side))

            pending = [()]
            while pending:
                prefix = pending.pop()
                closed = {key for key in leaves if key[0] == prefix}
                if closed:
                    leaves -= closed
                    continue
                check(prefix in branches, 'missing shortfall branch', root, prefix)
                allocation = branches.pop(prefix)
                check(len(allocation) == 2)
                nodes += 1
                covered = 0
                for i, pair in enumerate(allocation):
                    check(len(pair) == 2)
                    for x in pair:
                        check(type(x) is int and 0 < x <= ALL and not (covered & x))
                        covered |= x
                        if x not in types[i].solid:
                            check((i, x) not in prefix)
                            pending.append(prefix + ((i, x),))
                check(covered == ALL)
            check(not leaves and not branches, 'extraneous record', root)
        check(next(groups, None) is None)
    check(root == 897 and len(ids) == 1770 and nodes == 719)
    print('Verified 897 roots, 719 branching nodes, 1770 Farkas sums, 0 failures')


def verify_mms():
    stats = Counter()
    for P, Q in candidates():
        stats['roots'] += 1
        certify_pair(P, Q, stats)
    check(stats['roots'] == 897 and stats['systems'] == 2991)
    check(stats['contradictions'] == 1770 and stats['nodes'] == 719)
    print('MMS proof', dict(stats))
    # Ezra and Garbuz (2026), Section 3, in original item order.
    va = (1, 17, 3, 10, 1, 10, 7, 7, 7, 3, 18)
    vb = (1, 14, 5, 10, 1, 9, 6, 7, 7, 5, 19)
    for v, part in ((va, ('abc','def','ghi','jk')), (vb, ('dgj','aek','bh','cfi'))):
        check(''.join(sorted(''.join(part))) == 'abcdefghijk')
        check(all(sum(v[ord(c)-97] for c in b) == 21 for b in part))
        check(sum(v) == 84)

    def best_two(v):
        s = sums(v)
        best = [0]*(ALL+1)
        for x in range(1, ALL+1):
            y = x
            while y:
                best[x] = max(best[x], min(s[y], s[x^y]))
                y = (y-1) & x
        return best
    a, b = best_two(va), best_two(vb)
    optimum = max(min(a[x], b[ALL^x]) for x in range(ALL+1))
    check(optimum == 20)
    print('Published upper example: MMS 21, best common value', optimum)


def count_efx(v, cap=None):
    """Count complete EFX assignments for positive rows. Stop above cap if set."""
    m = len(v[0])
    check(len(v) == 4 and all(len(row) == m and min(row) > 0 for row in v))
    full = (1 << m)-1
    total = [sums(row) for row in v]
    trim = []
    for row in v:
        t = [0]
        s = [0]
        for x in row:
            t += [max(a, b+x) if a else 0 for a, b in zip(s, t)]
            s += [a+x for a in s]
        trim.append(t)
    count = 0

    def visit(i, rest, assigned):
        nonlocal count
        if not rest:
            return
        x = rest
        while x:
            if (rest ^ x).bit_count() >= 3-i:
                for j, b in enumerate(assigned):
                    if total[i][x] < trim[i][b] or total[j][b] < trim[j][x]:
                        break
                else:
                    if i == 3:
                        count += 1
                    else:
                        visit(i+1, rest ^ x, assigned+(x,))
                    if cap is not None and count > cap:
                        return
            x = 0 if i == 3 else (x-1) & rest

    visit(0, full, ())
    return count


HARD = [
    (
        (664, 1103, 844, 202, 473, 572),
        (894, 684, 679, 182, 465, 454),
        (268, 417, 1654, 831, 238, 465),
        (2092, 819, 683, 137, 136, 422),
    ),
    (
        (471, 967, 1234, 181, 194, 83, 33),
        (1724, 135, 248, 348, 648, 21, 24),
        (494, 2148, 232, 91, 29, 91, 57),
        (325, 349, 1726, 184, 60, 107, 31),
    ),
    (
        (2565, 1290, 645, 326, 179, 40, 91, 24),
        (689, 644, 2572, 337, 35, 88, 21, 250),
        (2939, 1298, 650, 328, 157, 48, 55, 20),
        (1046, 2577, 714, 322, 176, 83, 51, 34),
    ),
    (
        (1293, 5537, 18358, 45, 321, 170, 114, 32, 653),
        (6826, 1402, 1777, 17, 492, 646, 71, 82, 50),
        (1413, 1845, 5664, 734, 91, 167, 407, 60, 63),
        (3154, 2575, 2128, 944, 97, 30, 462, 108, 48),
    ),
    (
        (10256, 2844, 2560, 1287, 644, 52, 173, 89, 330, 36),
        (6809, 3418, 2574, 33, 49, 319, 266, 80, 652, 1287),
        (3861, 2569, 5134, 1286, 657, 334, 166, 81, 78, 38),
        (2564, 7267, 10246, 1295, 660, 330, 173, 87, 44, 40),
    ),
]


def repeat_search():
    """Optional exact replay of the exploratory search. MT19937 with seed 731."""
    state = [731]
    for i in range(1, 624):
        z = state[-1]
        state.append((1812433253*(z ^ (z >> 30))+i) & 0xffffffff)
    rng = Random(0)
    rng.setstate((3, tuple(state+[624]), None))

    def draw(n):
        return rng.getrandbits(32) % n

    for m in range(6, 11):
        floor = 4**m
        for restart in range(22):
            p = [[0]*m for _ in range(4)]
            for k in range(m):
                u = 1 << (m-k) if restart % 3 == 0 else 1+draw(100)
                for i in range(4):
                    p[i][k] = 1+draw(50) if restart % 3 == 2 else 10*u+draw(21)
            best = count_efx(p)
            for _ in range(95):
                q = [row.copy() for row in p]
                k, i = draw(m), draw(4)
                if draw(4) == 0:
                    j = draw(m)
                    q[i][k], q[i][j] = q[i][j], q[i][k]
                else:
                    x = q[i][k]
                    q[i][k] = max(1, x+draw(x+11)-x//2-5)
                score = count_efx(q, best)
                if score <= best:
                    p, best = q, score
                if best < floor:
                    floor, profile = best, tuple(map(tuple, p))
        check(profile == HARD[m-6], m, floor, profile)
        print('Replayed', m, 'goods, minimum', floor, flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    parser.add_argument('--random-ties', type=int, default=300,
                        help='number of extra seeded randomized construction tests')
    parser.add_argument('--export-farkas', metavar='FILE', help='write new JSON Lines file')
    parser.add_argument('--check-farkas', metavar='FILE', help='check exported sums without pivoting')
    args = parser.parse_args()
    if args.check_farkas:
        check_export(args.check_farkas)
        raise SystemExit(0)
    verify_finish()
    # Deterministic stress tests, separate from the two finite proofs.
    targeted_checks()
    examples(3000)
    if args.random_ties:
        print('Randomized tie breaking')
        examples(args.random_ties, Random(91703))
    counts = [count_efx(v) for v in HARD]
    check(counts == [6, 7, 12, 12, 10], counts)
    print('EFX counts for saved profiles', counts, flush=True)
    if args.export_farkas:
        with open(args.export_farkas, 'x', encoding='utf-8') as export_file:
            verify_mms()
    else:
        verify_mms()
    if args.replay:
        repeat_search()
    print('Address space limit in bytes', resource.getrlimit(resource.RLIMIT_AS)[0])
    print('PASS, 0 failures')
