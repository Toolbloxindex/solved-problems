"""Exact sector-length relaxations and rational primal/dual certificates."""

from fractions import Fraction as Q
from math import comb, lcm


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def kravchuk(n, k, r):
    return sum((-1)**j * 3**(k-j) * choose(r, j) * choose(n-r, k-j)
               for j in range(k + 1))


def purity_rows(n):
    return [[2**(n-m) * choose(n-r, m-r) - 2**m * choose(n-r, n-m-r)
             for r in range(n + 1)] for m in range((n + 1) // 2)]


def shadow_rows(n):
    return [[(-1)**r * kravchuk(n, k, r) for r in range(n + 1)]
            for k in range(n + 1)]


def inequalities(n, mode):
    """Return named rows a and rhs b for a dot (1, A1, ..., An) <= b."""
    for m, row in enumerate(purity_rows(n)):
        yield f'M{m}+', row, 0
        yield f'M{m}-', [-a for a in row], 0
    for k, row in enumerate(shadow_rows(n)):
        yield f'B{k}', [-a for a in row], 0
    if mode == 'shadow':
        return
    for m in range(1, n + 1):
        count = comb(n, m)
        terms = [choose(n-r, m-r) for r in range(n + 1)]
        spin = [(-1)**r * a for r, a in enumerate(terms)]
        even = [a if r % 2 == 0 else 0 for r, a in enumerate(terms)]
        low = 2**max(2*m-n, 0) * count
        high = 2**m * count
        yield f'purity{m}+', terms, high
        yield f'purity{m}-', [-a for a in terms], -low
        yield f'spin{m}+', spin, high
        yield f'spin{m}-', [-a for a in spin], 0
        # Sum of purity and spin overlap, Eq. (33). For even m this
        # full even-sector upper bound already follows from the two upper rows.
        yield f'even{m}+', even, high // (2 if m % 2 else 1)
    if mode in ('lifted', 'strengthened'):
        for k, threshold in ((1, 1), (2, 3), (3, 5), (4, 9), (5, 12)):
            if n >= threshold:
                yield f'known{k}', [int(r == k) for r in range(n + 1)], comb(n, k)
        # Lift the sharp upper bound on the full-body length of each marginal.
        for k in range(2, n + 1):
            cap = (2**(k-1) + int(k % 2 == 0)) * comb(n, k)
            yield f'full{k}', [int(r == k) for r in range(n + 1)], cap
    if mode == 'strengthened':
        for m in range(1, n + 1):
            # The time-symmetrized marginal is itself a state of rank at most
            # min(2**m, 2 * 2**(n-m)), so its purity is at least the reciprocal.
            even = [choose(n-r, m-r) if r % 2 == 0 else 0 for r in range(n + 1)]
            lower = 2**max(2*m-n-1, 0) * comb(n, m)
            yield f'even{m}-', [-a for a in even], -lower


def lp_rows(n, mode):
    source = (conditioned_rows(n, int(mode[-1])) if mode.startswith('conditional')
              else inequalities(n, mode))
    return {name: (row[1:], rhs-row[0]) for name, row, rhs in source}


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


class Simplex:
    """Two-phase tableau, with Bland's rule and a shared artificial variable."""

    def __init__(self, rows, objective):
        self.m = len(rows)
        self.n = len(objective)
        self.basic = list(range(self.n, self.n + self.m))
        self.nonbasic = [*range(self.n), -1]
        self.table = [[*map(Q, a), Q(-1), Q(b)] for a, b in rows]
        self.table.extend([[-Q(c) for c in objective] + [Q(0), Q(0)],
                           [Q(0)] * self.n + [Q(1), Q(0)]])
        self.pivots = 0

    def pivot(self, i, j):
        row = self.table[i]
        scale = 1 / row[j]
        for r, other in enumerate(self.table):
            if r == i or not other[j]:
                continue
            factor = other[j] * scale
            for c, value in enumerate(row):
                if c != j and value:
                    other[c] -= factor * value
            other[j] = -factor
        self.table[i] = [scale if c == j else scale * value
                         for c, value in enumerate(row)]
        self.basic[i], self.nonbasic[j] = self.nonbasic[j], self.basic[i]
        self.pivots += 1

    def phase(self, phase_one):
        objective = self.table[self.m + int(phase_one)]
        while True:
            # Pivot mutates this objective row in place.
            candidates = [j for j, v in enumerate(self.nonbasic)
                          if v != -1 and objective[j] < 0]
            if not candidates:
                return
            j = min(candidates, key=self.nonbasic.__getitem__)
            eligible = [i for i in range(self.m) if self.table[i][j] > 0]
            if not eligible:
                raise ArithmeticError('Unbounded linear program')
            i = min(eligible, key=lambda i: (self.table[i][-1] / self.table[i][j],
                                             self.basic[i]))
            self.pivot(i, j)

    def solve(self):
        i = min(range(self.m), key=lambda i: self.table[i][-1])
        if self.table[i][-1] < 0:
            self.pivot(i, self.n)
            self.phase(phase_one=True)
            if self.table[-1][-1] != 0:
                raise ArithmeticError('Infeasible linear program')
            if -1 in self.basic:
                i = self.basic.index(-1)
                candidates = [j for j, a in enumerate(self.table[i][:-1]) if a]
                if candidates:
                    self.pivot(i, min(candidates, key=self.nonbasic.__getitem__))
        self.phase(phase_one=False)
        x = [Q(0)] * self.n
        for i, var in enumerate(self.basic):
            if 0 <= var < self.n:
                x[var] = self.table[i][-1]
        y = [Q(0)] * self.m
        for j, var in enumerate(self.nonbasic):
            if var >= self.n:
                y[var-self.n] = self.table[self.m][j]
        return self.table[self.m][-1], x, y


def verify(rows, k, value, primal, dual):
    n = len(primal)
    assert 1 <= k <= n and min(primal) >= 0
    assert set(dual) <= rows.keys() and all(y >= 0 for y in dual.values())
    assert all(len(a) == n and dot(a, primal) <= b for a, b in rows.values())
    assert all(sum(y*rows[name][0][r] for name, y in dual.items()) >= int(r == k-1)
               for r in range(n))
    assert primal[k-1] == value == sum(y*rows[name][1] for name, y in dual.items())


def optimize(n, k, mode):
    rows = lp_rows(n, mode)
    solver = Simplex(list(rows.values()), [int(r == k) for r in range(1, n + 1)])
    value, primal, multipliers = solver.solve()
    dual = {name: y for name, y in zip(rows, multipliers, strict=True) if y}
    verify(rows, k, value, primal, dual)
    return {'n': n, 'k': k, 'mode': mode, 'value': str(value), 'binomial': comb(n, k),
            'primal': list(map(str, primal)), 'dual': {name: str(y) for name, y in dual.items()},
            'pivots': solver.pivots}


def condition_row(n, child, enumerator):
    """Lift a homogeneous child inequality through local basis measurements."""
    t = len(enumerator) - 1
    denominator = [3**r * comb(t, r) for r in range(t + 1)]
    # Use a common multiplier to keep all simplex input rows integral.
    factor = lcm(*denominator)
    return [sum(child[j-r] * choose(j, r) * choose(n-j, t-r)
                * enumerator[r] * (factor // denominator[r])
                for r in range(t + 1) if 0 <= j-r < len(child))
            for j in range(n + 1)]


def conditioned_rows(n, depth):
    yield from inequalities(n, 'strengthened')
    if depth <= 0:
        return
    for label, enumerator in (('P', (1, 1)), ('Bell', (1, 0, 3))):
        t = len(enumerator) - 1
        if t > depth or n <= t:
            continue
        for name, row, rhs in conditioned_rows(n-t, depth-t):
            row = row.copy()
            row[0] -= rhs
            yield label + '/' + name, condition_row(n, row, enumerator), 0
        for k in range(1, n-t+1):
            row = [-int(r == k) for r in range(n-t+1)]
            yield f'{label}/nonnegative{k}', condition_row(n, row, enumerator), 0
