#!/usr/bin/env python3
"""Independent small mathematical examples and boundary checks (no orbit search)."""
from itertools import combinations, permutations, product

P = list(permutations(range(5)))


def elements(s):
    return tuple(i for i in range(s.bit_length()) if s >> i & 1)


def mask(xs):
    return sum(1 << x for x in xs)


def examples():
    lines = tuple(map(mask, [(0,1,3,6,7), (0,2,4), (1,2,5), (3,4,5)]))
    U = 255
    triple = [mask(x) for x in combinations(range(8),3)]
    bd = {t for t in triple if all(t & l != t for l in lines)}
    bs = {U ^ t for t in bd}
    assert len(bs) == 43 and U ^ lines[0] == 52
    # K4 is the restriction of the dual to the original six points.
    b6 = sorted(t for t in bd if t < 64)
    for a in b6:
        b = 63 ^ a
        if b not in b6:
            continue
        nbrs = {x: [y for y in elements(b)
                    if a ^ ((1<<x)|(1<<y)) in b6 and b ^ ((1<<x)|(1<<y)) in b6]
                for x in elements(a)}
        for x,y in combinations(nbrs,2):
            if len(set(nbrs[x] + nbrs[y])) < 2:
                print(f'K4 base-order obstruction: {elements(a)=} {elements(b)=}; '
                      f'{x},{y} have only neighbours {sorted(set(nbrs[x]+nbrs[y]))}')
                break
        else:
            continue
        break
    else:
        raise AssertionError('missing K4 obstruction')

    def cover(rows):
        four = [tuple(1<<i for i in elements(x)) for x in rows]
        def go(k, used, cols):
            if k==5:
                for f in bs:
                    r = [tuple(1<<i for i in elements(f))[i] for i in range(5)]
                    if not any(all(col|r[j] in bs for col,j in zip(cols,p)) for p in P):
                        return None
                return tuple(cols)
            for tup in product(*(tuple(set(row) - set(occ)) for row,occ in zip(four[1:], used))):
                col = four[0][k] | tup[0] | tup[1] | tup[2]
                if col.bit_count() == 4 and any(col&b==col for b in bs):
                    sol = go(k+1, [occ+[x] for x,occ in zip(tup,used)], cols+[col])
                    if sol is not None:
                        return sol
            return None
        return go(0, [[],[],[]], [])

    rows = (31, 87, 103, 167, 205)
    assert set(rows) <= bs
    from functools import reduce
    from operator import or_
    assert all(reduce(or_, v) == U for v in combinations(rows,4))
    grid = cover(rows[:4]); assert grid
    print(f'nonbinary non-base-orderable host: {len(bs)} bases; rows={rows}; '
          f'columns={grid} extend by direct matching against all {len(bs)} fifth bases')


def flag_obstacle():
    rows = (61,62,91,103)  # U(5,7), hyperplanes of independent quadruples are their masks.
    row = [[1<<i for i in elements(s)] for s in rows]
    col = [[] for _ in range(5)]
    for j in range(5):
        for a,b,c in product(range(5), repeat=3):
            m = row[0][j] | row[1][a] | row[2][b] | row[3][c]
            if m.bit_count() == 4:
                col[j].append((a,b,c,m))
    cnt, ok, bad = 0, 0, None
    def extend(j, ua,ub,uc, hh, pp):
        nonlocal cnt,ok,bad
        if j < 5:
            for a,b,c,m in col[j]:
                if not ((1<<a)&ua or (1<<b)&ub or (1<<c)&uc):
                    extend(j+1, ua|1<<a, ub|1<<b, uc|1<<c, hh+(m,), pp+((a,b,c),))
            return
        cnt += 1
        if bad is None:
            from functools import reduce
            from operator import and_
            if any(reduce(and_, subset).bit_count() > 5 - len(subset)
                   for k in range(2, 6) for subset in combinations(hh, k)):
                bad = (hh, tuple(P.index(p) for p in zip(*pp)))
        # Work backwards from the full intersection; a flag exists iff one can
        # delete a hyperplane that excludes a point belonging to all the others.
        def peel(h):
            if not h:
                return True
            for i,x in enumerate(h):
                sub = h[:i]+h[i+1:]
                mt = 127
                for y in sub:
                    mt &= y
                if (mt & ~x) and peel(sub):
                    return True
            return False
        ok += peel(hh)
    extend(0, 0,0,0, (), ())
    assert cnt > 0 and ok == 0 and bad is not None
    print(f'flag obstacle: U(5,7) {rows=} has {cnt} independent-quadruple grids, {ok} omission flags')
    print(f'rank-Hall negative control for same rows: masks and permutation bytes: {bad}')
    return rows, bad[1]


if __name__ == '__main__':
    examples()
    flag_obstacle()
