#!/usr/bin/env python3
"""Exact permutation-group replay for selected metacyclic-Sylow examples.

The code enumerates actual G-conjugacy, C_G(P) and N_G(P). The computed
projective dimensions use the principal reduction and small quotient types,
not an independent computation of global modules or of block idempotents.
"""
import itertools as it
import json


def mul(a, b):
    return tuple(a[i] for i in b)


def inv(a):
    b = [0] * len(a)
    for i, j in enumerate(a):
        b[j] = i
    return tuple(b)


def order(a):
    n, b = 1, a
    while b != tuple(range(len(a))):
        b = mul(b, a)
        n += 1
    return n


def closure(gens, degree):
    e = tuple(range(degree))
    found, todo = {e}, [e]
    for a in todo:
        for b in gens:
            c = mul(a, b)
            if c not in found:
                found.add(c)
                todo.append(c)
    return frozenset(found)


def sylow_cyclic_index_two(G, family):
    q = len(G) & -len(G)
    e = tuple(range(len(next(iter(G)))))
    G = sorted(G)
    for x in G:
        if order(x) != q // 2:
            continue
        X = closure((x,), len(e))
        powers = [e]
        for _ in range(1, q // 2):
            powers.append(mul(x, powers[-1]))
        z = powers[q // 4]
        r = {'SD': q // 4 - 1, 'D': q // 2 - 1, 'Q': q // 2 - 1}[family]
        for y in G:
            if y in X or mul(y, y) != (z if family == 'Q' else e):
                continue
            if mul(y, x) == mul(powers[r], y):
                S = closure((x, y), len(e))
                assert len(S) == q and S <= set(G)
                return S
    raise AssertionError('Sylow presentation not found')


def all_subgroups(S):
    degree = len(next(iter(S)))
    triv = closure((), degree)
    seen, todo = {triv}, [(triv, ())]
    for P, gens in todo:
        for x in sorted(S - P):
            pg = gens + (x,)
            Q = closure(pg, degree)
            if Q not in seen:
                seen.add(Q)
                todo.append((Q, pg))
    return sorted(seen, key=lambda P: (len(P), sorted(P)))


def local_outer_degrees(N, C, P):
    e = tuple(range(len(next(iter(P)))))
    Z = P & C
    K = {mul(p, c) for p in P for c in C}
    assert len(K) * len(Z) == len(P) * len(C)
    ksize = len(K) // len(P)
    lsize = len(N) // len(K)
    assert len(N) == lsize * len(K)
    if not ksize % 2:
        return ksize, lsize, []
    if lsize == 1:
        return ksize, lsize, [1]
    if lsize & (lsize - 1) == 0:
        return ksize, lsize, []
    # Check the group type from the actual quotient group elements.
    left = set(N)
    orders = []
    while left:
        x = min(left)
        left -= {mul(x, u) for u in K}
        i, a = 1, x
        while a not in K:
            i, a = i + 1, mul(a, x)
        orders.append(i)
    assert e in K
    if sorted(orders) == [1, 3, 3]:
        return ksize, lsize, [1, 1, 1]
    assert sorted(orders) == [1, 2, 2, 2, 3, 3], (lsize, orders)
    return ksize, lsize, [2]


def profile(name, G, S):
    assert len(S) == len(G) & -len(G)
    conj = [(g, inv(g)) for g in sorted(G)]
    class_counts = {}
    for n in (2, 4):
        left = {g for g in G if order(g) == n}
        count = 0
        while left:
            x = min(left)
            left -= {mul(mul(g, x), h) for g, h in conj}
            count += 1
        class_counts[str(n)] = count
    available = set(all_subgroups(S))
    rows, degrees = [], []
    while available:
        P = min(available, key=lambda T: (len(T), sorted(T)))
        N, C = [], []
        for g, h in conj:
            permuted = frozenset(mul(mul(g, x), h) for x in P)
            available.discard(permuted)
            if permuted == P:
                N.append(g)
                if all(mul(g, x) == mul(x, g) for x in P):
                    C.append(g)
        ksize, lsize, dims = local_outer_degrees(N, frozenset(C), P)
        e = tuple(range(len(next(iter(P)))))
        tag = ('Sylow' if P == S else
               'V4' if len(P) == 4 and all(mul(x, x) == e for x in P) else
               'Q8' if len(P) == 8 and sum(order(x) == 2 for x in P) == 1
               and not any(order(x) == 8 for x in P) else '-')
        rows.append([len(P), tag, len(N), len(C), ksize, lsize, dims])
        degrees += dims
    return dict(name=name, group_order=len(G), sylow_order=len(S),
                class_counts=class_counts, local=sorted(degrees), rows=rows)


def regular_sd(q):
    r = q // 2
    x = tuple((j + 1) % r + b * r for b in range(2) for j in range(r))
    y = tuple(((r // 2 - 1) * j) % r + (1 - b) * r
              for b in range(2) for j in range(r))
    return closure((x, y), q)


def product_with_c3(S):
    n = len(next(iter(S)))
    return frozenset(g + tuple(n + (i + j) % 3 for i in range(3))
                     for g in S for j in range(3))


def matrices(q, dim, det_one, projective):
    vec = [v for v in it.product(range(q), repeat=dim) if any(v)]
    def norm(v):
        if not projective:
            return v
        t = pow(next(x for x in v if x), -1, q)
        return tuple(t * x % q for x in v)
    vec = sorted({norm(v) for v in vec})
    idx = {v: i for i, v in enumerate(vec)}
    perms = set()
    for M in it.product(range(q), repeat=dim * dim):
        if dim == 2:
            a,b,c,d = M
            det = a*d - b*c
        else:
            a,b,c,d,e,f,g,h,i = M
            det = a*(e*i - f*h) - b*(d*i - f*g) + c*(d*h - e*g)
        if not det % q or det_one and det % q != 1:
            continue
        rows = [M[j:j+dim] for j in range(0, dim * dim, dim)]
        perms.add(tuple(idx[norm(tuple(sum(t * x for t,x in zip(row,v)) % q
                                       for row in rows))] for v in vec))
    return frozenset(perms)


def m10():
    # a+bi is encoded a+3b; i^2=-1 over F3.  Infinity is 9.
    def add(a,b):
        return (a%3+b%3)%3 + 3*((a//3+b//3)%3)
    def neg(a):
        return (-a%3)%3 + 3*((-(a//3))%3)
    def times(a,b):
        x,y,u,v = a%3,a//3,b%3,b//3
        return (x*u-y*v)%3 + 3*((x*v+y*u)%3)
    reciprocals = {a: next(b for b in range(1,9) if times(a,b)==1)
                   for a in range(1,9)}
    squares = {times(a,a) for a in range(1,9)}
    perms = set()
    for a,b,c,d in it.product(range(9), repeat=4):
        if next((x for x in (a,b,c,d) if x), None) != 1:
            continue
        det = add(times(a,d),neg(times(b,c)))
        if not det:
            continue
        p = []
        for x in range(10):
            if x == 9:
                num, den = a,c
            else:
                if det not in squares:
                    x = times(times(x,x),x)
                num, den = add(times(a,x),b), add(times(c,x),d)
            p.append(times(num,reciprocals[den]) if den else 9)
        assert len(set(p)) == 10
        perms.add(tuple(p))
    return frozenset(perms)


def c4_w_c3():
    def action(f):
        return tuple((lambda a,b: a%4 + 4*(b%4))(*f(i%4,i//4)) for i in range(16))
    translations = (action(lambda a,b: (a+1,b)), action(lambda a,b: (a,b+1)))
    twist = action(lambda a,b: (-b,a-b))
    return closure(translations + (twist,), 16), closure(translations, 16)


def main():
    sd16, sd32 = regular_sd(16), regular_sd(32)
    gl, ls, m = matrices(3,2,False,False), matrices(3,3,True,True), m10()
    q8, q16 = matrices(3,2,True,False), matrices(7,2,True,False)
    v4, d8 = matrices(3,2,True,True), matrices(7,2,True,True)
    hom, hs = c4_w_c3()
    data = [
        ('SD16', sd16, sd16, 16, [1]),
        ('SD32', sd32, sd32, 32, [1]),
        ('SD16xC3', product_with_c3(sd16),
         frozenset(g + (16,17,18) for g in sd16), 48, [1]),
        ('GL2(3)', gl, sylow_cyclic_index_two(gl,'SD'), 48, [1,2]),
        ('M10', m, sylow_cyclic_index_two(m,'SD'), 720, [1,2]),
        ('PSL3(3)', ls, sylow_cyclic_index_two(ls,'SD'), 5616, [1,2,2]),
        ('SL2(3)', q8, sylow_cyclic_index_two(q8,'Q'), 24, [1,1,1]),
        ('PSL2(3)', v4, frozenset(g for g in v4 if order(g)<=2), 12, [1,1,1]),
        ('SL2(7)', q16, sylow_cyclic_index_two(q16,'Q'), 336, [1,2,2]),
        ('PSL2(7)', d8, sylow_cyclic_index_two(d8,'D'), 168, [1,2,2]),
        ('C4^2:C3', hom, hs, 48, [1,1,1]),
    ]
    results = {}
    for label, G, S, size, dims in data:
        assert len(G) == size, (label,len(G))
        assert S == closure(tuple(S),len(next(iter(S)))) and S <= G
        p = profile(label, G, S)
        assert p['local'] == dims, p
        if label in ('SD16','SD32','SD16xC3','GL2(3)','M10','PSL3(3)'):
            c = p['class_counts']
            assert dims == [1] + [2]*(4-c['2']-c['4'])
            for _, name, _, _, oddpart, outer, dd in p['rows']:
                if name in ('V4','Q8'):
                    assert oddpart % 2 and outer in (2,6)
                    assert (dd == [2]) == (c['2' if name == 'V4' else '4'] == 1)
        print(json.dumps(p,sort_keys=True),flush=True)
        results[label] = p
    assert results['GL2(3)']['class_counts'] == {'2':2,'4':1}
    assert results['M10']['class_counts'] == {'2':1,'4':2}


if __name__ == '__main__':
    main()
