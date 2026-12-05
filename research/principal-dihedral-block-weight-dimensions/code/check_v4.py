#!/usr/bin/env python3
"""Independent V4 normalizer check via the projective-line permutation action.

No subgroup traversal of the Sylow and no PSL matrix enumeration. For each q,
check V4 coverage by a single involution class and a fixed involution's neighbors.
"""
from collections import deque


def compose(a, b):
    return tuple(a[x] for x in b)


def inv(a):
    b = list(a)
    for i, j in enumerate(a):
        b[j] = i
    return tuple(b)


def orbit(q):
    if q == 9:  # a+b*i encoded as a+3*b over F3, i*i=-1
        def add(x, y):
            return (x + y) % 3 + 3 * ((x // 3 + y // 3) % 3)

        def neg(x):
            return (-x % 3) + 3 * (-(x // 3) % 3)

        def mul(x, y):
            a, b = x % 3, x // 3
            c, d = y % 3, y // 3
            return (a * c - b * d) % 3 + 3 * ((a * d + b * c) % 3)
    else:
        def add(x, y):
            return (x + y) % q

        def neg(x):
            return -x % q

        def mul(x, y):
            return x * y % q

    p_id = tuple(range(q + 1))
    inversion = (q,) + tuple(next(y for y in range(1, q) if mul(x, y) == neg(1))
                             for x in range(1, q)) + (0,)
    gens = [inversion] + [tuple(add(x, y) for x in range(q)) + (q,)
                          for y in range(1, q)]
    group = {p_id}
    queue = deque([p_id])
    while queue:
        for p in [queue.popleft()]:
            for t in gens:
                x = compose(p, t)
                if x not in group:
                    group.add(x)
                    queue.append(x)
    assert len(group) == q * (q - 1) * (q + 1) // 2
    return p_id, sorted(group), inversion


def run(q):
    ident, group, t = orbit(q)
    inverses = [(g, inv(g)) for g in group]

    def conj(g, x, gi):
        return compose(compose(g, x), gi)

    assert compose(t, t) == ident and t != ident
    involutions = {x for x in group if x != ident and compose(x, x) == ident}
    assert involutions == {conj(g, t, gi) for g, gi in inverses}
    todo = {frozenset([t, x, compose(t, x)]) for x in involutions
            if x != t and compose(t, x) == compose(x, t)}
    count_t = len(todo)
    normalizers = []
    while todo:
        v = min(todo, key=lambda xs: tuple(sorted(xs)))
        ns = cs = 0
        for g, gi in inverses:
            images = frozenset(conj(g, x, gi) for x in v)
            todo.discard(images)
            if images == v:
                ns += 1
                if all(conj(g, x, gi) == x for x in v):
                    cs += 1
        normalizers.append((ns, cs))
    patterns = [(12, 4)] if q == 5 else [(24, 4), (24, 4)]
    assert sorted(normalizers) == patterns
    print(f'{q=} {len(group)=} {len(involutions)=} {count_t=} V4_(N,C)={sorted(normalizers)}')


for q in (5, 7, 9, 17, 23):
    run(q)
