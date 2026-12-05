#!/usr/bin/env python3
"""Arithmetic and direct-conjugacy controls for the fixed C9 construction."""
from itertools import product
from math import prod


def factors(n):
    assert n >= 1
    ans = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            q = 1
            while n % p == 0:
                n //= p
                q *= p
            ans.append((p, q))
        p = p + 1 if p == 2 else p + 2
    if n != 1:
        ans.append((n, n))
    return ans


def prime(n):
    return n >= 2 and factors(n) == [(n, n)]


def norm(x, y):
    return x*x-x*y+y*y


def nclasses(mode):
    if mode == 'C7':
        modulus, dim = 7, 1
        act = lambda v: (2*v[0] % 7,)
    elif mode == 'C5^2':
        modulus, dim = 5, 2
        act = lambda v: (-v[1] % 5, (v[0]-v[1]) % 5)
    else:
        modulus, dim = 1, 0
        act = lambda v: v
    A = list(product(range(modulus), repeat=dim))
    table = {v: (v, act(v), act(act(v))) for v in A}
    assert all(act(w[2]) == v and (v == (0,)*dim or w[1] != v) for v,w in table.items())
    Bpowers = [pow(4, j, 19) for j in range(9)]
    assert len(set(Bpowers)) == 9 and pow(4, 9, 19) == 1

    def mul(g, h):
        a,b,j = g
        c,d,k = h
        return tuple((x+y) % modulus for x,y in zip(a, table[c][j % 3])), (b+Bpowers[j]*d) % 19, (j+k) % 9

    def inv(g):
        a,b,j = g
        k = (-j) % 9
        return tuple(-x % modulus for x in table[a][k % 3]), (-Bpowers[k]*b) % 19, k

    elements = list(product(A, range(19), range(9)))
    one = ((0,)*dim, 0, 0)
    pairs = [(g, inv(g)) for g in elements]
    assert all(mul(g, h) == mul(h, g) == one for g,h in pairs)
    unused = set(elements)
    class_count = 0
    while unused:
        c = next(iter(unused))
        orbit = {mul(mul(g,c),g_inv) for g,g_inv in pairs}
        assert orbit <= unused
        class_count += 1
        unused.difference_update(orbit)
    assert class_count == 8 + 3*len(A)
    print(f'{mode}: order={len(elements)}; direct conjugacy count={class_count}')


def local_controls(D):
    used = set()
    constants = []
    for d in range(3, D+1, 2):
        for b in range(1, d+1):
            r = next(d*k-1 for k in range(1+(21+d*(d+8))//d, 30_000)
                     if (d*k-1) not in used and prime(d*k-1))
            used.add(r)
            t0 = (b-pow(d, -1, r*r)+r) % (r*r)
            assert t0 % r and (t0-8) % r
            assert (1+d*(t0-b)) % (r*r) == d*r
            z = ((t0-8)*pow(3, -1, r*r)) % (r*r)
            x, y = next((x, y) for x in range(r) for y in range(r) if norm(x, y) % r == z % r)
            s = ((z-norm(x,y))//r)*pow(2*norm(x,y), -1, r) % r
            x, y = x*(1+r*s), y*(1+r*s)
            assert (8+3*norm(x,y)-t0) % (r*r) == 0
            constants.append((x,y,r*r,t0,r,d,b))
    M = 6*prod(r2 for x,y,r2,t0,r,d,b in constants)
    def crt(j):
        return (sum(row[j]*(M//row[2])*pow(M//row[2],-1,row[2]) for row in constants)
                + (M//6)*pow(M//6,-1,6)*(j == 0)) % M
    x0, y0 = crt(0), crt(1)
    assert x0 % 6 == 1 and y0 % 6 == 0
    for u,v in ((0,0), (3,-1), (-2,5)):
        a = norm(x0+M*u, y0+M*v)
        assert a % 6 == 1
        T = 8+3*a
        for _,_,r2,t0,r,d,b in constants:
            assert T % r2 == t0 and (1+d*(T-b)) % r2 == d*r
    print(f'D={D}: {len(constants)} CRT obstructions, modulus bits={M.bit_length()}, 3 sample pairs checked')


def find_example():
    """Look near the old endpoint for a concrete strict separation at cap 9."""
    for x in range(5774, 5850):
        for y in range(0, 30):
            a = norm(x,y)
            t = 8+3*a
            if a % 6 != 1 or t <= 100_000_001 or not prime(t):
                continue
            # A group of order 3, 5, 7, or 9 is abelian, so b=d here.
            certificates = []
            for d in (3,5,7,9):
                n = 1+d*(t-d)
                pp = next(((p,q) for p,q in factors(n) if q % d != 1), None)
                if pp is not None:
                    certificates.append((d, *pp))
            if len(certificates) == 4:
                assert prod(q for _,q in factors(a)) == a
                assert all(q % 3 == 1 for _,q in factors(a))
                print(f'prime t={t}; norm({x},{y})={a}; A factorization={factors(a)}; order={171*a}')
                print('Frobenius obstructions (d, prime, exact prime power):', certificates)
                return
    raise AssertionError('did not find a cap-9 example')


if __name__ == '__main__':
    for model in ('trivial','C7','C5^2'):
        nclasses(model)
    for D in (3, 9, 15):
        local_controls(D)
    find_example()
