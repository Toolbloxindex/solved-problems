#!/usr/bin/env python3
"""Independent integer scan; derivation in ANALYTIC-CHECK.md. Run without -O."""
from fractions import Fraction as F
from math import comb, gcd
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError('assertions must be enabled')

SMALL = 100_000
WORD = 80
UNIT = 1 << WORD


def log2(bits):
    # -log(1-1/2)=sum 1/(k*2**k). Tail is <2**(-bits).
    lo = sum((1 << (bits - k)) // k for k in range(1, bits+1))
    return lo, lo+bits+1, 1 << bits


def first(q, twice_n, l, h, scale):
    q2 = q*q
    z = 3*q2+1
    den = q*q2
    if scale*twice_n*z >= 3*den*h:
        return True
    if scale*twice_n*(5*z*(q2-1)+3) <= 15*den*(q2-1)*l:
        return False
    return None


def ceildiv(a, b):
    return (a+b-1)//b


def upper_power(b, n):
    value = UNIT
    while n:
        if n & 1:
            value = (value*b + UNIT-1) >> WORD
        n >>= 1
        if n:
            b = (b*b + UNIT-1) >> WORD
    return value


def scan_small():
    L, H, S = log2(128)
    assert L*16 > 11*S  # L > 11/16, hence (4/5)L > 11/20.
    for m in range(3, SMALL):
        q = 2*m-3
        n = L*(m-2)//S+1
        while True:
            ans = first(q, 2*n, L, H, S)
            if ans is None:
                ans = 2*pow(m-2, n) < pow(m-1, n)
            if ans:
                break
            n += 1
        if m < 10:
            assert sum(pow(k,n) for k in range(1,m)) <= pow(m,n), (m,n)
            continue
        assert 20*n > 11*m
        upper = 0
        done = 0
        for target in (40, 64, 128):
            J = min(m-1, target)
            upper += sum(upper_power(ceildiv(UNIT*(m-j),m),n)
                         for j in range(done+1,J+1))
            tail = ceildiv(UNIT*3**(J+1),2*5**J) if J < m-1 else 0
            if upper+tail <= UNIT:
                break
            done = J
        else:
            raise ArithmeticError(('small sweep could not reject',m,n))
    print(f'Direct sweep excludes all pairs for 3 <= m < {SMALL}', flush=True)


def moments(q, n):
    v = [q/(1-q)]
    for r in range(1,n+1):
        v.append(v[0]*(1+sum(comb(r,k)*v[k] for k in range(r))))
    return v


def check_expansion_constants():
    low, high, scale = log2(128)
    l, h = F(low, scale), F(high, scale)
    a, b, q = F(106,100), F(7,10), F(501,1000)
    assert 0 < l < h < b and 0 < 3*l/2-F(1,SMALL)
    assert 3*h/2+F(1,SMALL) < a
    assert (F(25,6)-6*h)*l*SMALL > 300
    assert 1/(2*(1-a/SMALL)) < q
    assert 1+F(11,20)+F(11,20)**2/2 > F(5,3)
    assert 200**4<F(5,4)**200 and F(201,200)**4<F(5,4) and q*F(5,4)<F(3,4)
    assert 8*(SMALL+2)**3*F(3,4)**(SMALL//2)<1
    assert F(3,4)*F(SMALL+2,SMALL)**3<1
    v = moments(q,6)
    P = 7*b*v[4]/12 + b*b*v[5]/8 + v[3]/3
    t_upper = 1+F(3,SMALL)+13*a*a+v[3]*a**3/6+P*a
    t_lower = 1+b*v[4]*a*a/4+P*a
    e_upper = b*b*v[5]/6+b*b*v[6]/(18*SMALL)
    e_lower = b*v[4]/2+b**3*v[6]/6+1
    assert e_upper+t_upper < 300 and e_lower+t_lower < 1000
    print('Independent uniform error constants certified by rational arithmetic', flush=True)


def euclid(x, s):
    while s:
        a, rem = divmod(x,s)
        yield a
        x,s = s,rem


def scan_large(e):
    l,h,s = log2(8*e+128)
    assert 36*h<25*s
    cutoff = 10**e
    Q = 2*cutoff-5
    lowers, uppers = euclid(l,s), euclid(h,s)
    quot = []
    pq = [(0,1)]
    p0,q0,p,q = 1,0,0,1
    assert next(lowers)==next(uppers)==0
    while q <= Q:
        a = next(lowers)
        assert a==next(uppers) and a>0
        quot.append(a)
        p0,p,q0,q = p,a*p+p0,q,a*q+q0
        pq.append((p,q))
    results = []
    first_pass, candidates, under = 0, 0, 0
    for j, ((p,q),a) in enumerate(zip(pq,quot)):
        if j%2 or not p or p%2 or not q%2:
            continue
        assert gcd(p,q) == 1
        t = 1
        while t*q <= Q and 4*t*t < a+2:
            m,n = (t*q+3)//2, t*p//2
            assert 3 <= m < cutoff and n >= 1
            candidates += 1
            if m < SMALL:
                under += 1
            else:
                ans = first(t*q,2*n,l,h,s)
                assert ans is not None
                if ans:
                    first_pass += 1
                    # d=m((m-3/2)L-n); verify applicability of the expansion.
                    assert 0 < m*(t*q*l-2*n*s) < m*(t*q*h-2*n*s) < 2*s
                    # D=2(d-L*gamma0); use monotonicity in L.
                    z = 6*m*t*q-25
                    edge = lambda x: m*(36*x*x+z*x*s-12*m*n*s*s)
                    if edge(l) >= 1000*6*s*s:
                        results.append((m,n,j,t))
                    elif edge(h) <= -300*6*s*s:
                        pass
                    else:
                        raise ArithmeticError(('independent expansion ambiguous',e,j,t))
            t += 2
    print(f'10^{e}: stop={len(quot)}, quarter trials={candidates} (small={under}), '
          f'first-pass large={first_pass}, second-fail={first_pass-len(results)}, pairs={len(results)}')
    result = sorted(results)
    assert len({(m,n) for m,n,_,_ in result}) == len(result)
    return result


def check_table(e, rows):
    p = Path('data') / f'census-{e}.tsv'
    hdr,*body = p.read_text().splitlines()
    assert hdr == 'm\tn\tj\tt'
    assert [tuple(map(int,line.split('\t'))) for line in body] == rows


if __name__=='__main__':
    check_expansion_constants()
    scan_small()
    old = scan_large(399)
    new = scan_large(1000)
    check_table(399,old)
    check_table(1000,new)
    assert old == [row for row in new if row[0] < 10**399]
    print(f'Exact TSV matches and nesting: {len(new)-len(old)} new; '
          f'first new j,t={new[len(old)][2:]}, last j,t={new[-1][2:]}')
