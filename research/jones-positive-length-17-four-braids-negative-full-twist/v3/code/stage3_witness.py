"""Two exact coefficient computations for the length-41 witness.

The second uses planar matching graphs, not link-state matrices or the Hecke
representation. Laurent dictionaries use A-degrees until conversion to t.
"""
from collections import Counter
from functools import cache
from itertools import product
from math import comb
import json
from stage2_witness import permutation, polynomial
from stage2_trace import components, connect, basis_words, closure_circles
from control import jones

ID=tuple((i,i+4) for i in range(4))

@cache
def join(diagram,g):
    edges=[[] for _ in range(12)]
    for i,j in diagram: connect(edges,i,j)
    connect(edges,4+g,5+g)
    connect(edges,8+g,9+g)
    for j in range(4):
        if j not in (g,g+1): connect(edges,4+j,8+j)
    out=[]; loops=0
    for c in components(edges):
        ends=tuple(sorted(i if i<4 else i-4 for i in c if i<4 or i>=8))
        if ends:
            assert len(ends)==2
            out.append(ends)
        else: loops+=1
    return tuple(sorted(out)),loops

def planar(w):
    states={(ID,0):1}
    wr=0
    for a in w:
        g=int(a)-1 if a in '123' else 'abc'.index(a)
        sign=1 if a in '123' else -1; wr+=sign
        new=Counter()
        for (d,i),c in states.items():
            new[d,i+sign]+=c
            new_d,loops=join(d,g)
            for j in range(loops+1):
                new[new_d,i-sign+4*j-2*loops]+=(-1)**loops*comb(loops,j)*c
        states={k:v for k,v in new.items() if v}
    out=Counter()
    for (d,i),c in states.items():
        l=closure_circles(d)-1
        for j in range(l+1):
            out[i-3*wr+4*j-2*l]+=(-1)**(l+wr)*comb(l,j)*c
    return {i:int(c) for i,c in out.items() if c}

def t_jones_from_homfly(P):
    J=Counter()
    for (v,z),c in P.items():
        assert z>=0
        for j in range(z+1): J[2*v-z+2*j]+=c*(-1)**(z-j)*comb(z,j)
    assert all(not c or i%2==0 for i,c in J.items())
    return {i//2:c for i,c in J.items() if c}

def main():
    simple_diagrams=basis_words()
    for d,g in product(simple_diagrams,range(3)):
        from stage2_trace import matching
        assert join(d,g)==matching(simple_diagrams[d]+(g,))
    for n in range(5):
        for w in product('123abc',repeat=n):
            assert planar(w)==jones(4,tuple(int(a) if a in '123' else -1-'abc'.index(a) for a in w)),w
    b='1'*39+'23'; word=b+'abacba'*6
    P=polynomial(word)
    exact=planar(word)
    assert all(i%4==0 for i in exact)
    J={-i//4:c for i,c in exact.items()}
    assert J==t_jones_from_homfly(P)
    assert permutation(word)==[2,3,4,1]
    assert (min(J),max(J))==(-13,29)
    assert (min(v for v,z in P), max(v for v,z in P),max(z for v,z in P))==(2,8,44)
    print(json.dumps(dict(positive_word=b,signed_word=word,permutation=permutation(word),
              homfly_terms=[[v,z,c] for (v,z),c in sorted(P.items())],
              jones_terms=sorted(J.items()),
              planar_direct_smoothing_comparisons=sum(6**i for i in range(5))),indent=2))

if __name__=='__main__': main()
