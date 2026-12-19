"""Small exact obstructions to proposed intermediate statements."""
from fractions import Fraction
from itertools import product
from local import inspect,member,sat_full,sat_split,construct_sat
from reserve import cores,rows,solve,verify


def opt(G,k,sets=None):
    R = rows(G,k,sets)
    return verify(*G[:2],R,solve(*G[:2],R))


def terminal_example(t,n):
    if n==3:
        # h=0, x=2, y=1. The core is two parallel copies.
        return 3,[(0,1)]*2+[(0,2),(1,2)],0,2,1
    # Every proper nonempty ideal is a prefix or a prefix plus x.
    return 5,[(0,1)]*3+[(1,2)]*2+[(2,3)]*3+[(1,4),(2,4)],0,4,3


def check(t):
    k = t//4+1
    for n in (3,5):
        G = terminal_example(t,n)
        D,tags = inspect(G,t)
        K,sets,M = list(cores(G))[0]
        assert opt(G,k)==opt(K,k,sets)==0
        assert sat_full(G,D,k) is not None
        assert sat_split(G,D,k,False) is not None
        print("Terminal example",t,n,"core",K[:2],"T,E",sets,"M",M)
    G = 3,[(0,1)]*2+[(0,2)]*(t-3)+[(1,2)],1,2,0
    D,tags = inspect(G,t)
    red = set(range(t))-{2}
    assert sat_full(G,D,k) is not None
    assert sat_split(G,D,k,False) is not None
    assert len(D)==2
    for I,c in D:
        assert 2 in c
        assert len(set(c)&red)>= (k-1 if I==1 else 1)
    assert construct_sat(G,D,k,red) is None
    print("Fixed allocation conflict",t,D)
    # Test the abstract reachability argument for every pair of arcs
    # that could form the one available blue resource in this example.
    for i in set(D[0][1])&set(D[1][1]):
        assert construct_sat(G,D,k,set(range(t))-{i}) is None


if __name__=="__main__":
    for t in (8,12,16,20):
        check(t)
