from itertools import permutations
def group():
    for a,b,c,d in __import__('itertools').product(range(2),repeat=4):
        for switch in range(2):
            def convert(s):
                x,y,u,v,w=map(int,s)
                if switch:x,y=y,x
                def base(i):
                    if i<4:return (i ^ (2*d)) ^ (a if i<2 else b)
                    return i^c
                if c:u,v=v,u
                if d and w<2:w^=1
                return ''.join(map(str,[base(x),base(y),u,v,w]))
            yield convert
if __name__=='__main__':
    import sys
    L=[frozenset(l.split()) for l in open(sys.argv[1])]
    assert len(L)==4096
    seen=set()
    for f in group():
        for F in L[:512]:seen.add(frozenset(map(f,F)))
    print("Six row local leaves",len(L),"representatives",512,"unmatched",len(set(L)-seen))
    assert set(L)<=seen
