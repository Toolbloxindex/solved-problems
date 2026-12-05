"""Dotted-cobordism and five-box closure core from the SRRT3 independent review.

Source: redteam-r4-srrt3/REDTEAM.md, appendix, with the r=3 box sizes.
This core does not use YUI, campaign PDs or Stage 4 certificate data.
"""

from collections import defaultdict
from functools import cache

H = ((0,1),(2,3))
V = ((0,2),(1,3))

def partition(n, links):
    parents = list(range(n))
    def root(x):
        while parents[x] != x:
            x = parents[x]
        return x
    for a,b in links:
        parents[root(a)] = root(b)
    groups = defaultdict(list)
    for i in range(n):
        groups[root(i)].append(i)
    return list(groups.values())

def endpoints(obj):
    return [next(i for i, arc in enumerate(obj[0]) if p in arc) for p in range(4)]

def size(obj):
    return 2+obj[1]

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def mask(indices):
    return sum(1 << i for i in indices)

@cache
def boundary(src, dst):
    return tuple(mask(g) for g in partition(size(src)+size(dst),
        [(a,size(src)+b) for a,b in zip(endpoints(src),endpoints(dst))]))

def gather(surfaces, links, appearances):
    owner = {p:i for i,(m,_,_) in enumerate(surfaces) for p in bits(m)}
    seams = [(owner[a],owner[b],cost) for a,b,cost in links]
    groups = partition(len(surfaces), [(a,b) for a,b,_ in seams])
    output = []
    for group in groups:
        chi = sum(surfaces[i][1] for i in group)
        chi -= sum(cost for a,b,cost in seams if a in group)
        dots = sum(surfaces[i][2] for i in group)
        new_pieces = 0
        for i in group:
            for piece in bits(surfaces[i][0]):
                new_pieces |= appearances.get(piece,0)
        output.append((new_pieces,chi,dots))
    return output

def reduce_surface(src,dst,surfaces):
    bd = boundary(src,dst)
    out = {0:1}
    for pieces,chi,dots in surfaces:
        circles = [i for i,b in enumerate(bd) if pieces & b]
        assert all(pieces & bd[i] == bd[i] for i in circles)
        delta = 2-len(circles)-chi
        assert delta>=0 and delta%2==0, (src,dst,surfaces)
        genus = delta//2
        if genus+dots > 1:
            return {}
        full = mask(circles)
        local = ({full: 2**genus} if genus+dots else
                 {full ^ (1<<i):1 for i in circles})
        out = {a|b:x*y for a,x in out.items() for b,y in local.items()}
    return out

@cache
def disks(src,dst,dots):
    return tuple((m,1,(dots>>i)&1) for i,m in enumerate(boundary(src,dst)))

@cache
def temporal(src, mid, dst, a, b):
    ns,nm,nt = map(size,(src,mid,dst))
    surfaces = list(disks(src,mid,a)) + [(m << (ns+nm),c,d) for m,c,d in disks(mid,dst,b)]
    links = [(ns+i,ns+nm+i,int(i<2)) for i in range(nm)]
    app = {i:1<<i for i in range(ns)}
    app.update({ns+2*nm+i:1<<(ns+i) for i in range(nt)})
    return reduce_surface(src,dst,gather(surfaces,links,app))

@cache
def stacked(top,bottom):
    t,b = endpoints(top),endpoints(bottom)
    cut = size(top)
    groups = partition(cut+size(bottom), [(t[i+2],cut+b[i]) for i in range(2)])
    ends = [t[0],t[1],cut+b[2],cut+b[3]]
    groups.sort(key=lambda g: min([i for i,x in enumerate(ends) if x in g]+[4]))
    arcs = tuple(tuple(i for i,x in enumerate(ends) if x in g) for g in groups[:2])
    return (arcs,len(groups)-2),groups

@cache
def horizontal(st, sb, tt, tb, a,b):
    src, gs = stacked(st,sb)
    dst, gt = stacked(tt,tb)
    ns, nt, ms, mt = map(size,(st,tt,sb,tb))
    surfaces = list(disks(st,tt,a)) + [(m << (ns+nt),c,d) for m,c,d in disks(sb,tb,b)]
    se,be = map(endpoints,(st,sb))
    links = [(se[i+2],ns+nt+be[i],1) for i in range(2)]
    app = {(x if x<ns else x+nt):1<<i for i,g in enumerate(gs) for x in g}
    app.update({(x+ns if x<nt else x+ns+ms):1<<(size(src)+i) for i,g in enumerate(gt) for x in g})
    return reduce_surface(src,dst,gather(surfaces,links,app))

def accumulate(to, frm, scale=1):
    for k,v in frm.items():
        val = to.get(k,0) + v*scale
        if val:
            to[k] = val
        else:
            to.pop(k,None)

def composed(src,mid,dst,left,right):
    out = {}
    for a,x in left.items():
        for b,y in right.items():
            accumulate(out,temporal(src,mid,dst,a,b),x*y)
    return out

def stacked_map(st,sb,tt,tb,left,right):
    out = {}
    for a,x in left.items():
        for b,y in right.items():
            accumulate(out,horizontal(st,sb,tt,tb,a,b),x*y)
    return out

identity = {0:1}
def block(length, zero):
    # Terms are (matching with circle count, raw degree, quantum shift).
    one = V if zero == H else H
    crossing = ((zero,0),(one,0))
    cells = [(crossing[0],0,0),(crossing[1],1,-1)]
    diff = {(0,1):identity}
    rev = [{(1,0):identity}]
    pair = {}
    for count in range(1,length):
        old = cells
        cells = []
        expansion = {}
        for i,(obj,deg,shift) in enumerate(old):
            for bit in (0,1):
                joined,_ = stacked(obj,crossing[bit])
                assert joined[1] <= 1
                bare = (joined[0],0)
                expansion[i,bit] = []
                for dot in range(1+joined[1]):
                    j = len(cells)
                    cells.append((bare,deg+bit,shift-bit+(2*dot-1 if joined[1] else 0)))
                    expansion[i,bit].append((j,joined,dot))
        def convert(entries, transitions):
            result = {}
            for (i,j),m in entries.items():
                si,ti = old[i][0],old[j][0]
                for sb,tb,factor,local in transitions(old[i][1]):
                    for s,src,sd in expansion[i,sb]:
                        for t,dst,td in expansion[j,tb]:
                            value = stacked_map(si,crossing[sb],ti,crossing[tb],m,local)
                            if src[1]:
                                val = {1<<2 if sd else 0:1}
                                value = composed(cells[s][0],src,dst,val,value)
                            if dst[1]:
                                cycles = len(boundary(dst,cells[t][0]))
                                val = {1<<(cycles-1) if not td else 0:1}
                                value = composed(cells[s][0],dst,cells[t][0],value,val)
                            if value:
                                accumulate(result.setdefault((s,t),{}),value,factor)
            return {k:v for k,v in result.items() if v}
        def same(deg):
            return [(0,0,1,identity),(1,1,1,identity)]
        def forward(deg):
            return [(0,1,(-1)**deg,identity)]
        def reverse(deg):
            return [(1,0,(-1)**deg,identity)]
        def old_after_new(deg):
            return reverse(deg)
        def new_after_old(deg):
            return reverse(deg-1)
        cell_identity = {(i,i):identity for i in range(len(old))}
        new_diff = convert(diff,same)
        for key,m in convert(cell_identity,forward).items():
            accumulate(new_diff.setdefault(key,{}),m)
        new_rev = [convert(m,same) for m in rev] + [convert(cell_identity,reverse)]
        new_pair = {key:convert(m,same) for key,m in pair.items()}
        for i,m in enumerate(rev):
            new_pair[count,i] = convert(m,new_after_old)
            new_pair[i,count] = convert(m,old_after_new)

        # Remove every invertible scalar pivot. Track the full map on each
        # unreduced saddle product by the current retract, including cross terms.
        live = set(range(len(cells)))
        while True:
            pivot = next(((a,b,m[0]) for (a,b),m in new_diff.items()
                          if set(m)=={0} and cells[a][0]==cells[b][0]
                          and abs(m[0])==1),None)
            if pivot is None:
                break
            a,b,u = pivot
            live.difference_update((a,b))
            obj = cells[a][0]
            incoming = {i:m for (i,j),m in new_diff.items() if j==b and i in live and m}
            outgoing = {j:m for (i,j),m in new_diff.items() if i==a and j in live and m}
            def transfer(entries):
                result = {}
                def add(i,j,m):
                    si,ti = cells[i][0],cells[j][0]
                    sources = incoming if i==a else {i:identity} if i in live else {}
                    targets = outgoing if j==b else {j:identity} if j in live else {}
                    for s,left in sources.items():
                        v = m if i!=a else composed(cells[s][0],obj,ti,left,m)
                        for t,right in targets.items():
                            q = v if j!=b else composed(cells[s][0],obj,cells[t][0],v,right)
                            if q:
                                scale = (-u)**(int(i==a)+int(j==b))
                                accumulate(result.setdefault((s,t),{}),q,scale)
                for (i,j),m in entries.items():
                    add(i,j,m)
                return {k:v for k,v in result.items() if v}
            new_diff = transfer(new_diff)
            new_rev = [transfer(m) for m in new_rev]
            new_pair = {key:transfer(m) for key,m in new_pair.items()}
        indices = sorted(live)
        remap = {i:j for j,i in enumerate(indices)}
        def compact(m):
            return {(remap[i],remap[j]):v for (i,j),v in m.items()}
        cells = [cells[i] for i in indices]
        diff,rev,pair = compact(new_diff),[compact(m) for m in new_rev],{key:compact(m) for key,m in new_pair.items()}
        assert len(cells)==count+2, (count,zero,cells,diff)
    return cells,diff,rev,pair

# Boxes A B C D T, with endpoints TL TR BL BR in each box.
EXTERIOR = ((0,16),(1,4),(5,18),(19,8),(9,12),
            (13,17),(3,6),(7,10),(11,14),(15,2))

def diagram(n):
    twists = (4,-3,-4,3,2*n)
    if n>0:
        twists = tuple(-x for x in twists)
    exterior = dict(EXTERIOR + tuple((b,a) for a,b in EXTERIOR))
    at = exterior[0]
    walk, down = [], {}
    while True:
        box,end = divmod(at,4)
        number = abs(twists[box])
        downward = end<2
        col = end%2
        down[box,end] = downward
        levels = range(number) if downward else range(number-1,-1,-1)
        for level in levels:
            over = ((col if downward else 1-col)==int(twists[box]>0))
            walk.append((box,level,over))
            col ^= 1
        at = exterior[4*box+col+(2 if downward else 0)]
        if at==exterior[0]:
            break
    assert len(walk)==2*sum(map(abs,twists))
    assert len(down)==10 and len(set(walk))==len(walk)
    anti = [sum(b==box and v for (b,e),v in down.items())==1 for box in range(5)]
    zero = [V if t>0 else H for t in twists]
    negative = [z!=(H if opposite else V) for z,opposite in zip(zero,anti)]
    return twists,zero,negative,walk,down

@cache
def closure(matchings):
    arcs = [(4*b+a,4*b+c) for b,obj in enumerate(matchings) for a,c in obj]
    groups = partition(20,list(EXTERIOR)+arcs)
    lookup = {endpoint:i for i,g in enumerate(groups) for endpoint in g}
    return groups, tuple(lookup[a] for a,c in arcs)

@cache
def evaluate(src,dst,moves):
    # Match each arc to its surface component. Glue the time rectangles
    # of the fixed exterior matching, each of Euler characteristic one.
    raw = []
    for box,(s,t,m) in enumerate(zip(src,dst,moves)):
        for pieces,chi,dots in disks((s,0),(t,0),m):
            raw.append((pieces<<(4*box),chi,dots))
    links = []
    for i,j in EXTERIOR:
        b,e = divmod(i,4)
        c,f = divmod(j,4)
        links.append((4*b+endpoints((src[b],0))[e],4*c+endpoints((src[c],0))[f],1))
    sg,sa = closure(src)
    tg,ta = closure(dst)
    app = {}
    for box in range(5):
        for a in range(2):
            app[4*box+a] = 1<<sa[2*box+a]
            app[4*box+a+2] = 1<<(len(sg)+ta[2*box+a])
    return tuple(gather(raw,links,app))

def apply_surface(src,dst,moves,inp):
    ns = len(closure(src)[0])
    out = {0:1}
    for pieces,chi,dots in evaluate(src,dst,moves):
        a,b = pieces & ((1<<ns)-1), pieces>>ns
        genus = (2-pieces.bit_count()-chi)//2
        assert genus>=0 and 2-2*genus-pieces.bit_count()==chi
        power = dots+genus+(a & inp).bit_count()
        if power>1:
            return {}
        factor = 2**genus
        options = {b:factor} if power else {b ^ (1<<k):factor for k in bits(b)}
        out = {u|v:x*y for u,x in out.items() for v,y in options.items()}
    return out

