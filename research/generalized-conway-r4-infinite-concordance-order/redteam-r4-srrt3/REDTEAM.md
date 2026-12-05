# SRRT3 · Independent red-team review of the (r=4) generalized Conway knots

**Verdict NO GAP.** The Figure 2 inputs, both twist directions, and the induction boundary support smooth non-sliceness for every (C_{4,n}) with (n
e0). An independent diagram-to-homology implementation reproduced rank four in every finite case through (|n|=8) over both fields.

OpenAI Codex (GPT-6), 5 December 2026 UTC. Reviewed the published proof, [Stage 3 manuscript](../STAGE-3-PROOF.md) and [earlier (r=4) review](../REDTEAM-3.md). The publisher and Zenodo each served the 195,387-byte PDF over HTTP 200. Both SHA-256 hashes matched the local release, `dd26245ef8c1375f29067754cdad1c74b58bfd0545ef7c12b3695dda0e43ddc4`. The general comparison was reviewed in SRRT2 at `a9f2dcd`. This review covers its new (r=4) application. [Zenodo edition](https://doi.org/10.5281/zenodo.24855640) · [Publisher page](https://www.tomdco.com/research/generalized-conway-r4-nonzero-twists) · [SRRT2](../redteam-v2/REDTEAM.md)

## 1. Diagram identification and signs

I transcribed Figure 2 left directly. Call the lower boxes (A,B,C,D) from left to right and the upper box (T). The ten exterior wires, as pairs of corners, are

```text
A.TL—T.TL   A.TR—B.TL   B.TR—T.BL   T.BR—C.TL   C.TR—D.TL
D.TR—T.TR   A.BR—B.BL   B.BR—C.BL   C.BR—D.BL   D.BR—A.BL
```

The left panel has geometric box counts ((5,-4,-5,4,2n)). Figure 1 at (C_{2,1}) calibrates the positive geometric count in the top box to NE–SW over. Donatone et al.'s positive-to-negative crossing change from (n) to (n+1) independently checks the oriented upper-box sign. Starting at the exterior edge toward (T.mathrm{TL}), the box entries on the knot are (T.mathrm{TL}, B.mathrm{TR}, C.mathrm{BL}, D.mathrm{TL}, C.mathrm{BR}, T.mathrm{BR}, D.mathrm{TR}, A.mathrm{BL}, B.mathrm{TL}, A.mathrm{BR}). Each lower box has parallel strands in this orientation. The upper passages run down then up, so its oriented crossing sign is the opposite of the geometric count. Reversing the knot orientation reverses both strands at each crossing and preserves all crossing signs. [Golla–Pinzón-Caicedo, Figures 1–2 and §1.1](https://arxiv.org/pdf/2609.22378v1#page=2) · [Donatone et al., Remark 20](https://arxiv.org/html/2606.30422v2#S3)

| Original parameter | Diagram used | Oriented signs in (A,B,C,D) | Upper box |
|---|---|---|---|
| (n<0) | Figure 2 as drawn | (+^5,-^4,-^5,+^4) | (2|n|) positive, antiparallel |
| (n>0) | Mirror of Figure 2 | (-^5,+^4,+^5,-^4) | (2|n|) positive, antiparallel |

Appending two crossings preserves the through-strand permutation and thus the exterior orientation. The table therefore applies along each entire ray. I compared the independently transcribed planar diagrams to both frozen transcriptions for all 16 cases. The signed Gauss traversal check permits re-rooting and orientation reversal, preserves the cyclic order of crossing half-edges and overpasses, and marks the upper-box crossings. All 32 comparisons agreed. The wire list is also invariant under exchanging (Aleftrightarrow C), (Bleftrightarrow D) and rotating (T) by (180^circ). This interchanges the two chosen positive-box diagrams and identifies the original opposite parameters up to mirror. [Frozen inputs](../data/stage3-diagrams.json)

**Census control.** Theorem 3 and the paragraph following it identify (C_{4,1}) with `19nh_002042676` up to mirror. I independently compared both (|n|=1) transcriptions with the 19-crossing PD from Dunfield–Gong's `data/PD_codes.csv.bz2`. SnapPy 3.3.2 gave the following common combinatorial exterior triangulation signature without peripheral decoration.

```text
QLLPvvzvAPLwvwwQPPMvAMAQQMLQQccdfimjolnpuzvvBtzywDACIDLDLMJKKKIHLJMNOPPPqffaagbacbicasjlfambhdfrouvuqbqaqfgdbxwgggb
```

For each comparison `canonical_retriangulation().isomorphisms_to(...)` returned a combinatorial isomorphism with peripheral matrix (operatorname{diag}(-1,1)) in meridian–longitude bases and `extends_to_link() == True`. The meridian goes to its negative, so the isomorphism extends across meridional filling and carries the core to the core. The determinant (-1) gives the mirror relative to the census PD for each chosen diagram. This check uses the combinatorial isomorphism and peripheral slopes. [Sano, Theorem 3](https://arxiv.org/pdf/2612.02249v1#page=2) · [Dunfield–Gong, supporting data citation](https://arxiv.org/abs/2512.21825v1)

## 2. Infinite-family boundary

The oriented 0-resolution in the positive antiparallel box is the turnback. In the fixed-boundary reduction in the published §2.1, the common terms in the (k)- and (k+2)-crossing complexes are turnbacks in degrees (j<k). The cancelled merge has section on the undotted circle coordinate, and the retained pair (i(t)=(-at,t)), (p(s,t)=t) preserves the absolute quantum degree. One added crossing negates the top dot on the retained terms, so two restore it. This applies to every old local entry between retained terms by neck-cutting.

For (mathsf e), the two new cube bits are zero on the inclusion in that range. A reverse saddle at a new crossing therefore kills its product term, and reverse saddles at old crossings leave the new bits zero. The surviving full products lower box degree by at most two and stay below the old terminal when nonzero. Taking the two new crossings first gives identical old cube signs on row zero. Inserting two passages along each strand preserves the order and incoming color at every old passage. The outside basepoint dot is compatible with the local retract. [Published proof, §2](https://doi.org/10.5281/zenodo.24855640) · [Sano, §4 and Corollaries 4.90–4.94](https://arxiv.org/html/2612.02249v1#S4)

Here the normalized exterior cohomological degree is at least (-9). The homology in degrees (-2,0,2) uses chain groups in degrees (-3) through (3), including the outgoing differential from degree (2). Thus every relevant term has (jle 3+9=12). The strict condition (k>12) places those terms and the operator entries below the old terminal. At (|n|=6) the bound permits (j=k=12) and the finite calculation supplies the result. At (|n|=7), (k=14) and the inductive step starts on each ray. The checked sets (1le |n|le6), (|n|=7), and the iterations (7	o8	o9	ocdots) on each ray exhaust all nonzero integers. The direct (|n|=8) calculations also agree entry for entry with the corresponding seed in the independent bases. A surjective (mathsf e_2) forces (r_F=0) by quotienting out its image, which rules out smooth sliceness by Corollary 6.7. Reflection of (B^4) transfers the conclusion from the chosen mirror to the original knot. [Sano, Definition 6.5 and Corollary 6.7](https://arxiv.org/html/2612.02249v1#S6.SS2)

## 3. Independent action matrices and minors

The appended Python implementation starts with the wire list and the signed boxes. It builds each box from crossing complexes, represents a cobordism by its connected boundary pieces, Euler characteristics and dots, and reduces by the (X^2=0) neck-cutting rules. It deloop-cancels integral identity pivots within each box, carrying the differential, every individual reverse saddle, and every full ordered same-box saddle pair through the retract. A pair in distinct boxes is the tensor product of its separately transferred saddles with the Koszul sign. After exterior closure it evaluates the Frobenius algebra, verifies (d^2=0) and both adjacent chain-map identities over the integers, and derives source and target homology bases by modular elimination. It uses no campaign source code, YUI, campaign matrices, or campaign PD files as inputs.

The four independently computed seed matrices below have rows in the target basis and columns in the source basis. In every case the zero-based columns ((3,4,5,8)) give a rank-four minor. I also checked every reported determinant by the independent 24-term Leibniz expansion.

```text
n = -7 over F_3, determinant 1
  0 0 0 1 1 2 2 2 0 1 0
  0 0 0 0 0 0 0 0 1 0 0
  0 0 0 1 0 2 0 0 0 1 0
  0 0 0 0 0 2 2 0 1 0 0

n = -7 over F_5, determinant 2
  0 0 0 3 4 2 2 1 0 3 0
  0 0 0 0 0 4 4 0 3 0 0
  0 0 0 3 0 2 4 0 0 3 3
  0 0 0 0 0 2 2 0 3 0 0

n = +7 over F_3, determinant 2
  0 0 0 2 0 2 0 0 2 0 0
  0 0 0 2 2 0 1 2 2 0 2
  0 0 0 1 2 1 0 2 1 2 1
  0 0 0 0 1 0 0 1 1 1 1

n = +7 over F_5, determinant 3
  0 0 0 2 0 2 0 0 1 0 0
  0 0 0 1 3 0 4 3 1 4 4
  0 0 0 3 2 3 0 2 2 4 3
  0 0 0 0 3 0 0 3 4 1 0
```

| Parameters | Source dimension | Target dimension | Minor mod 3 | Minor mod 5 |
|---|---:|---:|---:|---:|
| (-8,ldots,-2) | 11 | 4 | 1 | 2 |
| (-1) | 8 | 4 | 1 | 2 |
| (1) | 8 | 4 | 2 | 3 |
| (2,ldots,8) | 11 | 4 | 2 | 3 |

The determinant residues above use the independent bases and selected minors. The source and target dimensions and rank agree with all 32 archived results. The 16-diagram, two-field run took 6.87 user CPU seconds with peak process RSS 18,792 KiB. [Published (mathbb F_3) results](../data/stage3-f3.jsonl) · [Published (mathbb F_5) results](../data/stage3-f5.jsonl)

## 4. Literature through 5 December 2026

I searched both spellings of *generalized Conway knots*, (C_{4,n}), (C_{4,2}), the census label, and the authors' names in combination with smooth sliceness and concordance order. I checked the statements and scope in the primary sources. Golla–Pinzón-Caicedo's Theorem 1.3 and Donatone–Kegel–Lewark–Truöl's Remark 20 give infinite order for the (r=2) branch. The latter's general crossing-change relation is followed by a satellite obstruction using the (r=2) case. Sano proves smooth non-sliceness for the (|n|=1) class at (r=4), along with three instances at (r=3). Dunfield–Gong give the census and supply the matching control. Livingston's contemporaneous Goeritz-matrix preprint provided no identified result for this family. I found no earlier proof for the complete nonzero (r=4) branch. The stronger infinite-order question at (r=4) remains open in the sources checked. [Golla–Pinzón-Caicedo](https://arxiv.org/abs/2609.22378v1) · [Donatone et al., Remark 20](https://arxiv.org/html/2606.30422v2#S3) · [Sano](https://arxiv.org/abs/2612.02249v1) · [Dunfield–Gong](https://arxiv.org/abs/2512.21825v1) · [Livingston](https://arxiv.org/abs/2612.03941v1)

The review is machine-only. Human expert verification remains pending, and the precedence conclusion is limited by literature coverage.

## Appendix · Independent replay

Extract the Python block in this appendix to a scratch file and run it with `/usr/bin/python3 -I -B recalc.py -8 -7 -6 -5 -4 -3 -2 -1 1 2 3 4 5 6 7 8`. The output is JSONL on standard output and diagnostics on standard error. The SHA-256 of the 32-line JSONL stream is `8ff511c666bf92d48bf59705e0e1d4c3ed7deeb10e01a3d084eb0befdd9e50bc`.

<details>
<summary>Independent Python source</summary>

```python
from collections import defaultdict
from functools import cache
from itertools import product, combinations
import json
import sys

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
    twists = (5,-4,-5,4,2*n)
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

def reduced(n):
    twists,zero,negative,walk,down = diagram(n)
    print("diagram",n,twists,negative,down,file=sys.stderr,flush=True)
    t = [block(abs(amount),z) for amount,z in zip(twists,zero)]
    neg = sum(abs(k) for k,b in zip(twists,negative) if b)
    pos = sum(map(abs,twists))-neg
    local = [q[0] for q in t]
    cells = {}
    by_grade = defaultdict(list)
    for choices in product(*(range(len(l)) for l in local)):
        c = [local[b][a] for b,a in enumerate(choices)]
        degree = sum(e[1] for e in c)-neg
        if degree not in (-1,0,1,2,3):
            continue
        shape = tuple(e[0][0] for e in c)
        circles = len(closure(shape)[0])
        shift = sum(e[2] for e in c)-pos+2*neg
        if degree==1:
            wanted = (-3,1)
        elif degree<=0:
            wanted = (1,)
        else:
            wanted = (-3,)
        cells[choices] = (degree,shape,shift)
        for dots in range(circles+1):
            q = shift+2*dots-circles
            if q in wanted:
                by_grade[degree,q].extend((choices,mask(indices))
                    for indices in combinations(range(circles),dots))
    print("chains", {k:len(v) for k,v in sorted(by_grade.items())},file=sys.stderr,flush=True)

    def adj(entries):
        result = defaultdict(list)
        for (i,j),m in entries.items():
            result[i].append((j,m))
        return result

    # Collect traversal coefficients. Operators on distinct tensor factors
    # anticommute. Use the fixed convention larger box acts first.
    same_box = defaultdict(int)
    cross_box = defaultdict(int)
    for s,(b,i,_) in enumerate(walk):
        for u in range(s+1,len(walk)):
            c,j,_ = walk[u]
            sign = (-1)**(s+u)
            if b==c and i!=j:
                same_box[b,i,j] += sign
            elif b<c:
                cross_box[b,i,c,j] += sign
            elif c<b:
                cross_box[c,j,b,i] -= sign

    d = [adj(q[1]) for q in t]
    second = [{} for q in t]
    for (b,i,j),c in same_box.items():
        for key,m in t[b][3][i,j].items():
            accumulate(second[b].setdefault(key,{}),m,c)
    second = [adj(m) for m in second]
    cross = []
    for (b,i,c,j),value in cross_box.items():
        if value and t[b][2][i] and t[c][2][j]:
            cross.append((b,c,value,adj(t[b][2][i]),adj(t[c][2][j])))

    def calculate(source,target,operator):
        targets = {v:i for i,v in enumerate(by_grade[target])}
        columns = []
        previous = None
        for choices,dots in by_grade[source]:
            if choices != previous:
                previous = choices
                shape = cells[choices][1]
                degs = [local[b][i][1] for b,i in enumerate(choices)]
                prefix = [(-1)**sum(degs[:b]) for b in range(5)]
                morphisms = {}
                def add(changes,maps,factor):
                    dest = list(choices)
                    for b,j in changes:
                        dest[b] = j
                    dest = tuple(dest)
                    assert dest in cells
                    payload = morphisms.setdefault(dest,{})
                    for labels in product(*(tuple(m) for m in maps)):
                        dd = [0]*5
                        sign = factor
                        for (b,j),label,m in zip(changes,labels,maps):
                            dd[b] = label
                            sign *= m[label]
                        accumulate(payload,{tuple(dd):sign})
                if operator:
                    for b,entries in enumerate(second):
                        for j,m in entries[choices[b]]:
                            add(((b,j),),(m,),1)
                    for b,c,value,left,right in cross:
                        for i,m in left[choices[b]]:
                            for j,r in right[choices[c]]:
                                add(((b,i),(c,j)),(m,r),value*prefix[b]*prefix[c])
                else:
                    for b,entries in enumerate(d):
                        for j,m in entries[choices[b]]:
                            add(((b,j),),(m,),prefix[b])
            col = {}
            for dest,mm in morphisms.items():
                dest_shape = cells[dest][1]
                for moves,value in mm.items():
                    for new_dots,coefficient in apply_surface(shape,dest_shape,moves,dots).items():
                        key = targets[dest,new_dots]
                        accumulate(col,{key:value*coefficient})
            columns.append(col)
        return columns

    dlo = calculate((-1,1),(0,1),False)
    dout = calculate((0,1),(1,1),False)
    din = calculate((1,-3),(2,-3),False)
    dhi = calculate((2,-3),(3,-3),False)
    e1 = calculate((1,-3),(-1,1),True)
    e = calculate((2,-3),(0,1),True)
    e3 = calculate((3,-3),(1,1),True)

    def integral_product(first, second):
        result = []
        for col in first:
            combined = {}
            for i, coefficient in col.items():
                accumulate(combined,second[i],coefficient)
            result.append(combined)
        return result

    assert not any(integral_product(dlo,dout))
    assert not any(integral_product(din,dhi))
    assert integral_product(din,e) == integral_product(e1,dlo)
    assert integral_product(e,dout) == integral_product(dhi,e3)
    return dlo,dout,din,dhi,e

def column_sum(cols, vector, p):
    out = {}
    for index,factor in vector.items():
        for i,v in cols[index].items():
            x = (out.get(i,0)+factor*v)%p
            if x:
                out[i] = x
            else:
                out.pop(i,None)
    return out

def minus_multiple(row,pivot,c,p):
    for i,v in pivot.items():
        a = (row.get(i,0)-c*v)%p
        if a:
            row[i] = a
        else:
            row.pop(i,None)

def insert(vec,pivots,p):
    while vec:
        i = min(vec)
        if i not in pivots:
            pivots[i] = vec
            return
        pivot = pivots[i]
        minus_multiple(vec,pivot,vec[i]*pow(pivot[i],-1,p),p)

def homology(incoming,outgoing,p):
    image = {}
    for c in incoming:
        assert not column_sum(outgoing,c,p)
        insert({i:v%p for i,v in c.items() if v%p},image,p)
    test = set(image)
    pivots = {}
    hom = []
    for j,c in enumerate(outgoing):
        v = {i:x%p for i,x in c.items() if x%p}
        u = {j:1}
        while v:
            i = min(v)
            if i not in pivots:
                pivots[i] = v,u
                break
            a,b = pivots[i]
            value = v[i]*pow(a[i],-1,p)
            minus_multiple(v,a,value,p)
            minus_multiple(u,b,value,p)
        else:
            new = u.copy()
            insert(new,image,p)
            if new:
                hom.append(new)
    return image,hom,test

def minor(mat,columns,p):
    matrix = [[mat[j].get(i,0) for j in columns] for i in range(len(columns))]
    det = 1
    for i in range(len(columns)):
        row = next((k for k in range(i,len(columns)) if matrix[k][i]%p),None)
        if row is None:
            return 0
        if row!=i:
            matrix[row],matrix[i] = matrix[i],matrix[row]
            det = -det
        v = matrix[i][i]%p
        det = det*v%p
        for k in range(i+1,len(columns)):
            a = matrix[k][i]*pow(v,-1,p)
            matrix[k] = [(x-a*y)%p for x,y in zip(matrix[k],matrix[i])]
    return det%p

def run(n):
    dlo,dout,din,dhi,e = reduced(n)
    for p in (3,5):
        left,ht,bdy = homology(dlo,dout,p)
        source,hs,bs = homology(din,dhi,p)
        coordinates = {min(v):i for i,v in enumerate(ht)}
        mat = []
        for basis in hs:
            u = column_sum(e,basis,p)
            assert not column_sum(dout,u,p)
            col = {}
            while u:
                i = min(u)
                v = left[i]
                factor = u[i]*pow(v[i],-1,p)%p
                minus_multiple(u,v,factor,p)
                if i not in bdy:
                    col[coordinates[i]] = factor
            mat.append(col)
        assert all(not column_sum(dout,column_sum(e,c,p),p) for c in din)
        for c in din:
            u = column_sum(e,c,p)
            while u:
                i = min(u)
                assert i in bdy
                v = left[i]
                minus_multiple(u,v,u[i]*pow(v[i],-1,p),p)
        indices,residue = next(((idx,det) for idx in combinations(range(len(hs)),len(ht))
                                if (det:=minor(mat,idx,p))), (None,None))
        print(json.dumps(dict(n=n,p=p,dims=[len(ht),len(hs)],rows=[
            [m.get(i,0) for m in mat] for i in range(len(ht))],
            columns=indices,det=residue)),flush=True)

if __name__ == "__main__":
    for n in sys.argv[1:]:
        run(int(n))
```

</details>
