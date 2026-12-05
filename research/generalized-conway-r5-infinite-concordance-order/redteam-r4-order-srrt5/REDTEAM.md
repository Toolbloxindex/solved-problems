# SRRT5 · Independent second review of the r = 4 infinite-order proof

**NO GAP. Confidence high in the theorem and corollary, and moderate in literature completeness.** The most delicate step is the degree-3 action transfer at the first admissible old box length, $k=14$. The outgoing differential uses chain degree 4, whose largest possible local index is 13. The support induction starts at the old length $k=22$, where its windows meet between degrees 11 and 12.

OpenAI Codex (GPT-6), 5 December 2026 UTC. This review takes the connected-sum obstruction and the diagram identification from SRRT4 and SRRT3. The publisher and Zenodo each served the 169,853-byte PDF with SHA-256 `83c8afc1538bf61ef908e427626f465c7b763f10132dc70e0a6c12af2ab12fa3`, matching the release receipt. DataCite lists the title and issue date as 5 December 2026. [Published PDF](https://www.tomdco.com/research/generalized-conway-r4-infinite-concordance-order.pdf) · [Zenodo edition](https://doi.org/10.5281/zenodo.24857849) · [SRRT4](../redteam-r3-order-srrt4/REDTEAM.md) · [SRRT3](../redteam-r4-srrt3/REDTEAM.md)

## 1. Jordan blocks and finite cases

I recomputed all 24 signed cases $1\le \lvert n\rvert\le 12$ using the signed lengths and exterior wires from the Figure 2 trace. For $n=\pm 1,\pm 2,\pm 3$, my code builds the complete raw binary resolution cube of **each** of the five boxes, including all raw forward edges, reverse edges and same-box reverse-saddle pairs. For $n=\pm 1$, the resolutions thus factor as $32\cdot 16\cdot 32\cdot 16\cdot 4=2^{20}$. The solver works on the five factors, cancels after building the full local cubes and then takes their planar closure. It avoids materializing a matrix of the closed $2^{20}$-vertex cube. For $\lvert n\rvert\ge 4$, the four lower cubes are still built in full. The upper cube uses the incremental crossing contraction from SRRT3. In both paths, an entire same-box pair is transferred through a single retract, and products across distinct boxes use the tensor sign. I reused the credited low-level SRRT3 dotted-surface arithmetic and closure evaluator. The raw cube builder, pivot schedule, assembled operator, homology basis calculation and archive comparison are in the appendix. [SRRT3 source](../redteam-r4-srrt3/REDTEAM.md#appendix--independent-replay)

In all cases the reduced matrices satisfy $d^2=0$ and $dE=Ed$. I took explicit cycles modulo boundaries and applied $E,E^2,E^3$ to their representatives. The induced $E^3$ was zero throughout. Every bigraded dimension and both nontrivial ranks match the Stage 5 archive on the negative ray and its graded dual on the positive ray. I reconstructed the interval decomposition by descending top degree and subtracting the contributions of each located interval from the remaining ranks. The published certificate hashes and verifier also reproduce exactly. [Archived ranks](../data/stage5-tangle.jsonl) · [Certificate replay](../release-5/REPLAY.md)

Here $m=\lvert n\rvert$. The table gives the computed block counts in the entire finite range. A length-three block is a graded shift of the free rank-one module over $\mathbb F_3[E]/(E^3)$.

| Signed twists | Diagonal | Dimension | Length 1 | Length 2 | Length 3 |
| --- | ---: | ---: | ---: | ---: | ---: |
| $-m$ | $-2$ | $112m$ | $8m$ | $10m$ | $28m$ |
| $\pm m$ | $0$ | $112m+1$ | $8m$ | $10m-1$ | $28m+1$ |
| $+m$ | $+2$ | $112m$ | $8m$ | $10m$ | $28m$ |

On the negative ray every short block on diagonal zero has centre at least 1, with equality in all finite cases. At the action seed $n=-7$, dimensions on $(-2,0)$ are $(784,785)$. At the support seed $n=-11$ they are $(1232,1233)$, and at $n=-12$ they are $(1344,1345)$. At $n=-11$ the triples $(\dim,\operatorname{rk}E,\operatorname{rk}E^2)$ in diagonal-zero degrees $0,1,2,3$ are $(6,0,0),(10,2,0),(18,6,0),(26,9,2)$. In particular there is one singleton of centre 1. The transfer preserves its multiplicity using sources at most 3. The short-block condition continues along the whole negative ray. At the support seed, the two nonzero groups in degree 0 have dimensions 54 and 6. The low support window preserves both, so both diagonals continue to occur.

The hypothesis needed by published §2.1 concerns short blocks **on** diagonal zero. There are also short blocks off that diagonal. The diagrams with positive parameters have diagonal-zero short blocks with negative centres, including the raw $n=+1$ case whose centres are $-7,-5,-3,-1$. Reflection complements the resolution bits and dualizes the saddle maps using the Frobenius trace. On the marked circle the annihilator of the dot ideal is the dot ideal, and it identifies with the quotient by multiplication by the dot with the compensating quantum shift. This gives the normalized grading reversal $(h,q)\mapsto(-h,-q)$. For the cube signs a complement changes an edge at crossing $c$ by $(-1)^c$ with zero-based order, which is removed by a vertex sign. Transposition reverses the order of the two reverse saddles, contributing a common sign by odd anticommutation. The mirror therefore reverses the centres and preserves the lengths. The diagram mirror pairing from SRRT3 works for every twist length, so the positive ray is handled by reflecting the entire connected sum, as stated in the paper. [Published §§2.1–2.3](https://www.tomdco.com/research/generalized-conway-r4-infinite-concordance-order.pdf) · [Sano, §4](https://arxiv.org/html/2612.02249v1#S4)

## 2. Transfer and the two cutoffs

Use $k=2\lvert n\rvert$ for the **old** positive antiparallel twist box, $j$ for local cochain degree, and $a\in [-9,9]$ for exterior normalized cochain degree. The lower boxes have 18 crossings, nine of each sign, so total degree is $a+j$.

- **Support, published §2.2.** A degree $s$ homology calculation needs chain degrees $s-1,s,s+1$. The largest possible local degree is $s+1+9$, which is at most $k-1$ for $s\le k-11$. The other comparison needs $j\ge 2$ in the larger diagram, which holds for all three chain degrees when $s-1-9\ge 2$, or $s\ge 12$. The shift from the old diagram to the new is $(2,-4)$, including the terminal and the map into it, and preserves $\delta=q+2h$. At $k=22$ the low window includes degree 11 and the high window starts at 12. At $k=20$, degrees 10 and 11 fall between the guaranteed windows, and $k=22$ is computed directly. The support induction therefore starts with $22\to 24$.
- **Action, published §2.2, the analogue of SRRT4's Lemma 5.** The block multiplicity depends on ranks with sources at $i$ and $i+2$. For lengths $l\le 2$ and centre $i-l+1\le 0$, $i\le 1$, so the maximum source is degree 3. Outputs and intermediate degrees only decrease. Taking the incoming and outgoing chain groups adds degree 4, so the maximum $j$ is 13. The transfer starts with $14\to 16$, and every smaller case is finite. At $k=12$ the proof makes no use of this comparison.
- **Whole saddle products.** With the inserted crossings first in cube order, the retained inclusions at all needed local degrees land in the double zero row. An old reverse saddle leaves both inserted bits unchanged, and any product using a new reverse saddle vanishes. For a surviving pair the two retractions each replace the top dot by its negative on the full turnback entry, restoring the entry after two steps. The shift in each old cube sign is zero on the double zero row, and each old traversal position shifts by an even number of passages. The basepoint lies in the exterior and its dot commutes with the maps. This intertwines the induced action in both successive applications that give $E^2$. $E^3=0$ supplies the last possible term in the multiplicity formula.

The recomputed low path ranks match on every finite transition from $14\to 16$ through $22\to 24$. The recomputed support dimensions also match in both claimed windows on every consecutive negative-ray pair in the finite cut. Together, the two propagations cover every larger old length. [Published §2.2](https://www.tomdco.com/research/generalized-conway-r4-infinite-concordance-order.pdf) · [SRRT4, operator window](../redteam-r3-order-srrt4/REDTEAM.md)

## 3. Literature through 5 December 2026

Golla and Pinzón-Caicedo already **conjectured** infinite order for this branch in Conjecture 1.4. Their Theorem 1.3 and the alternative argument of Donatone, Kegel, Lewark and Truöl, Remark 20 in v2, prove the $r=2$ case. Remark 20's crossing-change comparison is general, and its order obstruction evaluates an $r=2$ satellite. Sano, Theorem 3 and the paragraph following it, proves individual non-sliceness for $19nh_{002042676}=C_{4,1}$ up to mirror and cites the order statement as a conjecture. The earlier campaign releases address individual-copy non-sliceness for all nonzero twists at $r=4$, and infinite order for $r=3$. [Golla–Pinzón-Caicedo](https://arxiv.org/html/2609.22378v1#S1.SS1) · [Donatone et al.](https://arxiv.org/html/2606.30422v2#S3) · [Sano](https://arxiv.org/html/2612.02249v1#S1) · [Stage 3](https://doi.org/10.5281/zenodo.24855640) · [Stage 4](https://doi.org/10.5281/zenodo.24856509)

I checked arXiv version histories and searched for both spellings of generalized Conway with concordance order, the $C_{4,n}$ and $C_{4,1}$ notation, the census identifier, the authors' names and the Stage 5 DOI. The checked primary sources, including Livingston's contemporaneous preprint, yielded no earlier proof for this branch or named $r=4$ instance. Stage 5 is a public claim and computer-assisted proof of the whole fixed-$r=4$ branch. The search supports Tier B as a solution of that open family. This review gives machine verification and a bounded precedence check. [Livingston](https://arxiv.org/abs/2612.03941) · [Stage 5 DOI metadata](https://api.datacite.org/dois/10.5281/zenodo.24857849)

## Appendix · Replay

The three invocations below took 164 CPU seconds in total with peak RSS 54 MB. The JSONL columns are homological degree, quantum degree, homology dimension, rank of the action and rank of its square. The comparison checks the full paths, block counts and both finite stabilization windows.

```bash
campaign=/srv/lts-research/campaigns/slice-ribbon-targeted
scratch=/srv/lts-factory/.srrt5-replay
mkdir -p "$scratch"
awk '/^```python$/{p=1; next} /^```$/{if(p) exit} p' \
  "$campaign/redteam-r4-srrt3/REDTEAM.md" > "$scratch/srrt3_core.py"
awk '/^```python$/{++n; next} /^```$/{if(n==1) exit} n==1' \
  "$campaign/redteam-r4-order-srrt5/REDTEAM.md" > "$scratch/audit.py"
awk '/^```python$/{++n; next} /^```$/{if(n==2) exit} n==2' \
  "$campaign/redteam-r4-order-srrt5/REDTEAM.md" > "$scratch/compare.py"
nice -n 10 /usr/bin/python3 -I -B "$scratch/audit.py" -1 1 > "$scratch/raw.jsonl"
nice -n 10 /usr/bin/python3 -I -B "$scratch/audit.py" \
  -2 -3 -4 -5 -6 -7 -8 -9 -10 -11 -12 7 11 12 > "$scratch/finite.jsonl"
nice -n 10 /usr/bin/python3 -I -B "$scratch/audit.py" 2 3 4 5 6 8 9 10 > "$scratch/mirror.jsonl"
/usr/bin/python3 -I -B "$scratch/compare.py" "$campaign/data/stage5-tangle.jsonl" \
  "$scratch/raw.jsonl" "$scratch/finite.jsonl" "$scratch/mirror.jsonl"
```

| Replay output | SHA-256 |
| --- | --- |
| `raw.jsonl` | `acc68028fccd353e9fbdce10dc4d07a58172bb476f52457d254d2bcff7b4eda2` |
| `finite.jsonl` | `ce51a879897868ae9b42bb80419afd1f372ba1049aea70d62050b404c66356d9` |
| `mirror.jsonl` | `ebdcdaf09a06b241628cd7984cdf5f54043482dc9d257dd46155f595d3a441a4` |

<details>
<summary>Cube construction, action and homology</summary>

```python
"""SRRT5 exact computation. Argument is a list of signed twist parameters."""
from collections import defaultdict, Counter
from functools import cache
from itertools import combinations, product
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import srrt3_core as surface

F = 3
UNIT = {0: 1}


def add(dst, src, scale=1):
    for k, v in src.items():
        value = (dst.get(k, 0) + scale*v) % F
        if value:
            dst[k] = value
        else:
            dst.pop(k, None)


def compose(columns, vector):
    out = {}
    for i, v in vector.items():
        add(out, columns[i], v)
    return out


def raw_box(length, zero):
    """Enumerate all binary resolutions and edges before any cancellation."""
    crossing = ((zero, 0), (surface.V if zero == surface.H else surface.H, 0))

    @cache
    def shape(count, state):
        if count == 1:
            return crossing[state]
        return surface.stacked(shape(count-1, state >> 1), crossing[state & 1])[0]

    @cache
    def raw_saddle(count, s, t):
        if count == 1:
            return UNIT
        if s == t:
            loops = shape(count,s)[1]
            return {((a << 2) | (((1<<loops)-1 ^ a) << (2+loops))): 1
                    for a in range(1<<loops)}
        si, ti = s & 1, t & 1
        return surface.stacked_map(shape(count-1, s >> 1), crossing[si],
                                   shape(count-1, t >> 1), crossing[ti],
                                   raw_saddle(count-1, s >> 1, t >> 1), UNIT)

    cells = []
    resolution = {}
    for s in range(1 << length):
        obj = shape(length, s)
        bare = (obj[0], 0)
        loops = obj[1]
        resolution[s] = []
        for label in range(1 << loops):
            index = len(cells)
            weight = s.bit_count()
            cells.append((bare, weight, -weight + 2*label.bit_count() - loops))
            cup = {label << 2: 1}
            cap = {((1 << loops)-1 ^ label) << 2: 1}
            resolution[s].append((index, cup, cap))

    def entry(result, s, t, morphism, sign):
        src, dst = shape(length, s), shape(length, t)
        for i, cup, _ in resolution[s]:
            u = surface.composed(cells[i][0], src, dst, cup, morphism)
            if u:
                for j, _, cap in resolution[t]:
                    v = surface.composed(cells[i][0], dst, cells[j][0], u, cap)
                    add(result.setdefault((i, j), {}), v, sign)

    d = {}
    one = [dict() for _ in range(length)]
    two = {(a,b): {} for a in range(length) for b in range(a+1, length)}
    for s in resolution:
        for a in range(length):
            bit = 1 << (length-1-a)
            t = s ^ bit
            sign = (-1)**((s >> (length-a)).bit_count())
            saddle = raw_saddle(length, s, t)
            if s & bit:
                entry(one[a], s, t, saddle, sign)
                continue
            entry(d, s, t, saddle, sign)
        for a, b in two:
            ba, bb = (1 << (length-1-c) for c in (a,b))
            if s & ba and s & bb:
                t = s ^ bb
                u = t ^ ba
                sign = (-1)**((s >> (length-b)).bit_count() + (t >> (length-a)).bit_count())
                whole = surface.composed(shape(length,s), shape(length,t), shape(length,u),
                                         raw_saddle(length,s,t), raw_saddle(length,t,u))
                entry(two[a,b], s, u, whole, sign)

    live = set(range(len(cells)))
    while True:
        pivot = next(((i,j,m[0]) for (i,j),m in reversed(d.items()) if set(m)=={0}
                      and cells[i][0]==cells[j][0]), None)
        if pivot is None:
            break
        a, b, unit = pivot
        live.difference_update((a,b))
        incoming = [(i,m) for (i,j),m in d.items() if j==b and i in live]
        outgoing = [(j,m) for (i,j),m in d.items() if i==a and j in live]

        def retract(matrix):
            out = {}
            for (i,j),m in matrix.items():
                if not m or i==b or j==a:
                    continue
                sources = incoming if i==a else [(i,UNIT)]
                targets = outgoing if j==b else [(j,UNIT)]
                for s,c in sources:
                    first = surface.composed(cells[s][0], cells[i][0], cells[j][0], c,m) if i==a else m
                    for t,v in targets:
                        term = surface.composed(cells[s][0], cells[j][0], cells[t][0], first,v) if j==b else first
                        add(out.setdefault((s,t),{}), term, (-unit)**((i==a)+(j==b)))
            return {k:v for k,v in out.items() if v}

        d = retract(d)
        one = list(map(retract, one))
        two = {k:retract(v) for k,v in two.items()}

    order = sorted(live)
    index = {x:i for i,x in enumerate(order)}
    def renumber(matrix):
        return {(index[i],index[j]):m for (i,j),m in matrix.items() if m}
    return [cells[x] for x in order], renumber(d), list(map(renumber,one)), {
        (a,b): renumber(two[a,b]) if a<b else {k:{i:-c for i,c in v.items()}
                                            for k,v in renumber(two[b,a]).items()}
        for a in range(length) for b in range(length) if a!=b}


def diagram(n):
    twists = 5, -4, -5, 4, 2*n
    length = tuple(map(abs,twists))
    zero = [surface.V if t>0 else surface.H for t in twists]
    negatives = 9 + (length[-1] if n>0 else 0)
    # From the oriented Figure 2 wire trace with basepoint on A.TL--T.TL.
    passes = [(4,True),(1,True),(2,False),(3,True),(2,False),
              (4,False),(3,True),(0,False),(1,True),(0,False)]
    walk = [(b,i) for b,down in passes
            for i in (range(length[b]) if down else reversed(range(length[b])))]
    assert len(walk)==2*sum(length) and len(Counter(walk))==sum(length)
    return length, zero, negatives, walk


def assemble(n):
    length, zero, negatives, walk = diagram(n)
    local = [(raw_box if k<=6 else surface.block)(k,z) for k,z in zip(length,zero)]
    # For long upper boxes only, surface.block is the SRRT3 incremental raw
    # crossing contraction. The +/-1 calculations use raw_box in all five boxes.
    d_moves, e_moves = defaultdict(list), defaultdict(list)
    for b, (_,matrix,_,_) in enumerate(local):
        for (i,j),m in matrix.items():
            d_moves[b,i].append((j,m))
    traversal = Counter()
    for s,t in combinations(range(len(walk)),2):
        a,b = walk[s],walk[t]
        if a!=b:
            traversal[min(a,b),max(a,b)] += (-1)**(s+t) * (1 if a<b else -1)
    for ((b,a),(c,z)),weight in traversal.items():
        if not weight % 3:
            continue
        if b==c:
            for (i,j),m in local[b][3][a,z].items():
                e_moves[b,i].append((j,None,None,m,weight))
        else:
            right = defaultdict(list)
            for (i,j),m in local[c][2][z].items():
                if m:
                    right[i].append((j,m))
            for (i,j),m in local[b][2][a].items():
                if m and right:
                    e_moves[b,i].append((j,c,right,m,weight))

    info = {}
    graded = defaultdict(dict)
    for state in product(*(range(len(box[0])) for box in local)):
        terms = [box[0][i] for box,i in zip(local,state)]
        degrees = [t[1] for t in terms]
        h = sum(degrees) - negatives
        shapes = tuple(t[0][0] for t in terms)
        circles, _ = surface.closure(shapes)
        base = next(j for j,points in enumerate(circles) if 0 in points)
        q0 = sum(t[2] for t in terms) - sum(length) + 3*negatives + 1-len(circles)
        info[state] = shapes, base, tuple((-1)**sum(degrees[:b]) for b in range(5))
        for labels in range(1 << len(circles)):
            if not (labels>>base)&1:
                group = graded[h, q0+2*labels.bit_count()]
                group[state,labels] = len(group)

    def maps(state, operator):
        shape, _, signs = info[state]
        moves = []
        for b,i in enumerate(state):
            if operator:
                for j,c,right,m,weight in e_moves[b,i]:
                    if c is None:
                        moves.append((((b,j,m),),weight))
                    else:
                        for k,v in right[state[c]]:
                            moves.append((((b,j,m),(c,k,v)),weight*signs[b]*signs[c]))
            else:
                for j,m in d_moves[b,i]:
                    moves.append((((b,j,m),),signs[b]))
        out = defaultdict(dict)
        for changes, sign in moves:
            target = list(state)
            for b,i,_ in changes:
                target[b] = i
            for terms in product(*(m.items() for _,_,m in changes)):
                dots = [0]*5
                coefficient = sign
                for (b,_,_), (labels,v) in zip(changes,terms):
                    dots[b] = labels
                    coefficient *= v
                add(out[tuple(target)], {tuple(dots): coefficient})
        return out

    def matrices(operator):
        result = {}
        for (h,q),group in graded.items():
            dst = graded.get((h-2,q+4) if operator else (h+1,q), {})
            columns = []
            prior = None
            for state,labels in group:
                if state!=prior:
                    entries = maps(state,operator)
                    shape = info[state][0]
                    prior = state
                column = {}
                for target,operations in entries.items():
                    target_shape, base, _ = info[target]
                    for dots,c in operations.items():
                        for output,v in surface.apply_surface(shape,target_shape,dots,labels).items():
                            if not (output>>base)&1:
                                add(column,{dst[target,output]:v},c)
                columns.append(column)
            result[h,q] = columns
        return result

    return graded, matrices(False), matrices(True)


def reduce(v, pivots):
    while v:
        i = min(v)
        if i not in pivots:
            return
        w = pivots[i]
        add(v,w,-v[i]*w[i])


def insert(v,pivots):
    reduce(v,pivots)
    if v:
        pivots[min(v)] = v


def find_cycles(columns):
    forward, lifts, cycles = {}, {}, []
    for i,column in enumerate(columns):
        v, lift = dict(column), {i:1}
        while v and (j:=min(v)) in forward:
            w = forward[j]
            scalar = -v[j]*w[j]
            add(v,w,scalar)
            add(lift,lifts[j],scalar)
        if v:
            j = min(v)
            forward[j],lifts[j] = v,lift
        else:
            cycles.append(lift)
    return cycles


def calculate(n):
    grades,d,e = assemble(n)
    boundaries, homology = {}, {}
    for h,q in sorted(grades):
        out = d[h,q]
        outgoing = d.get((h+1,q),[])
        ep = e.get((h+1,q),[])
        dt = d.get((h-2,q+4),[])
        for dc,ec in zip(out,e[h,q]):
            assert not compose(outgoing,dc)
            assert compose(ep,dc)==compose(dt,ec)
        b = boundaries[h,q] = {}
        for col in d.get((h-1,q),[]):
            insert(dict(col),b)
        complete = b.copy()
        homology[h,q] = basis = []
        for cycle in find_cycles(out):
            reduced = cycle.copy()
            reduce(reduced,complete)
            if reduced:
                complete[min(reduced)] = reduced
                basis.append(reduced)
    paths = []
    for (h,q),basis in homology.items():
        if not basis:
            continue
        vectors = basis
        ranks = []
        for j in range(1,4):
            vectors = [compose(e.get((h-2*(j-1),q+4*(j-1)),[]),v) for v in vectors]
            b = boundaries.get((h-2*j,q+4*j),{})
            target = b.copy()
            for v in vectors:
                insert(v.copy(),target)
            ranks.append(len(target)-len(b))
        assert not ranks[2]
        paths.append([h,q,len(basis),*ranks[:2]])
    return dict(n=n, chain_dimension=sum(map(len,grades.values())), paths=paths)


if __name__ == "__main__":
    for parameter in map(int,sys.argv[1:]):
        print(json.dumps(calculate(parameter),separators=(",",":")),flush=True)
```

</details>

<details>
<summary>Comparison and interval reconstruction</summary>

```python
from collections import Counter
import json
from pathlib import Path
import sys


def load(filename):
    return {r['n']:r for r in map(json.loads,Path(filename).read_text().splitlines())}


def intervals(paths):
    # Descend by top h. Once higher blocks have been subtracted, the
    # surviving ranks at h count only blocks beginning at h.
    remaining = {(h,q):[k,a,b] for h,q,k,a,b in paths}
    blocks = Counter()
    for (h,q) in sorted(remaining,reverse=True):
        dim,rank,square = remaining[h,q]
        counts = dim-rank,rank-square,square
        for l,count in enumerate(counts,1):
            assert count>=0
            if count:
                blocks[q+2*h,h-l+1,l] += count
                for offset in range(l):
                    ranks = remaining[h-2*offset,q+4*offset]
                    for j in range(l-offset):
                        ranks[j] -= count
    assert not any(any(row) for row in remaining.values())
    return blocks


def reflect(paths):
    p = {(h,q):[k,a,b] for h,q,k,a,b in paths}
    return sorted([-h,-q,k,p.get((h+2,q-4),(0,0,0))[1],
                          p.get((h+4,q-8),(0,0,0))[2]]
                  for h,q,k,a,b in paths)


def main():
    archive = load(sys.argv[1])
    computed = {}
    for filename in sys.argv[2:]:
        computed.update(load(filename))
    assert set(archive) == set(range(-12,0))
    assert set(computed) == set(range(-12,0))|set(range(1,13))
    for n,r in sorted(computed.items()):
        paths = r['paths']
        expect = archive[-abs(n)]['paths']
        assert paths == (expect if n<0 else reflect(expect))
        blocks = intervals(paths)
        sign = 1 if n<0 else -1
        support = Counter()
        for (diagonal,center,l),count in blocks.items():
            support[diagonal] += l*count
        assert support == {0:112*abs(n)+1,-2*sign:112*abs(n)}
        short = [sign*center for (delta,center,l) in blocks if delta==0 and l<3]
        assert min(short)==1
        summary = {delta:[sum(count for (d,c,l),count in blocks.items()
                              if d==delta and l==length) for length in (1,2,3)]
                   for delta in sorted(support)}
        print(n,r['chain_dimension'],summary)


    def by_grade(n):
        return {(h,q):(dim,e,e2) for h,q,dim,e,e2 in computed[n]['paths']}

    for n in range(-1,-12,-1):
        k = -2*n
        old, new = by_grade(n), by_grade(n-1)
        if k>=14:
            assert {g:v for g,v in old.items() if g[0]<=3} == {
                g:v for g,v in new.items() if g[0]<=3}
        assert {g:v[0] for g,v in old.items() if g[0]<=k-11} == {
            g:v[0] for g,v in new.items() if g[0]<=k-11}
        assert {(h+2,q-4):v[0] for (h,q),v in old.items() if h>=10} == {
            g:v[0] for g,v in new.items() if g[0]>=12}


if __name__ == '__main__':
    main()
```

</details>
