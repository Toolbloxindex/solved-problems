# Strict half occupancy in the negative core of a Negami semi-cover

5 December 2026 UTC · Internal proof and finite certificate

**Theorem.** Let $G'$ be a planar semi-cover of $K_{1,2,2,2}$ and $H$ its negative $K_4$ core, satisfying Annor–Nikolayevsky–Payne (ANP25) Lemma 4. If $h$ is the fold of $H$ and $t$ is the number of positive facial triangles in $G'$, then $t\ge h/2+1$. This excludes the equality case $t=h/2$ of the earlier core bound at every fold. [ANP25, Lemma 4 and Conjecture 2](https://arxiv.org/html/2311.01672v2#S4) · [Earlier core bound](STRUCTURAL-20.md)

## The equality structure

The all-negative triangles of $H$ are facial by Lemma 4(c–d). If the exterior is such a triangle, every apex is interior. The $h$ apices all have a positive neighbor of label 1, and those neighbors are distinct by the semi-cover condition at positive vertices. Each positive vertex lies on a positive facial triangle by Lemma 4(c–d), so $t\ge h\ge h/2+1$. The last inequality uses Lemma 4(e), which implies $h\ge2$. Henceforth the exterior survives contraction of the all-negative triangles. [ANP25, §§2 and 4](https://arxiv.org/html/2311.01672v2)

Contract these triangles to obtain a plane cubic bipartite multigraph $Q$, with $h$ apices and $h$ contracted triangles. The absolute label of the negative endpoint of each old apex edge colors the corresponding edge of $Q$. This is a proper three-edge-coloring. Each edge lies in a two-color cycle, so $Q$ is bridgeless. A connected bridgeless cubic graph has no cut vertex, as each component left by such a vertex would need at least two of its three incident edges. Its face boundaries are cycles, allowing digons. The edge coloring integrates to a face coloring by $\mathbb F_2^2$, exterior zero, with the two face colors differing by the crossed edge color. The sum around a dual circuit vanishes because the crossed edges form a cut and the three colors sum to zero at each vertex. At every vertex the three faces have distinct colors. [Stage 20, face coloring](STRUCTURAL-20.md#face-colors-determined-by-core-labels)

Write $m$ for the number of apices on the exterior, $q$ for the number of contracted triangles incident with bounded zero faces, and $u_0$ for the total positive occupancy of those faces. The exterior also has $m$ contracted triangles. All zero faces are pairwise vertex-disjoint. There are $3h-2(m+q)$ edges between nonzero faces. Each corresponds to an interior negative site and contributes both its positive-neighbor ports. Every positive triangle in a nonzero face uses exactly four such ports, two for each negative label other than that face's fixed label. Thus $4(t-u_0)=2(3h-2(m+q))$. It follows that $h$ is even and $t=h/2+(h-m-q)+u_0\ge h/2$. At equality the zero faces cover every vertex and each bounded zero face is empty. The edges between nonzero faces form a perfect matching of $Q$. [Stage 20, port balances](STRUCTURAL-20.md#three-port-balances)

In a face of nonzero color $i$, the two one-negative types $(-j,i,k)$ and $(-k,i,j)$, where $\{i,j,k\}=\{1,2,3\}$, are forced short. For either mixed type, a lift through this face can only move between two nonzero face colors, and cannot reach the exterior. Lemma 4(c–d) then makes each lift component a facial triangle. Hence each matching site supplies both its ports to exactly one of its two incident nonzero faces. It is called unused in the other face. [Stage 20, short lifts](STRUCTURAL-20.md#two-short-mixed-types-in-every-nonzero-face)

In a nonzero face of $Q$, traverse the boundary so that matching edges go from apex to contracted triangle. The edges between a zero and a nonzero face alternate with matching edges. The corresponding boundary in $H$ consists of cyclic blocks (apex, matching site, fixed site), with matching sites labeled $-j$ or $-k$ and fixed sites labeled $-i$. In particular the gap from a matching site to the next has a fixed site followed by the apex of the next matching edge. If that apex is interior, the gap lies along a bounded zero face. Its fixed site needs both positive ports in the nonzero face because the zero face is empty. We refer to this as a mandatory fixed site. These statements also hold for a contracted digon, which expands to a triangular face incident with an apex. [ANP25, Lemma 4(a–d,g–h)](https://arxiv.org/html/2311.01672v2#S4)

## A face needs an unused site with an exterior apex

Consider a nonzero face $F$ of color $i$ and suppose every matching site unused there has an interior apex. If $F$ is empty, every matching site is unused. Then every preceding fixed site is mandatory, which contradicts the empty face. Suppose $F$ contains a positive triangle.

For each positive triangle, form the arc joining its two matching sites through its vertex of label $i$. The two short faces ensure that these arcs have distinct endpoints and disjoint interiors. The other positive vertices of each triangle, labeled $j,k$, lie together on one side of its arc because their edge avoids every arc. The arcs cut the disk into regions with a tree for the adjacency graph. Orient each tree edge toward the region containing the corresponding pair of vertices $j,k$. Choose a sink region $R$. It has at least one incident arc, and for each incident arc it contains that pair of vertices. These are all the positive vertices of labels $j,k$ in $R$. Each vertex of such a pair is incident to its own matching anchor, so it lies in a region incident to its own arc. [Stage 21, first dissection](STRUCTURAL-21.md#a-strict-occupancy-bound-for-one-face)

On the side toward $R$, an arc can be replaced by the path from one matching anchor through the two vertices of labels $j,k$ to the other anchor. The strip swept by the replacement is a disk of three facial triangles. It consists of the two forced short triangles and the positive triangle. The strip contains no other spokes in its interior. In the remaining disk the pair of vertices becomes two consecutive sources on the boundary. Their spokes to a fixed site and an apex stay inside this disk. All such spokes are noncrossing. At a fixed site or apex that receives two of those spokes, split its two contacts into consecutive boundary points in their induced order.

In the original boundary order, segments between the source pairs contain one or more gaps, each consisting of a fixed site followed by an apex. Between successive gaps in a segment is a matching site unused in $F$. Thus every gap except the last in a segment has a mandatory fixed site, by the assumption on its following unused matching edge. All its ports are represented because the site lies on the boundary of $R$ away from the endpoints of the dissection arcs. Discarding all other spokes gives exactly the relaxation below, which admits no matching. Therefore each nonzero face has an unused matching site whose apex is on the exterior.

## Finite boundary-language certificate

Use lowercase `z`, `a` for spokes departing to a fixed site and an apex, respectively. Use uppercase `Z`, `A` for the corresponding arrivals. A single source contributes `za` or `az`. An optional fixed site contributes zero, one or two `Z` tokens, and a mandatory fixed site contributes `ZZ`. An apex contributes zero, one or two `A` tokens because the source labels are $j,k$ only. Start anywhere just before a pair of sources. The resulting word belongs to the regular language

```text
((za|az)(za|az) (ZZ A{0,2})* Z{0,2} A{0,2})+
```

A noncrossing matching pairs each token to the opposite case of the same letter. Its word is generated by the grammar with the empty word, concatenation and wrapping by any pair of opposite tokens. Indeed, the partner of the first token separates a matched interior interval from the remaining interval, and induction applies to both. The grammar can be intersected with the displayed regular language by testing a relation on pairs of automaton states.

The automaton starts at state 0, accepts at state 13 and has the following edges. The edge from 13 to 0 allows additional source pairs and their gap runs. `ε` is the empty edge.

| Label | Directed edges |
|---|---|
| `z` | 0→1, 2→3, 3→4, 5→6 |
| `a` | 0→2, 1→3, 3→5, 4→6 |
| `Z` | 6→7, 7→8, 6→11, 11→10 |
| `A` | 8→9, 9→6, 10→12, 12→13 |
| `ε` | 8→6, 9→6, 6→10, 11→10, 10→13, 12→13, 13→0 |

The following relation contains the diagonal and empty edges, is transitive, and contains $(p,s)$ whenever $p\xrightarrow{x}q$, $(q,r)$ belongs to the relation, and $r\xrightarrow{x^{-1}}s$. Thus induction on the grammar puts every balanced path in the relation. Its first row excludes $(0,13)$. The replay checks every closure condition directly and separately recomputes the least relation. [Direct certificate checker](p1s22/verify.py) · [Closure computation](p1s22/automaton.py)

```text
0   0
1   0 1 13
2   2
3   0 2 3 12 13
4   0 2 4 12 13
5   0 1 2 3 4 5 6 7 10 11 12 13
6   0 1 2 3 4 6 10 12 13
7   0 1 2 3 4 6 7 10 12 13
8   0 1 2 3 4 5 6 7 8 10 11 12 13
9   0 1 2 3 4 5 6 7 9 10 11 12 13
10  0 2 10 13
11  0 1 2 3 10 11 12 13
12  0 2 12 13
13  0 13
```

## Global contradiction and fold-30 effect

Let $z$ count all zero faces, including digons and the exterior. By Euler's formula, $Q$ has $h+2-z$ nonzero faces. Each needs an unused matching site based at an exterior apex by the disk argument. A matching edge supplies such a site to only one nonzero face, and each exterior apex supplies one matching edge. Thus $h+2-z\le m$. The bounded zero faces are vertex-disjoint and each uses at least one of the $h-m$ interior apices. Thus $z-1\le h-m$, which gives $h+2-z\ge m+1$. This contradicts equality $t=h/2$ and proves the theorem.

Under the existing score cutoff $h+t\le21$ at ambient fold 30, the theorem removes $(12,6)$ and $(14,7)$ from the seven candidate strata, leaving the five strata recorded in [the stage report](STAGE-22.md). The negative core on that extraction has $h\le12$. Fold 30 and the full conjectures of ANP and Negami remain open. The proof at $t=h/2$ exploits both the covering of every core vertex by zero faces and the emptiness of bounded zero faces. At $t>h/2$, the balance permits uncovered vertices or positive triangles in bounded zero faces. [Stage 16 cutoff](STRUCTURAL-16.md) · [Stage 20 frontier](STRUCTURAL-20.md#consequences-at-fold-30)

OpenAI Codex (GPT-6 family) developed the proof, code and same-session verification from research revision `c05415e`. The certificate verifies the finite boundary-language obstruction. The geometric and graph-theoretic reductions have written proofs and await independent mathematical, human expert and Lean verification. [Replay](p1s22/REPLAY.md)
