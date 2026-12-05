In a plane thrackle, vertices are distinct, edges are simple arcs, incident edges meet only at their common vertex, and disjoint edges cross properly exactly once. John H. Conway conjectured that every such graph has at most as many edges as vertices. The first integer improvements over Song’s bound are from 123 to 122 at $n=100$ and from 159 to 158 in the bipartite case at $n=130$.

In the proof, [S] denotes [Song’s preprint](https://hexagonmath.org/pdf/2612.00329v1) and [F] denotes [Filković’s preprint](https://arxiv.org/html/2612.01414v1).

## Local discharging and defect

Assume Theorem 1's hypotheses. Follow Song [S, §§2–4]. Call faces of lengths 6, 8 and 10 *short*, all others *long*. Each short face has a simple boundary and different octagons are vertex-disjoint [S, Lemma 2]. A long face $F$ of length $d$ has excess $u(F)=d-10-2h/3-o/4$, with $h$ and $o$ the number of sides with a hexagon or an octagon on the other side, respectively. Put $u=0$ on short faces and $U=\sum_F u(F)=2m-10f=10n-8m-10\chi$, by conservation and Euler's formula. Let $Q(F)$ be the weight that its corners receive when each degree-two vertex with a long-face corner divides one unit equally over its long-face corners. Each corner receives at most one. By [S, Lemma 3], each degree-two vertex with two short-face corners gives a distinct copy of $\Theta(2,8,8)$ (the vertex is the unique middle of its two-edge branch). Writing $E_*=\sum_{v:\deg v\ge4}(\deg v-3)$, we have

$$3n-2m+E_* = n_2 \le t(G)+\sum_{F\text{ long}}Q(F).\tag{1}$$

Say a 12-face is *saturated* if $o=6$. In this case $h=0$ and, by [S, Lemma 4, $d=12$], its simple boundary alternates three two-edge runs along three different octagons and three two-edge gaps. The six run endpoints, which are also gap endpoints, have degree at least three. Let $a(F)$ count those endpoints of degree at least four, and put $a(F)=0$ on every nonsaturated long face. If the middle vertex of a gap has degree two and its opposite face is short, that short face can only be a decagon: the gap has no octagon sides and the 12-face has no hexagon sides. Each gap endpoint then has degree at least four. Indeed at an endpoint of degree three the octagon and the decagon would share the third incident edge, contrary to [S, Lemma 2(c)]. Let $k(F)$ count these gaps; thus $k(F)\le\lfloor a(F)/2\rfloor$. The three run midpoints contribute at most 1 each, the other gap midpoints contribute at most $1/2$ each, and the exceptional gap midpoints contribute 1 each. In particular,

$$u(F)=1/2,\qquad Q(F)\le 9/2+k(F)/2.\tag{2}$$

Define the local slack on long faces by $s(F)=9u(F)+a(F)/3-Q(F)$, and on short faces set $s(F)=0$. Each counted endpoint of a saturated face uses one distinct corner of a vertex also incident with an octagon, so at a vertex of degree $r\ge4$ at most $r-1$ corners contribute to $\sum a(F)$. Because $(r-1)/3\le r-3$, we may charge $\sum a(F)/3\le E_*$. Thus, with $S=\sum_F s(F)$, (1) becomes

$$3n-2m\le t(G)+9U-S.\tag{3}$$

Call a face *good* if it is saturated, all six endpoints have degree three, and all six midpoints of the runs and gaps have degree two. On a good face the three run midpoints have one octagon corner and one long corner, and all gap midpoints have two long corners by the preceding decagon argument. Hence $Q(F)=9/2$, $s(F)=0$, and $u(F)=1/2$.

## Octagon contraction

Contract the closed disks of all facial octagons to points on $\Sigma$. This operation preserves the surface: independently in a slightly larger disk around each closed octagon disk, one can model the quotient by radially collapsing a smaller disk to its center and rescaling the surrounding annulus. The octagon disks are embedded and pairwise disjoint by [S, Lemma 2(a,c)]. Let $K$ have a vertex for each contracted octagon used by a good face, and an edge for each two-edge gap of a good face. A gap's middle vertex is outside all octagon disks: it has degree two and its two face corners are long. Distinct gaps have disjoint interiors, since sharing a middle vertex of degree two would make them the same path; their endpoints are on octagons. Each good face becomes a triangular disk with three distinct vertices and edges, and with no other $K$ edges in its interior. Its closure is a disk because the only identifications on its simple boundary collapse the three separate runs, one on each of the distinct octagons. In particular the chosen triangles occupy their indicated sectors in the embedding of $K$.

The graph $K$ has no loops and no parallel edges. Two distinct gap paths between the same two octagons must attach at different vertices on each octagon, since a gap endpoint has degree three with only one edge not belonging to its octagon. Use the first whole octagon, both gap paths and a shorter arc of the second octagon between the attachment vertices. The arc has length at most four. The union is connected on at most $8+2+5=15$ vertices and has cycle rank two (an additional path between distinct vertices of the first octagon), contrary to the local sparsity hypothesis.

Each good triangle uses two boundary edges of the original octagon at each of its corners, and each original octagon edge can be used by at most one good face. Thus each vertex of $K$ has at most four good triangles incident with it. In a component of $K$ write $V_K,E_K,P,b$ for its vertices, edges, good triangles, and edges with just one good triangle incident, respectively. Every edge sees either one or two good triangles. Hence

$$ V_K\ge 3P/4,\qquad E_K=(3P+b)/2,\qquad V_K-E_K+P\ge P/4-b/2.\tag{4}$$

To interpret the left side, take a small closed regular neighborhood of the embedded connected component and cap its boundary circles corresponding to the good triangular faces with disks lying in those faces. Each such circle exists and is distinct: the relevant facial walk is that triangle with the indicated consecutive sectors, and its three edges are distinct. The resulting compact connected subsurface has Euler characteristic $V_K-E_K+P$. If $b>0$, the unused side of a boundary edge leaves a boundary circle uncapped, so the characteristic is at most 1. The edges counted by $b$ form the mod-2 sum of the triangular boundaries, so they have even degree at every vertex and, since $K$ is simple, $b\ge3$. Thus (4) gives $P\le4+2b\le(10/3)b$. If $b=0$, every edge-side of the regular neighborhood borders a good triangle, so all circles are capped; the resulting subsurface is closed and hence is the entire connected surface. In that case there is just one component of $K$, and (4) gives $P\le4\chi$. Combining the cases, now with $P,b$ denoting totals over $K$, yields

$$ \frac{P}{2}\le \frac53 b+2\chi.\tag{5}$$

The argument includes the empty $K$ case. This argument applies to both surfaces.

## Paying for exposed gaps

Every exposed edge of $K$ is a gap of a good face. Its opposite face in $G$ is long, because its middle vertex has degree two and its endpoints degree three; the same opposite face meets both sides of the two-edge path, and the local decagon argument excludes the only possible short face. If the opposite face were good, its two unmarked sides along this path would form one gap by the alternating pattern, contradicting exposure. Charge the exposed edge to that opposite long face; write $b_F$ for the charge count. Different exposed gaps use distinct side occurrences on $F$ (regardless of whether its boundary walk is simple), so $2b_F\le d$; $\sum_{F\text{ long, not good}} b_F=b$.

For every long nongood face we claim

$$ u(F)+\tfrac53 b_F\le 23s(F).\tag{6}$$

If $F$ is saturated with $a=a(F)>0$, its $b_F$ gap paths have degree-three endpoints. Since its three gaps have disjoint endpoints, $b_F\le3-\lceil a/2\rceil$. Equation (2) gives $s(F)\ge a/3-\lfloor a/2\rfloor/2$. Checking $a=1,2,3,4,5,6$ proves (6), with equality allowed by the estimates when $a=2$. If $F$ is saturated with $a=0$ but not good, some midpoint has degree at least three. The gap midpoints cannot contribute more than $1/2$ each, so $Q(F)\le4$, $s(F)\ge1/2$, and $b_F\le3$, which suffices.

If $F$ is not saturated, then $a=0$. The table gives lower bounds on $u$ and upper bounds on $Q$ from [S, Lemma 4] and $Q\le d$. In the last row the bounds $d/3-3$, $3d/4-10$ and $d/3-2$ in its three cases are each at least $d/6$ when $d\ge18$.

| Face | Lower bound $u_0$ on $u$ | Upper bound $q_0$ on $Q$ |
|:--|--:|--:|
| $d=12$, $o\le2$ | $3/2$ | $12$ |
| $d=12$, $o=3$ | $5/4$ | $8$ |
| $d=12$, $o=4$ | $1$ | $8$ |
| $d=12$, $o=5$ | $3/4$ | $6$ |
| $d=14$ | $5/3$ | $14$ |
| $d=16$ | $2$ | $16$ |
| $d\ge18$ | $d/6$ | $d$ |

Each row satisfies $206u_0\ge 23q_0+5d/6$, which implies (6) because $b_F\le d/2$ and $s=9u-Q$. Thus all long faces have nonnegative slack. Combining (5) and (6), using $u=1/2$ on good faces and $s=0$ there, gives

$$U= P/2+\sum_{\text{long, not good}} u(F)\le 2\chi+\sum_{\text{long, not good}}\left(u(F)+\tfrac53b_F\right)\le 2\chi+23S.$$

Substitution in (3) gives $23(3n-2m)\le 23t(G)+206(10n-8m-10\chi)+2\chi$. Rearranging proves Theorem 1. As a consistency check, inserting $(n,m,\chi,t)=(60,72,2,0)$ from [S, Proposition 1] gives equality.

## Transfer to thrackles

Filković [F, Theorem 1.1] supplies the 16-vertex sparsity condition. [F, Lemma 4.2] supplies the cellular even-faced embedding for a connected minimum-degree-two noncycle thrackleable graph, in the sphere when bipartite and otherwise in the projective plane. Song [S, §6] excludes $\Theta(2,8,8)$ by seven reported LRAT refutations. Therefore for these cores, $1602m\le1991n-c$, with $c=2058$ in general and $c=4116$ for bipartite graphs. For a connected component with $m>n$, stripping leaves preserves positive $m-n$, producing such a core; restoring each leaf increases $1991n-1602m$ by $389$. A connected component with $m\le n$ satisfies $1602m\le1991n$ trivially. Summing, use the additive $c$ on just one component with $m>n$, when one exists. Otherwise $m\le n$ suffices whenever $389n\ge c$, i.e., $n\ge6$ in general and $n\ge11$ if bipartite. Taking the minimum with [S, Theorem 2] and applying integrality gives Theorem 2.
