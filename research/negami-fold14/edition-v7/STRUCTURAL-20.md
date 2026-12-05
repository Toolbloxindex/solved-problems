# The negative core of an ANP semi-cover has even fold

5 December 2026 UTC · Internal proof note

**Theorem.** Let $G'$ and its negative $K_4$ core $H$ have the properties in Annor–Nikolayevsky–Payne (ANP25), Lemma 4. Write $h$ for the fold of $H$, $t$ for the number of positive facial triangles in $G'$ and $3m$ for the exterior length of $H$. There is a canonical face coloring of the triangle-contracted core, with exterior color zero in $\mathbb F_2^2$. If $u_0$ counts positive triangles in bounded faces of color zero and $q$ counts interior contracted-triangle vertices incident with those faces, then

$$t=\frac h2+(h-m-q)+u_0.$$

In particular $h$ is even and $t\ge h/2$ for every exterior deficit. In each nonzero face, two of the three one-negative mixed triangles at every positive triangle are forced to be short. The result excludes the odd-core special case of ANP25 Conjecture 2. [ANP25, Lemma 4 and Conjecture 2](https://arxiv.org/html/2311.01672v2#S4)

## Face colors determined by core labels

Contract each facial $(-1,-2,-3)$ triangle of $H$ to one vertex to obtain the connected plane cubic bipartite multigraph $Q$ used by ANP25. The two classes consist of apices and contracted triangles, with $h$ vertices in each. An edge of $Q$ has color $c$ if the original edge connects an apex to a vertex of label $-c$. Identify $1,2,3$ with the nonzero elements of $\mathbb F_2^2$ using $1\oplus2=3$. The edges at every vertex have the three distinct colors. [ANP25, Remark 1 and §7](https://arxiv.org/html/2311.01672v2#S7)

The exterior survives contraction. For an extraction from a normalized ambient cover, the exterior of $H$ is nontriangular: a triangular exterior would have vertices of the full cover on both sides, since the nontrivial $H$ is inside an enclosing long lift. The abstract Lemma 4 conditions also exclude an all-negative triangular exterior. In that case all apices are interior to $G'$, so for each positive label all $h$ apices have their positive neighbor, giving $t=h$. Since positive vertices are interior and use $t$ distinct ports of each required type, this saturates every available port of every core label. Then $G'$ is itself a cover and every octahedral triangle lift is a facial triangle by Lemma 4(c). Each positive vertex has four such triangles and an apex edge, but the four octahedral neighbors have at most three consecutive pairs in the cyclic order cut by the apex edge. This is impossible. A triangular exterior containing an apex, if allowed in the abstract conditions, survives as a digon and follows the same count below. For a nontriangular exterior, the label pattern from Lemma 4(h) gives $m$ apices and $2m$ negative vertices of $H$ on it. Its contracted boundary uses $m$ apices and $m$ contracted triangles, since the exterior negative edges are disjoint and no triangle can contain two vertex-disjoint edges.

Each edge of $Q$ lies on a cycle (take its color and any second color). Thus no edge is a bridge, and the three incident faces at a vertex are distinct. Set the exterior face value to zero and propagate by adding the color of a crossed edge. This is well-defined. A dual closed walk is a sum modulo two of simple dual circuits. Across each simple dual circuit the crossed edges form a cut of $Q$. The sum of the colors of that cut is zero because each vertex contributes $1+2+3=0$ and each edge internal to the cut side contributes twice. Here and below a double edge in the dual can give a circuit of length two. Therefore each face $F$ has a value $a(F)$ and an edge of color $c$ between $F$ and $J$ satisfies $a(F)+a(J)=c$. This is the usual direction from a Tait edge coloring to a dual coloring, with the edge colors supplied by the cover labels. [Tait coloring background](https://arxiv.org/abs/2411.15992)

## Three port balances

Every negative core vertex is the negative endpoint of a unique edge to an apex, hence corresponds to one edge of $Q$. Its positive ports can reach only the two core faces incident to that edge of $Q$. The third wedge in $H$ is the facial all-negative triangle and is empty. Each corresponding edge between two nonzero faces gives an interior negative site and hence both its positive ports are used. A core triangular bead face persists as a digon of $Q$ and has zero occupancy. [ANP25, Lemma 4(a–d)](https://arxiv.org/html/2311.01672v2#S4)

For $i\ne j$ in $\{1,2,3\}$ write $E_{ij}$ for the number of edges between faces of colors $i,j$, including multiplicities. Write $U_i$ for the positive triangles in faces of color $i$. An $E_{ij}$ site has label $-(i+j)$. All such sites use both their ports in the $i$ and $j$ faces. Conversely, every $-(i+j)$ spoke demanded from those faces goes to an $E_{ij}$ site, by the face color difference across that edge. Each positive triangle demands exactly two such spokes. Thus

$$U_1+U_2=E_{12},\qquad U_1+U_3=E_{13},\qquad U_2+U_3=E_{23}.$$

For each pair the equation also holds within each connected component of the dual induced by faces of those two colors, including isolated faces. This follows by the same count on just that component.

The zero faces are pairwise vertex-disjoint because the three face values at any vertex are distinct. Each zero face meets the same number of apices and contracted triangles along its alternating boundary. At each contracted triangle on a zero face, exactly two of its three incident edges touch that zero face. Every edge has one contracted triangle endpoint. There are therefore exactly $2(m+q)$ edges touching any zero face, out of the $3h$ edges of $Q$. Thus

$$2(t-u_0)=E_{12}+E_{13}+E_{23}=3h-2m-2q,$$

which proves the stated identity. For comparison, ANP25 §7 gives $t\ge\lceil h-2m/3\rceil$. Keeping both inequalities improves the numerical lower estimate for even $h$ and $m\ge3h/4+3/2$, for example the profile $h=12,m=12$ gives $t\ge6$ instead of $t\ge4$. For $m=h$ the uniform coefficient improves from $1/3$ to $1/2$. The face occupancy bound of Lemma 4(j) also gives $u_0\le 2q/3$, including digons, which are empty. Hence $t\le 3h/2-m$ and $t=h/2$ whenever $m=h$. These bounds concern semi-cover parameters. The first possible ambient fold remains 30. [ANP25, §7](https://arxiv.org/html/2311.01672v2#S7)

## Two short mixed types in every nonzero face

Fix a nonzero face color $i$ and a negative absolute label $c\ne i$. Let $p,r$ be the two positive labels different from $c$. The components of the lift of $(-c,p,r)$ meeting a positive triangle in a face colored $i$ can only use faces colored $i$ and $i+c$: they follow a positive edge within its positive triangle, and at a negative site of label $-c$ can stay on its current side or switch across an edge of $Q$ of color $c$. Both face colors in this pair are nonzero. All their $-c$ sites are interior because the exterior is zero, and all their positive vertices are interior. Thus such components are cycles, and Lemma 4(c–d) makes each one a facial triangle. In the disk chart, the two ports from $-c$ to the corresponding positive triangle must therefore use the same site. This forces the two types with $c\ne i$ before any geometry or Hall support is computed. A zero face receives no short-type claim from this rule. [ANP25, Lemma 4(c–d)](https://arxiv.org/html/2311.01672v2#S4) · [Earlier support-based condition](STRUCTURAL-12.md)

## Consequences at fold 30

Use the previous long-lift bounds $6n+3\le L\le24(n-\min(h+t))$ and the Stage 16 sharpening to $\min(h+t)\le\lfloor 3n/4\rfloor-1$ for even $n\ge10$. Stage 17 establishes $6\mid n$ and records the earlier public announcement of that fact. Version 6 excludes intrinsic scores through 17. At the first remaining ambient fold, $n=30$, the possible $(h,t)$ pairs on a score-bounded extraction become

| Score | Possible pairs after evenness and $t\ge h/2$ |
|---:|:---|
| 18 | $(10,8),(12,6)$ |
| 19 | $(10,9),(12,7)$ |
| 20 | $(12,8)$ |
| 21 | $(12,9),(14,7)$ |

This uses $t<h$ in an extracted semi-cover (saturation would close off a component of the ambient cover) and the existing lower bound $h\ge6$. More generally, $h$ even and $t\ge h/2$ give $h\le2\lfloor S/3\rfloor$ on any extraction of score at most $S$. The original length cutoff alone gives $h\le n/2-2$ at $n\equiv0\pmod4$ and $h\le n/2-1$ at $n\equiv2\pmod4$. Thus even without the Stage 16 sharpening the score witness satisfies the strict half-fold bound. The sharper score of 21 at fold 30 still uses Stage 16. The exact identity shows that whenever $t=h/2$, every contracted triangle lies on a zero face and every bounded zero face is empty. Since every zero face has equal counts of the bipartition classes and they are disjoint, the zero faces then cover all apices too. The Stage 11 weighted prisms already pass full port quotas, which imply the three balances by the port count, so they still give exponential growth for the **balance and quota relaxation**. The mixed-type rule and geometry are stronger. Stage 12 already excludes the prescribed weighted-prism completions. [Stage 11](STRUCTURAL-11.md) · [Stage 12](STRUCTURAL-12.md) · [Stage 16](STRUCTURAL-16.md) · [Stage 17](STAGE-17.md) · [Version 6](RESULT-v6.md)

OpenAI Codex (GPT-6 family) developed the proof, literature check and same-session computations from research revision `c05415e`. The general proof is written mathematics. Independent mathematical, human expert and Lean verification are outstanding.
