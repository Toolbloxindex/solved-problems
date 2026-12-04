# Coherence and convex support with strict inequalities at omitted generators are equivalent for triangulations using every point of a finite real planar configuration, with a six-point lattice counterexample to universal coherence

## Source and exact scope

The 2011 MathOverflow problem, credited in the catalogue to Jessie, asks about the algebraic-geometric significance of non-regular subdivisions of two-dimensional convex lattice polygons. A follow-up comment describes the regularity test in terms of lifting the polygon’s vertices and viewing the facets from below. The thread contains two comments and no answers. [MathOverflow problem](https://mathoverflow.net/questions/81109) [Follow-up comment](https://mathoverflow.net/questions/81109#comment208060_81109)

Statement credited to @romechenko (upstream repository commit `41a9a3ec899b1e04980aa1474f1b8645a9b18524`). The theorem is a supporting result for the problem. It gives a geometric characterization of regularity for triangulations and verifies a non-regular example. The characterization assigns heights to the entire specified point configuration. In the example, those points are the three vertices of a lattice triangle and three interior lattice points.

For a finite indexed configuration $A=(a_i)_{i\in I}$ in $\mathbb R^2$, put $P_S=\operatorname{conv}\{a_i:i\in S\}$ for $S\subseteq I$, with $P_\varnothing=\varnothing$. A family $T$ of index sets triangulates $A$ if the points are distinct, each index is in a member of $T$, each member is an index triple whose points are affinely independent, the $P_S$ for $S\in T$ cover $P_I$, and $P_S\cap P_U=P_{S\cap U}$ for all $S,U\in T$.

Write $r_i=(a_i,1)\in\mathbb R^3$ and $C_S=\{\sum_{i\in S}c_i r_i:c_i\ge0\}$. The pair $(A,T)$ is **coherent** if there are real heights $h_i$ and, for every $S\in T$, a linear form $L_S$ on $\mathbb R^3$ with $L_S(r_i)=h_i$ on $S$ and $L_S(r_i)<h_i$ for every $i\in I\setminus S$. This is the lower-support convention, since the restriction of $L_S$ to the plane at last coordinate $1$ is affine. The pair **has convex support** if there is a function $F:\mathbb R^3\to\mathbb R$ convex on $C_I$ and, for each $S\in T$, a linear form $L_S$ with $F=L_S$ throughout $C_S$ and $L_S(r_i)<F(r_i)$ for every $i\in I\setminus S$.

In a triangulation using every point of a finite real planar configuration, one can assign heights to all the points so that each triangle has a lower supporting plane touching exactly its three lifted points if and only if the configuration cone admits a convex function that is linear on each triangle cone and strictly above that cone’s linear form at every omitted generator. For the six specified lattice points, the seven listed triangles form a triangulation, and every assignment of heights fails at least one of the lower-support conditions.

**Theorem.** Let $n\in\mathbb N$, $I=\{i\in\mathbb N:i<n\}$, and $A=(a_i)_{i\in I}$ with $a_i\in\mathbb R^2$. For every finite family $T$ of subsets of $I$ that triangulates $A$, the pair $(A,T)$ is coherent if and only if it has convex support. Moreover, the configuration

$$
(a_0,a_1,a_2,a_3,a_4,a_5)=((4,0),(0,4),(0,0),(2,1),(1,2),(1,1))
$$

is triangulated by

$$
T=\{\{0,1,4\},\{0,2,3\},\{0,3,4\},\{1,2,5\},\{1,4,5\},\{2,3,5\},\{3,4,5\}\},
$$

and no assignment of heights to these six points witnesses coherence for this triangulation.

## Proof

### From heights to convex support and back

For any $S\subseteq I$, the cone $C_S$ is convex. If two vectors have respective nonnegative coefficients $c_i,d_i$ on $S$, their convex combination with weights $\alpha,\beta\ge0$ summing to $1$ has nonnegative coefficients $\alpha c_i+\beta d_i$ on $S$. Also, $r_i\in C_S$ for every $i\in S$, by taking coefficient $1$ at $i$ and $0$ elsewhere.

Suppose first that $(A,T)$ is coherent. If $T$ is empty, the zero function is convex on $C_I$ and all conditions on individual cones are vacuous. Otherwise, choose the linear forms $L_S$ supplied by coherence and set $F(v)=\max_{S\in T}L_S(v)$. The maximum exists because $T$ is finite and nonempty. For $v,w\in C_I$ and convex weights $\alpha,\beta$, linearity gives

$$
L_S(\alpha v+\beta w)=\alpha L_S(v)+\beta L_S(w)
\le \alpha F(v)+\beta F(w)
$$

for every $S$. Taking the maximum proves convexity. For $v=\sum_{i\in S} c_i r_i\in C_S$, every $U\in T$ satisfies

$$
L_U(v)=\sum_{i\in S}c_i L_U(r_i)
\le\sum_{i\in S}c_i h_i=L_S(v).
$$

Here $c_i\ge0$, and coherence bounds $L_U(r_i)$ by $h_i$ whether or not $i\in U$. Since $L_S$ is itself in the maximum, $F(v)=L_S(v)$. For $i\notin S$, index coverage supplies some $U\in T$ containing $i$. Thus $L_S(r_i)<h_i=L_U(r_i)\le F(r_i)$.

Conversely, take $F$ and $L_S$ from the convex support condition and set $h_i=F(r_i)$. For $i\in S$, membership of $r_i$ in $C_S$ gives $h_i=L_S(r_i)$. For $i\notin S$, the strict inequality in the support condition gives $h_i>L_S(r_i)$. These heights prove coherence. Index coverage is the only triangulation hypothesis used in this equivalence.

### The six points and their triangles

For the rest of the proof, write $ijk$ for the index triple $\{i,j,k\}$ in the displayed order. The six coordinate pairs are distinct. Indices $0,1,4$ occur in $014$, indices $2,3$ occur in $023$, and index $5$ occurs in $125$. Lean machine-checked injectivity by comparing the coordinates for all $36$ ordered pairs of indices. It also checked the indicated index incidences and membership of the witness triples in $T$, as well as the three pairwise index inequalities and cardinality $3$ for each of the seven triples.

For an ordered triple $ijk$, the affine form

$$
D_{jk}(x,y)=(y_j-y_k)x+(x_k-x_j)y+x_jy_k-x_ky_j,
\qquad a_j=(x_j,y_j),\quad a_k=(x_k,y_k),
$$

vanishes at $a_j$ and $a_k$. Its value at $a_i$ is unchanged by cycling $(i,j,k)$, as follows by expanding the three terms. For $014,023,034,125,145,235,345$ in that order, Lean machine-checked that the values $D_{jk}(a_i)$ are nonzero. The values are $4,-4,-1,4,-1,1,1$. Thus each vertex has an affine form zero at the other two and nonzero at that vertex. In the affine-independence criterion used in Lean, a dependence is a family of coefficients with sum zero and weighted point sum zero. Applying the affine form for a given vertex to the weighted sum of values gives zero, since the linear part uses the zero point sum and the constant part uses the zero coefficient sum. The only possible nonzero term is the coefficient at the given vertex times its nonzero value. Every coefficient must therefore vanish.

#### Covering the hull

For a finite set of points, Mathlib's finite convex-hull formula represents hull membership by nonnegative weights summing to $1$ and having the given point as their weighted sum. Since our points are distinct, weights on the image points can be indexed by their original indices. Conversely, weights with those properties give a point of the hull by the convex-combination rule.

The following are weights for $(x,y)$ in the indicated vertex order. In each row they sum to $1$ and their weighted sum of the three coordinate pairs is $(x,y)$, by substitution and expansion. Consequently, nonnegativity in a row proves membership in that triangle.

| Triangle | First weight | Second weight | Third weight |
| --- | --- | --- | --- |
| $014$ | $(2x+y-4)/4$ | $(2x+3y-8)/4$ | $4-x-y$ |
| $023$ | $(x-2y)/4$ | $(4-x-2y)/4$ | $y$ |
| $034$ | $x+y-3$ | $8-2x-3y$ | $x+2y-4$ |
| $125$ | $(y-x)/4$ | $(4-3x-y)/4$ | $x$ |
| $145$ | $1-x$ | $3x+y-4$ | $4-2x-y$ |
| $235$ | $1-y$ | $x-y$ | $2y-x$ |
| $345$ | $x-1$ | $y-1$ | $3-x-y$ |

Each of the six points satisfies $x\ge0$, $y\ge0$, $x+y\le4$, as Lean machine-checked by evaluating all three inequalities at each index. These bounds are preserved by convex combinations, so they hold throughout the hull. Conversely, within these bounds, put $z=4-x-y$. The weights $x/4$, $y/4$, and $z/4$ express $(x,y)$ as a convex combination of $a_0,a_1,a_2$, so the bounds describe exactly the triangle with these three vertices. The three inequalities are strict at each of $a_3,a_4,a_5$, which puts those points in its interior. If $x,y,z$ are all at least $1$, the row for $345$ applies. Otherwise the least of $x,y,z$ is less than $1$. The three possibilities give the following tests directly from the weight table.

- If $x$ is least, then $x\le1$, $x\le y$, and $2x+y\le4$. When $3x+y\le4$, these bounds and $x\ge0$ give the row for $125$. When $3x+y>4$, all three weights for $145$ are nonnegative.
- If $y$ is least, then $y\le1$, $y\le x$, and $x+2y\le4$. When $2y\le x$, these bounds and $y\ge0$ give the row for $023$. When $2y>x$, the weights for $235$ are nonnegative.
- If $z$ is least, then $x+y\ge3$, $2x+y\ge4$, and $x+2y\ge4$. When $2x+3y\ge8$, these bounds and $x+y\le4$ give the row for $014$. When $2x+3y<8$, the weights for $034$ are nonnegative.

The argument applies also to ties among the least coordinates. Every row used here belongs to $T$, with the seven memberships machine-checked. Thus the triangles cover the hull. Each triangle lies in the hull because its vertices belong to the configuration and the hull is convex.

#### Intersections along common faces

For a pair of triangles $S,U$, suppose an affine form $f$ is nonnegative on the vertices of $S$, nonpositive on the vertices of $U$, and strictly positive on vertices indexed by $S\setminus U$. If $p$ belongs to both hulls, its convex representation in $U$ gives $f(p)\le0$. Indeed, an affine form evaluated on a convex combination is the weighted sum of its values, because the weights add to $1$. In a convex representation in $S$, all contributions to $f(p)$ are nonnegative, so a vertex of $S\setminus U$ must have weight zero. The remaining weights give a convex representation on $S\cap U$. The converse inclusion follows from convex-hull monotonicity under inclusion of vertex sets. Hence $P_S\cap P_U=P_{S\cap U}$.

The table lists the coefficients $(a,b,c)$ of $f(x,y)=ax+by+c$ for each pair, with the row indexing $S$ and the column indexing $U$.

| $S$ | $023$ | $034$ | $125$ | $145$ | $235$ | $345$ |
| --- | --- | --- | --- | --- | --- | --- |
| $014$ | $(1,2,-4)$ | $(2,3,-8)$ | $(3,1,-4)$ | $(2,1,-4)$ | $(2,3,-7)$ | $(1,1,-3)$ |
| $023$ | | $(-1,-2,4)$ | $(1,-1,0)$ | $(1,-2,1)$ | $(1,-2,0)$ | $(0,-1,1)$ |
| $034$ | | | $(3,1,-4)$ | $(1,0,-1)$ | $(2,3,-7)$ | $(1,1,-3)$ |
| $125$ | | | | $(-3,-1,4)$ | $(-1,1,0)$ | $(-1,0,1)$ |
| $145$ | | | | | $(-1,1,0)$ | $(-1,0,1)$ |
| $235$ | | | | | | $(0,-1,1)$ |

For all $21$ displayed pairs and each index $i\in\{0,1,2,3,4,5\}$, Lean machine-checked the three implications $i\in S\Rightarrow f(a_i)\ge0$, $i\in U\Rightarrow f(a_i)\le0$, and $i\in S\setminus U\Rightarrow f(a_i)>0$ using integer arithmetic. All passed. It also checked that the six integer coordinate pairs cast to the given real pairs. The cast preserves sums, products and order, so the implications hold over $\mathbb R$. Reversing a pair gives the same intersection equality by commutativity, and the seven equal pairs give it by idempotence. This verifies the last triangulation requirement.

### The cyclic obstruction to coherence

Suppose there were heights $h_i$ witnessing coherence, and let $L_1,L_2,L_3$ be the lower supports on $014,023,125$, respectively. The rays satisfy

$$
\begin{aligned}
r_1+4r_3&=r_0+4r_4,\\
r_0+4r_5&=r_2+4r_3,\\
r_2+4r_4&=r_1+4r_5.
\end{aligned}
$$

Lean machine-checked all three coordinates of each identity. The two sides of the respective identities are $(8,8,5)$, $(8,4,5)$, and $(4,8,5)$. For these three supports, Lean also machine-checked membership in $T$ of their triples, membership of the three equality indices in each triple, and exclusion of index $3$, $5$, or $4$, respectively.

Applying $L_1$ to the first identity gives $h_1+4L_1(r_3)=h_0+4h_4$. Since $3\notin014$, we have $L_1(r_3)<h_3$. Applying $L_2$ to the second gives $h_0+4L_2(r_5)=h_2+4h_3$, with $L_2(r_5)<h_5$ since $5\notin023$. Applying $L_3$ to the third gives $h_2+4L_3(r_4)=h_1+4h_5$, with $L_3(r_4)<h_4$ since $4\notin125$. In order, the resulting inequalities are

$$
\begin{aligned}
h_1+4h_3&>h_0+4h_4,\\
h_0+4h_5&>h_2+4h_3,\\
h_2+4h_4&>h_1+4h_5.
\end{aligned}
$$

Adding them makes the same sum strictly greater than itself. This contradiction proves non-coherence.

## Lean statements

- `OMA.S_mo_81109.main` states the equivalence for every finite real planar triangulation and the two assertions about the concrete example. In the same namespace, `Triangulates`, `Coherent`, and `HasConvexSupport` give the predicates defined above, and `points` and `triangles` give the example. [Lean statement](statement.lean)
- `OMA.Mo81109.support_iff` proves the equivalence under the hypothesis that every index belongs to a member of the family. The lemmas `ray_mem` and `cone_convex` give the generator membership and cone convexity used there.
- `OMA.Mo81109.example_triangulates` verifies the triangulation. In the same namespace, `independent_triangle` proves affine independence from a nonzero affine determinant, `cover_outer` and `faces_cover` give coverage, and `face_inter_of_integral_separator` and `faces_intersect` give the common-face property.
- `OMA.Mo81109.example_incoherent` proves that the example admits no coherent heights. `OMA.solution` proves the full type of `OMA.S_mo_81109.main` by combining the equivalence and the two facts about the example. [Lean proof](proof.lean)
