# A spectral obstruction for the residual order-275 action

Internal proof note, 2026-12-05. AI-assisted derivation and checks (OpenAI Responses API, gpt-6.2-sol high). The graph-level proof below is written mathematics, not a Lean formalization or a human-reviewed result. No publication.

**Claim 1 (cyclic order 55).** In a simple undirected strongly regular graph with parameters $(3250,57,0,1)$, suppose $H=K\times Z\cong C_{55}$ acts faithfully, with $|K|=11$ and $|Z|=5$. Every nonidentity member of $H$ fixes precisely the same pentagon $F$. Write $a_1(g)=|\{v:v\sim gv\}|$. Then $a_1(g)=385$ on $Z\setminus\{1\}$ and $a_1(g)=55$ on $H\setminus Z$. The fixed-point assertion is the known part (Mačaj–Širáň, Lemma 15); a proof is included.

**Claim 2 (the order-275 action).** Suppose $G=Z\times(K\rtimes\langle t\rangle)$, where $t$ has order five and acts nontrivially on $K$, acts faithfully on the same graph. If an element of order five outside $H$ rotates $F$ and fixes a Hoffman–Singleton subgraph pointwise, then $Z$ acts freely on that subgraph and sends no vertex there to a neighbor. In particular the alternative “$Z$ sends all 50 vertices to neighbors” is impossible. More explicitly: let $W$ be the vertices at distance two from $F$ (distance to the set), let $D$ be the quotient adjacency matrix of the induced graph on $W$ by $H$, and let $T$ permute its rows by $t$. The only possible pairs
\[
\bigl(|\operatorname{Fix}(T)|,\operatorname{tr}(DT)\bigr)=(4,28),\ (14,23)
\]
are necessary conditions, not existence claims. Neither $C_{55}$ nor $G$ is excluded by this note.

## 1. Cyclic quotient

By [Ishida, Thm. 1.2 and Lemma 2.2](https://arxiv.org/html/2606.29183v2), any nonidentity $k\in K$ fixes a pentagon $F$ and has $a_1(k)=55$; an order-five element fixes no vertices, a pentagon or a Hoffman–Singleton graph. For $1\ne z\in Z$, $K$ acts on $\operatorname{Fix}(z)$ with non-singleton orbits of size 11. The intersection with $F$ is either empty or all five; the fixed-subgraph alternatives and congruence modulo 11 imply that $z$ fixes no vertex off $F$. Thus $H$ acts freely off $F$. The $7$-eigenspace projector of adjacency is rational, and the trace of $g$ on it is $(a_1(g)+8a_0(g)-65)/15$, where $a_0$ counts fixed vertices ([Mačaj–Širáň, Lemmas 3 and 11](https://doi.org/10.1016/j.laa.2009.07.018)). In particular $a_1$ is invariant under coprime powers. If $z$ rotates $F$, the contributions of $F$ to $a_1(z)$ and $a_1(z^2)$ are 5 and 0 in some order; all other contributions are multiples of 55 because $H$ is abelian and free off $F$. This contradicts equality of the two counts. Thus $H$ fixes $F$ pointwise.

For each $x\in F$, let $L_x$ be its 55 neighbors off $F$. The sets $L_x$ are disjoint by girth five and the diameter two of the pentagon. Each is a single free $H$-orbit. No edge lies inside one $L_x$ because any two vertices there share $x$. The remaining vertices form $W$ and split into 54 free $H$-orbits. Every $w\in W$ has exactly one neighbor in each $L_x$: the unique common neighbor of $w$ and $x$ must lie there, since $w$ has no neighbor in $F$. Hence $D$ is symmetric, integral, and has row sum 52. The $W$-block of the quotient of $A^2+A=56I+J$ gives
\[
D^2+D=56I+50J_{54}.
\]
Indeed the five off-block $L_x$ entries in each row are 1, the reverse entries are also 1 by equal orbit size, and the quotient of $J$ on $W$ is $55J_{54}$. Thus $D$ has eigenvalues $52$ on constants and $7,-8$ on their orthogonal complement. Its trace is $15s-372$, where $s$ is the multiplicity of 7.

The induced graph within a free $H$-orbit is an undirected Cayley graph. Two distinct inverse pairs of labels give a quadrangle since $H$ is abelian, so its degree is 0 or 2. For any particular label $g$ its contribution to $a_1(g)$ is 55 per occurrence. There are 10 nonidentity elements of $K$, four of $Z$, and 40 generators of $H$. Write $a_1(g)=55n$ for nonidentity $g\in Z$ and $55m$ for generators of $H$ (constant within each set by powers). The rational trace formula gives $n,m\equiv1\pmod3$. Every displacement counted here is in $W$, since $F$ is fixed and each $L_x$ is independent. Therefore
\[
\operatorname{tr}D=10+4n+40m\le108,\qquad \operatorname{tr}D\equiv3\pmod{15}.
\]
These force $m=1,n=7,s=30$. In particular the two central inverse pairs each occur as internal labels on exactly seven $W$ rows. The other 25 positive diagonal rows use one $K$ or order-55 pair. This proves Claim 1.

## 2. Complement orbits and the two trace candidates

Conjugation by $t$ on $H$ is an automorphism $\alpha$ that fixes $Z$ pointwise and has no nonidentity fixed point in $K$. Every $T$-fixed row has precisely five vertices fixed by exactly one of the representatives $tz^a$ ($a\in\mathbf F_5$ for a fixed generator $z$): the action on the row is affine on $H$, and changing the representative eliminates the $K$ translation, leaving a unique cancelling $Z$ translation. Every fixed vertex of $tz^a$ is on a stabilized $H$-orbit (or in $F$). On every stabilized row the internal $H$-label set is $\alpha$-invariant. Since it has at most two elements, those labels, if present, are in $Z$.

If $t$ fixes $F$ pointwise, all five leaf orbits $L_x$ are stabilized. The unique class representative $tz^a$ fixing vertices in one of them must fix a Hoffman–Singleton graph. Each vertex of $F$ then has five fixed neighbors outside $F$, so this is the same representative for all five leaf orbits. The other four representatives fix just $F$. In $W$ there are exactly four stabilized rows, accounting for the remaining 20 fixed vertices. If $t$ rotates $F$, all fixed vertices of each $tz^a$ lie in $W$. The number $f$ of stabilized rows is the sum over $a$ of $a_0(tz^a)/5$ and is 4 modulo five. The five summands are in $\{0,1,10\}$, so exactly four are 1 and the fifth is 0 or 10. Thus $f=4$ or 14.

When $f=4$, the counts of stabilized rows with each central inverse pair are 2 modulo five (each pair occurs seven times and any non-stabilized rows arrive in fives). Hence each pair occurs twice on the stabilized rows, whose diagonal sum is eight. In the $f=14$ case, the four fixed pentagons force positive diagonals on their four respective rows. The other ten rows meet a fixed Hoffman–Singleton graph in a free $Z$-orbit each. In that graph $a_1(z)=a_1(z^2)$ by rationality of the eigenspace projectors, so the counts of its two internal central pairs are some common $h\in\{0,1,2,3,4,5\}$. Its symmetric quotient has row sum 7 and nonconstant eigenvalues $2,-3$, by the strongly regular identity for parameters $(50,7,0,1)$. Thus $4h=5s'-20$ for an integer $s'$, giving $h=0$ or 5. The four pentagons again contribute two of each pair. So the stabilized diagonal sum $E$ is 8 if $h=0$ and 28 if $h=5$.

The common twisted trace $U=\operatorname{tr}(DT^j)$ for $j=1,2,3,4$ exists for the following reason. For the full quotient by $H$ these traces are averages of $a_1(ht^j)$ over $h\in H$ by the averaging projector onto the invariant subspace. All these cosets consist of elements of order five, and taking the $j$-th power bijects $Ht$ with $Ht^j$; coprime powers preserve $a_1$. To pass to $D$, the subtracted traces on $F$ and the leaf-orbit rows together are independent of $j$. They vanish if $t$ fixes $F$. If $t$ rotates $F$ they sum to 5: for leaves, the quotient entry between $L_x,L_y$ is 0 when $x\sim y$ (girth) and 1 when $x,y$ have distance two on $F$ (unique common neighbor of a point in $L_x$ with $y$). Thus for every power exactly one of the two parts contributes five.

Write $m_T=(54-f)/5$. Every nontrivial complex eigenspace of $T$ has dimension $m_T$ and $D$-trace $(78-U)/5$ by the roots-of-unity projector. Hence $U=78+40m_T-75r$, where $r$ is the multiplicity of 7 on such a space. In each five-cycle of rows denote the common diagonal by $d$ and its two phase entries by $b_1,b_2$. The indicator of these five rows in the Rayleigh bound for $D$ gives
\[
d+2b_1+2b_2\le 7+(52-7)\frac{5}{54}=\frac{67}{6}.
\]
This is even, so at most 10. If the diagonal label pair of a five-cycle is central, the union of its five $H$-orbits is a free $G$-orbit with an internal Cayley graph, and a central inverse pair permits no other pair (commuting pairs would make a quadrangle). Hence $b_1=b_2=0$ and $d=2$ for those cycles. There are exactly two such cycles when $E=8$ and none when $E=28$. Finally $U=E+5\sum b_1=E+5\sum b_2$ and $\sum d=(78-E)/5$. The resulting arithmetic is:

| $f$ | $E$ | admissible $U$ by these bounds | $r$ |
|---:|---:|---:|---:|
| 4 | 8 | 28 | 6 |
| 14 | 8 | 23 | 5 |
| 14 | 28 | 98 | 4 |

## 3. A rank obstruction eliminates the last line

Suppose $(f,E,U)=(14,28,98)$. Let $S$ index the 14 stabilized rows. The ten from the Hoffman–Singleton fixed graph each contain a $Z$-pentagon; in this quotient every off-diagonal entry is at most 1. Indeed a point outside a pentagon cannot have two neighbors in it, since any two of its vertices are either adjacent or already have a common neighbor in the pentagon. The quotient is $2I+A$, where $A$ has zero diagonal and row sum 5. Its strongly regular identity is $A^2+5A=5J$. Distinct nonadjacent rows have five common neighbors, and adjacent rows have none. Thus $A$ is the adjacency of $K_{5,5}$, with sides $P,Q$. Extend $A$ to the 14 rows by zeros on the four other rows.

For a pair of stabilized rows, choose representatives fixed by their respective $tz^a$ classes. The action on the $H$-labels of the block is affine, with linear part $\alpha$. If the classes differ, this action has no fixed labels (nonzero translation in $Z$); if the classes agree, the fixed labels are precisely those in the fixed graph quotient. All other labels are in cycles of five. Thus $D_S=2I+A+5X$. Here $X$ is a symmetric zero-diagonal zero-one matrix: apply the Rayleigh bound to the two-row indicator to obtain $2+D_{ij}\le7+45(2/54)=26/3$, so $D_{ij}\le6$.

The $T$-invariant space of $D$ has dimension 22, with multiplicity $30-4\cdot4=14$ for eigenvalue 7 and multiplicity 7 for $-8$, plus the constant space. Consequently
\[
L= I-X-A/5+J/6
\]
is positive semidefinite of rank at most seven: it is the principal matrix on $S$ of $(7I-D+(5/6)J)/5$, restricted to the invariant space, where the numerator vanishes on constants and the 7-eigenspace. The following elementary argument contradicts this rank bound.

*An edge of $X$ between $P,Q$.* Regard $L$ as a Gram matrix. The sum of the two corresponding vectors has squared norm $4/15$ and each vector has squared norm $7/6$. For any third vertex, its inner product with that sum is $2/15$ on $P\cup Q$ and $1/3$ on the four other vertices, minus its number of $X$-edges to the pair. One or more such edges would violate Cauchy–Schwarz, since $(2/3)^2>(4/15)(7/6)$. Thus the pair is isolated in $X$. Project away the span of its two vectors, whose sum and difference are orthogonal with squared norms $4/15,22/5$. The residual Gram blocks are
\[
I-X_{P\cup Q\setminus\mathrm{pair}}+ss^\top/11,\qquad I-X_{\mathrm{other}}-J/4,\qquad -X_{\mathrm{cross}},
\]
where $s$ has signs $+1,-1$ on the remaining members of $P,Q$. Cauchy–Schwarz forbids all $X$-edges among the four other vertices (inner product $-5/4$, diagonal $3/4$) and across the two residual blocks (inner product $-1$, diagonals $12/11,3/4$). Hence the other block has rank 3 and is orthogonal to the remaining eight vertices. The graph of $X$ has no triangle: the indicator of a triangle gives $3-6+9/6<0$ even before subtracting $A/5$. Every triangle-free graph on six or more vertices has an independent triple (among five other vertices, take three neighbors or three nonneighbors of a vertex). The three independent remaining vertices have a positive definite matrix $I+ss^\top/11$. The total rank is at least $2+3+3=8$.

*No edge of $X$ between $P,Q$.* Within either side $P$ or $Q$ there can be no three-edge path with distinct vertices or three-leaf star. The vectors $(1,2,2,1)$ along such a path or $(3,1,1,1)$ at center and leaves give quadratic form zero for the path or star, or negative if there are extra edges. In the zero case, positive semidefiniteness forces the vector into the kernel, yet its pairing with any vertex of the opposite side is $-6/30\ne0$. Along with the absence of triangles, this forces the components within each side to be isolated vertices, edges, or three-vertex paths. A three-vertex path is also impossible: the vector $(2,3,2,-1,-1)$ on that side (first three entries along the path) gives at most $-5+25/6<0$, whether or not the remaining two vertices are joined. Each side is therefore a matching. On the ten vertices the block diagonal matrix with blocks $I-X_P,I-X_Q$ is positive semidefinite, and $L$ adds a positive definite form in the two side sums (coefficients $1/6$ on the diagonal, $-1/30$ off it). A vector in the kernel must be constant on each matched pair, zero on isolated vertices, and sum to zero on each side. As there are at most two pairs on either side, the nullity is at most two. Again the rank is at least eight.

Both cases contradict the rank bound, finishing Claim 2.

## 4. A reduction for the next lift

The five leaf matchings can all be normalized simultaneously. Assign coordinates in $H$ to each $L_x$ and to each of the 54 free far rows. For each far row take the five coordinates of the leaf neighbors of its representative. For any two distinct leaf types the differences of their coordinates across the 54 columns are distinct, because two distinct far vertices cannot share two neighbors. The one missing difference is the negative sum of the other 54 (the sum of all elements of the odd cyclic group is zero). Hence the ten missing differences are mutually consistent: add a 55th artificial column whose entries are the negatives of the row sums. Resetting the origins of the leaf coordinates to this column makes all missing differences zero. In particular the leaf matchings have label zero, as they account for the unique forbidden difference for each adjacent pair of leaf types. This gives an augmented $5\times55$ difference matrix over $C_{55}$ with all rowwise differences permutations of $H$; the artificial column is not a graph orbit. This reduction does not assert existence or extendibility of any such matrix.
