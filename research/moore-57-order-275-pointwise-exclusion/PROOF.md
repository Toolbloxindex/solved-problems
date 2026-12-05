# No Faithful SmallGroup(275,3) Action on an srg(3250,57,0,1) Fixes the C11-Fixed Pentagon Pointwise

**Theorem.** Let $\Gamma$ be a simple undirected strongly regular graph with parameters $(3250,57,0,1)$, and let $G=Z\times(K\rtimes\langle t\rangle)\cong\operatorname{SmallGroup}(275,3)$, with $Z=C_5$, $K=C_{11}$ and $t$ of order five acting nontrivially on $K$. There is no faithful action of $G$ on $\Gamma$ that fixes the $K$-fixed pentagon pointwise. Thus a faithful action of this type would act on that pentagon by rotations with kernel $H=ZK$.

## Source and scope

Yawara Ishida, order-275 tracker and problem context. Tomás Correia, statement author for this result. The rotating action and the existence of the degree-57 Moore graph remain open. The proof combines a written graph reduction with exact finite enumeration.

## Proof

### Eleven fixed copies

Use the prime-order fixed-subgraph classification recorded by Yawara Ishida in Lemma 2.2(4),(6). The fixed graph of a generator of $K$ is a pentagon $F$. An order-five element fixing $F$ has fixed graph either $F$ or a Hoffman–Singleton graph through $F$. In the pointwise case, any nonidentity $z\in Z$ has its fixed vertices off $F$ in free $K$-orbits, since $z$ commutes with $K$. The Hoffman–Singleton alternative would give 45 such vertices, which is not divisible by 11. Thus both $Z$ and $K$ act freely off $F$. An element of $H$ with nontrivial $K$ component has a power of order 11, so $H$ acts freely off $F$ as well. [Ishida, arXiv:2606.29183v2](https://arxiv.org/html/2606.29183v2)

The five leaf sets $L_p=N(p)\setminus F$ for $p\in F$ are disjoint, each of size 55, and each forms a free $H$-orbit. Let $W$ be the set of vertices at distance two from $F$. Each $w\in W$ has exactly one neighbor in each $L_p$ by common-neighbor uniqueness. There are 54 $H$-orbits on $W$.

On an $H$-orbit stabilized by $t$, the action of $t$ is affine on $H$. Its linear part fixes the $Z$ coordinate and is multiplication by a nonidentity fifth root of unity on the $K$ coordinate. Exactly one central translate of $t$ cancels its central shift, and that translate fixes exactly five vertices of the orbit because the fixed-point equation on $K$ has a unique solution. This applies to every leaf orbit. A translate $u$ that fixes a leaf fixes a Hoffman–Singleton graph $S$ containing $F$. In $S$, each $p\in F$ has five neighbors off $F$, so $u$ is the unique translate that fixes leaves in every leaf orbit. The remaining 20 vertices of $S$ lie in $W$. Every central translate of $t$ that fixes any vertex of $W$ has a Hoffman–Singleton fixed graph through $F$ and must therefore fix a leaf. It follows that exactly four $H$-orbits in $W$ are stabilized, all accounted for by $S$. The remaining 50 $H$-orbits form ten $G$-orbits of size 275.

Choose a generator $k$ of $K$, and put $S_a=k^a S$ for $a\in\mathbf F_{11}$. The copies are disjoint off $F$. Indeed, if $y\in S\setminus F$ and $k^a y\in S$, then $u$ fixes both vertices and conjugates $k^a$ to $k^{qa}$ with $q\ne1$. Freeness implies $a=0$. Since $Z$ commutes with $u$, it preserves $S$, and the copies cover the five leaf orbits and the four stabilized far orbits off $F$.

There are no edges between the off-$F$ parts of distinct copies. For $r,s\in S\setminus F$, the set of labels $\{g\in K:r\sim gs\}$ is invariant under conjugation by $u$. A nonidentity label would give five labels. Their 20 ordered differences among the ten nonidentity elements of $K$ would repeat, so two distinct vertices in the $K$-orbit of $r$ would share two distinct neighbors in the $K$-orbit of $s$. This argument also applies when the two orbits coincide. A quadrangle is impossible. Thus the label set is contained in $\{1\}$. Finally, a vertex outside any $S_a$ has at most one neighbor in it, since two such neighbors are at distance at most two inside $S_a$ and would yield a triangle or quadrangle.

### The necessary orbit matrices

The quotient on the four far $Z$-orbits inside $S$ is $2I_4$. To see this, each far vertex in $S$ has one neighbor in each of the five leaf sets inside $S$, and the corresponding reverse quotient entries are one because all orbits have size five. On the four far rows, the symmetric nonnegative matrix $B$ has row sum two. The Hoffman–Singleton identity $A_S^2+A_S=6I+J$ gives $B^2+B=6I$, since the five leaf contributions cancel the quotient of $J$. Its eigenvalues are $2$ or $-3$, with absolute value at most two by the row sum. Hence $B=2I_4$. The absence of inter-copy edges makes this also the block on the four stabilized $H$-orbits in $W$.

The $H$-orbit quotient $D$ of the induced graph on $W$ has row sum 52 and satisfies $D^2+D=56I+50J$. The original adjacency identity is $A^2+A=56I+J$. The quotient of $J$ on these equal-sized orbits is $55J$, and the five leaf orbits contribute $5J$ to the product. Compress the ten five-cycles of far rows under the complement. The quotient has block form $\left(\begin{smallmatrix}2I_4&5V\\ V^\top&C\end{smallmatrix}\right)$. Here $V\in\mathbb Z_{\ge0}^{4\times10}$ counts neighbors in stabilized far orbits from a vertex in each regular far orbit, and $C\in\mathbb Z_{\ge0}^{10\times10}$ is symmetric. Write $s=V^\top\mathbf1$. The row-sum and quadratic identities give
$$
V\mathbf1=10\mathbf1,\qquad VV^\top=10I+10J,\qquad s\le6\mathbf1,\qquad
C\mathbf1=52\mathbf1-s,
$$
$$
VC+3V=50J,\qquad C^2+C+5V^\top V=56I+250J.
$$
The cap on $s$ follows from the five leaf neighbors and at most one neighbor in each of eleven copies.

**Finite lemma.** No pair of nonnegative integer matrices with these properties has a column of $V$ summing to one or two. Both exact enumerators checked 146 mixed blocks with such a column, up to row and column permutations, and found zero compatible $C$. The searches use the displayed equations alone. See the [exhaustion argument and replay](https://github.com/Toolbloxindex/solved-problems/blob/main/research/moore-57-order-275-pointwise-exclusion/data/stage9/REPLAY.md#finite-exhaustion).

### Four forced misses

Choose $y\in S\cap W$ and put $y'=ky\in S_1\cap W$. The vertices are nonadjacent by off-copy separation, so they have a common neighbor $x$. Neither endpoint has a neighbor in $F$. A vertex in any off-$F$ part of a copy cannot be adjacent to both endpoints, again by off-copy separation. Hence $x$ is in a regular far orbit and has at least two stabilized far neighbors.

For each $q\in\{3,4,5,9\}$, let $i\in\{1,2,3,4\}$ satisfy $u^i k u^{-i}=k^q$, and set $g_q=ku^i$. It sends $y$ to $y'$. The element $g_q$ fixes $S_c$ pointwise for $c=(1-q)^{-1}$ in $\mathbf F_{11}$, because it equals $k^c u^i k^{-c}$. The four fixed copy indices are distinct and avoid 0 and 1. Also $g_qx\ne x$ by regularity. If $x$ had any neighbor $w$ in $S_c$, then $x$ and $g_qx$ would have the two distinct common neighbors $w$ and $y'$. Indeed $g_q$ fixes $w$, preserves the edge from $x$ to $y$, and $y'$ lies outside $S_c$. Thus $x$ misses each of four copies.

The five leaf neighbors of $x$ and its $s_j$ stabilized far neighbors occupy distinct copies, where $j$ is its regular far orbit. Therefore $5+s_j\le7$. The two endpoints give $s_j\ge2$, so $s_j=2$, contradicting the finite lemma. This proves the theorem. For the corollary, Mačaj and Širáň establish in the $q=11$ case of Proposition 8 that $Z$ fixes $F$ pointwise in any action of this group. Thus $H$ lies in the kernel of the action on $F$. The image in the dihedral group of order ten is nontrivial by the pointwise exclusion. It has order five and its kernel is exactly $H$. $\square$ [Mačaj–Širáň, Proposition 8, p. 2396](https://www.academia.edu/178604545/Search_for_properties_of_the_missing_Moore_graph)

This edition builds on Tomás Correia’s campaign Stages 5–6 and 8 (5 December 2026). Mačaj and Širáň give the equitable quotient method and identify the eleven-copy configuration. Dalfó describes the distance partition of a single copy. The four simultaneous misses and their mixed-column obstruction give the exclusion here.

## Credits and license

OpenAI Codex (GPT-6 family) developed the proof, code and exposition on 5 December 2026 UTC. A separate OpenAI Responses API session (gpt-6.2-sol high) reviewed the argument and implemented an independent checker. OpenAI Codex prepared and verified this edition. Tomás Correia takes responsibility for the content as published.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); Lean code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
