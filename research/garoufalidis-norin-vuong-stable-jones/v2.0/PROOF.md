# Induced-subgraph degree bounds and the fourth and fifth Euler exponents of stable colored Jones tails

Tomás Correia · Independent researcher · [www.tomdco.com](https://www.tomdco.com/)  
9 December 2026 · Version 2.0

## Abstract

The stable colored Jones tail of an alternating link has a multiplicative expansion indexed by the induced subgraphs of its reduced Tait graph. We prove that the factor of a connected graph starts at degree at least one less than its vertex count. Consequently each Euler exponent of order at least two is an integer linear combination of induced counts of graphs on at most one more vertex than the order. The proof bounds the order of edge-subset coefficients in the planar state sum by the rank of a spanning forest. This proves the product and locality conjectures of Garoufalidis, Norin and Vuong. An exact computation on graphs with at most six vertices then gives their conjectured fourth and fifth Euler exponents. Factors of disconnected graphs and graphs with a clique separator are identically one. For a complete bipartite graph with one part of size two and the other of size at least two, the degree bound is attained with coefficient one. Independent AI review checked the written proofs and exact computations. Human specialist review is pending.

## Introduction

The stable tail of the colored Jones polynomials of an alternating link is determined by its reduced Tait graph. Dasbach and Lin computed the first stable coefficients, and Garoufalidis and Lê gave a state sum for the entire tail. Garoufalidis, Norin and Vuong expressed the first four coefficients in terms of induced counts and conjectured bounds on the size of the graphs needed in each degree. They also proposed formulas for the fourth and fifth Euler exponents, supported by the finite checks in their Appendix A. [Dasbach and Lin, Theorem 4.4](https://doi.org/10.1112/S0010437X06002296) · [Garoufalidis and Lê, Theorem 2 and Corollary 2](https://link.springer.com/article/10.1186/2197-9847-2-1) · [Garoufalidis, Norin and Vuong, Theorem 1.3, Conjectures 1.5, 1.7 and 1.8 and Appendix A](https://arxiv.org/abs/1309.5867v2)

Garoufalidis and Lê report all-orders polynomiality of the tail coefficients in induced plane subgraph counts, citing the 2014 preprint *Graph counting and the stable coefficients of the Jones polynomial* by Stavros Garoufalidis and Sergey Norin. The published description specifies neither the $k+1$ vertex bound for Euler exponents nor the $|V(H)|-1$ lower bound on factor degree, and gives no universal fourth or fifth exponent formula. The scope of the unavailable preprint remains unresolved. [Garoufalidis and Lê, §1.9, p. 11 and reference 42](https://link.springer.com/article/10.1186/2197-9847-2-1)

All graphs below are finite and simple. For a nonempty planar graph $G$, let $\Phi_G$ be the stable tail in the normalization of Garoufalidis, Norin and Vuong and set $R(G)=(1-q)^{|V(G)|-|E(G)|-1}\Phi_G(q)$. Put $R(\varnothing)=1$. Write $i(H,G)$ for the number of vertex subsets inducing a copy of $H$, and define
$$
\Psi_H(q)=\prod_{W\subseteq V(H)}R(H[W])^{(-1)^{|V(H)|-|W|}}. \tag{1}
$$
Call a connected graph irreducible if it has no vertex or edge connected-sum decomposition into two proper graphs. Write $C_k(G)$ for the exponent of $1-q^k$ in the Euler expansion of $R(G)$.

**Theorem 1 (Induced-subgraph locality).** For every nonempty connected planar graph $H$, the factor $\Psi_H$ belongs to $1+q^{|V(H)|-1}\mathbb Z[[q]]$. The universal product
$$
R(G)=\prod_{H\ {\rm connected,\ irreducible}}\Psi_H^{i(H,G)}
$$
holds for every planar graph $G$, with the product indexed by isomorphism classes. For each $k\ge2$, the exponent $C_k(G)$ is an integer linear combination of the induced counts of irreducible planar graphs on at most $k+1$ vertices. Together with the vertex and edge gluing laws for $\Phi_G$, this proves Conjectures 1.7 and 1.8. [Garoufalidis, Norin and Vuong, Conjectures 1.7–1.8 and Eq. (11)](https://arxiv.org/pdf/1309.5867v2#page=6)

**Theorem 2 (Fourth and fifth exponents).** For every planar graph $G$, let $c_3$ count induced triangles and let $c_{j,i}=i(Gv^j_i,G)$, where the graphs $Gv^j_i$ are indexed as in Figures 1, 10 and 11 of Garoufalidis, Norin and Vuong. Then
$$
\begin{aligned}
 C_4 &= c_3-c_{4,1}+5c_{4,2}+c_{5,1}-c_{5,2}-2c_{5,3}-3c_{5,4},\\
 C_5 &= c_3-c_{4,1}+12c_{4,2}+c_{5,1}-4c_{5,3}-9c_{5,4}\\
     &\quad-c_{6,1}+c_{6,2}-2c_{6,3}-c_{6,4}+2c_{6,5}+3c_{6,6}\\
     &\quad+4c_{6,8}-4c_{6,9}+2c_{6,10}+c_{6,11}-3c_{6,12}+4c_{6,13}
                   +c_{6,14}\\
     &\quad-5c_{6,16}-16c_{6,18}+c_{6,19}.
\end{aligned}
$$
These are Eqs. (9) and (10) of Conjecture 1.5. [Garoufalidis, Norin and Vuong, Conjecture 1.5](https://arxiv.org/pdf/1309.5867v2#page=5)

**Theorem 3 (Clique separators).** The factors in (1) give the unique isomorphism-invariant assignment $\Psi_H\in 1+q^2\mathbb Z[[q]]$, with $\Psi_\varnothing=1$, satisfying $R(G)=\prod_{H\ne\varnothing}\Psi_H^{i(H,G)}$ for every planar graph $G$. If $H$ is disconnected, or deleting a clique of $H$ leaves at least two nonempty components, then $\Psi_H=1$.

**Theorem 4 (Sharpness).** For every integer $r\ge2$, the factor of the complete bipartite graph with parts of size two and $r$ satisfies
$$
\Psi_{K_{2,r}}(q)=1+q^{r+1}+O(q^{r+2}).
$$

Theorems 3 and 4 were proved in the first version. Here we write the unrooted state sum as a multiaffine interpolation of tails of edge-deleted graphs. Integer layers of the face heights bound the order of each edge-set coefficient by its spanning-forest rank. The logarithm leaves only connected edge supports, and vertex-subset inversion retains those that use every vertex. The resulting locality reduces the fourth and fifth formulas to a computation on irreducible graphs of at most six vertices. For clique separators we apply gluing on every induced subgraph and cancel the proper-subset terms. The complete bipartite calculation takes a finite difference of the logarithm of the explicit pretzel tail. [Correia, Theorems 1–2 and §§2–3](https://doi.org/10.5281/zenodo.24994370) · [Garoufalidis and Vuong, Remark 2.2(b)](https://arxiv.org/pdf/1304.1071v3#page=8) · [Hajij, Corollary 6.5](https://arxiv.org/pdf/1308.2369v4#page=29) · [Elhamdadi and Hajij, Proposition 6.2](https://arxiv.org/pdf/1512.00129v4#page=19)

## Proof of Theorem 1

### The state sum without a root-vertex constraint

Work on the sphere and designate one face as outer. Let $G$ initially be connected and have at least one edge. Write $a_f$ for the face heights, with $a_\infty=0$, and $b_v$ for the vertex heights. These are integers satisfying $a_f+b_v\ge 0$ at every corner. The degree $\ell_f$ of a face counts edges with multiplicity along its boundary walk. Write $(q)_j=\prod_{i=1}^j(1-q^i)$ and $(q)_\infty=\prod_{i\ge1}(1-q^i)$. For an edge $e=uv$ with adjacent faces $f,g$, possibly the same, put

$$
M_e=\frac{(q)_\infty}{1-q}\,
\frac{q^{((a_f+b_u)(a_f+b_v)+(a_g+b_u)(a_g+b_v))/2}}
{\big((q)_{a_f+b_u}(q)_{a_f+b_v}(q)_{a_g+b_u}(q)_{a_g+b_v}\big)^{1/2}}.
\tag{2}
$$

Square roots of series with constant term one are taken with constant term one over $\mathbb Q$. Let $B=2\sum_v b_v+\sum_f(\ell_f-2)a_f$. The standard rooted sum for $R(G)$ is

$$
(1-q)^{|V(G)|-1}\sum_{a,b:\,b_r=0}(-1)^Bq^{B/2}\prod_e M_e,
\tag{3}
$$

where $r$ is a vertex of the outer face. A corner is a sector between consecutive edge sides. A face can occur more than once at a vertex. Each corner occurs twice in the factors under square roots, once for each side of the sector. The quadratic exponent in (2) expands to the face terms and edge terms of the standard exponent. This gives (3) from Eq. (1) and Eqs. (22)–(23) of Garoufalidis, Norin and Vuong. [Garoufalidis, Norin and Vuong, Eq. (1), §3.1 and Eqs. (22)–(23)](https://arxiv.org/pdf/1309.5867v2#page=10) · [Garoufalidis and Vuong, §1.1 and Eqs. (1)–(3)](https://arxiv.org/pdf/1304.1071v3#page=2)

We first establish the convergence bound needed here and in the edge expansion. Use $\nu$ for order in $q$, allowing half-integer values. Put $m_v=\min_{f\ni v} a_f$ and $s_v=b_v+m_v\ge0$. If edge $e$ has unequal face heights $a_f,a_g$, both corner heights on the higher side are at least $|a_f-a_g|$. Thus $\nu(M_e)\ge |a_f-a_g|/2$. This bound also holds when the heights are equal. Define

$$
L=\frac B2+\frac12\sum_{e=uv}|a_f-a_g|
 =\sum_v s_v+\sum_e\max(a_f,a_g)-\sum_f a_f-\sum_v m_v.
\tag{4}
$$

For each integer $k$, let $X_k$ be the union of the closed faces with $a_f\ge k$, with their edges and vertices. Let $p_k$ be the number of vertices incident to a face in $X_k$ and a face outside it. Let $c_k$ be the number of connected components of $X_k$. Then

$$
L=\sum_v s_v+\sum_{k\in\mathbb Z}\big(p_k-\chi(X_k)+2\mathbf 1_{k\le0}\big).
\tag{5}
$$

Indeed, for each height $h$, $h=\sum_{k\in\mathbb Z}(\mathbf 1_{h\ge k}-\mathbf 1_{k\le0})$. In (4) the edge term at level $k$ counts the edges of $X_k$, the face term counts its faces, and the vertex term counts the vertices all of whose incident faces belong to $X_k$. Using Euler's formula for the full map gives (5). The layer expression is zero for an empty or full $X_k$ since the outer face has height zero.

For a nonempty proper $X_k$, $\chi(X_k)\le c_k$. One proof uses the cellular chain complex over the rationals. A two-cycle in the sphere has equal coefficients on all faces, by comparing the coefficients across each edge and using connectedness of the planar dual. A two-cycle supported on a proper set of faces is therefore zero. The same holds for $X_k$, giving $\chi(X_k)=c_k-\dim H_1(X_k;\mathbb Q)$. Each component of a nonempty proper $X_k$ has a boundary edge. To see it, follow a dual path from one of its faces to an unselected face, and use the first edge at which the path leaves the selected faces. Its two distinct endpoints belong to that component and contribute to $p_k$. In particular $p_k\ge 2c_k$. Thus (5) bounds $L$ below by $\sum_v s_v$ plus the number of nonempty proper layers. Since $a_\infty=0$, the number of these layers is $\max_f a_f-\min_f a_f$. A bound on $L$ bounds all the face heights, all $s_v$, and then all vertex heights. It follows that all states contributing through any fixed degree form a finite set even without fixing $b_r$. The same convergence applies if each $M_e$ is replaced by $I_e=\mathbf 1_{a_f=a_g}$ or by $D_e=M_e-I_e$, since each satisfies the bound $\nu\ge |a_f-a_g|/2$.

Garoufalidis and Vuong's unrooted state sum gives the following formula after normalization. We include a path-limit derivation for the connected plane maps used in the deletion argument. [Garoufalidis and Vuong, Remark 2.2(b), Eq. (8)](https://arxiv.org/pdf/1304.1071v3#page=8)

The formula is

$$
R(G)=(1-q)^{|V(G)|}\sum_{a,b}(-1)^Bq^{B/2}\prod_e M_e.
\tag{6}
$$

For the proof put $\pi_y=(1-q)q^y$ and $T_{xy}=(q)_\infty q^{(x+1)y}/((q)_x(q)_y)$ for $x,y\ge0$. A path in the outer face has both adjacent face heights zero, so (2) on one path edge is $T_{xy}/\pi_y$. The row sums of $T$ are one. Indeed $\sum_{y\ge0} q^{(x+1)y}/(q)_y=(q)_x/(q)_\infty$, by grouping partitions with all parts at least $x+1$ by their number of parts. Reversibility follows from $\pi_xT_{xy}=\pi_yT_{yx}$, so $\pi$ is stationary. Put $P_{xy}=\pi_y$, and $U=T-P$. Then $TP=PT=P^2=P$ and $T^d=P+U^d$ for every $d\ge1$. Since $\nu(U_{xy})\ge\max(1,y)$, we have $\nu((U^d)_{xy}/\pi_y)\ge d-1$. The order bound on $U$ follows from the factor $q^y$ for $y\ge1$ and cancellation of the constant coefficient for $y=0$. These products are coefficientwise finite, since each factor has order at least its destination index.

Attach a path of length $d$ in the outer face at $r$ and use its new endpoint as root, of height zero. The vertex gluing law and the one-edge value make the normalized tail unchanged. Summing the added path in (3) gives exactly the right side of (6) with the extra factor $(T^d)_{0,b_r}/\pi_{b_r}$ in each summand. In fact the $d-1$ internal path vertices each get the weight $\pi$ after distributing the normalization, and each path edge has weight $T_{xy}/\pi_y$ in the direction from the new root towards $r$. The original exterior still has face height zero. The extra factor differs from one by a series of order at least $d-1$, uniformly in $b_r$. The convergence bound for (6) permits the coefficientwise limit, proving (6). [Garoufalidis, Norin and Vuong, Lemma 3.2 and Eq. (25)](https://arxiv.org/pdf/1309.5867v2#page=11)

For an isolated vertex use one outer face of degree zero and the condition $b_v+a_\infty\ge0$. Formula (6) then gives $(1-q)\sum_{b_v\ge0}q^{b_v}=1$. For disconnected graphs, (6) is taken as the product of the connected component expressions, each with its own chosen outer face. This agrees with $R$ by the disjoint-union gluing law. An empty graph contributes one.

### Edge deletion in the interpolating sum

For each $e\in E(G)$ introduce an indeterminate $t_e$ and replace $M_e$ in (6) by $I_e+t_eD_e$, with $I_e,D_e$ as above. Write $Z_G(\mathbf t)$ for the resulting multiaffine polynomial. For disconnected graphs use the product over the components. We claim that for any $F\subseteq E(G)$,

$$
Z_G(\mathbf 1_F)=R((V(G),F)).
\tag{7}
$$

Here the vector has entry one on $F$ and zero otherwise. To prove (7), delete each edge with zero variable. If it is a nonbridge, its adjacent faces are distinct and $I_e$ identifies their heights. The merged face has degree $\ell_f+\ell_g-2$, so its term in $B$ is the sum of the two previous face terms. The corner conditions and the retained weights agree, as does the outer-face height convention.

If the edge is a bridge, both adjacent faces have the same height $a$. Keep the outer face in the component on its side of the split, or in either component if the bridge was on the outer face. The other component uses the face incident to the removed bridge as its distinguished face. Before shifting its heights both new copies of the old adjacent face have height $a$. Their degrees sum to the old degree minus two, even when one component is a single vertex. Therefore the old $B/2$ is the sum of the two new expressions $B_i/2$ plus $2a$. In a connected component, adding $c$ to every face height and subtracting $c$ from every vertex height changes $B_i/2$ by $-2c$, since $\sum_f(\ell_f-2)/2=|E|-|F|=|V|-2$. Set $c=-a$ in the second component. This makes its distinguished face zero and absorbs $2a$. The change preserves all corner heights, retained weights and signs. The normalization $(1-q)^{|V|}$ splits between the components. The two sets of variables after this shift are independent, with a reversible correspondence to the old variables satisfying the edge deletion. This proves (7) by repeated deletion. The preceding argument also works with indeterminates on retained edges, with outer faces inherited as specified.

For $F\subseteq E(G)$ write $\beta(F)$ for the coefficient of $\prod_{e\in F}t_e$ in $Z_G$. By (7) and Boolean inversion it equals

$$
\beta(F)=\sum_{S\subseteq F}(-1)^{|F|-|S|}R((V(G),S)).
\tag{8}
$$

In particular $\beta(\varnothing)=1$ and all $\beta(F)$ are integral series in integer degrees. To estimate $\beta(F)$ we may start with the spanning subgraph on $F$ and take the coefficient of all its edge variables, by the same formula (8). This avoids a choice of faces inherited from edges outside $F$.

### The spanning-forest degree bound

For a set of edges $F$, let $r(F)$ be its spanning-forest rank, the number of vertices minus the number of components of $(V(G),F)$, counting isolated vertices. We prove

$$
\nu(\beta(F))\ge r(F).
\tag{9}
$$

It suffices to prove the bound $|V|-1$ on a connected spanning component with edges, using the product of the component expressions. Each term in its coefficient of full edge support uses $D_e$ at every edge. If the two face heights at $e$ coincide and at least one endpoint has corner height zero, call $e$ an element of $J$. Then $M_e$ has constant coefficient one, and $\nu(D_e)\ge1$. All other edges still satisfy $\nu(D_e)\ge|a_f-a_g|/2$. Each term of full edge support therefore has order at least $L+|J|$.

We show that this quantity pays for the rank of the whole graph. Put $z_v=-b_v$, so $s_v=m_v-z_v$. At each nonempty proper level $k$ and in each component of $X_k$, connect all its boundary vertices by an abstract tree and include all vertices of that component with $z_v<k\le m_v$ in the tree. At a full level, use a tree on just the vertices with $z_v<k\le m_v$ if there are any. An empty level contributes no tree. For a proper nonempty level, the number of tree edges required for the boundary vertices is $p_k-c_k$. This is at most the corresponding summand in (5), since $\chi(X_k)\le c_k$. Each additional vertex costs at most one edge and can be charged to one of the $s_v$ levels for that vertex. These additions are disjoint from the boundary vertices at that level, because $k\le m_v$ means that all its incident faces are selected. Include every edge in $J$ as well, at a cost of $|J|$.

The resulting abstract edges connect the endpoints of every original edge. For unequal face heights choose an integer $k$ strictly above the lower height and at most the higher one. Both endpoints are boundary vertices of the same component of $X_k$, since the original edge belongs to $X_k$. If the edge has equal face heights $a$ and belongs to $J$, it was included directly. In the remaining case $z_u<a$ and $z_v<a$. At the level $k=1+\max(z_u,z_v)\le a$ both endpoints lie in the same component of $X_k$. Each is either on the boundary or is one of the added vertices, since each has $z_v<k$ and a vertex of $X_k$ off the boundary has $m_v\ge k$. This connects the endpoints in all cases. Because the original graph is connected, the abstract edges have rank $|V|-1$. Their number is bounded by $L+|J|$. This proves (9).

### Connected support and induced inversion

The empty coefficient of $Z_G$ is one, and by (9) every nonempty edge coefficient has positive order. We may thus take the formal logarithm $\log Z_G$ in the ring of $q$-series whose coefficients are polynomials in the $t_e$. If $F$ has at least two nonempty edge components, specialize all variables off $F$ to zero. The specialized polynomial factors over the components by (7), since the two multiaffine polynomials agree on every Boolean input and $R$ is multiplicative over components. Its logarithm is the sum of the logarithms for the components. It follows that any monomial with a nonempty edge support in $\log Z_G$ has connected support.

Furthermore, every contribution to a monomial of support $F$ in the logarithm is a rational multiple of a product of coefficients $\beta(F_i)$ in which $\bigcup_i F_i=F$. By (9), its order is at least $\sum_i r(F_i)\ge r(F)$. The last inequality follows by taking a spanning forest in each $(V,F_i)$: the union of these forests has the same components as $(V,F)$, so their total size is at least $r(F)$. Thus if a monomial in $\log Z_G$ has support $F$, it has order at least $|V(F)|-1$, where $V(F)$ is the set of endpoints of its edges.

For a subset $W$ of vertices, set $t_e=1$ on the edges with both endpoints in $W$ and $t_e=0$ on all other edges. By (7), $Z_G$ specializes to $R(G[W])$, since the extra isolated vertices have normalized value one. The alternating vertex sum of these specializations of $\log Z_G$ equals $\log\Psi_G$ from (1). A monomial in this sum survives exactly when $V(F)=V(G)$, by the alternating sum over all $W$ containing its endpoints. Exponentiation proves the order bound. For the one-vertex graph the factor is one by (6).

The product and cancellation proved below leave only connected irreducible factors. Finally, the unique Euler expansion of a unit in $1+q\mathbb Z[[q]]$ is obtained by successively removing its first nonconstant term with an integer power of $1-q^k$. Each factor in the product contributes zero at every order below its valuation bound. Collecting the remaining factors proves the statement on $C_k$. [Garoufalidis, Norin and Vuong, Lemmas 1.4 and 3.2](https://arxiv.org/abs/1309.5867v2) · [Hajij, Eq. (6.5)](https://arxiv.org/pdf/1308.2369v4#page=28)

## Proof of Theorem 2. The fourth and fifth exponents

Fix $k=4$ or $k=5$. The difference between $C_k$ and the proposed right side is a linear combination of induced counts of connected irreducible graphs on at most $k+1$ vertices. This follows from Theorem 1 and the explicit size of the graphs in the proposed formulas. Evaluate this difference at each of those graphs in increasing order of size. Once its coefficients on smaller graphs vanish, evaluating at a graph of the current size gives its own coefficient, because it contains one copy of itself and zero copies of the other graphs of the same size. Thus it suffices to check equality on those graphs. The normalized tail is one on the single vertex and the single edge.

We use the graph classes of Figures 1, 10 and 11 in the original paper. Through degree five, the values in the table are obtained both from the rooted state sum and from (6). The same values result from counting subsets that induce the graphs in the two formulas. The appendix specifies the enumeration and replay. [Garoufalidis, Norin and Vuong, Eqs. (9)–(10), Figs. 1, 10 and 11 and Appendix A](https://arxiv.org/abs/1309.5867v2)

| Graph order | Pairs of fourth and fifth exponents in graph-index order |
| --- | --- |
| 3 | $(1,1)$ |
| 4 | $(-1,-1)$, $(9,16)$ |
| 5 | $(1,1)$, $(-4,-3)$, $(-2,-4)$, $(0,-6)$, $(17,31)$ |
| 6, indices 1–10 | $(-10,-7)$, $(1,2)$, $(-9,-13)$, $(0,-1)$, $(4,6)$, $(3,6)$, $(6,11)$, $(6,10)$, $(-8,-20)$, $(0,2)$ |
| 6, indices 11–19 | $(-5,-5)$, $(-8,-20)$, $(-1,3)$, $(-3,-6)$, $(8,9)$, $(-7,-28)$, $(25,46)$, $(-13,-65)$, $(-7,-4)$ |

## Proof of Theorem 3. Clique separators

All series and products below are formal. For nonempty $G$, the coefficient of $q$ in $\Phi_G$ is $|V(G)|-|E(G)|-1$, so $R(G)$ is a unit with zero linear coefficient. The disjoint-union law in Lemma 3.2(b) gives $(1-q)\Phi_{G_1\sqcup G_2}=\Phi_{G_1}\Phi_{G_2}$ for nonempty pieces. The normalization makes $R$ multiplicative. At a shared vertex or edge the gluing laws give $R(G)=R(G_1)R(G_2)$, since the normalizing exponent $1-|V|+|E|$ vanishes on a vertex and an edge. At a facial triangle $K_3$ the law is
$$
 \Phi_G\Phi_{K_3}=\Phi_{G_1}\Phi_{G_2}.
$$
This is the graph version of Hajij's Eq. (6.6), using his normalized tail from Remark 6.1 and choosing the sign with constant coefficient one. Repeated boundary edges in the gluing picture may be identified because the tail is invariant under reducing parallel edges. The normalization gives the corresponding identity $R(G)R(K_3)=R(G_1)R(G_2)$, by inclusion-exclusion for vertices and edges. These laws include the case of extra disconnected components and cut-vertex blocks on either side. For the triangle identity one applies the law to the unique two-connected block containing the triangle on each side. Their union is two-connected, and the other blocks on both sides contribute by vertex multiplicativity. For an edge one uses the block containing the edge, with a single-edge block contributing one. [Garoufalidis, Norin and Vuong, Eqs. (3), (6) and Lemma 3.2](https://arxiv.org/abs/1309.5867v2), [Hajij, Remark 6.1 and Eqs. (6.5)–(6.6)](https://arxiv.org/pdf/1308.2369v4#page=27).

The expression (1) is isomorphism-invariant and lies in $1+q^2\mathbb Z[[q]]$. Multiplying over all induced vertex sets $U\subseteq V(G)$ collects the factor $R(G[S])$ with exponent
$\sum_{S\subseteq U\subseteq V(G)}(-1)^{|U|-|S|}$.
The exponent is zero unless $S=V(G)$, when it is one. Grouping by induced isomorphism type gives the expansion. Conversely the factor for $G$ occurs once in the expansion on $G$, and all other factors come from proper vertex sets. This forces the assignment by induction on the vertex count.

Suppose $H=H_1\cup H_2$, where $V_1$ and $V_2$ are the vertex sets of the two proper induced pieces and their intersection $Q$ is empty or a clique on at most three vertices. Assume in the triangular case that the pieces lie on opposite sides of the triangle in a plane embedding. There are no edges between the two exclusive parts. For each $S\subseteq V(H)$, restricting the two pieces gives a gluing along $S\cap Q$. If this intersection is the whole triangle, the induced pieces still have it as a facial boundary on the gluing side. Thus the laws above give
$$
 R(H[S])\,R(H[S\cap Q])
   =R(H[S\cap V_1])\,R(H[S\cap V_2]).
$$
For every function $F$ from subsets of a proper vertex set $W$ to the multiplicative group of units,
$$
 \prod_{S\subseteq V(H)}F(S\cap W)^{(-1)^{|V(H)|-|S|}}=1
$$
by pairing the subsets that differ in one vertex outside $W$. Applying this three times, with $W=Q,V_1,V_2$, gives $\Psi_H=1$. This handles disconnected graphs, cut vertices and clique separators of size two.

Now assume $H$ is connected and has no clique separator of size one or two. Let $Q$ be a separating triangle. Every component of $H-Q$ has neighbors at all three vertices of $Q$. A proper subset of neighbors would itself be a smaller clique separator. In a plane embedding each component lies on one side of the triangle. On a given side, choose one edge from each corner to one such component. Join the three interior endpoints by a tree in the component and discard branches that do not lead to a corner. This gives an embedded tree with the three corners as its leaves and all other points in the open disk. The three branches of this tree divide the disk into regions each incident to only two corners. Another component in that disk could then reach at most two corners without crossing the tree. There is consequently one component on each side. Cutting along the triangle gives the required facial gluing.

A nonempty planar clique has at most four vertices. If a clique on four vertices separates $H$, any component off that clique lies in one of the four triangular faces of the embedded complete graph. The three corners of that face separate the component from the fourth clique vertex. The preceding cases therefore cover every clique separator.

## Proof of Theorem 4. Complete bipartite factors

Write $P_j=R(K_{2,j})$ for $j\ge0$, including the two isolated vertices at $j=0$. For $j\ge2$, the graph is $L_{j-1}$ in Elhamdadi and Hajij's Fig. 13. The upper and lower vertices are joined by $j$ internally disjoint paths of length two, with one on the left and $j-1$ on the right. With the reduced normalization and constant term one, their Proposition 6.2, Eq. (6.7), gives
$$
 P_j=(1-q)^{1-j}(q)_\infty^{\,j}\sum_{i\ge0}\frac{q^i}{(q)_i^j},
 \qquad (q)_i=\prod_{a=1}^i(1-q^a).
$$
For $j=0$, the geometric series gives $P_0=1$. For $j=1$, the sum is $1/(q)_\infty$, by sorting partitions by their number of parts, so the displayed expression gives $P_1=1$, as required for a tree. [Elhamdadi and Hajij, §6, Fig. 13 and Proposition 6.2](https://arxiv.org/pdf/1512.00129#page=17).

Put $w_i=(1-q)q^i$, $X=(q)_\infty/(1-q)$ and $Y_i=(q)_i^{-1}-1$. Then
$$
 P_j=X^j\left(1+\sum_{\ell=1}^{j}\binom{j}{\ell}\mu_\ell\right),
 \qquad \mu_\ell=\sum_{i\ge0}w_iY_i^\ell .
$$
Here $Y_0=0$, and every $Y_i$ for $i\ge1$ starts with $q$. Thus each $\mu_\ell$ starts with $q^{\ell+1}$ with coefficient one, coming from $i=1$. These sums converge as formal series because the powers of $q$ in $w_i$ tend to infinity.

Subsets missing either of the two vertices in the first part induce forests, and $R=1$ on forests by the vertex and disjoint-union gluing laws. Taking logarithms of the Möbius product therefore yields
$$
 \log\Psi_{K_{2,r}}=\sum_{j=0}^{r}(-1)^{r-j}\binom{r}{j}\log P_j .
$$
The right side is the $r$-th forward difference at zero. It kills the term $j\log X$ because $r\ge2$.

Let $U(j)=\sum_{\ell\ge1}\binom{j}{\ell}\mu_\ell$, where in each degree the sum is finite. We may take coefficients in $\mathbb Q[j][[q]]$. A term in $U(j)^t$ with indices $\ell_1,\dots,\ell_t$ has polynomial degree at most $\ell_1+\cdots+\ell_t$ and starts at $q^{\ell_1+\cdots+\ell_t+t}$. Hence $[q^m]\log(1+U(j))$ has degree at most $m-1$, and the terms with $t\ge2$ have degree at most $m-2$. The forward difference kills all degrees below $r$, so $\log\Psi_{K_{2,r}}$ vanishes through $q^r$. At $q^{r+1}$ the sole term of degree $r$ is $\binom{j}{r}$, from $\mu_r$, and its $r$-th forward difference is one. Exponentiation preserves that first nonzero coefficient and gives Theorem 4.

## References

- Tomás Correia, *Trivial induced colored Jones tail factors for disconnected graphs and graphs with clique separators, and sharp degree for complete bipartite graphs with parts two and at least two*, version 1.0, 9 December 2026. [Zenodo](https://doi.org/10.5281/zenodo.24994370)
- Cody Armond and Oliver T. Dasbach, *Rogers–Ramanujan type identities and the head and tail of the colored Jones polynomial*, 2011. [arXiv](https://arxiv.org/abs/1106.3948)
- Oliver T. Dasbach and Xiao-Song Lin, *On the head and the tail of the colored Jones polynomial*, Compositio Mathematica 142 (2006), 1332–1342. [DOI](https://doi.org/10.1112/S0010437X06002296)
- Mohamed Elhamdadi and Mustafa Hajij, *Pretzel Knots and q-Series*, Osaka J. Math. 54 (2017), 363–381. [Journal copy](https://doi.org/10.18910/61896) · [arXiv v4](https://arxiv.org/abs/1512.00129v4)
- Stavros Garoufalidis and Thang T. Q. Lê, *Nahm sums, stability and the colored Jones polynomial*, Research in the Mathematical Sciences 2 (2015), article 1. [DOI](https://doi.org/10.1186/2197-9847-2-1)
- Stavros Garoufalidis, Sergey Norin and Thao Vuong, *Flag algebras and the stable coefficients of the Jones polynomial*, European Journal of Combinatorics 51 (2016), 165–189. [DOI](https://doi.org/10.1016/j.ejc.2015.05.001)
- Stavros Garoufalidis and Thao Vuong, *Alternating knots, planar graphs and q-series*, Ramanujan Journal 36 (2015), 501–527. [arXiv v3](https://arxiv.org/abs/1304.1071v3)
- Mustafa Hajij, *The tail of a quantum spin network*, Ramanujan Journal 40 (2016), 135–176. [DOI](https://doi.org/10.1007/s11139-015-9705-9)

## Appendix: Verification

### Carried forward
| Source | Theorem | Location |
| --- | --- | --- |
| 10.5281/zenodo.24994370 | Theorem 1 | Theorem 3 and its proof. Appendix A.2, triangle-sum replay. |
| 10.5281/zenodo.24994370 | Theorem 2 | Theorem 4 and its proof. Appendix A.2, bipartite and independent leading-coefficient replays. |
| Locality argument | Theorem 1 | Theorem 1 and its proof. Appendix A.1, edge-deletion checks. |
| Exponent census | Theorem 2 | Theorem 2 and its proof. Appendix A.1, finite census and independent computation. |

### A.1. Locality and the finite reduction

The all-orders locality, separator and sharpness claims have written proofs. The fourth and fifth formulas use exact integer computations following the reduction in Theorem 2. Independent AI review checked the preceding versions of the written arguments and reproduced the finite step from a separate enumeration. That independent computation uses the recorded face walks and a separate transcription of the graph drawings and formula coefficients. Human specialist review and Lean verification are pending.

The census takes all labeled simple graphs on three through six vertices with at least as many edges as vertices and at most $3n-6$ edges on $n$ vertices. A connected irreducible planar graph with at least three vertices has minimum degree two, and Euler's inequality gives the upper bound. Test connectivity after deleting each vertex and each pair forming an edge, as well as connectivity of the original graph. Classify by least edge mask among degree-ordered labelings. For each class represented in the source drawings, check the plane rotation system by its dart walks. For each other class, enumerate all cyclic orders and rule out Euler characteristic two. The independent census instead tests for the three possible Kuratowski subdivisions on at most six vertices: the complete graph on five vertices, that graph with one edge subdivided once, and the complete bipartite graph with both parts of size three. The two censuses give $1,2,5,19$ classes by order. [Garoufalidis, Norin and Vuong, Figs. 1, 9–11](https://arxiv.org/pdf/1309.5867v2#page=26)

For each plane map, the root-free calculation enumerates all face layers with cost at most five in (5), and then all nonnegative vertex surpluses that fit the remaining cost. The rooted calculation enumerates vertex heights first, using the admissible-state bounds for the two-connected plane inputs, and sums face heights independently. Both use exact truncated integer polynomial arithmetic. The independent calculation enumerates the face heights in their bounded box and sums the vertices by monotone increase of surplus. It extracts exponents by logarithmic differentiation and triangular division. Each of the 54 comparisons of an exponent with its induced-count formula succeeds. The author replay also checks deletion and the rank bounds for all 64 spanning subgraphs of the complete graph on four vertices and checks a bridge in a bounded face. [Garoufalidis and Vuong, Theorem 1.2 and Corollary 3.2](https://arxiv.org/pdf/1304.1071v3#page=10)

The nineteen tails in Figure 9 agree with the computation through degree five. Its exponent rows for $Gv^6_{13}$ and $Gv^6_{14}$ give different values from the series in the same rows. The correct pairs $(C_4,C_5)$ are $(-1,3)$ and $(-3,-6)$, respectively, and both satisfy the conjectured formulas. [Garoufalidis, Norin and Vuong, Fig. 9 and Eqs. (9)–(10)](https://arxiv.org/abs/1309.5867v2)

From the source directory with Python 3.14 and its standard library:

~~~sh
set -o pipefail
nice -n 10 python3 -B code/check_locality.py | cmp data/locality-stage3.jsonl -
nice -n 10 python3 -IB checks/check_independent.py
~~~

The JSON Lines certificate records each graph, labeled face walks, the tail and Euler coefficients, and edge-deletion checks. Its SHA-256 is `849d64cc725f03e678c15fec6433217d2e52ce51013ea088d2a3de246f604613`. The two checkers have SHA-256 `0f29c17093a882628614a89aa9bfe62875bf0384bf29fe1543de288e67f3f3d9` and `f9122fadca96f4d92c2de9b0795a24e15a85f53b686ceaf4aa3c2730c1b4eaf8`, respectively.

### A.2. Clique separators and complete bipartite factors

From the same directory:

~~~sh
nice -n 10 python3 -B code/probe.py triangle-sums
nice -n 10 python3 -B code/probe.py bipartite
nice -n 10 python3 -IB checks/check_bipartite.py
~~~

Compare the first two outputs to the JSON Lines files `data/triangle-sums.jsonl` and `data/bipartite.jsonl`, omitting only CPU timing fields. The triangle check tests three separating-triangle examples through degree eight, including two octahedra joined at a face. The bipartite check compares the state sum and the published pretzel series through degree eight for second-part sizes two through seven, and checks the first nonconstant coefficient. The separate integer script uses restricted partitions and triangular division to verify the predicted logarithmic derivative for second-part sizes two through twenty-four. Its recorded output is `data/independent-bipartite.txt`. The original paper and the archived inputs and replay are available in the first version. [Correia, Appendix A and replay archive](https://doi.org/10.5281/zenodo.24994370)

### A.3. Credits and availability

Machine-reviewed written proofs with exact integer computation for the finite census. Human specialist review and Lean formalization are pending. OpenAI Codex (GPT-6, serving variant unspecified, 9 December 2026) assisted with proofs, code, literature checks, drafting and an independent review with separate computations. Gemini 4 Neon independently audited the proofs and replayed the exact checks. A further Codex session prepared this release. The author takes responsibility for the content as published.
