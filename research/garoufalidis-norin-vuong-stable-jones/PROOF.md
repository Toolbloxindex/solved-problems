# Trivial induced colored Jones tail factors for disconnected graphs and graphs with clique separators, and sharp degree for complete bipartite graphs with parts two and at least two

The normalized stable colored Jones tail of a finite simple planar graph has a unique multiplicative expansion indexed by its induced subgraphs. Using gluing identities and subset inversion, we prove that the factor of a disconnected graph or a graph with a clique separator is the identity series in every degree. For a complete bipartite graph with one part of size two and the other of size at least two, a finite difference of the logarithm of the explicit pretzel tail gives a first nonconstant term with coefficient one and degree one less than the number of vertices. These theorems give partial progress on the degree cutoff conjectured by Garoufalidis, Norin and Vuong.

## Introduction

The stable tail of the colored Jones polynomials of an alternating link can be computed from a reduced Tait graph. Garoufalidis and Lê gave its state-sum formula. Garoufalidis, Norin and Vuong expressed its first four coefficients in terms of induced subgraphs and conjectured an Euler product in which a graph on a given number of vertices can only contribute from a specified degree onward. [Garoufalidis and Lê, Theorem 2 and Corollary 2](https://doi.org/10.1186/2197-9847-2-1), [Garoufalidis, Norin and Vuong, Eq. (1), Theorem 1.3 and Conjectures 1.7–1.8](https://arxiv.org/abs/1309.5867v2).

**Theorem 1.** Let \(G\) be a finite simple planar graph and let \(\Phi_G\) be its stable colored Jones tail in the normalization of Garoufalidis, Norin and Vuong. For a nonempty graph put
\[
 R(G)=\Phi_G(q)(1-q)^{|V(G)|-|E(G)|-1},
\]
and put \(R(\varnothing)=1\). There is a unique isomorphism-invariant assignment \(\Psi_H\) of series in \(1+q^2\mathbb Z[[q]]\) to finite simple planar graphs, with \(\Psi_\varnothing=1\), such that
\[
 R(G)=\prod_{H\ne\varnothing}\Psi_H(q)^{i(H,G)},
\]
where the product runs over isomorphism classes and \(i(H,G)\) counts vertex subsets of \(G\) inducing \(H\). If \(H\) is disconnected or deleting a clique of \(H\) leaves at least two nonempty components, then \(\Psi_H=1\).

In particular, the factors of connected graphs with a separating triangle are trivial. A triangle separator need not make a graph reducible in the sense of Conjecture 1.8, whose connected-sum operations use a vertex or an edge. The theorem reduces the remaining degree bound to connected graphs without a clique separator. It gives no degree bound for those factors.

**Theorem 2.** For every integer \(r\ge2\), the factor of the complete bipartite graph with part sizes two and \(r\) satisfies
\[
 \Psi_{K_{2,r}}(q)=1+q^{r+1}+O(q^{r+2}).
\]
Thus the degree cutoff in the conjecture holds with equality on this family.

The gluing inputs are multiplicativity along a vertex and an edge and Hajij's product for gluing two plane graphs along a facial triangle. We apply them to every induced subgraph of a clique sum. Each surviving term depends on a proper subset of the full vertex set and cancels in the Möbius product. Planarity lets us use the facial gluing identity for abstract triangle separators. [Garoufalidis, Norin and Vuong, Lemma 3.2](https://arxiv.org/pdf/1309.5867v2#page=11), [Armond and Dasbach, Theorem 5.1](https://arxiv.org/pdf/1106.3948#page=23), [Hajij, Corollary 6.5](https://arxiv.org/pdf/1308.2369v4#page=29).

For the complete bipartite family, the explicit pretzel tail formula of Elhamdadi and Hajij expresses the normalized tails as moments of a single sequence of formal series. We apply a finite difference to their logarithms and use the degree of the resulting polynomials. [Elhamdadi and Hajij, Proposition 6.2 and Fig. 13 in the arXiv version](https://arxiv.org/abs/1512.00129).

## 2. Proof of Theorem 1

All series and products below are formal. The coefficient of \(q\) in \(\Phi_G\) is \(|V(G)|-|E(G)|-1\), so \(R(G)\) is a unit with zero linear coefficient. For a disjoint union the normalization makes \(R\) multiplicative. At a shared vertex or edge the gluing laws give \(R(G)=R(G_1)R(G_2)\), since the normalizing exponent \(1-|V|+|E|\) vanishes on a vertex and an edge. At a facial triangle \(K_3\) the law is
\[
 \Phi_G\Phi_{K_3}=\Phi_{G_1}\Phi_{G_2}.
\]
This is the graph version of Hajij's Eq. (6.6), using his normalized tail from Remark 6.1 and choosing the sign with constant coefficient one. Repeated boundary edges in the gluing picture may be identified because the tail is invariant under reducing parallel edges. The normalization gives the corresponding identity \(R(G)R(K_3)=R(G_1)R(G_2)\), by inclusion-exclusion for vertices and edges. These laws include the case of extra disconnected components and cut-vertex blocks on either side. For the triangle identity one applies the law to the unique two-connected block containing the triangle on each side. Their union is two-connected, and the other blocks on both sides contribute by vertex multiplicativity. For an edge one uses the block containing the edge, with a single-edge block contributing one. [Garoufalidis, Norin and Vuong, Eqs. (3), (6) and Lemma 3.2](https://arxiv.org/abs/1309.5867v2), [Hajij, Remark 6.1 and Eqs. (6.5)–(6.6)](https://arxiv.org/pdf/1308.2369v4#page=27).

For a graph \(H\) define
\[
 \Psi_H=\prod_{S\subseteq V(H)}R(H[S])^{(-1)^{|V(H)|-|S|}} .
\]
This is isomorphism-invariant and lies in \(1+q^2\mathbb Z[[q]]\). Multiplying over all induced vertex sets \(U\subseteq V(G)\) collects the factor \(R(G[S])\) with exponent
\(\sum_{S\subseteq U\subseteq V(G)}(-1)^{|U|-|S|}\).
The exponent is zero unless \(S=V(G)\), when it is one. Grouping by induced isomorphism type gives the expansion. Conversely the factor for \(G\) occurs once in the expansion on \(G\), and all other factors come from proper vertex sets. This forces the assignment by induction on the vertex count.

Suppose \(H=H_1\cup H_2\), where \(V_1\) and \(V_2\) are the vertex sets of the two proper induced pieces and their intersection \(Q\) is empty or a clique on at most three vertices. Assume in the triangular case that the pieces lie on opposite sides of the triangle in a plane embedding. There are no edges between the two exclusive parts. For each \(S\subseteq V(H)\), restricting the two pieces gives a gluing along \(S\cap Q\). If this intersection is the whole triangle, the induced pieces still have it as a facial boundary on the gluing side. Thus the laws above give
\[
 R(H[S])\,R(H[S\cap Q])
   =R(H[S\cap V_1])\,R(H[S\cap V_2]).
\]
For every function \(F\) from subsets of a proper vertex set \(W\) to the multiplicative group of units,
\[
 \prod_{S\subseteq V(H)}F(S\cap W)^{(-1)^{|V(H)|-|S|}}=1
\]
by pairing the subsets that differ in one vertex outside \(W\). Applying this three times, with \(W=Q,V_1,V_2\), gives \(\Psi_H=1\). This handles disconnected graphs, cut vertices and clique separators of size two.

Now assume \(H\) is connected and has no clique separator of size one or two. Let \(Q\) be a separating triangle. Every component of \(H-Q\) has neighbors at all three vertices of \(Q\). A proper subset of neighbors would itself be a smaller clique separator. In a plane embedding each component lies on one side of the triangle. On a given side one such component supplies an embedded tree with the three corners as its leaves and all other points in the open disk. The three branches of this tree divide the disk into regions each incident to only two corners. Another component in that disk could then reach at most two corners without crossing the tree. There is consequently one component on each side. Cutting along the triangle gives the required facial gluing.

A planar clique has at most four vertices. If a clique on four vertices separates \(H\), any component off that clique lies in one of the four triangular faces of the embedded complete graph. The three corners of that face separate the component from the fourth clique vertex. The preceding cases therefore cover every clique separator. \(\square\)

## 3. Proof of Theorem 2

Write \(P_j=R(K_{2,j})\) for \(j\ge0\), including the two isolated vertices at \(j=0\). For \(j\ge2\), the graph is \(L_{j-1}\) in Elhamdadi and Hajij's Fig. 13. The upper and lower vertices are joined by \(j\) internally disjoint paths of length two, with one on the left and \(j-1\) on the right. With the reduced normalization and constant term one, their Proposition 6.2, Eq. (6.7), gives
\[
 P_j=(1-q)^{1-j}(q)_\infty^{\,j}\sum_{i\ge0}\frac{q^i}{(q)_i^j},
 \qquad (q)_i=\prod_{a=1}^i(1-q^a).
\]
For \(j=0\), the geometric series gives \(P_0=1\). For \(j=1\), the sum is \(1/(q)_\infty\), by sorting partitions by their number of parts, so the displayed expression gives \(P_1=1\), as required for a tree. [Elhamdadi and Hajij, §6, Fig. 13 and Proposition 6.2](https://arxiv.org/pdf/1512.00129#page=17).

Put \(w_i=(1-q)q^i\), \(X=(q)_\infty/(1-q)\) and \(Y_i=(q)_i^{-1}-1\). Then
\[
 P_j=X^j\left(1+\sum_{\ell=1}^{j}\binom{j}{\ell}\mu_\ell\right),
 \qquad \mu_\ell=\sum_{i\ge0}w_iY_i^\ell .
\]
Here \(Y_0=0\), and every \(Y_i\) for \(i\ge1\) starts with \(q\). Thus each \(\mu_\ell\) starts with \(q^{\ell+1}\) with coefficient one, coming from \(i=1\). These sums converge as formal series because the powers of \(q\) in \(w_i\) tend to infinity.

Subsets missing either of the two vertices in the first part induce forests, and \(R=1\) on forests by the vertex and disjoint-union gluing laws. Taking logarithms of the Möbius product therefore yields
\[
 \log\Psi_{K_{2,r}}=\sum_{j=0}^{r}(-1)^{r-j}\binom{r}{j}\log P_j .
\]
The right side is the \(r\)-th forward difference at zero. It kills the term \(j\log X\) because \(r\ge2\).

Let \(U(j)=\sum_{\ell\ge1}\binom{j}{\ell}\mu_\ell\), where in each degree the sum is finite. We may take coefficients in \(\mathbb Q[j][[q]]\). A term in \(U(j)^t\) with indices \(\ell_1,\dots,\ell_t\) has polynomial degree at most \(\ell_1+\cdots+\ell_t\) and starts at \(q^{\ell_1+\cdots+\ell_t+t}\). Hence \([q^m]\log(1+U(j))\) has degree at most \(m-1\), and the terms with \(t\ge2\) have degree at most \(m-2\). The forward difference kills all degrees below \(r\), so \(\log\Psi_{K_{2,r}}\) vanishes through \(q^r\). At \(q^{r+1}\) the sole term of degree \(r\) is \(\binom{j}{r}\), from \(\mu_r\), and its \(r\)-th forward difference is one. Exponentiating gives Theorem 2. \(\square\)

## 4. Consequence for the locality conjecture

For a fixed \(k\ge2\), extract the exponent of \(1-q^k\) from each \(\Psi_H\) by the unique integral Euler expansion. This expresses \(C_k(G)\) as a sum over induced subgraphs, with the coefficient of every graph with a clique separator equal to zero. The statement conjectured by Garoufalidis, Norin and Vuong is equivalent to the vanishing of these exponents for graphs on more than \(k+1\) vertices. By Theorem 1, only connected graphs without a clique separator need to be considered for that vanishing problem. [Garoufalidis, Norin and Vuong, Lemma 1.4 and Conjectures 1.7–1.8](https://arxiv.org/pdf/1309.5867v2#page=5).

## References

- Cody Armond and Oliver T. Dasbach, *Rogers–Ramanujan type identities and the head and tail of the colored Jones polynomial*, arXiv preprint, 2011. [arXiv:1106.3948](https://arxiv.org/abs/1106.3948).
- Mohamed Elhamdadi and Mustafa Hajij, *Pretzel Knots and q-Series*, Osaka J. Math. 54 (2017), 363–381. [Journal copy](https://doi.org/10.18910/61896).
- Stavros Garoufalidis and Thang T. Q. Lê, *Nahm sums, stability and the colored Jones polynomial*, Res. Math. Sci. 2 (2015), article 1. [DOI](https://doi.org/10.1186/2197-9847-2-1).
- Stavros Garoufalidis, Sergey Norin and Thao Vuong, *Flag algebras and the stable coefficients of the Jones polynomial*, European J. Combin. 51 (2016), 165–189. [DOI](https://doi.org/10.1016/j.ejc.2015.05.001).
- Mustafa Hajij, *The tail of a quantum spin network*, Ramanujan J. 40 (2016), 135–176. [DOI](https://doi.org/10.1007/s11139-015-9705-9).

## Verification

Written proofs with independent AI review and exact integer checks on finite examples. Human specialist review and Lean formalization are pending. The degree cutoff remains open in general for connected planar graphs without clique separators. The finite replays check examples of the two infinite-scope theorems.

See the [finite verification replay](REPLAY.md). OpenAI Codex (GPT-6, serving variant unspecified, 9 December 2026) assisted with the literature search, proof development, computations and drafting. A separate Codex session checked the proofs and primary sources, replayed the certificates and implemented a separate bipartite check. A further Codex session prepared the preprint and website summary. The author takes responsibility for the content as published.

Text and PDF are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original verification code is licensed under [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
