# Core-point finiteness modulo all-ones translations characterizes 2-homogeneity for transitive permutation groups

## Abstract

An integral vector is a core point for a permutation group if the convex hull of its coordinate orbit contains only orbit points as integral points. We prove that a permutation group acting transitively on at least two coordinates has finitely many core points modulo integer translations by the all-ones vector exactly when it is transitive on unordered coordinate pairs. In every other case, infinitely many core points have coordinate sum one. For a primitive action whose sum-zero space splits over the rationals, we choose a nonzero shortest projection of an integral vector of coordinate sum one. Its stabilizer either fixes an integral direction in the complementary space or supplies a family of subsets whose incidence distinguishes the coordinates. Each case gives an integral ray of core points. For primitive affine groups with several orbits of dual line directions, the ray is explicit and its orbit simplices have strictly increasing normalized lattice volumes. The deductive proof received independent AI review.

## Introduction


Core points reduce integer convex feasibility with permutation symmetry to a search over integer orbits. For a finite transitive permutation group \(G\) on a set \(X\) of size \(n\), write \(e_x\) for the coordinate vector at \(x\) and \(\mathbf 1\) for the vector with every coordinate equal to one. An integer vector \(z\) is a core point if \(\operatorname{conv}(Gz)\cap\mathbb Z^X=Gz\). The fixed integral vectors of the action are exactly \(\mathbb Z\mathbf 1\). [Herr, Rehn and Schürmann, Theorem 4 on symmetric feasibility](https://arxiv.org/pdf/1202.0435v3#page=3)

Herr, Rehn and Schürmann asked whether the core points are finite modulo \(\mathbb Z\mathbf 1\) exactly when the group acts transitively on the unordered pairs of distinct coordinates. This is 2-homogeneity. They proved the finite direction, gave infinite constructions for imprimitive groups and groups with an irrational invariant subspace, and reported verification through degree 127. Rehn gave a conditional ray construction for a coordinate vector with globally minimal projection. Shahverdi, Banihashemi and Bremner used this criterion for individual primitive actions in degrees 15, 21 and 45. Ladisch and Schürmann established translation infinitude when the integral normalizer is infinite. Their Theorem 4.1 and Remark 4.6 give infinitely many examples in coordinate sum one: the coordinate orbit spans the ambient space, so its centralizer orbit is infinite, and the subgroup fixing the all-ones vector has index at most two and preserves coordinate sum. Their Conjecture 5.12 concerns the distinct question of finiteness under normalizer equivalence. [Ladisch and Schürmann, Theorem 4.1 and Remark 4.6](https://arxiv.org/pdf/1703.01152v3#page=11) Doolittle, Katthän, Nill and Santos discuss finiteness of empty orbit polytopes in their work on empty simplices. [Herr, Rehn and Schürmann, Conjecture 21 and following paragraph](https://arxiv.org/pdf/1401.3638v2#page=17) · [Rehn, §5.4, Proposition 5.37](https://rosdok.uni-rostock.de/file/rosdok_disshab_0000001151/rosdok_derivate_0000005285/Dissertation_Rehn_2014.pdf#page=81) · [Shahverdi, Banihashemi and Bremner, §7](https://arxiv.org/pdf/2007.10863v7#page=27) · [Ladisch and Schürmann, Conjecture 5.12](https://arxiv.org/pdf/1703.01152v3#page=20) · [Doolittle, Katthän, Nill and Santos, §1, Finiteness](https://arxiv.org/pdf/2103.14925#page=5)

**Theorem 1.** Let \(G\) be a transitive permutation group on a finite set \(X\) of size at least two. There are finitely many \(G\)-core points in \(\mathbb Z^X\) modulo \(\mathbb Z\mathbf 1\) if and only if \(G\) is transitive on the unordered pairs in \(X\). If \(G\) is not transitive on those pairs, it has infinitely many core points of coordinate sum one.

**Theorem 2.** Suppose \(G\) is primitive and the real sum-zero space has a nonzero proper rational \(G\)-invariant subspace. There are integral vectors \(z,w\) with coordinate sums one and zero, respectively, and with \(w\ne0\), such that \(z+mw\) is a \(G\)-core point for every integer \(m\ge0\).

**Theorem 3.** Let \(V\) be a nonzero finite-dimensional vector space over a prime field \(\mathbb F_p\), and let \(H\leq \mathrm{GL}(V)\) act irreducibly. In the affine action of \(G=V\rtimes H\) on \(V\), the core points are finite modulo \(\mathbb Z\mathbf 1\) if and only if \(G\) is \(2\)-homogeneous. If \(H\) has more than one orbit on the one-dimensional subspaces of \(V^*\), there is an explicit integral ray of core points of coordinate sum one. Their orbit polytopes are empty simplices of strictly increasing normalized lattice volume.

Rehn's orthogonality argument gives a nonzero shortest projected vector on one side of a rational splitting of the sum-zero space. A fixed direction on the other side lets us translate a shortest integral lift and use projection minimality. Our additional step handles zero fixed space. The stabilizer's coordinate orbits give binary incidence rows orthogonal to the complementary space, and their translates separate coordinates by primitivity. Section 2 gives the incidence criterion, which also gives an explicit simplex volume. Sections 3 and 4 prove the ray theorem and the finiteness equivalence. Sections 5 and 6 give the affine formula, the affine case of the normalizer conjecture, and the subset, Grassmann, Cartesian and graph constructions from the first edition. [Rehn, §5.4, equation (5.31)](https://rosdok.uni-rostock.de/file/rosdok_disshab_0000001151/rosdok_derivate_0000005285/Dissertation_Rehn_2014.pdf#page=80) · [First edition, 9 December 2026](https://doi.org/10.5281/zenodo.24990407)

## 2. The incidence criterion

**Proposition 4.** Let \(G\) act transitively on \(X\). Let \(\mathcal F\) be a \(G\)-invariant family of subsets of \(X\), and let \(B\) be the incidence matrix \(B_{F,x}=[x\in F]\), using brackets for an indicator. Suppose the columns of \(B\) are pairwise distinct and \(0<\operatorname{rank} B<n\). Put \(W=\ker B\), let \(P_W\) be the orthogonal projector onto \(W\), and choose a positive integer \(c\) with \(cP_W\) integral. For every \(a\in X\) and integer \(m\geq0\),

\[
z_m=(I+mcP_W)e_a
\]

is an integral core point of coordinate sum one. The normalized volume of its orbit simplex is \((1+mc)^{\dim W}\).

**Proof.** A rational basis matrix \(D\) for \(W\) gives \(P_W=D(D^{\mathsf T}D)^{-1}D^{\mathsf T}\), so \(c\) exists. The row space and \(W\) are \(G\)-invariant. As \(G\) acts by orthogonal maps, \(P_W\) commutes with \(G\). The sum of the rows of \(B\) is a positive constant vector. Indeed, transitivity gives the same number of sets containing each point, and positive rank guarantees some incidence. Thus \(W\subseteq\mathbf 1^\perp\).

Set \(T=I+mcP_W\). The orbit of \(Te_a\) consists of the \(Te_x\), with \(BTe_x=Be_x\). If \(y=\sum_x\lambda_xTe_x\) is integral, where the weights are nonnegative and sum to one, then \(By\) is integral and lies in the unit cube. In any row, a convex average of zeros and ones equals an endpoint only if the positive-weight terms agree. The columns \(Be_x\) for which \(\lambda_x>0\) therefore agree in every row. Distinctness forces \(y=Te_x\) for a single \(x\).

The map \(T\) preserves the hyperplane of coordinate sum one and is invertible, with eigenvalue \(1+mc\) on \(W\) and eigenvalue one on its orthogonal complement. It maps the standard simplex, whose normalized volume is one, to the orbit simplex. Its determinant on \(\mathbf 1^\perp\) gives the stated volume.

All points of the ray lie in layer one, which contains at most one representative of each class modulo \(\mathbb Z\mathbf 1\). The increasing volumes also distinguish the orbit simplices under affine lattice equivalence. In particular they distinguish the core points under normalizer equivalence, since an integral unimodular map normalizing the group, followed by an integral translation fixed by the group, takes one orbit hull to the other and preserves normalized volume [Ladisch and Schürmann, Definition 2.3 and Lemma 2.4](https://arxiv.org/pdf/1703.01152v3#page=5).

## 3. Rays from rational invariant subspaces

We use the usual inner product on \(\mathbb R^X\). Write \(n=|X|\), \(\mathbf1\) for the all-ones vector, \(e_x\) for a coordinate vector, and

\[
L=\{u\in\mathbb Z^X:\langle u,\mathbf1\rangle=1\}.
\]

All points of a coordinate orbit have the same Euclidean norm. Strict convexity of squared norm implies that every distinct orbit point is a vertex of its convex hull. Thus \(u\) is core for \(G\) precisely when every integral point of \(\operatorname{conv}(Gu)\) belongs to \(Gu\).

### 3.1. A shortest projected point

Under the hypotheses of Theorem 2, write \(\mathbf1^\perp=V\oplus W\) as an orthogonal sum of nonzero rational invariant spaces. The complementary space to a rational invariant space inside \(\mathbf1^\perp\) is rational, since it is the solution space of rational linear equations. For either space \(U\), let \(P_U\) be its orthogonal projector. The projector commutes with \(G\), since \(G\) acts orthogonally and preserves \(U\). For a rational basis matrix \(D\) of \(U\), the formula \(P_U=D(D^{\mathsf T}D)^{-1}D^{\mathsf T}\) shows that the entries are rational. Thus \(P_U L\) is contained in \(d^{-1}\mathbb Z^X\) for some positive integer \(d\). It is nonempty and has a vector of least norm.

If \(P_V a=0\) and \(P_W b=0\) for some \(a,b\in L\), then \(a=\mathbf1/n+w_0\) and \(b=\mathbf1/n+v_0\), with \(w_0\in W\) and \(v_0\in V\). Orthogonality gives \(\langle a,b\rangle=1/n\), which contradicts integrality. This is Rehn's argument for the sum-one layer. Interchanging \(V,W\) if necessary, take \(p\) of least norm in \(P_V L\) with \(0\notin P_V L\). Let \(H=\{g\in G:gp=p\}\). The group \(H\) is intransitive on \(X\) because it fixes the nonzero sum-zero vector \(p\). [Rehn, §5.4, equation (5.31) and the paragraph following it](https://rosdok.uni-rostock.de/file/rosdok_disshab_0000001151/rosdok_derivate_0000005285/Dissertation_Rehn_2014.pdf#page=80)

### 3.2. The stabilizer fixes a complementary direction

Suppose \(H\) fixes a nonzero vector in \(W\). The fixed space in \(W\) is rational, by the rational equations \(hw=w\) for \(h\in H\). Choose a nonzero integral \(w\) in that space. Among all lifts of \(p\) in \(L\), choose a lift \(z\) of least Euclidean norm. This minimum exists because the integral lattice has finitely many points in any bounded ball and the fiber is nonempty. Every point of \(Hz\) is in the fiber and has norm \(\|z\|\). A convex combination of two or more distinct orbit points with positive weights has smaller norm. Hence every integral point in \(\operatorname{conv}(Hz)\) lies in \(Hz\). Since \(H\) fixes \(w\), translation by \(mw\) shows that \(z+mw\) is core for \(H\) for every integer \(m\).

Write \(u=z+mw\). If an integral \(y\) belongs to \(\operatorname{conv}(Gu)\), it lies in \(L\), and its projection is a convex combination of translates of \(p\). They all have norm \(\|p\|\). The minimality of \(p\) in \(P_V L\) and strict convexity of squared norm force all the projected points with positive weight to coincide, say at \(g_0p\). Every such translate of \(u\) therefore belongs to \(g_0Hu\). Since \(g_0^{-1}y\) is integral and \(u\) is core for \(H\), it follows that \(y\in Gu\). This proves the claimed ray in this case and gives the projection step of Herr, Rehn and Schürmann's Proposition 24 and Corollary 25. [Herr–Rehn–Schürmann, Proposition 24 and Corollary 25](https://arxiv.org/pdf/1401.3638v2#page=19)

### 3.3. The stabilizer gives a subset incidence matrix

Suppose that the vectors in \(W\) fixed by \(H\) form the zero space. Choose one \(H\)-orbit \(S\subset X\). It is nonempty and proper. Its indicator \(\mathbf1_S\) is fixed by \(H\), so \(P_W\mathbf1_S\) is fixed by \(H\) and is zero. Every indicator of a \(G\)-translate of \(S\) is consequently orthogonal to \(W\).

Let \(B\) be the matrix whose rows are these indicators. The relation that two coordinates have equal columns in \(B\) is a \(G\)-invariant equivalence relation, since \(G\) permutes the rows. The row indexed by \(S\) has both a zero and a one. Primitivity therefore makes the relation equality, and all columns are distinct.

Choose a positive integer \(c\) such that \(cP_W\) is integral. For \(m\ge0\) define \(T_m=I+mcP_W\). This map is invertible, preserves coordinate sums and commutes with \(G\). For any \(a\in X\), put \(u_m=T_me_a\). Each \(u_m\) is integral and its orbit hull is the image under \(T_m\) of the standard simplex \(\operatorname{conv}\{e_x:x\in X\}\). Any integral point in this image has the form \(T_mq\) for a nonnegative vector \(q\) of coordinate sum one. Since \(BP_W=0\), the vector \(Bq=BT_mq\) is integral. Each entry is an average of zeros and ones. It can be integral only if the columns with positive weights agree in that row. The columns are distinct, so \(q=e_x\) for some \(x\). This proves that \(u_m\) is core. At least one \(P_W e_a\) is nonzero because the coordinate vectors span \(\mathbb R^X\) and \(W\ne0\). Choosing such an \(a\) gives the promised ray with base \(e_a\) and direction \(cP_We_a\), completing the proof of Theorem 2.

## 4. Proof of the finiteness equivalence

Herr, Rehn and Schürmann's Corollary 10 gives finiteness for groups transitive on unordered pairs. Suppose that \(G\) is not transitive on unordered pairs. For imprimitive \(G\), their Theorem 28 gives infinitely many core points in \(L\), since the size of a nontrivial block is greater than one and hence does not divide the layer index one. For primitive \(G\) with a nonzero proper rational invariant subspace in \(\mathbf1^\perp\), Theorem 2 gives the conclusion. [Herr–Rehn–Schürmann, Corollary 10](https://arxiv.org/pdf/1401.3638v2#page=6) · [Herr–Rehn–Schürmann, Theorem 28](https://arxiv.org/pdf/1401.3638v2#page=21)

For the remaining case let \(A\) be the symmetric adjacency matrix of one orbit of \(G\) on unordered pairs. It commutes with \(G\) and is regular by transitivity. On \(\mathbf1^\perp\), the matrix \(A\) is nonscalar. A scalar restriction would give \(A=\lambda I+(k-\lambda)J/n\), where \(k\) is its row sum and \(J\) is the all-ones matrix. This would make all off-diagonal entries equal, although the chosen pair orbit is nonempty and proper. The spectral theorem now gives a nonzero proper real eigenspace \(E\) in \(\mathbf1^\perp\), invariant under \(G\). If that eigenspace contained a nonzero rational vector, the span of its \(G\)-orbit would be a nonzero proper rational invariant subspace, contrary to the case assumption. The same argument applies to its orthogonal complement \(F=E^\perp\cap\mathbf1^\perp\): both \(E\) and \(F\) are nonzero proper invariant subspaces, so neither contains a nonzero rational vector. We give the projection argument of Herr, Rehn and Schürmann's Theorem 32 in this case. [Herr, Rehn and Schürmann, §5.3, Lemma 36 and Theorems 32 and 38](https://arxiv.org/pdf/1401.3638v2#page=24)

Let \(P\) be the orthogonal projection onto \(E\) and let \(\Lambda=\mathbb Z^X\cap\mathbf 1^\perp\). By Kronecker's criterion, \(P\Lambda\) is dense in \(E\) if the only \(u\in E\) pairing integrally with \(P\Lambda\) is zero. Such a vector satisfies \(u_x-u_y\in\mathbb Z\) for all \(x,y\), by pairing with \(P(e_x-e_y)\). Because the coordinate sum of \(u\) is zero, all its coordinates are rational, so \(u=0\). Thus \(PL\), a translate of \(P\Lambda\), is dense. The kernel of \(P\) on the sum-zero space is \(F\), which contains no nonzero rational vector. Hence \(P\) is injective on \(L\). Also, if \(Pz=0\) for \(z\in L\), then \(z-\mathbf1/n\) would be a nonzero rational vector in \(F\).

Given \(\varepsilon>0\), choose a point in \(L\) with projection of norm less than \(\varepsilon\). Within the closed ball about zero with radius the norm of that point, choose \(z\in L\) of minimal projected norm. Its orbit hull is in the same ball. If an integral point of that hull were a convex combination of two or more distinct orbit points with positive weights, their projections would be distinct by injectivity and have the same norm by invariance of \(E\). Strict convexity of squared norm would give a point of smaller projected norm in the ball. Thus \(z\) is core, and its projected norm is positive and less than \(\varepsilon\). This gives infinitely many core points in \(L\).

In every infinite case, distinct points in \(L\) remain distinct modulo \(\mathbb Z\mathbf1\), because translation by \(t\mathbf1\) changes the coordinate sum by \(tn\). This completes the proof of Theorem 1. In degree one, all integral points are core and form one translation class.

## 5. Affine groups

The affine action in Theorem 3 is primitive. A block containing zero is an additive subgroup because translation by any of its points stabilizes the block. The stabilizer \(H\) of zero preserves the block, so irreducibility over the prime field forces it to be \(\{0\}\) or \(V\).

Write \(d=\dim V\), \(n=p^d\), and let \(\mathcal P\) be the set of one-dimensional subspaces of \(V^*\). For \(L\in\mathcal P\) choose a nonzero form \(\ell_L\in L\). Let \(U_L\) be the rational functions on \(V\) that are constant on the fibers of \(\ell_L\) and sum to zero. This space has dimension \(p-1\). Forms from different lines are linearly independent, so each joint pair of values occurs equally often. This gives \(U_L\perp U_{L'}\) for distinct lines. Since \(|\mathcal P|=(p^d-1)/(p-1)\), we have

\[
\mathbb Q^V=\mathbb Q\mathbf 1\;\oplus\!\bigoplus_{L\in\mathcal P} U_L.
\]

The affine group permutes these spaces by the dual action of \(H\). The orthogonal projector \(P_L\) onto \(U_L\) is averaging over \(\ker\ell_L\) minus averaging over \(V\). It is a rational linear combination of translations and has entries

\[
(nP_L)_{x,y}=p[\ell_L(x)=\ell_L(y)]-1.
\]

A translation of \(\ell_L\)-value one acts by a \(p\)-cycle on the fibers. On the sum-zero functions on those fibers its characteristic polynomial is \(1+t+\cdots+t^{p-1}\). This polynomial is irreducible over \(\mathbb Q\) by Eisenstein after substituting \(t+1\) for \(t\). Thus \(U_L\) is rationally irreducible under the translations. A rational \(G\)-invariant subspace in the sum-zero space is preserved by each \(P_L\), so is a sum of some \(U_L\). The selected lines form a union of \(H\)-orbits. This is the affine rational irreducibility criterion in Dixon's analysis, where the dual lines arise as Galois orbits on nontrivial translation characters [Dixon, Lemma 8(a) and Theorem 12](https://doi.org/10.1017/S0004972700038508).

### 5.1. Several dual line orbits

Choose one \(H\)-orbit \(\mathcal O\) on \(\mathcal P\) and let \(\mathcal F\) consist of the fibers of the \(\ell_L\) for \(L\in\mathcal O\). This is a \(G\)-invariant family of hyperplanes. The selected forms span \(V^*\) because their span is nonzero and \(H\)-invariant and its annihilator must vanish by irreducibility. Thus the incidence columns distinguish the points of \(V\), as in Figure 1.

```{=latex}
\begin{center}
\begin{tikzpicture}[x=8mm,y=8mm]
\foreach \i in {0,1,2}{
  \draw[blue!65,thick] (\i,-0.23)--(\i,2.23);
  \draw[black!60,thick] (-0.23,\i)--(2.23,\i);
  \foreach \j in {0,1,2}{\fill (\i,\j) circle (1.35pt);}
}
\fill[red!80!black] (1,2) circle (2.5pt);
\node[anchor=west] at (2.5,1.58) {$V=\mathbb F_3^2$};
\node[anchor=west] at (2.5,0.82) {selected fibers $x=i$ and $y=j$};
\node[anchor=west] at (2.5,0.06) {marked point $(1,2)$};
\end{tikzpicture}
\end{center}
```

**Figure 1.** For the affine group with signed coordinate permutations over the field of three elements as its linear part, the coordinate lines give one orbit of fibers. Every point belongs to one horizontal and one vertical fiber, which together determine it. The two diagonal directions form the other orbit of dual lines.

For a selected direction, all its fiber indicators span the constants and \(U_L\). Therefore the row space of \(B\) is the constants plus the \(U_L\) with \(L\in\mathcal O\). Its orthogonal kernel is the sum of the omitted \(U_L\) and is nonzero. Taking \(c=n\) in Proposition 4 gives \(z_m=e_a+mw\) with

\[
w_x=\sum_{L\notin\mathcal O}\bigl(p[\ell_L(x)=\ell_L(a)]-1\bigr).
\]

The normalized simplex volume is \((1+mn)^{\dim W}\), where \(W=\ker B\). In particular \(G\) has infinitely many classes modulo \(\mathbb Z\mathbf 1\). The same incidence family also verifies the hypothesis of Rehn's Proposition 5.37 for the sum of the selected \(U_L\). For an integer vector of coordinate sum one, let \(s_t\) be its coordinate sum on the fiber \(\ell_L=t\). Then \(\sum_t s_t=1\), and its squared projection onto \(U_L\) is \((p\sum_t s_t^2-1)/n\). A coordinate vector minimizes this quantity simultaneously for all \(L\). This gives the connection with Rehn's projection criterion.

The increasing normalized volumes give infinitely many normalizer classes by Proposition 4. The preceding decomposition shows that rational reducibility of the sum-zero representation is equivalent to having several dual line orbits. This proves Ladisch and Schürmann’s Conjecture 5.12 for primitive affine groups. [Conjecture 5.12](https://arxiv.org/pdf/1703.01152v3#page=20)

### 5.2. One dual line orbit

When the dual lines form one orbit, the decomposition at the start of this section makes the rational sum-zero representation irreducible. If \(G\) is not 2-homogeneous, the proper pair-orbit adjacency eigenspace and its complementary space give the dense, injective projection on layer one proved in Section 4. The minimum projected norm in successively chosen balls yields infinitely many core points there. For 2-homogeneous \(G\), Corollary 10 of Herr, Rehn and Schürmann gives finiteness. This completes the proof of Theorem 3. [Herr, Rehn and Schürmann, Corollary 10](https://arxiv.org/pdf/1401.3638v2#page=6)

Conversely, a primitive permutation group with a nontrivial abelian normal subgroup has an elementary abelian minimal nontrivial normal subgroup inside it. This follows by taking characteristic primary subgroups and the subgroup annihilated by a prime. Its orbits form an invariant partition, so it is transitive, and a faithful transitive abelian permutation group is regular. The group is the semidirect product of the regular subgroup and a point stabilizer. The linear action is irreducible, since a proper nonzero invariant subgroup of translations would give a block system by taking cosets. Minimal normal subgroups of finite solvable groups are abelian, as their derived subgroups are characteristic. This gives the stated solvable case.

## 6. Other incidence actions

**Corollary 5.** Proposition 4 applies to each transitive action in the following list.

1.  permutations of a \(k\)-set acting on its \(r\)-subsets, for \(2\leq r\leq k-2\).

2.  semilinear maps of a \(k\)-dimensional vector space over \(\mathbb F_q\) acting on its \(r\)-subspaces, for \(2\leq r\leq k-2\).

3.  permutations of the Cartesian power of a \(q\)-set with \(d\) factors, where \(q,d\geq2\), preserving the family of coordinate fibers.

**Proof.** For subsets use incidence with the points of the \(k\)-set. The columns distinguish the subsets and there are only \(k<\binom{k}{r}\) rows. For Grassmannians use incidence with one-dimensional subspaces. The columns distinguish \(r\)-spaces. By counting incidences, the ratio of the number of \(r\)-spaces to the number of lines equals the number of \((r-1)\)-spaces in dimension \(k-1\) divided by the number of lines in dimension \(r\). The numerator is at least the number of \((r-1)\)-spaces in dimension \(r+1\), which by duality is the number of \(2\)-spaces there. Counting ordered bases gives \((q^{r+1}-1)(q^r-1)/((q^2-1)(q-1))\), strictly greater than \((q^r-1)/(q-1)\). Thus there are fewer rows than columns. For a Cartesian power, the fibers distinguish tuples. Their rows span the constants and the sum-zero functions of each individual coordinate. These summands are mutually orthogonal and their total dimension is \(1+d(q-1)<q^d\) by the binomial theorem.

For the Johnson action of the symmetric group on the edges of a \(k\)-set, fix an edge \(a\). An integral direction is

\[
w_e=\begin{cases}
  (k-2)(k-3) & e=a,\\
  -(k-3) & |e\cap a|=1,\\
  2 & e\cap a=\varnothing.
 \end{cases}
\]

Here the vertex and edge incidence matrix \(B\) satisfies \(BB^{\mathsf T}=(k-2)I+J\), with \(J\) the all-ones matrix. The projector is \(I-B^{\mathsf T}(BB^{\mathsf T})^{-1}B\). Using \((BB^{\mathsf T})^{-1}=(I-J/(2k-2))/(k-2)\) gives the displayed column at \(a\) after multiplying by \((k-1)(k-2)\). The image under \(B^{\mathsf T}\) of the sum-zero space on vertices is the standard summand. There are three orbits on ordered edge pairs, so the complex commutant has dimension three. The two inequivalent constituents from vertices, including the constants, leave an irreducible kernel. In the subset realization of the permutation module on tabloids of shape \((k-2,2)\), a polytabloid has four signed edge terms whose contributions cancel at each vertex. Hence the kernel is the Specht summand \(V_{(k-2,2)}\). For \(k\geq5\) the action is primitive because any nontrivial invariant equivalence relation would contain one of the two non-diagonal orbitals, and both orbital graphs are connected. In the disjointness graph two intersecting edges have a common disjoint edge. In the intersection graph two disjoint edges have a common intersecting edge.

**Corollary 6.** Let a primitive group preserve a regular graph on \(X\). If the graph has a nontrivial equitable partition into two cells and its adjacency matrix is nonscalar on \(\mathbf 1^\perp\), Proposition 4 applies.

**Proof.** Let \(S\) be a cell, \(b\) its indicator, and \(A\) the adjacency matrix. Equitability means that the neighbor count into \(S\) depends only on the cell. Thus \(Ab\) is a linear combination of \(b\) and \(\mathbf 1\). Because the graph is regular, \(b-(|S|/n)\mathbf 1\) is an eigenvector in \(\mathbf 1^\perp\). The incidence rows for the orbit of \(S\) lie in the sum of the constants and that eigenspace, a proper space by the nonscalar hypothesis. Equality of columns defines an invariant equivalence relation. Since \(S\) distinguishes some pair, primitivity forces this relation to be equality.

The McLaughlin graph has parameters \((275,112,30,56)\) and a 5-clique. [Brouwer and van Lint, §C(i)](https://pure.tue.nl/ws/files/2394798/595248.pdf#page=29) · [Haemers and Tonchev, Theorem 8.1](https://repository.tilburguniversity.edu/bitstreams/8c40a980-8b36-4d6e-a3ae-3bec43c25ca5/download)

The 270 outside neighbor counts \(b_v\) into the clique have sum \(5\cdot108=540\) and \(\sum_v\binom{b_v}{2}=\binom52(30-3)=270\). Thus \(\sum_v(b_v-2)^2=0\), so every outside vertex has two neighbors in the clique. The clique's centered indicator has eigenvalue \(2\). The graph is connected by its common-neighbor counts, and its complement is connected since its degree is \(162\) on \(275\) vertices. The rank-three action is therefore primitive. An invariant equivalence relation containing a pair of different vertices contains the edges of one of these connected graphs and hence identifies all vertices. [Brouwer and van Lint, §C(i)](https://pure.tue.nl/ws/files/2394798/595248.pdf#page=29)

The strongly regular identity \(A^2=56I-26A+56J\) gives augmentation eigenvalues \(2\) and \(-28\). The trace gives multiplicity \(22\) for \(-28\). On constants and the 2-eigenspace the operator \(10I+2J-5A\) is zero. On the \(-28\) eigenspace it acts by \(150\). The three-dimensional commutant makes the two nonconstant eigenspaces irreducible, so the clique-orbit rows span exactly the constants and the 2-eigenspace. The column of \(10I+2J-5A\) at any vertex is therefore an integral ray direction, and the normalized volumes are \((1+150m)^{22}\).


## Verification

### Carried forward

| Source | Theorem | Location |
| --- | --- | --- |
| 10.5281/zenodo.24990407 | Theorem 1 | First edition p. 1 and §3, pp. 2–4. Here Theorem 3 and §5 give the affine equivalence, the explicit dual-line ray and its volume, and the affine case of Ladisch and Schürmann's Conjecture 5.12. Replay below. |
| 10.5281/zenodo.24990407 | Proposition 2 | First edition §2, p. 2. Here Proposition 4 and §2 give the criterion, the volume formula, and separation under normalizer equivalence. Replay below. |
| 10.5281/zenodo.24990407 | Corollary 3 | First edition §4, pp. 4–5. Here Corollary 5 and §6 give the subset, Grassmann and Cartesian constructions, including the explicit Johnson direction. Replay below. |
| 10.5281/zenodo.24990407 | Corollary 4 | First edition §4, p. 5. Here Corollary 6 and §6 give the equitable partition criterion and the McLaughlin ray with volume \((1+150m)^{22}\). Replay below. |
| Earlier general proof, included here | Theorem 1 | Here Theorem 1 and §4 prove the equivalence for all transitive permutation groups and infinitude in layer one in the infinite case. |
| Earlier general proof, included here | Theorem 2 | Here Theorem 2 and §3 prove the integral ray result for primitive rationally reducible actions. Replay below. |

### Exact replays

The proofs are deductive. The Python 3.14.4 programs use exact integer and rational arithmetic to check selected examples. The replay archive has the following SHA-256 digest.

`9b5c7083df9f186c0cd18081000d9b3808bdc9b6b2061a729b3396404a893c5d`

The combined replay archive accompanies this paper at its DOI.

**Affine and incidence examples.** The controls enumerate the lattice points for six cyclic four-coordinate simplices and check a positive rational convex combination of twelve symmetric-group orbit vertices. The benchmark checks distinct columns, row incidence and integral kernel vectors for the inputs in its CSV, including Johnson degrees 10, 15, 21 and 136 and affine degrees 169, 243 and 625. The graph replay constructs the McLaughlin graph from the 23-point Witt design, checks all 37,675 common-neighbor counts, and verifies the 5-clique indexed by 0, 23, 25, 36 and 38. The separate exact enumeration checks 1, 10,000 and 130,321 lattice quotient classes in the nine-coordinate signed-swap affine simplices at parameters zero, one and two. It finds nine vertices and zero extra points at each parameter. The repeated-column control has four extra points. [Herr, Rehn and Schürmann, Example 26](https://arxiv.org/pdf/1401.3638v2#page=20)

Run the original four replay commands from `published-affine/` in the combined archive, or from the root of the first edition's replay archive. The first edition gives the timing and hardware for its recorded run. [First edition, Appendix A](https://doi.org/10.5281/zenodo.24990407)

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B code/replay.py controls
nice -n 10 python3 -I -B code/replay.py benchmark
nice -n 10 python3 -I -B code/mclaughlin.py
nice -n 10 python3 -I -B redteam/check_affine.py
```

Compare the controls verbatim with `data/controls.txt`, the benchmark except its last field with `data/benchmark.csv`, the graph output except the CPU line with `data/mclaughlin.txt`, and the independent enumeration with `redteam/affine-check.txt`.

**Two rays on the edges of the complete graph on five vertices.** Let \(U\) consist of edge weights \(a_i+a_j\) with \(\sum_i a_i=0\), and let \(W\) be its orthogonal complement in the sum-zero space. A coordinate vector gives a shortest projection onto \(U\). Every integral edge weighting of sum one has an integral degree vector \(d\) of sum two, so \(\|d\|^2\geq2\), with equality for the degree vector of an edge. With \(d_0=d-(2/5)\mathbf1\), the squared projection norm is \(\|d_0\|^2/3\), since the degree map sends \((a_i+a_j)_{i<j}\) to \(3a\) when \(\sum_i a_i=0\). The edge stabilizer fixes the direction given by six times the \(W\)-projection of its coordinate vector. For the other ray, the twelve pentagon indicators are orthogonal to \(U\) and distinguish all ten edges. They certify the direction given by fifteen times the \(U\)-projection of a coordinate vector.

At parameter one the two orbit simplices have 16,807 and 65,536 layer-one quotient classes, respectively. In each case only the ten vertices are integral. The replay computes fractional parts of barycentric coordinates of integral points of coordinate sum one. For \(T=I+cP\) with \(P\) an orthogonal projector, \(T^{-1}=I-cP/(1+c)\). The columns of \(cP\) give the computation modulo \(1+c\). A nonzero residue yields a simplex point exactly when its representatives in \([0,1)\) sum to one. The zero residue gives the vertices. Run from `general-proof/` in the combined archive.

```sh
set -o pipefail
sha256sum -c data/STAGE-4-SHA256SUMS
nice -n 10 /usr/bin/python3 -I -B code/check_stage_four.py | diff -u data/stage-4-core-rays.txt -
```


The consolidated deductive proof received an independent mathematical review. Its separate exact checks included three parameter values each for cyclic actions on four and five coordinates, and both ten-coordinate simplices described above. The independent computations found zero extra integral points in the stated cases. The Python 3.14.4 programs and outputs are supplied in the archives. The recorded affine benchmark used 1.86 user CPU seconds and 116,496 KiB peak memory on x86-64 Linux with an Intel Core i5-10400.

Machine-reviewed only. The deductive proof received independent AI mathematical review, with exact integer and rational checks of selected examples. Human specialist review and Lean kernel verification are pending.

OpenAI Codex (GPT-6, serving variant unspecified, 9 December 2026) developed and consolidated the proofs, drafted the paper and wrote and replayed the example checks. Separate OpenAI Codex sessions independently reviewed the affine proof and the consolidated proof and ran separate exact example checks. Gemini 4 Neon independently reviewed the general proof. OpenAI Codex prepared this release.

### Acknowledgements

The projection framework is due to Herr, Rehn and Schürmann and Rehn's dissertation. Dixon supplied the affine representation criterion. The graph example uses the McLaughlin action and clique witness from Brouwer and van Lint and from Haemers and Tonchev. The first edition, its source archive and original replay remain available by DOI. The text and PDF are licensed CC BY 4.0 and the replay code Apache 2.0. [First edition and archives](https://doi.org/10.5281/zenodo.24990407) · [Text license](https://creativecommons.org/licenses/by/4.0/) · [Code license](https://www.apache.org/licenses/LICENSE-2.0)
