# Principal-minor valuations under the rank-at-most-one condition

# Introduction

Principal minors of skew-symmetric matrices give an algebraic construction of valuated even $\Delta$-matroids [Rincón (2012), Sections 4 and 5](https://doi.org/10.1016/j.jcta.2011.08.001). Cheung, Chin, Liu and Vinzant [Cheung, Chin, Liu and Vinzant (2026), Theorem 6.1](https://doi.org/10.5802/alco.512) showed that Hermitian and skew-Hermitian matrices over valued fields give valuated $\Delta$-matroids. They asked whether the same conclusion holds after a rank-one perturbation of a specified form [Cheung, Chin, Liu and Vinzant (2026), Conjectures 6.14 and 6.17](https://doi.org/10.5802/alco.512). They proved the skew-Hermitian perturbation case in odd residue characteristic and the characteristic-two Hermitian perturbation case for a trivial valuation [Cheung, Chin, Liu and Vinzant (2026), Propositions 6.15 and 6.18](https://doi.org/10.5802/alco.512). Their two questions account for the odd-dimensional Hermitian case of their construction of valuated $\Delta$-matroids from isotropic subspaces [Cheung, Chin, Liu and Vinzant (2026), Remark 7.5](https://doi.org/10.5802/alco.512).

Over the complex Puiseux field with its usual conjugation, the principal-minor claim also follows from Chin’s coefficient-valuation theorem for stable polynomials. Multiplying $A$ by $-1$ if necessary makes $A+A^*$ positive semidefinite, since a Hermitian matrix of rank at most one has a single sign. The sum of $A$ and a diagonal matrix with positive real parts is then nonsingular, as the real part of its quadratic form is positive on every nonzero vector. Thus the principal-minor generating polynomial is stable after rotating the variables from the upper half-plane to the right half-plane. The resulting coefficient valuations agree with the principal-minor valuations up to complementation of the index sets [Chin (2026), Theorem 4.1](https://arxiv.org/pdf/2609.13501v1#page=5).

The Hermitian and skew-Hermitian cases are due to Cheung, Chin, Liu and Vinzant. Our contribution is a rank condition and a proof valid in every characteristic that cover both perturbations and the odd-dimensional Hermitian case. Let $(K,\nu)$ be a field with a nonarchimedean valuation $\nu\colon K\to\mathbb R\cup\{\infty\}$ and an automorphic involution preserving $\nu$. Write $A^*=\overline A^{\,T}$ for the conjugate transpose and $A_S=\det A[S,S]$ for a principal minor, with $A_\varnothing=1$.

**Theorem 1.** If $A\in K^{n\times n}$ and $\operatorname{rank}(A+A^*)\leq 1$, then $S\mapsto \nu(A_S)$ is a valuated $\Delta$-matroid.

**Corollary 2.** Both of the following families have valuated $\Delta$-matroid principal-minor valuations.

1. $A=B+C$, with $B$ skew-Hermitian and $C$ Hermitian of rank one.
2. In characteristic two, $A=B+\omega C$, with $B$ and $C$ Hermitian, $\operatorname{rank}C=1$, and $\omega+\overline\omega=1$.

These are Conjectures 6.14 and 6.17 of the journal article, respectively, numbered 6.13 and 6.16 in the arXiv preprint [Cheung, Chin, Liu and Vinzant (2026)](https://doi.org/10.5802/alco.512).

**Corollary 3.** Let $V$ be a nondegenerate Hermitian space of dimension $2n+1$ and Witt index $n$, with a nontrivial involution as above. Fix a Witt basis of $n$ hyperbolic pairs and one anisotropic vector. For an $n$-dimensional maximal isotropic subspace, the valuations of the transversal minors obtained by choosing one coordinate in each hyperbolic pair form a valuated $\Delta$-matroid on $[n]$. This is Conjecture 7.3 with the hypotheses of Theorem 7.2 in the source [Cheung, Chin, Liu and Vinzant (2026)](https://doi.org/10.5802/alco.512).

For Theorem 1, diagonal congruence absorbs a linear functional defining a lower face. A principal pivot at a minimizing set preserves the rank condition and makes all principal-minor valuations nonnegative. The $1\times1$ and $2\times2$ minors then force every entry into the valuation ring. Symmetric exchange follows by reducing the pivoted matrix and inspecting one row of a nonsingular principal submatrix. For Corollary 3, a choice of one independent coordinate per hyperbolic pair identifies the isotropic subspace with the graph of a matrix satisfying the rank condition.

# Principal pivots and integrality

For $T\subseteq[n]$, let $P_T$ be the diagonal projection onto the coordinates in $T$. For any matrix $M$, the determinant of $I-P_T+P_T M$ is $M_T$. Indeed, ordering $T$ before its complement by the same permutation on rows and columns gives a block upper triangular matrix with diagonal blocks $M[T,T]$ and the complementary identity.

**Lemma 4.** If $M_T\ne 0$, put
$$
X=I-P_T+P_T M,\qquad Y=P_T+(I-P_T)M,\qquad N=YX^{-1}.
$$
For every $U\subseteq[n]$,
$$
N_U=\frac{M_{T\triangle U}}{M_T},\qquad
N+N^*=(X^{-1})^*(M+M^*)X^{-1}.
$$

**Proof.**
The matrix $(I-P_U+P_U N)X=(I-P_U)X+P_UY$ has row $i$ of $M$ if $i\in T\triangle U$, and row $i$ of the identity otherwise. Taking determinants gives the first identity. For the second, $P_T=P_T^*$ and $P_T(I-P_T)=0$ give
$$
X^*Y=(I-P_T)M+M^*P_T,\qquad X^*Y+Y^*X=M+M^*.
$$
Substitute $Y=NX$ and multiply by the two inverses. $\square$

Write $\mathcal O=\{x:\nu(x)\geq0\}$ for the valuation ring, $\mathfrak m=\{x:\nu(x)>0\}$ for its maximal ideal, and $k=\mathcal O/\mathfrak m$ for the residue field. The involution preserves both $\mathcal O$ and $\mathfrak m$ and induces an involution on $k$.

**Lemma 5.** Suppose $\operatorname{rank}(N+N^*)\leq1$, and every principal minor of $N$ of order one or two lies in $\mathcal O$. Then $N$ has entries in $\mathcal O$. Its reduction $R$ satisfies $\operatorname{rank}(R+R^*)\leq1$.

**Proof.**
The diagonal entries of $N$ are integral. Put $H=N+N^*$, so the diagonal entries of $H$ are integral too. Rank at most one and Hermitian symmetry give
$$
H_{ii}H_{jj}=H_{ij}H_{ji}=H_{ij}\overline{H_{ij}},
$$
where the subscripts on entries denote matrix positions. Thus if $H_{ij}\ne0$, its valuation is half that of the integral product on the left. So every entry of $H$ is integral. If some off-diagonal $N_{ij}$ had negative valuation, the equality $H_{ij}=N_{ij}+\overline{N_{ji}}$ would force $\nu(N_{ji})=\nu(N_{ij})<0$, since a sum of terms with unequal valuations has the smaller valuation. This would give
$$
\nu(N_{ii}N_{jj}-N_{ij}N_{ji})
 =2\nu(N_{ij})<0.
$$
The assumed integrality of this principal minor rules that out. Finally, all $2\times2$ minors of $H$ vanish and remain zero after reduction. $\square$

**Lemma 6.** Let $R$ be a matrix over a field with involution, with $\operatorname{rank}(R+R^*)\leq1$. If $R_U\ne0$ and $i\in U$, there exists $j\in U$ with $R_{\{i,j\}}\ne0$. The choice $j=i$ gives the singleton.

**Proof.**
If $R_{ii}\ne0$, take $j=i$. Otherwise $H=R+R^*$ has $H_{ii}=0$. The identity $H_{ij}\overline{H_{ij}}=H_{ii}H_{jj}=0$ implies $H_{ij}=0$ for all $j$. In particular $R_{ji}=-\overline{R_{ij}}$. Row $i$ of the invertible block $R[U,U]$ has a nonzero entry $R_{ij}$, where $j\ne i$. The principal minor on $\{i,j\}$ is then $R_{ij}\overline{R_{ij}}\ne0$. $\square$

# Proof of Theorem 1

For every $w\in\mathbb R^n$, let $\mathcal F_w$ be the sets minimizing
$$
\nu(A_S)+\sum_{i\in S}w_i.
$$
The minimum is finite because $A_\varnothing=1$. In the regular subdivision defined by the finite heights $\nu(A_S)$, the cells are the convex hulls of the indicator vectors of these minimizing families. This follows by scaling the positive last coordinate of the normal to a lower face to one. We use the symmetric exchange definition of a $\Delta$-matroid [Cheung, Chin, Liu and Vinzant (2026), §1](https://doi.org/10.5802/alco.512). If $T,S\in\mathcal F_w$ and $i\in T\triangle S$, there must be $j\in T\triangle S$ such that $T\triangle\{i,j\}\in\mathcal F_w$.

We first realize the weights over a field extension. On the rational function field $L=K(z_1,\ldots,z_n)$, extend the involution by fixing each $z_i$. Give a nonzero polynomial $\sum_m a_m z^m$ value
$$
\min_{m:\,a_m\ne0}\left(\nu(a_m)+\tfrac12\sum_i m_iw_i\right)
$$
and give a fraction the difference of the numerator and denominator values. To verify multiplicativity on polynomials, choose in each factor the lexicographically least exponent of minimum weight. Their sum occurs from only one pair of minimum-weight exponents, since lexicographic order is preserved under addition. All other contributions to that coefficient have strictly larger valuation, so the coefficient realizes the sum of the two minimum weights. All other product terms have weight at least that sum. The triangle inequality follows coefficientwise. The resulting valuation extends $\nu$, preserves the involution, and satisfies $\nu(z_i)=w_i/2$.

Let $D=\operatorname{diag}(z_1,\ldots,z_n)$ and $M=DAD$. As $D=D^*$, the matrix $M+M^*$ has rank at most one. Also $\nu(M_S)=\nu(A_S)+\sum_{i\in S}w_i$. Fix $T\in\mathcal F_w$ and pivot $M$ at $T$ by Lemma 4. Every $N_U$ has nonnegative valuation and $N+N^*$ has rank at most one. Lemma 5 gives an integral $N$, so its residue $R$ satisfies
$$
R_U\ne0\quad\Longleftrightarrow\quad \nu(N_U)=0
\quad\Longleftrightarrow\quad T\triangle U\in\mathcal F_w.
$$
For $S\in\mathcal F_w$ and $i\in T\triangle S$, apply Lemma 6 with $U=T\triangle S$. The resulting $j$ gives $T\triangle\{i,j\}\in\mathcal F_w$, as required. Thus every cell is a $\Delta$-matroid polytope. $\square$

# Proofs of the corollaries

For Corollary 2(1), $A+A^*=2C$. For Corollary 2(2), $A+A^*=(\omega+\overline\omega)C=C$. Both have rank at most one, including when $2C=0$. Apply Theorem 1. $\square$

For Corollary 3, write the Hermitian form in coordinates $(x,y,z)$ as
$$
b\big((x,y,z),(x',y',z')\big)
=x^*y'+y^*x'+\alpha\overline z z',
$$
with $\alpha\ne0$ fixed by the involution. Let $L$ be the maximal isotropic subspace. Choose a largest independent family of restrictions to $L$ of coordinate functionals, taking at most one from each pair. Swap the two coordinates in selected pairs if necessary and index the chosen functionals by $x_1,\ldots,x_r$. For $v\in L$ in their common kernel, both coordinates in every unchosen pair vanish by maximality of the independent family. Thus $b(v,v)=\alpha\overline z z=0$, so $z=0$. Now $v$ has only the coordinates $y_1,\ldots,y_r$ possibly nonzero. Since $b(v,v')=0$ for every $v'\in L$, the independence of $x_1,\ldots,x_r$ on $L$ forces those $y$-coordinates to vanish. The common kernel is zero, so $r=\dim L=n$.

Use $x$ as coordinates on $L$, so that $y=Ax$ and $z=ux$ for a row $u$. Isotropy gives $A+A^*=-\alpha u^*u$, of rank at most one. The determinant for the chart that selects $y_i$ for $i\in S$ and $x_i$ otherwise is $A_S$, up to a sign from coordinate order. The change to the $x$-basis multiplies all transversal determinants by the same nonzero scalar, and each pair swap flips a cube coordinate. Both operations preserve the property of being a valuated $\Delta$-matroid. Theorem 1 applies. $\square$

# Verification

The written proof received independent AI review. The Lean files and exact arithmetic can be replayed as described in [REPLAY.md](REPLAY.md). Human specialist review is pending. OpenAI Codex developed the proof and wrote the arithmetic checks. Gemini reviewed the proof and formalized it in Lean.
