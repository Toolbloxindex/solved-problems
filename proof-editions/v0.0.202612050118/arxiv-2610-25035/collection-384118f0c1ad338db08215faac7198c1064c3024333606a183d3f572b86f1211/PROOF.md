# A real symmetric matrix of any finite size is saddle exactly when it has at most one positive and at most one negative eigenvalue, counted with multiplicity

## Source and exact scope

Jian Ge, Mijia Lai and Yuntian Zhu ask whether a compact connected Riemannian manifold $(M^n,g)$ with smooth boundary and $n\geq 3$ must be isometric to the standard hemisphere if its sectional curvature is at least $1$, its boundary is isometric to the standard unit sphere, and the boundary’s second fundamental form is Codazzi. [Saddle Codazzi tensor on spheres and hemisphere rigidity (2026)](https://arxiv.org/abs/2610.25035)

The Lean proof formalizes the eigenvalue characterization in the paper’s rank-two lemma, a supporting result for the hemisphere rigidity problem. The statement is from the upstream repository at commit `ae27933512517071023c18255fd9dbc80e5a1c98` (statement credited to @yhay81).

Use the Euclidean dot product on $\mathbb R^n$. For a real symmetric matrix $A$, the form $h_A(u,v)=u^TAv$ is called saddle if its restriction to each two-dimensional subspace has nonpositive determinant in an orthonormal basis. Any two such bases give the same determinant, since an orthogonal change of basis multiplies it by the square of a determinant of absolute value $1$.

For a real symmetric matrix of any finite size, the plane test can be decided by counting eigenvalues on either side of zero. It passes exactly when at most one entry in the eigenvalue list is above zero and at most one is below zero. Repeated eigenvalues are counted separately.

**Theorem.** For every integer $n\geq 0$ and every real symmetric $n\times n$ matrix $A$, let $\lambda_1,\ldots,\lambda_n$ list its eigenvalues with multiplicity. The inequality
$$
(u^TAu)(v^TAv)-(u^TAv)^2\leq 0
$$
holds for every pair $u,v\in\mathbb R^n$ with $u^Tu=v^Tv=1$ and $u^Tv=0$ if and only if each of the sets $\{i\in\{1,\ldots,n\}:\lambda_i>0\}$ and $\{i\in\{1,\ldots,n\}:\lambda_i<0\}$ has cardinality at most one.

## Proof

### Orthogonal diagonalization

The real spectral theorem applies because $A$ is symmetric. It supplies a matrix $Q$ whose columns are an orthonormal eigenbasis and for which
$$
Q^TQ=QQ^T=I,\qquad Q^TAQ=D=\operatorname{diag}(\lambda_1,\ldots,\lambda_n).
$$
The checked proof uses Mathlib’s unitary eigenvector matrix and its diagonalization identity. Over $\mathbb R$, conjugate transpose is transpose, so the two unitary identities give the two orthogonality identities above.

For any $x,y\in\mathbb R^n$, associativity and the transpose identity $(Qx)^T=x^TQ^T$ give
$$
(Qx)^T(Qy)=x^Ty,\qquad (Qx)^TA(Qy)=x^TDy.
$$
Thus the change of coordinates preserves orthonormality and expresses the form in eigenvalue coordinates.

### What the saddle condition forces

Assume the determinant inequality holds on every orthonormal pair. For distinct indices $i,j$, the coordinate vectors $e_i,e_j$ have unit length and disjoint supports. Hence $Qe_i,Qe_j$ are an orthonormal pair. Their two diagonal form values are $\lambda_i,\lambda_j$, and their mixed form value is $0$ because $D$ is diagonal. The determinant inequality gives $\lambda_i\lambda_j\leq 0$.

For a finite set to have cardinality at most one is equivalent to any two of its elements being equal. Two distinct indices with positive eigenvalues would give a positive product, and so would two distinct indices with negative eigenvalues. Thus both cardinality bounds follow. Conversely, if both bounds hold, a positive product $\lambda_i\lambda_j$ would force both eigenvalues to be strictly positive or both to be strictly negative, so their indices would coincide. The two bounds therefore give $\lambda_i\lambda_j\leq 0$ for every $i\ne j$.

### Why the eigenvalue bounds suffice

Assume the two cardinality bounds and take any $x,y\in\mathbb R^n$. Since $D$ is diagonal, $x^TDy=\sum_i\lambda_i x_i y_i$, with all sums over the coordinate indices. The determinant expression satisfies
$$
2\bigl((x^TDx)(y^TDy)-(x^TDy)^2\bigr)
=\sum_{i,j}\lambda_i\lambda_j(x_i y_j-x_j y_i)^2.
$$
Indeed, the two squared terms in the expansion on the right have equal sums by exchanging $i$ and $j$. Each sum factors as $(\sum_i\lambda_i x_i^2)(\sum_j\lambda_j y_j^2)$. The cross term sums to $-2(\sum_i\lambda_i x_i y_i)^2$ by distributing the product of the two sums. This gives the identity.

When $i=j$ the summand vanishes. When $i\ne j$, the factor $\lambda_i\lambda_j$ is nonpositive by the cardinality bounds, and the square is nonnegative. Every summand is therefore nonpositive. Dividing by $2$ gives the determinant inequality for $D$ on every pair $x,y$.

Now take any orthonormal pair $u,v$ for the original test and put $x=Q^Tu$, $y=Q^Tv$. Since $QQ^T=I$, we have $Qx=u$ and $Qy=v$. The form identity from the diagonalization transfers all three entries of the determinant expression from $D$ on $x,y$ to $A$ on $u,v$, proving the inequality. The sums and pairwise conditions also apply in dimensions zero and one, where there are no distinct pairs of coordinate indices and no orthonormal pairs.

## Lean statements

- `OMA.S_arxiv_2610_25035.main` states the equivalence for all square real matrices indexed by `Fin n` with the symmetry hypothesis `Matrix.IsHermitian`. [Lean statement](statement.lean)
- `OMA.SaddleEigenvalues.saddleTransport` gives the change-of-coordinates identity for the bilinear form, and `OMA.SaddleEigenvalues.saddleWeightedSum` writes the diagonal form as a weighted coordinate sum.
- `OMA.SaddleEigenvalues.saddlePairwiseIff` equates the nonpositive products at distinct indices with the two eigenvalue count bounds.
- `OMA.SaddleEigenvalues.saddleDiagonalNonpos` derives the determinant inequality for arbitrary pairs of vectors from the nonpositive products at distinct indices.
- `OMA.solution` proves the type of the upstream declaration using orthogonal diagonalization and the four lemmas. [Lean proof](proof.lean)

## References

[Source problem](<https://arxiv.org/abs/2610.25035>) — Jian Ge, Mijia Lai, Yuntian Zhu  
Formal statement — credited to @yhay81
