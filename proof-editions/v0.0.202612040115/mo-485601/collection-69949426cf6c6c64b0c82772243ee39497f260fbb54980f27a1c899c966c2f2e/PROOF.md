# Unique harmonic representatives for square-zero linear maps on finite-dimensional real inner product spaces

## Source and exact scope

The MathOverflow problem, credited to user90041 in the catalogue, asks why the Hodge Laplacian on differential forms on a Riemannian manifold has the same algebraic form as the difference of two cochain-homotopic maps. [MathOverflow problem](https://mathoverflow.net/questions/485601)

This supporting result uses the statement from LeftToSolve's open-math-agents repository (commit 1b9d17c179439077ebd6848a0896cf16fd374415). It isolates the algebraic identity in an ungraded, finite-dimensional real inner product space. The Laplacian and the zero map satisfy the algebraic cochain homotopy identity, with the adjoint as the homotopy operator. A vector is closed if it is in the kernel of the differential, exact if it is in the image of the differential, and harmonic if the Laplacian sends it to zero.

For every square-zero linear endomorphism of a finite-dimensional real inner product space, the Laplacian formed with its adjoint commutes with the endomorphism. On a closed vector it is obtained by applying the adjoint and then the endomorphism, so its value is exact. Each class of closed vectors modulo exact vectors has exactly one harmonic representative.

**Theorem.** Let $V$ be any finite-dimensional real inner product space and let $d:V\to V$ be any linear map satisfying $d\circ d=0$. Set $\delta=d^*$, the adjoint with respect to the given inner product, and $L=d\circ\delta+\delta\circ d$. Then

1. $d\circ L=L\circ d$.
2. For every $z\in V$ with $dz=0$, one has $Lz=d(\delta z)$.
3. For every $z\in V$ with $dz=0$, there is a unique $h\in V$ such that $Lh=0$ and there exists $y\in V$ with $z=h+dy$.

## Proof

### Harmonic vectors and the orthogonal complement

The adjoint identity gives $\langle da,b\rangle=\langle a,\delta b\rangle$. By symmetry of the real inner product it also gives $\langle\delta a,b\rangle=\langle a,db\rangle$. Hence for any $x\in V$,

$$
\langle Lx,x\rangle
=\langle d(\delta x),x\rangle+\langle\delta(dx),x\rangle
=\|\delta x\|^2+\|dx\|^2.
$$

If $Lx=0$, the two nonnegative squared norms sum to zero. Each is therefore zero, so $dx=0$ and $\delta x=0$. Conversely, if both vectors vanish, then $Lx=0$ by its defining formula.

Write $R=\operatorname{im}d$. If $x\in R^\perp$, then $d(\delta x)\in R$, so

$$
\|\delta x\|^2=\langle d(\delta x),x\rangle=0.
$$

Thus $\delta x=0$. Conversely, if $\delta x=0$, then every element $dy$ of $R$ satisfies $\langle dy,x\rangle=\langle y,\delta x\rangle=0$. This proves $R^\perp=\ker\delta$.

### Commutation and action on closed vectors

From $d^2=0$ and linearity, for each $x\in V$ we get

$$
d(Lx)=d(d(\delta x))+d(\delta(dx))=d(\delta(dx)),
\qquad
L(dx)=d(\delta(dx))+\delta(d(dx))=d(\delta(dx)).
$$

Equality on every vector gives $d\circ L=L\circ d$. If $dz=0$, then $\delta(dz)=0$, so $Lz=d(\delta z)$. On closed vectors, its value represents zero in $\ker d/R$, since it belongs to $R$ and $d^2=0$ gives $R\subseteq\ker d$.

### Existence and uniqueness of the representative

The orthogonal decomposition theorem gives $V=R\oplus R^\perp$. It applies because $R$ is a subspace of a finite-dimensional inner product space and is therefore finite-dimensional and complete. In particular every vector is a sum of one vector in $R$ and one in $R^\perp$, and their intersection is $\{0\}$.

Fix $z$ with $dz=0$. Decompose it as $z=h+dy$ with $h\in R^\perp$, using the definition of $R$ to write its range component as $dy$. Applying $d$ gives $0=dh+d(dy)=dh$. Also $\delta h=0$ because $h\in R^\perp$. The harmonic characterization gives $Lh=0$.

If $h'$ is a harmonic vector with $z=h'+dy'$ for some $y'\in V$, then $\delta h'=0$ by the same characterization. Both $h'$ and $h$ belong to $R^\perp$, so their difference belongs to $R^\perp$. Comparing the two expressions for $z$ gives $h'-h=dy-dy'=d(y-y')\in R$. The intersection property forces $h'-h=0$, proving uniqueness.

## Lean statements

- `OMA.S_mo_485601.main` states the commutation identity, the formula on closed vectors, and existence and uniqueness of the harmonic representative under the stated finite-dimensional real hypotheses. [Lean statement](statement.lean)
- `OMA.solution` proves exactly that declaration's type. Its local facts `square_zero`, `adjoint_right`, and `adjoint_left` supply the pointwise square-zero and adjoint identities. `harmonic` and `orthogonal_iff` establish the two kernel characterizations. The final part uses `Submodule.isCompl_orthogonal` for both the decomposition and the zero intersection. [Lean proof](proof.lean)

## References

[Source problem](<https://mathoverflow.net/questions/485601>) — user90041  
Formal statement — from LeftToSolve's open-math-agents repository (commit 1b9d17c179439077ebd6848a0896cf16fd374415)
