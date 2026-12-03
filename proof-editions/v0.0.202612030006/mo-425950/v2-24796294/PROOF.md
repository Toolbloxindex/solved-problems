# The transported Frobenius determines a model over a prime field

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/425950) (2022).

**Theorem.** Let $p$ be prime, and let $Y,Z$ be schemes over $\mathbb F_p$ with isomorphisms over $\overline{\mathbb F}_p$ from their base changes to the same scheme $X$. On each base change, take the endomorphism that fixes the projection to the model and acts by the $p$th-power Frobenius on the algebraic-closure factor. If these endomorphisms agree as morphisms of the underlying scheme $X$, then $Y\cong Z$ over $\mathbb F_p$.

## Proof

Write $k=\mathbb F_p$, $L=\overline k$ and $\sigma(a)=a^p$. Let $\phi$ denote the common transported endomorphism. The projections $\pi_Y:X\to Y$ and $\pi_Z:X\to Z$ are invariant under $\phi$. We use the fact that any morphism out of $Y_L$ invariant under $1\times\sigma$ descends uniquely through the projection $Y_L\to Y$.

First consider an invariant open of $Y_L$. Restrict to an affine chart $\operatorname{Spec}A$ of $Y$, and let $I\subseteq L\otimes_k A$ be the radical ideal of the closed complement in the base-changed chart. Frobenius preserves $I$. Fix a $k$-basis of $A$ and write tensors in the corresponding $L$-basis. For a nonzero $w\in I$, choose a nonzero $z\in I$ with inclusion-minimal support among those supported on the coordinates of $w$, and normalize one nonzero coordinate of $z$ to $1$. Then $\sigma(z)-z$ belongs to $I$, and its support is strictly smaller than that of $z$ if it is nonzero. Hence $z$ is fixed, so its coefficients lie in $k$. Subtracting a scalar multiple of $z$ from $w$ cancels the normalized coordinate. Induction on the support size now writes $w$ as an $L$-linear combination of elements of $I$ coming from $A$. Thus $I$ is extended from $I\cap A$, and the closed complement is a pullback on every affine chart. In particular the open is a union of full fibers. The faithfully flat, quasi-compact projection is a quotient map on underlying spaces, so this open descends to an open of $Y$.

Now let $f:Y_L\to W$ be invariant. The inverse images of affine opens of $W$ descend by the preceding argument. On an affine chart $\operatorname{Spec}A$ of such a descended open, the map to the affine open of $W$ is given by a ring map with values in $L\otimes_k A$ fixed by Frobenius. In the same basis, a tensor is fixed precisely when each of its finitely many scalar coefficients is fixed, hence in $k$. The fixed field is $k$ because the $p$ elements of $k$ are all roots of $T^p-T$, a polynomial of degree $p$. The ring map therefore factors uniquely through $A$. The affine maps agree on overlaps because the faithfully flat projections are epimorphisms of schemes, and they glue to the asserted unique map.

Apply descent to $\pi_Z$ viewed on $Y_L$ and to $\pi_Y$ viewed on $Z_L$. This gives maps $Y\to Z$ and $Z\to Y$ whose compositions become the identities after the faithfully flat projections. Uniqueness forces the compositions to be identities and also forces both maps to respect the structure maps to $\operatorname{Spec}k$. Thus $Y$ and $Z$ are isomorphic over $k$.

## Lean statements

- `OMA.S_mo_425950.main` states the problem. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-425950/statement.lean).
- `OMA.solution` proves that statement. [Proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-425950/proof.lean).
