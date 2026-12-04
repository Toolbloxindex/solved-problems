# Product of integer-weight characters on $U(1)$

## Source and exact scope

In the MathOverflow problem, richrow asks for a formula for the tensor-product decomposition of irreducible $U(n)$ representations with integral highest weights. The problem also expresses the decomposition in terms of characters and singles out pairs where one weight has nonnegative entries and the other has nonpositive entries. [MathOverflow problem](https://mathoverflow.net/questions/398071)

Statement from LeftToSolve's open-math-agents repository (commit 7f5e0bbdd1037c502ba75c1568f45719830447b6).

Identify $U(1)$ with the multiplicative group of complex numbers of modulus one. At any element of this group, multiplying the character values for two integer weights gives the value for their sum. The weights may have either sign or be zero. This function identity on the unit circle is a supporting result for the tensor-product problem through its character formulation.

**Theorem.** Let $S^1=\{z\in\mathbb C:|z|=1\}$ with complex multiplication and let $\iota:S^1\hookrightarrow\mathbb C$ be the inclusion. For every $m,n\in\mathbb Z$, the two maps from $S^1$ to $\mathbb C$ satisfy

$$
\bigl(z\mapsto\iota(z^m)\,\iota(z^n)\bigr)
=
\bigl(z\mapsto\iota(z^{m+n})\bigr).
$$

The powers are taken in $S^1$, using the group inverse for negative exponents.

## Proof

Fix integers $m,n$. By function extensionality, it suffices to compare the values of the two maps at an arbitrary $z\in S^1$. The unit circle is a group because complex multiplication preserves modulus one, the identity has modulus one, and each element is nonzero with inverse of modulus one. The integer power law `zpow_add` in this group gives $z^{m+n}=z^m z^n$.

Apply the inclusion to this equality and use the fact that multiplication in $S^1$ is induced by complex multiplication. The resulting equality is

$$
\iota(z^{m+n})=\iota(z^m z^n)=\iota(z^m)\,\iota(z^n).
$$

Lean rewrites the right-hand side of the pointwise goal by `zpow_add` and simplifies the coercion of the product. Since $z$ was arbitrary, the two maps coincide.

## Lean statements

- `OMA.S_mo_398071.main` states the function equality for all integer weights with domain `Circle` and codomain `ℂ`. [Lean statement](statement.lean)
- `OMA.solution` proves the proposition stated by `OMA.S_mo_398071.main`. [Lean proof](proof.lean)
