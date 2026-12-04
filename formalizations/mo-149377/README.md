# Replacing commutative C*-algebras by simple ones: formal statement

[Source problem](https://mathoverflow.net/questions/149377) (2013)

Is there a simple C$^*$-algebra $A$ with $K_*(A) \cong K_*(\mathbb{C})$ such that there is an injection $Homeo(\mathbb{R}^{2n}) \to Aut(A)$?

## What the formal statement says

For each natural number $n$ there is a nonzero complex C*-algebra $A$, with no unit required, whose only norm-closed two-sided ideals are $0$ and $A$ and for which there is an injective group homomorphism from all self-homeomorphisms of $\mathbb R^{2n}$ to the complex-linear *-automorphisms of $A$. In each of degrees 0 and 1, the K-group of $A$ is additively isomorphic to the corresponding group of $\mathbb C$, with both groups defined using norm homotopy and block sum of finite idempotent or invertible matrices, respectively, over the forced unitization and with scalar classes killed.

## Scope notes

The dimension parameter ranges over all natural numbers, with Euclidean space given by the indices below 2 * n → ℝ in the product topology. Algebras use complex a C*-algebra with no unit assumed structure, which allows algebras with or without a unit. Simplicity requires a nonzero algebra whose only norm-closed two-sided ideals are zero and the whole algebra. The injection is a group homomorphism from all self-homeomorphisms to all complex linear star-algebra automorphisms, with both groups under composition. Operator K-theory is taken as a pair of additive groups in degrees zero and one, with a degree-preserving isomorphism. Each group is presented by norm-homotopy classes of idempotents or invertibles in finite matrices over the forced unitization, using block sum for addition and killing the classes from the scalar inclusion. supplies the unitization, matrices, paths, free abelian groups, and group quotients. The carrier of the algebra lies in the statement's universe.

The following material from the source is outside the formal statement. The introductory problem about a functorial construction for arbitrary commutative C*-algebras, the example involving a trivial action on the scalars, and the comment about permuting tensor factors.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030004/mo-149377) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/173800)

## Verification

Accepted by the official LeftToSolve checker at pin `36db136fe4f297e3882955b2a2ca3665e9239dc8`. The [Lean statement](statement.lean) has SHA-256 `5300c71c1a8fc2a4d71c051a9bed0f03fa8d4bf0b3389cdc2dee52e489a0045b`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-149377)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
