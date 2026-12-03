# Extending vector bundles over a regular divisor in a regular affine scheme: formal statement

[Source problem](https://mathoverflow.net/questions/300755) (2018)

Let $A$ be a regular Noetherian ring, let $f$ be an element of $A$ with regular quotient $A/(f)A$, and let $N$ be a finitely generated projective $A[f^{-1}]$-module. Does there necessarily exist a finitely generated projective $A$-module $M$ such that $M \otimes_{A} A[f^{-1}] \simeq N$ as $A[f^{-1}]$-modules?

## What the formal statement says

The statement formalizes the following problem. Let $A$ be a regular Noetherian ring, let $f$ be an element of $A$ with regular quotient $A/(f)A$, and let $N$ be a finitely generated projective $A[f^{-1}]$-module. Does there necessarily exist a finitely generated projective $A$-module $M$ such that $M \otimes_{A} A[f^{-1}] \simeq N$ as $A[f^{-1}]$-modules?

## Scope notes

Rings are commutative with identity. regular ring includes Noetherianity and regularity at every prime localization. The quotient uses the principal ideal span {f}, and away f inverts the powers of f. Modules are bundled in module cat, with finite generation and projectivity expressed by finite and projective. The given module can have a carrier in any universe. The extending module uses the maximum of the ring and given module universes. Scalar extension places the localization on the left to use its canonical module action on the tensor product. Tensor symmetry identifies this with the displayed factor order. The isomorphism is a linear equivalence over the localization.

The following material from the source is outside the formal statement. Quillen's original formulation and the special cases and references discussed in the problem comments.

## Status

Proved by us · [Proof page](https://www.tomdco.com/proofs/v0.0.202612030003/mo-300755) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174949)

## Verification

Accepted by the official LeftToSolve checker at pin `96d85997473fa2ae2e862f8100f6430de826be5b`. The [Lean statement](statement.lean) has SHA-256 `d84e7fe24f68075cf76694d88cccacb0b6be7de981dc8641b188653f67e4631d`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-300755)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
