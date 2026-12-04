# Can the Lie group Aff(1) be extended?: formal statement

[Source problem](https://mathoverflow.net/questions/423565) (2022)

I was wondering if there can exist an even larger (but still finite-dimensional) Lie group of transformations over $\mathbb{R}^1$, which contains $\text{Aff}(1)$ as a subgroup.

## What the formal statement says

There exists a finite-dimensional Hausdorff, second-countable real Lie group acting faithfully and jointly smoothly on the real line. Its image in the permutation group of $\mathbb R$ strictly contains the group of all maps $x\mapsto ax+b$ with $a,b\in\mathbb R$ and $a\ne 0$.

## Scope notes

The real line is ℝ with its standard smooth structure and its affine structure over itself. The full affine group consists of the real affine equivalences ℝ ≃ᵃ[ℝ] ℝ, whose maps have the form x ↦ a * x + b with a ≠ 0 and a, b : ℝ. The ambient group is Hausdorff and second countable, with a manifold structure without boundary modeled on the ℝ-valued tuples of length n for a natural number n. compatible manifold charts and lie group are used at smoothness ∞. A group of transformations is represented by a a group or monoid action that is jointly smooth (cont m diff s mul) and faithful (faithful s mul). Proper containment is strict inclusion of the images of the two groups in permutations ℝ.

The following material from the source is outside the formal statement. The introductory observations about translations and scaling, the infinite-dimensional diffeomorphism group, and the comment about Möbius transformations on the real line with a point at infinity.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030006/mo-423565) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/182916)

## Verification

Accepted by the official LeftToSolve checker at pin `48787d671245334ae39909bb348c9de7d0bd8058`. The [Lean statement](statement.lean) has SHA-256 `7894324c28ea49b03c13a13a39d1b187e3d973cd7adf00ed388ab6619bd68cba`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-423565)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
