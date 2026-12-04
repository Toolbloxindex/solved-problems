# Abelian varieties (over ℚ) with large Mordell–Weil rank: formal statement

[Source problem](https://mathoverflow.net/questions/294552) (2018)

The problem asks for an abelian variety of each prescribed positive dimension whose Mordell–Weil rank exceeds any prescribed positive real multiple of that dimension. “My problem is this: let $g \geq 1$ be a positive integer.

## What the formal statement says

For every integer $g\geq 1$ and every real $C>0$, there exists a $g$-dimensional abelian variety $A$ over $\mathbb Q$ whose group $A(\mathbb Q)$ has finite $\mathbb Z$-rank $r>Cg$.

## Scope notes

The base field is ℚ. An abelian variety is a commutative group object in category of schemes over Spec ℚ whose structure morphism is smooth, proper and geometrically connected. Its underlying scheme has topological Krull dimension g : ℕ, compared in with a least element adjoined ℕ∞. Its group of rational points is the group of morphisms from the terminal object of that over-category, with the induced group law written additively. The Mordell–Weil rank is the ℤ-module rank of this group, required to equal a natural number r as a cardinal. The positive coefficient C and the strict inequality are in ℝ, with g and r cast to ℝ.

The following material from the source is outside the formal statement. The problem about a function u tending to infinity and its logarithmic example, or the background results on elliptic-curve ranks, finite generation and products.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174002)

## Verification

Accepted by the official LeftToSolve checker at pin `c6115c0e019549a5703651318c24c68a5dfa3c53`. The [Lean statement](statement.lean) has SHA-256 `a164cff38ae0fdf4f7707c7e3c13ed81de5faef0364c9fd1fdc16df1f63b88f7`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-294552)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
