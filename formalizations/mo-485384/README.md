# Banach algebras that are (nearly) isomorphic to their duals as bimodules: formal statement

[Source problem](https://mathoverflow.net/questions/485384) (2025)

Let $A$ be a simple, unital Banach algebra. “Suppose there exists an injective continuous bimodule map $D:A\to A^*$ with dense range.

## What the formal statement says

Every unital real or complex Banach algebra $A$ that is simple as a ring is finite-dimensional over its scalar field if it admits an injective continuous linear bimodule map into its continuous dual with operator-norm dense range. The dual actions are $(aφ)(x)=φ(xa)$ and $(φa)(x)=φ(ax)$.

## Scope notes

The scalar field is real or complex, expressed by RCLike. normed ring, normed algebra and complete space give a unital Banach algebra with a submultiplicative norm. simple ring means the algebra is nonzero and has only the zero and whole two-sided ideals. the continuous linear dual is the continuous scalar-valued dual with the operator norm. A continuous bimodule map is a continuous linear map satisfying the two action identities, evaluated at each $x\in A$ with $(a f)(x)=f(xa)$ and $(f a)(x)=f(ax)$. dense range uses the operator-norm topology of the dual. finite dimensional is over the base field.

The following material from the source is outside the formal statement. The surjective case in the footnote, the observations about tracial functionals and commutators, and the comment about weighted group algebras.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030007/mo-485384) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/188930)

## Verification

Accepted by the official LeftToSolve checker at pin `5dbb53e472e0283d1df983f6aa2fb978478b9391`. The [Lean statement](statement.lean) has SHA-256 `ba4edfc42af9a82030b5f9f3866ee950ab0a7c40dde1d67e85d379b31d997613`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-485384)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
