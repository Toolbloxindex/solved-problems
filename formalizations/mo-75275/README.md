# Sheaves with free abelian stalks over a compact space: formal statement

[Source problem](https://mathoverflow.net/questions/75275) (2011)

The problem concerns a sheaf $S$ of abelian groups over a compact space $X$. Suppose each stalk $S_x$ is finite rank free.

## What the formal statement says

For every compact topological space $X$ and every sheaf $S$ of abelian groups on $X$, if each stalk $S_x$ is a free abelian group of finite rank, possibly varying with $x$, then the group $S(X)$ of global sections is free abelian and may have arbitrary rank.

## Scope notes

Compact means compactness, with no separation axiom. The space and the underlying types of the abelian groups use a shared universe. The sheaf is a sheaf add comm grp cat. Its stalks are given by stalk at every point of the space, and its global sections are the value of its presheaf on the whole open set. All abelian groups have their canonical ℤ-module structure. Finite-rank free means both free ℤ and finite ℤ, allowing rank zero and allowing the rank to depend on the point. Freeness of global sections means free ℤ with arbitrary rank.

The following material from the source is outside the formal statement. The comments' separate result for the constant sheaf of integers.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030007/mo-75275) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/189330)

## Verification

Accepted by the official LeftToSolve checker at pin `1aa9c4b1892bbdb6a4d9f1131473b77f57620b15`. The [Lean statement](statement.lean) has SHA-256 `5d4b8e5dc8cabaace982f97525d97c0ef40aa1e62a04da10562ee3d5890135f1`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-75275)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
