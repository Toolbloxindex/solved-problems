# Wedderburn–Malcev principal theorem for graded-finite algebras: formal statement

[Source problem](https://mathoverflow.net/questions/477425) (2024)

Let $k$ be an arbitrary field and $A$ a graded-finite $\mathbb{Z}$-graded $k$-algebra with graded Jacobson radical $J$. Does $A$ have a subalgebra $S$ such that $A = S\oplus J$?

## What the formal statement says

Let $k$ be any field and $A$ any unital associative ℤ-graded $k$-algebra with finite-dimensional homogeneous components. If $J$ is the intersection of the maximal proper homogeneous left ideals of $A$, then there is a unital $k$-subalgebra $S\subseteq A$ with $A=S\oplus J$ as $k$-vector spaces.

## Scope notes

The field has typeclass Field, and the associative unital algebra uses Ring and Algebra, allowing noncommutative multiplication. The grading is a family of k-submodules indexed by all of ℤ, with graded algebra giving the direct sum and its compatibility with multiplication and the unit. Graded-finite means finite dimensional over k for every component. The graded Jacobson radical is the intersection of maximal proper homogeneous left ideals, using homogeneous. The complement is a unital Subalgebra with no grading requirement. The direct sum is compl in the lattice of k-submodules, after restricting scalars on the radical.

The following material from the source is outside the formal statement. The introductory finite-dimensional and Curtis assertions, the polynomial example, and the optional bounded-below variant in the edit.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030002/mo-477425) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174027)

## Verification

Accepted by the official LeftToSolve checker at pin `d4f6765cdb07b9381a4441080cc7f7c0bee98e3d`. The [Lean statement](statement.lean) has SHA-256 `b5a7ff7e4d6c55492591d491834bbf9ca4d278b7c74564710c5bcfe09d2f69eb`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-477425)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
