# Ergodic actions with co-finite stabilizers: formal statement

[Source problem](https://mathoverflow.net/questions/141131) (2013)

Let a locally compact, second countable group $G$ act measurably on a standard probability space $(X,\nu)$, and assume that $\nu$ is $G$-invariant. Suppose that for $\nu$-almost every $x$, the coset space $G/G_x$ of the stabilizer $G_x$ admits a $G$-invariant probability measure.

## What the formal statement says

The statement formalizes the following problem. Let a locally compact, second countable group $G$ act measurably on a standard probability space $(X,\nu)$, and assume that $\nu$ is $G$-invariant. Suppose that for $\nu$-almost every $x$, the coset space $G/G_x$ of the stabilizer $G_x$ admits a $G$-invariant probability measure. Does it follow that if $\nu$ is ergodic then it is supported on a $G$-orbit?

## Scope notes

The group is Hausdorff and carries its Borel σ-algebra. The space is a standard borel space with a probability measure, and MeasurableSMul₂ requires the action to be jointly measurable. Cofiniteness uses the space of left cosets of the stabilizer, with its quotient topology, Borel σ-algebra, and left translation action. Invariance and ergodicity use s mul invariant measure and ergodic s mul. Supported on an orbit means that almost every point lies in the same orbit.

The following material from the source is outside the formal statement. The discussion of discrete and Lie groups in the problem and the amenable-group observation in the comment.

## Status

Proved by us · [Proof page](https://www.tomdco.com/proofs/v0.0.202612030005/mo-141131) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/182916)

## Verification

Accepted by the official LeftToSolve checker at pin `248b72868d098b306b4842c50aaf10e9e0b3ad6f`. The [Lean statement](statement.lean) has SHA-256 `c0566d310f5f8c5c30181a53628aee530bb781d83d8566835331cad5a44a6f29`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-141131)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
