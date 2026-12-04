# A kind of algebraic sphere?: formal statement

[Source problem](https://mathoverflow.net/questions/393635) (2021)

Let $Sch$ be the 1-category of schemes. Is there a cosimplicial scheme $D^\bullet$ and a sequence of schemes $S_1, S_2, ...$ such that the geometric realization of the simplicial set $Hom_{Sch}(D^\bullet,S_n)$ is homotopy equivalent to the topological $n$-sphere $S^n$?

## What the formal statement says

There exist a single cosimplicial scheme $D^\bullet$ and a sequence of schemes $(S_n)_{n\ge1}$ such that for every positive integer $n$, the simplicial set with $k$-simplices $\operatorname{Hom}(D^k,S_n)$ and operators given by precomposition has geometric realization homotopy equivalent to the unit sphere in $\mathbb R^{n+1}$.

## Scope notes

scheme.{u} is the ordinary category of schemes in an arbitrary universe. A cosimplicial scheme is a cosimplicial object in that category. The positive natural numbers ℕ+ index the sequence from 1, and the same cosimplicial scheme serves all indices. The simplicial set is op ⋙ yoneda.obj (S n), with operators given by precomposition. to top gives its geometric realization. The sphere is the radius-one metric sphere centered at zero in real Euclidean space with n + 1 coordinates, with its subspace topology. Nonempty (homotopy equiv _ _) expresses the existence of a homotopy equivalence.

The following material from the source is outside the formal statement. The analogous example in topological spaces and the constructions suggested in the source comment.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030004/mo-393635) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175299)

## Verification

Accepted by the official LeftToSolve checker at pin `5e92c309afe5127f6ec39e52bba53f7d23f8e333`. The [Lean statement](statement.lean) has SHA-256 `4f50afb369d44939f42da328f14326d1012fc91e68df34fe24c52226e911709d`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-393635)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
