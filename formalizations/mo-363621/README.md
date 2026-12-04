# Global functions on smooth varieties: formal statement

[Source problem](https://mathoverflow.net/questions/363621) (2020)

Let $k$ be a field. Let $X\to \mathrm{Spec}\:k$ be a smooth morphism.

## What the formal statement says

For every field $k$ and every smooth $k$-scheme $X$, there exists a smooth separated $k$-scheme $X'$ whose ring of global functions is isomorphic to that of $X$ as a $k$-algebra. The $k$-algebra structures are induced by the respective structure morphisms.

## Scope notes

The field and both schemes use a common arbitrary universe. The field is a Field, its spectrum is Spec (of k), and smoothness and separatedness are morphism properties Smooth and separated. Both schemes range over all Schemes in that universe. Global sections are sections of the structure sheaf on the top open ⊤. Each structure morphism induces the algebra structure on those sections by pullback, using the canonical identification of the global sections of the field spectrum with the field. The symbol $\approx$ means existence of a alg equiv over $k$.

The formal statement covers the source problem under these conventions.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030006/mo-363621) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175088)

## Verification

Accepted by the official LeftToSolve checker at pin `7e8bfcc998b6b9e55aee0ef91fc60a6ad846c266`. The [Lean statement](statement.lean) has SHA-256 `071426da62a59a84cf42b324fe73045f389f25221036c199e35293216210669d`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-363621)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
