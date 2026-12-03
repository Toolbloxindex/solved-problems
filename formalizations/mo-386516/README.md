# Rigid boolean inclusions?: formal statement

[Source problem](https://mathoverflow.net/questions/386516) (2021)

The problem asks for a proper complete inclusion whose pointwise stabilizer is trivial, with both algebras atomless and admitting nonidentity automorphisms. Can there exist a proper, rigid, complete boolean inclusion $A \subseteq B$ such that $A$ and $B$ are nonrigid, atomless$^*$ boolean algebras?

## What the formal statement says

The statement formalizes the following problem. The problem asks for a proper complete inclusion whose pointwise stabilizer is trivial, with both algebras atomless and admitting nonidentity automorphisms. Can there exist a proper, rigid, complete boolean inclusion $A \subseteq B$ such that $A$ and $B$ are nonrigid, atomless$^*$ boolean algebras?

## Scope notes

Both carriers lie in the same arbitrary universe and carry complete boolean algebra structure. An injective complete lattice hom identifies the smaller algebra with its image and preserves joins and meets of arbitrary subsets, including the empty subset. These operations determine the Boolean operations and bounds. Properness means the map is not surjective. Automorphisms are order isomorphisms, which preserve the Boolean operations and bounds, and the identity is refl. An algebra is atomless when none of its elements satisfies atom, with bottom as the Boolean zero. Pointwise fixing is equality on every image element.

The following material from the source is outside the formal statement. The footnote's example allowing atoms, the proposed operator-algebra analogy, and the forcing variants in the comments.

## Status

Proved by us · [Proof page](https://www.tomdco.com/proofs/v0.0.202612030006/mo-386516) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/187164)

## Verification

Accepted by the official LeftToSolve checker at pin `430e492d1fe388c2d9d4b291786bfd428e786a35`. The [Lean statement](statement.lean) has SHA-256 `c4b1342612856ecc9a683a7fa1b68fc25cd516e2bc6e9cefd9844c3a891b017d`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-386516)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
