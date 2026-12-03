# Does a finitely generated aspherical group have an aspherical presentation with a finite generating set?: formal statement

[Source problem](https://mathoverflow.net/questions/144412) (2013)

Let $G$ be a finitely generated group. Suppose $G$ has an aspherical presentation with a countably infinite generating set.

## What the formal statement says

The statement formalizes the following problem. Let $G$ be a finitely generated group. Suppose $G$ has an aspherical presentation with a countably infinite generating set. Does $G$ have an aspherical presentation with a finite generating set?” Asphericity means that the universal cover of the presentation complex is contractible.

## Scope notes

Groups and finite generation use Group and fg. The generator types are small, with countable infinitude given by an equivalence with ℕ and finiteness given by Finite, allowing zero generators. Relators are a set of words in free group X, identified under free reduction. The relator set may be infinite. The standard one-vertex presentation complex has one oriented loop per generator and one oriented 2-cell per relator. It presents G when presented group is multiplicatively isomorphic to G. Over ℤ, the lifted 2-cells are indexed by pairs of a quotient group element and a relator, and form a free abelian group. The abelianization of the relators' normal closure is the first integral homology of the lifted 1-skeleton. The relative homology boundary sends each lifted 2-cell to the class of its attaching loop, represented by the relator conjugated by a chosen lift of the quotient element. This boundary has kernel the second integral homology of the universal cover. For the simply connected two-dimensional cover, vanishing of this homology is equivalent to contractibility by the Hurewicz and Whitehead theorems.

The following material from the source is outside the formal statement. The small-cancellation motivation and the variants for combinatorially, diagrammatically, or singularly aspherical presentations.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/173923)

## Verification

Accepted by the official LeftToSolve checker at pin `fdf6236534cb52012ed1dbcaac3180918a2e33e4`. The [Lean statement](statement.lean) has SHA-256 `3b07c97da554dd238fa62f5b9abc951545ea1a2df6a9b6c4143dddfce686369a`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-144412)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
