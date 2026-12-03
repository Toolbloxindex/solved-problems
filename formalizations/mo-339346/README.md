# A particular pushout of homologicaly rational spaces: formal statement

[Source problem](https://mathoverflow.net/questions/339346) (2019)

Let a contractible Hausdorff topological group X contain the discrete additive real group as a closed subgroup. Form E by balancing the usual real line and X over this subgroup, and form D as the topological pushout of the power of the canonical map from X to E and the ordered multiplication map.

## What the formal statement says

The statement formalizes the following problem. Let a contractible Hausdorff topological group X contain the discrete additive real group as a closed subgroup. Form E by balancing the usual real line and X over this subgroup, and form D as the topological pushout of the power of the canonical map from X to E and the ordered multiplication map. The problem asks, “Is the homology $H_{i}(D,\mathbf{Z})$ a rational vector space for $i>0$?

## Scope notes

The subgroup inclusion is an injective homomorphism from Multiplicative ℝ whose range is closed and discrete in the subspace topology. The other copy of ℝ has the usual topology. The balanced product has the quotient topology, with the right translation on X and the left translation on the real coordinate. The map h sends x to the class of (0, x). The power arity n is a natural number, and powers are products indexed by the n indices starting at zero with increasing index order for multiplication and the group identity as the empty product. The pushout is in the category of topological spaces. The homological degree i is a positive natural number. Homology is singular homology in add comm grp cat with coefficient group ℤ lifted to the universe of X. Rational vector space structure means a Module ℚ structure on the resulting additive group.

The formal statement covers the source problem under these conventions.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174660)

## Verification

Accepted by the official LeftToSolve checker at pin `0e34eefa35fb5930241526bb4568441f7629c25b`. The [Lean statement](statement.lean) has SHA-256 `d3bcdc0ec6d3b8f06a3d4846bc9c62440468f1dd0debe699c9e8566e12ea6344`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-339346)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
