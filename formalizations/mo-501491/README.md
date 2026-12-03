# Subgroup structure of $\mathrm{J}_4$: formal statement

[Source problem](https://mathoverflow.net/questions/501491) (2025)

Is it possible to construct $2^4:\mathrm{A}_8$ and $2^6:(\mathrm{L}_3(2)\times\mathrm{S}_3)$ as intersections of some copies of $\mathrm{M}_{24}$ and $\mathrm{L}_5(2)$ inside $\mathrm{J}_4$? Each type is to be realized by an intersection of one copy of each group inside the same $\mathrm{J}_4$, with the pair of copies chosen separately for each type.

## What the formal statement says

The statement formalizes the following problem. Is it possible to construct $2^4:\mathrm{A}_8$ and $2^6:(\mathrm{L}_3(2)\times\mathrm{S}_3)$ as intersections of some copies of $\mathrm{M}_{24}$ and $\mathrm{L}_5(2)$ inside $\mathrm{J}_4$? Each type is to be realized by an intersection of one copy of each group inside the same $\mathrm{J}_4$, with the pair of copies chosen separately for each type.

## Scope notes

The ambient group and each Mathieu subgroup are identified up to isomorphism by finiteness, group simplicity, and their respective orders natural-number cardinality. The field of two elements is the integers modulo 2. The group $\mathrm{L}_5(2)$ is the group of linear automorphisms of its five-dimensional vector space, since over this field the determinant and scalar quotients are trivial. For $k=1,2$ the two target types are the setwise stabilizers of the span of the first $k$ coordinate vectors, with coordinates indexed by the 5 indices starting at zero from zero. The block upper triangular form gives normal elementary abelian kernels of ranks $4$ and $6$, with the block diagonal actions. The complements are $\mathrm{GL}_1(2)\times\mathrm{GL}_4(2)\cong\mathrm{A}_8$ and $\mathrm{GL}_2(2)\times\mathrm{GL}_3(2)\cong\mathrm{S}_3\times\mathrm{L}_3(2)$. Copies are Subgroups, their intersection is their infimum, and isomorphism is Nonempty of multiplicative equivalence type.

The following material from the source is outside the formal statement. The classification of the common maximal-subgroup types, the background assertions about embedding chains, and the observation about other sporadic groups.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/173940)

## Verification

Accepted by the official LeftToSolve checker at pin `6ba7b04b90d22877b6b23e98a2ccf8538837580e`. The [Lean statement](statement.lean) has SHA-256 `aaacede3d4f1cb709a5b108e9565fce57d7d75240cbab3fdefc7ae43d974e9ca`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-501491)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
