# Does the sheaf $\mathcal{O}^*$ on a complex manifold have an acyclic cover?: formal statement

[Source problem](https://mathoverflow.net/questions/346293) (2019)

For a complex manifold with the sheaf of nonvanishing holomorphic functions, the problem asks "Does it have an acyclic cover?" The cover must consist of open sets on each of which, and on each of whose finite intersections, all positive-degree cohomology groups of this sheaf vanish.

## What the formal statement says

The statement formalizes the following problem. For a complex manifold with the sheaf of nonvanishing holomorphic functions, the Does it have an acyclic cover?" The cover must consist of open sets on each of which, and on each of whose finite intersections, all positive-degree cohomology groups of this sheaf vanish.

## Scope notes

The complex dimension is a natural number, and the manifold is Hausdorff and second-countable, with smooth manifold structure over ℂ modeled on the ℂ-valued tuples of length d. Smoothness over ℂ is equivalent to holomorphy. The structure sheaf is smooth sheaf comm ring with values in ℂ, in the same Lean universe as the manifold. Its section rings' units are written additively for sheaf cohomology. Sheafification packages the units presheaf as a sheaf. The cover is a set of opens with supremum the whole manifold. Intersections range over nonempty finite subfamilies, including singletons and allowing empty resulting opens. Cohomology on each intersection is h', in degrees k + 1 for a natural number k, and vanishing means the group is subsingleton.

The following material from the source is outside the formal statement. The problem's proposed cover by Stein opens with contractible intersections, its background statements about the structure sheaf and exponential sequence, and the answer for complex dimension one.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175208)

## Verification

Accepted by the official LeftToSolve checker at pin `290e9adafbc8c509c3e55be81f5d08f356dc7895`. The [Lean statement](statement.lean) has SHA-256 `90784cfff6897fd664fa6c8ec61d7743e75e3740f7c9d43c6624bdfa557bd41e`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-346293)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
