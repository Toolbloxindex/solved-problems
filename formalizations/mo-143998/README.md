# Quotient categories and essential extension: formal statement

[Source problem](https://mathoverflow.net/questions/143998) (2013)

For every right Noetherian positively graded ring, the canonical projection from graded right modules to their quotient by the torsion modules sends each essential extension to an essential extension. The catalogue asks, “Does $\pi$ preserves essential extensions?

## What the formal statement says

For every right Noetherian $\mathbb N$-graded ring, the projection from $\mathbb Z$-graded right modules with degree-zero maps to the Serre quotient by torsion sends every essential extension to an essential extension. A module is torsion if each element is annihilated by all homogeneous scalars of sufficiently high degree, with the threshold allowed to depend on the element. In either category, a monomorphism $f$ is essential if every map $g$ out of its codomain is monic whenever $g\circ f$ is monic.

## Scope notes

The ring is associative and unital, with an internal ℕ-grading (graded ring); right Noetherian means noetherian ring on its opposite ring. Modules are unital right modules, represented by module cat over the opposite ring, with an internal ℤ-grading whose degree increases by the degree of a homogeneous scalar. Arrows are right-linear maps of degree zero. The ring and underlying modules are taken in a common arbitrary universe. A torsion element is annihilated by all homogeneous scalars in degrees at or above some natural number depending on the element. Torsion modules form the full subcategory on the modules whose elements are all torsion. The Serre quotient and projection are localization and q for the maps with torsion kernel and cokernel. An essential extension is a monomorphism f such that g is monic whenever f ≫ g is monic.

The following material from the source is outside the formal statement. The preservation of injective envelopes and the comment about torsion submodules of injective modules being injective.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030002/mo-143998)

## Verification

Accepted by the official LeftToSolve checker at pin `5eb1973eae6feb75ec6bbc6dce457d39b2b52078`. The [Lean statement](statement.lean) has SHA-256 `5b751859a47d60ea1552adb242b09b68759805826fa6595020a3cc38e4331b5f`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-143998)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
