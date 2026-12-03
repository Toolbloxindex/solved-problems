# Rational equivalence of smooth closed manifolds: formal statement

[Source problem](https://mathoverflow.net/questions/429394) (2022)

All spaces are simply connected. A rational equivalence is a continuous map inducing an isomorphism on rational homology in every degree.

## What the formal statement says

The statement formalizes the following problem. All spaces are simply connected. A rational equivalence is a continuous map inducing an isomorphism on rational homology in every degree. Suppose two smooth compact manifolds without boundary are connected by a finite zigzag of rational equivalences, with each map allowed to point in either direction. “Can one choose a sequence of rational equivalences from $X$ to $Y$ that only passes through smooth compact manifolds of dimension $\dim X=\dim Y$?

## Scope notes

Spaces are objects of the category of topological spaces in a common arbitrary universe, with simple connectedness expressed by simply connected space. Maps are continuous. Rational homology is ordinary singular homology in all natural-number degrees with coefficients in the rank-one rational module ULift ℚ. A zigzag of length k : ℕ has vertices indexed by the indices below k + 1 and arrows between successive vertices, with either direction chosen independently for each arrow. Length zero is allowed for coincident endpoints. A smooth compact manifold of dimension d : ℕ is a compact, Hausdorff, second-countable space admitting a smooth (∞) atlas modeled on the full Euclidean space Euclidean space ℝ (the d indices starting at zero), hence without boundary. The conclusion includes equality of the endpoint dimensions and uses that common dimension at every vertex.

The following material from the source is outside the formal statement. The localization characterization and roof in the note, and the special cases and proposed obstructions in the comments.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174722)

## Verification

Accepted by the official LeftToSolve checker at pin `0e34eefa35fb5930241526bb4568441f7629c25b`. The [Lean statement](statement.lean) has SHA-256 `8f4f625e5ddeca3e5696447c8d4f824ec7eaa55f63d8f910f10cbc0a3888b462`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-429394)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
