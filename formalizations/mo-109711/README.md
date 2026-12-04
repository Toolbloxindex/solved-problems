# H-spaces without rational homology: formal statement

[Source problem](https://mathoverflow.net/questions/109711) (2012)

Does there exist a simply connected, non-contractible manifold $M$, which is an $H$-space, and whose rational homology groups vanish in positive degrees?

## What the formal statement says

There exists a simply connected, noncontractible, Hausdorff, second-countable manifold $M$ of finite dimension without boundary whose rational singular homology vanishes in every positive degree. The manifold admits a continuous multiplication $M\times M\to M$ and a point for which left and right multiplication are each homotopic to the identity, with the homotopies allowed to move that point.

## Scope notes

A manifold is a Hausdorff, second-countable topological space in Type with a a system of compatible local charts atlas modeled on Euclidean space ℝ (the d indices starting at zero) for some d : ℕ, using charts without boundary. Simple connectivity and contractibility use simply connected space and contractible space. An H-space has a continuous multiplication on the product topology and a point that is a left and right unit up to ordinary homotopy. Either homotopy may move that point. Rational homology is unreduced singular homology in module cat ℚ with coefficients in the regular module ℚ. Vanishing means zero in each natural-number degree greater than zero.

The following material from the source is outside the formal statement. The author's motivating loop-space homotopy type and the discussion of results under finite generation of homology.

## Status

Open

## Verification

Accepted by the official LeftToSolve checker at pin `6e605c7be65ac19974b9580ecea4aebde67b18d3`. The [Lean statement](statement.lean) has SHA-256 `4491eda5cb2d85ef9693bed89b3e602f9c41b635cc50b1d85f7b6db1a8b08749`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-109711)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
