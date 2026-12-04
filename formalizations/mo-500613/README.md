# "Finiteness theorem for limit cycles": formal statement

[Source problem](https://mathoverflow.net/questions/500613) (2025)

The problem asks, “Is it true to say that every polynomial vector field on a connected affine 2 dimensional manifold $M$ has finitely many limit cycle?” Here a polynomial vector field is a polynomial section of the tangent bundle in its induced affine charts.

## What the formal statement says

On every connected, Hausdorff, second-countable real affine surface without boundary, a tangent vector field whose two components in affine coordinates are locally polynomial has only finitely many limit cycles. These are counted as distinct images of nonconstant integral curves with a positive period, defined for all real times, and each such image must have an open neighborhood containing no other periodic orbit in its entirety.

## Scope notes

The surface is real, Hausdorff, second countable, connected, and without boundary, with a charted space modeled on Euclidean space ℝ (the 2 indices starting at zero). Each atlas transition agrees on its source with an invertible affine map of the model plane. A section is a dependent function into the tangent spaces. Near every point, the chart differential sends the section to two real bivariate polynomials evaluated at the base coordinates. A periodic orbit is the image of a nonconstant manifold integral curve defined on all real times with a positive period. It is a limit cycle if it has an open neighborhood containing no other periodic orbit in its entirety. Finiteness counts these orbit images as sets of points.

The following material from the source is outside the formal statement. The planar finiteness theorem, the analytic finiteness claim for compact surfaces, or the problem about analytic compactification.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030003/mo-500613) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174910)

## Verification

Accepted by the official LeftToSolve checker at pin `a7548963352dec640aa42cdd6c400536f5472790`. The [Lean statement](statement.lean) has SHA-256 `40507cff252118c3ef39a726b4348788472d0ee97cb3b5a7689e4cb92c3e1085`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-500613)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
