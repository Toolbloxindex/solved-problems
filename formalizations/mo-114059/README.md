# Absolutely Continuous Invariant Measures for Piecewise Convex Maps: formal statement

[Source problem](https://mathoverflow.net/questions/114059) (2012)

The problem asks, “Is it known that such functions f preserve absolutely continuous invariant probability measures?” Here the maps are continuous self-maps of the real unit interval, strictly increasing on the closed left half with values zero at zero and one at the midpoint, symmetric about the midpoint, right differentiable at zero with derivative greater than one, and convex but not strictly convex on each closed half. Each such map is asserted to preserve some absolutely continuous probability measure.

## What the formal statement says

The such functions f preserve absolutely continuous invariant probability measures. Here the maps are continuous self-maps of the real unit interval, strictly increasing on the closed left half with values zero at zero and one at the midpoint, symmetric about the midpoint, right differentiable at zero with derivative greater than one, and convex but not strictly convex on each closed half. Each such map is asserted to preserve some absolutely continuous probability measure.

## Scope notes

The domain and codomain are the closed unit interval, the real closed interval [0,1]. An ambient real function represents the map by restriction, with maps of one set into the other imposing the codomain condition. strict mono on, continuous on, and the reflection identity refer to the displayed closed intervals. has deriv within at at zero in the closed unit interval is the right derivative, with a real derivative value. convex on and the negation of strict convex on hold separately on [0,1/2] and [1/2,1]. The probability measure is on the Borel space of the subtype the closed unit interval. Absolute continuity is with respect to real Lebesgue measure pulled back along the subtype inclusion, and invariance uses measure preserving for the self-map on that subtype.

The following material from the source is outside the formal statement. Existence results for additional regularity hypotheses and comments about stability under perturbation.

## Status

Proved by us · [Proof page](https://www.tomdco.com/proofs/v0.0.202612030009/mo-114059) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/180993)

## Verification

Accepted by the official LeftToSolve checker at pin `f4b255678dabafb992216cf3174c50ec1ed45c2c`. The [Lean statement](statement.lean) has SHA-256 `e5a43d7057d751433586e1196aeb6892248abbc7e76e21b12dd5e66297dc3f62`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-114059)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
