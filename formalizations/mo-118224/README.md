# Complex curves covered by smooth plane curves: formal statement

[Source problem](https://mathoverflow.net/questions/118224) (2013)

Is it true that for every smooth compact complex curve $C$ there exists a smooth curve $C'$ in $\mathbb CP^2$ that admits a non-trivial morphism (i.e. holomorphic map) $C'\to C$?

## What the formal statement says

Every compact connected Riemann surface $C$ admits a nonconstant holomorphic map to it from a compact connected Riemann surface $C'$ that embeds in $\mathbb{CP}^2$ by an injective holomorphic immersion.

## Scope notes

A smooth compact complex curve is a connected, compact, Hausdorff, second-countable complex analytic manifold modeled on $\mathbb C$. The projective plane is Projectivization ℂ (the ℂ-valued tuples of length 3). A smooth plane curve is presented by an injective holomorphic immersion of a smooth compact complex curve into this plane, so its image is a closed complex submanifold. Holomorphy and immersion into the plane are checked in the three standard affine charts by using local homogeneous representatives with one coordinate equal to one. cont m diff at and smoothness in manifold charts at regularity ω express complex analyticity. A nonzero mfderiv expresses immersion from a one-dimensional source. Non-trivial means nonconstant.

The following material from the source is outside the formal statement. The motivation concerning Polizzi's problem, the exercise on birational models of $C\times\mathbb CP^1$, and the comments on hyperelliptic examples and moduli.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/183797)

## Verification

Accepted by the official LeftToSolve checker at pin `42d86a30dc685f00d3db5dc01463d5d909689943`. The [Lean statement](statement.lean) has SHA-256 `cad7a073b4fa4b77a55ef46d31dba54953a97bffd8d0ce4fe7dea3497249e7d5`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-118224)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
