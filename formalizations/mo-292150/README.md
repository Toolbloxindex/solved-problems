# Recovering SU(2)-space when the orbit space is a 3 sphere with 3 singular orbits: formal statement

[Source problem](https://mathoverflow.net/questions/292150) (2018)

Let $M$ be a simply connected closed smooth six-manifold with a smooth $SU(2)$ action whose orbit space is homeomorphic to $S^3$, with exactly three singular orbits of type $SU(2)/U(1)$ and all other orbits of type $SU(2)$. For example, is $M$ necessarily homeomorphic to $SU(3)/T^2$, or could it be something else?

## What the formal statement says

The statement formalizes the following problem. Let $M$ be a simply connected closed smooth six-manifold with a smooth $SU(2)$ action whose orbit space is homeomorphic to $S^3$, with exactly three singular orbits of type $SU(2)/U(1)$ and all other orbits of type $SU(2)$. For example, is $M$ necessarily homeomorphic to $SU(3)/T^2$, or could it be something else? The proposition asserts that every such $M$ is homeomorphic to $SU(3)/T^2$.

## Scope notes

The manifold is Hausdorff, second countable, compact and modeled without boundary on real Euclidean six-space. Smooth means real $C^\infty$. $SU(n)$ uses special unitary complex matrices indexed by the n indices starting at zero. Smoothness of the action is expressed by local smooth extensions of the action map in the real manifold of complex matrix entries times $M$. The orbit space has the quotient topology. A principal orbit has trivial stabilizer, and a singular orbit has a stabilizer conjugate to the diagonal torus of $SU(2)$. The singular orbit count is the extended cardinality of their images in the quotient. $S^3$ is the unit sphere in real Euclidean four-space. $T^2$ is the diagonal subgroup of $SU(3)$, and $SU(3)/T^2$ has the left coset quotient topology. The conclusion uses an ordinary homeomorphism.

The following material from the source is outside the formal statement. The orbit data of the motivating block action, the triviality of the regular bundle, the gluing description and possibilities, the cohomology computations, and the proposed determination by characteristic classes.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175707)

## Verification

Accepted by the official LeftToSolve checker at pin `3d770fe3067ff7ee43e56ecb7bb2838c0e102dc8`. The [Lean statement](statement.lean) has SHA-256 `950db65dd36954944d0658ed4871b5fd3f49b616d71f65408742299c8391ff58`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-292150)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
