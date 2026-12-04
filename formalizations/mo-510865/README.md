# For compact manifolds, is the space of homeomorphisms homotopy equivalent to a CW complex?: formal statement

[Source problem](https://mathoverflow.net/questions/510865) (2026)

The problem “Is it also unknown, for a compact manifold $X$, whether $\mathrm{Homeo}(X)$ has CW homotopy type?” is stated as the proposition that for every compact topological manifold $X$, the space of self-homeomorphisms fixing the manifold boundary pointwise is homotopy equivalent to a CW complex.

## What the formal statement says

For every compact Hausdorff topological manifold $X$ of finite dimension, the space of self-homeomorphisms that fix each point of $\partial X$ is homotopy equivalent to a Hausdorff CW complex. The space inherits its topology from the compact-open topology on continuous self-maps of $X$, and the boundary condition is vacuous when $\partial X$ is empty, including in dimension zero.

## Scope notes

The dimension ranges over all $n : \mathbb{N}$. A compact manifold is a Hausdorff compact space with a a system of compatible local charts structure over real Euclidean half-space for positive dimension and over real Euclidean $0$-space for dimension zero. Compactness and the local models give second countability. The boundary in positive dimension is boundary for the half-space model. In dimension zero the boundary is empty. The subspace of self-homeomorphisms fixing it pointwise has the topology induced by compact-open topology on continuous self-maps. The CW space is a Hausdorff space whose whole carrier has a cw complex structure. The two spaces lie in the same universe. Homotopy equivalence is homotopy equiv.

The following material from the source is outside the formal statement. The ANR problem, the background claims for PL homeomorphisms and diffeomorphisms, and the separate follow-up about spheres and disks.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175450)

## Verification

Accepted by the official LeftToSolve checker at pin `97ac413e4af3380c9240bbe7ed9db113943f4391`. The [Lean statement](statement.lean) has SHA-256 `98f363c023d3065fd6862994fa115c15cc3a681562ec1c533bb67f7017709475`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-510865)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
