# Is there an upper bound on the number of critical points of a spherical harmonic on a local scale?: formal statement

[Source problem](https://mathoverflow.net/questions/306326) (2018)

Is there an upper bound, independent of d, to the number of critical points of $y_d$ contained in the spherical disk? The bound is uniform over spherical harmonics of positive degree $d$ on the unit two-sphere and over centers of disks of radius $1/d^2$.

## What the formal statement says

There is a single natural number $B$ such that, for every positive integer $d$, every real spherical harmonic of degree $d$ on the unit two-sphere, and every center on the sphere, the open geodesic disk of radius $1/d^2$ contains at most $B$ distinct critical points of that harmonic. The harmonics are restrictions of nonzero homogeneous harmonic polynomials on $\mathbb R^3$, and critical points are the points where the differential along the sphere vanishes.

## Scope notes

The degree and bound are natural numbers, with positive degree required by the radius. The unit two-sphere is sphere in real Euclidean three-space. A real spherical harmonic of degree $d$ is the restriction of a nonzero homogeneous real polynomial of degree $d$ whose Euclidean Laplacian vanishes, expressed using homogeneous and pderiv. The open spherical disk uses angle between the unit radius vectors as geodesic distance in radians. A point is critical when the ambient polynomial gradient is a scalar multiple of its radius vector, so the differential of the restriction vanishes. encard counts distinct critical points and includes infinite sets.

The following material from the source is outside the formal statement. The cited global construction attaining the maximum number of critical points and the commenters' suggested construction of clusters along an equator.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030006/mo-306326) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/188930)

## Verification

Accepted by the official LeftToSolve checker at pin `c18e30531e28f7aa093a86eeea84eb3cab5055f9`. The [Lean statement](statement.lean) has SHA-256 `f68be8cd70395a72ff766a3cad040349c54773a79838ea2e9d057642e5c2c6a6`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-306326)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
