# Fundamental group of the complement to a plane curve with unramified normalization: formal statement

[Source problem](https://mathoverflow.net/questions/431114) (2022)

The problem asks for an irreducible complex projective plane curve whose normalization morphism is unramified and whose complement has a noncommutative fundamental group. Could you help me with examples of curves with this property for which $\pi_1(\mathbb P^2-C)$ is not commutative?

## What the formal statement says

There exists a curve $C\subset\mathbb P^2(\mathbb C)$ cut out by an irreducible homogeneous polynomial such that, in each standard affine chart, the germ of $C$ at every point is a finite union of smooth complex analytic branches. For some basepoint in the complement, the fundamental group of $\mathbb P^2(\mathbb C)\setminus C$ is nonabelian.

## Scope notes

The curve is reduced and is represented by an irreducible homogeneous polynomial in three variables over ℂ, with variables indexed by the 3 indices starting at zero. Projective points use Projectivization with the quotient topology from nonzero complex triples. In chart i, the i-th homogeneous coordinate is set to 1, and the other coordinates are indexed in order by the 2 indices starting at zero. Unramified normalization means that at each curve point the germ is a finite union of smooth complex analytic branches. Each branch is the zero germ of a function analytic on a neighborhood and with nonzero complex Fréchet derivative at the point. The complement has the subspace topology and uses fundamental group. The complement is path connected, so the noncommutativity condition is independent of the basepoint.

The following material from the source is outside the formal statement. The comments' claims about cuspidal curves, Milnor fibers, or the abelian complement group of a quartic with one simple triple point.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030005/mo-431114) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175610)

## Verification

Accepted by the official LeftToSolve checker at pin `e57af6c00c16a2eed0e08da8566e414ec428a059`. The [Lean statement](statement.lean) has SHA-256 `3a415e3da45680d0e314e6188cb65f4eb069e49ec808b52651530520f6e6b1eb`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-431114)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
