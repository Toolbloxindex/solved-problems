# Irreducibility of linear intersection?: formal statement

[Source problem](https://mathoverflow.net/questions/225190) (2015)

Fix a nonsingular algebraic variety X in complex affine n-space and let Z consist of the k-planes whose intersection with X has dimension at least one. Given an irreducible intersection for one plane in Z, the author asks, “Can we say that for a generic element $L'$ in $Z$, $L'\cap X$ is irreducible?

## What the formal statement says

For natural numbers $k,n$, let $X\subseteq\mathbb C^n$ be the zero locus of a prime ideal with smooth coordinate ring over $\mathbb C$, and let $Z$ be the locus in the Grassmannian of $k$-dimensional vector subspaces through the origin whose intersections with $X$ have Krull dimension at least one. If $L\cap X$ is Zariski irreducible for even one $L\in Z$, then it is Zariski irreducible for every $L$ in some relatively Zariski-open dense subset of $Z$.

## Scope notes

The indices k and n are natural numbers, and a k-plane is a k-dimensional complex vector subspace through the origin. The affine variety X is the complex zero locus of a prime ideal of the multivariate polynomial ring, with nonsingularity expressed by smooth for its coordinate ring over ℂ. Intersection dimension is the Krull dimension of the polynomial ring modulo the vanishing ideal of the intersection. Irreducibility is irreducible of the underlying point set in the affine Zariski topology. The Grassmannian has the Zariski topology given by the quotient from full-rank row frames, and generic means on a dense relatively open subset of Z.

The following material from the source is outside the formal statement. The note about the Bertini range and the comments about singular cones, nonreduced intersections, and changes of dimension.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030005/mo-225190) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/182916)

## Verification

Accepted by the official LeftToSolve checker at pin `3232ab30ecb22c139cfa0421e7a9b2a5b647c517`. The [Lean statement](statement.lean) has SHA-256 `e80a958e543530468708d56ad61601ee51b2b4c4a21f9f66017db146ed5f4e11`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-225190)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
