# Detecting linear dependence on multiplicative groups: formal statement

[Source problem](https://mathoverflow.net/questions/86237) (2012)

Let G = $\mathbb{G}_m^2/\mathbb{Q}$ and let $\Gamma \subseteq G(\mathbb{Q})$ be a free abelian group of rank 2. Assume that the set of primes $p$ for which $\Gamma \mod p$ is cyclic has positive density.

## What the formal statement says

Let $\Gamma\le (\mathbb Q^\times)^2$ be free abelian of rank two, and consider the primes $p$ at which every element of $\Gamma$ reduces to a point of $(\mathbb F_p^\times)^2$ and the resulting image is cyclic. If the proportion of such primes among all primes up to $N$ tends to a strictly positive limit as $N\to\infty$, then the image of $\Gamma$ in $(\overline{\mathbb Q}^{\times})^2$ lies in a proper subgroup cut out there by polynomials with rational coefficients.

## Scope notes

The split torus over a field has points given by pairs of units, and rank two means a multiplicative group isomorphism with the additive group $\mathbb{Z}^2$. For a natural prime $p$, reduction uses the residue field the integers modulo p and is defined on a rational unit when it reduces to a unit there. The reduction of $\Gamma$ is used at primes where every element reduces, and cyclicity is cyclic of the resulting subgroup. Density is natural density relative to primes, taken as a real limit of counts up to $N+2$ with $N \in \mathbb{N}$ and denominator prime counting (N + 2). A proper algebraic subgroup is a subgroup of the torus points over $\overline{\mathbb{Q}}$ cut out there by polynomials over $\mathbb{Q}$, using zero locus in the two torus coordinates. Properness is strict containment in the geometric torus. Rational points are included by scalar extension.

The formal statement covers the source problem under these conventions.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030009/mo-86237) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175470)

## Verification

Accepted by the official LeftToSolve checker at pin `2a050a76adfb7f950e3e7cccfb66ae1a597a2d4b`. The [Lean statement](statement.lean) has SHA-256 `67ec96e2fe3faf1886ed7dc2b50a30cbf6b6048851c5a63e727548ed7b8f86f7`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-86237)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
