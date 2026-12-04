# An injection from curve to projective plane is subscheme inclusion: formal statement

[Source problem](https://mathoverflow.net/questions/326343) (2019)

Let $X$ be a connected scheme with a finite type morphism of relative dimension one to $\mathrm{Spec}\,\mathbb{C}$, and let $f$ be a $\mathbb{C}$-morphism from $X$ to the projective plane that is injective on the underlying topological spaces. Is it true that $f(X)$ is a locally closed subset of $\mathbb{P}^2$?

## What the formal statement says

For every connected scheme $X$ of finite type over $\mathbb C$ with Krull dimension one, a $\mathbb C$-morphism $f:X\to\mathbb P^2_{\mathbb C}$ that is injective on all scheme points has locally closed image in the Zariski topology. The conclusion concerns the image as a subset of the projective plane.

## Scope notes

Schemes are taken in the universe of $\mathbb{C}$. Finite type is locally of finite type and quasi-compact. The base has one point, so relative dimension one is expressed by topological Krull dimension one of $X$. The projective plane is Proj of the polynomial ring in the three variables indexed by the 3 indices starting at zero, with its $\mathbb{N}$-grading by total degree. Its structure morphism is induced by the constant polynomials in degree zero. A $\mathbb{C}$-morphism commutes with the structure morphisms. Injectivity and image use the underlying functions on all scheme points, and locally closed means the intersection of an open set and a closed set in the Zariski topology.

The following material from the source is outside the formal statement. Chevalley's constructibility statement, the suggested topological embedding and finiteness of the omitted points, the assertion about the topology on closed points, and the comment about dropping injectivity.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030006/mo-326343) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/182916)

## Verification

Accepted by the official LeftToSolve checker at pin `c803926a397ba7bf00a17c8ff8577fc9e2c53874`. The [Lean statement](statement.lean) has SHA-256 `3a5b03b16bec23cb5bdca6b82c846690721e00f0a5e56cce2e1b3e6a4714df35`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-326343)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
