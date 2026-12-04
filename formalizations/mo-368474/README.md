# Galois representation with infinite image but finite image everywhere locally: formal statement

[Source problem](https://mathoverflow.net/questions/368474) (2020)

The problem fixes a prime $l$ and considers a semisimple continuous representation $\phi:\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})\to GL_n(\mathbb{Q}_l)$ whose restriction to $\mathrm{Gal}(\overline{\mathbb{Q}_p}/\mathbb{Q}_p)$ has finite image at every prime $p$, including $p=l$. It asks, “Can $\phi$ have infinite image?

## What the formal statement says

For every prime $\ell$, there exist a finite dimension $n$ and a continuous semisimple representation of the absolute Galois group of $\mathbb Q$ in $\operatorname{GL}_n(\mathbb Q_\ell)$ with infinite image. Its restriction to the absolute Galois group of $\mathbb Q_p$ has finite image for every prime $p$, including $\ell$, using the restriction homomorphism induced by a choice of compatible algebraic closures.

## Scope notes

The coefficient prime $l$ is arbitrary and fixed before choosing the representation and its dimension $n$. The primes $l$ and $p$ are natural numbers with primality instances, and $n$ is a natural number with matrix indices in the n indices starting at zero starting at zero. Dimension zero has a trivial general linear group. The quantifier over $p$ ranges over the finite primes. The fields are ℚ and Padic fields. The absolute Galois groups are automorphism groups of algebraic closures with their Krull topologies. Local restriction uses the inclusion of rationals into $\mathbb{Q}_p$ and a chosen embedding of algebraic closures over $\mathbb{Q}$, with other choices giving conjugate images. The target is the matrix general linear group with its topology as units of the matrix ring over $\mathbb{Q}_l$. Continuity is Continuous, semisimplicity is semisimple module for the induced action of the group algebra, and image cardinality is expressed by finiteness and infinitude on function ranges.

The following material from the source is outside the formal statement. The background assertions about the de Rham property, infinite ramification and its density, and examples of infinitely ramified representations. The source comment also cites Corollary 13 of Khare, Larsen, and Ramakrishna.

## Status

LeftToSolve PR · [Proof page](https://www.tomdco.com/research/v0.0.202612030008/mo-368474) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/189871)

## Verification

Accepted by the official LeftToSolve checker at pin `273b098c26d2066ce7d6f31d42f0e9305a1008a2`. The [Lean statement](statement.lean) has SHA-256 `421b6955c29d80a8f55ce7eb325da9d701242b50a2ea3f392665ab6c67071caa`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-368474)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
