# Simple Ore extensions: formal statement

[Source problem](https://mathoverflow.net/questions/68233) (2011)

The problem is “If $R[x;\sigma,\delta]$ is a simple ring, is $\sigma$ necessarily an injective map?” It asks whether simplicity forces injectivity for every Ore extension of an associative unital ring, with an arbitrary ring endomorphism and its associated twisted derivation.

## What the formal statement says

Let $R$ and $A$ be associative unital rings, let $\sigma:R\to R$ and $\iota:R\to A$ be unital ring homomorphisms, let $\delta:R\to R$ be additive, and let $x\in A$. Assume $\delta(rs)=\sigma(r)\delta(s)+\delta(r)s$ for all $r,s\in R$, that $x\iota(r)=\iota(\sigma(r))x+\iota(\delta(r))$ for every $r\in R$, and that every element of $A$ has a unique finitely supported expansion $\sum_{n\ge0}\iota(r_n)x^n$. If $A$ is simple, then $\sigma$ is injective.

## Scope notes

’s Ring allows noncommutative associative unital rings. The endomorphism and coefficient map are unital ring homs, and the derivation is an add monoid hom with the left σ-twisted Leibniz rule. A candidate extension is an ambient ring with a coefficient map and an element x satisfying the Ore relation. Exponents run over ℕ, with the constant term at zero. Using Finsupp for the finitely supported coefficients, bijectivity of the sum of left coefficients times powers of x expresses existence and uniqueness of normal forms. Simplicity is ’s simple ring, using the simple order of two-sided ideals. Injectivity is injective.

The following material from the source is outside the formal statement. The request for a counterexample, the commuting case, the kernel-stability observations, the reduced abelian case, and the examples of nonsimple extensions.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030004/mo-68233) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175319)

## Verification

Accepted by the official LeftToSolve checker at pin `d3fc8a71f2649d6d0804106a27998f433c38a769`. The [Lean statement](statement.lean) has SHA-256 `06921a23b93b3406a0b346cbac2782d7b1a198b9a45ea5e9284b7809c3338209`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-68233)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
