# Connectedness of fibers for a flat, proper morphism: formal statement

[Source problem](https://mathoverflow.net/questions/201016) (2015)

Let $f:X \to Y$ be a flat proper morphism of noetherian schemes of finite type over a field. Assume that $Y$ is an integral scheme and the generic fiber of $f$ is irreducible of dimension $1$.

## What the formal statement says

Over any field $k$, suppose $f\colon X\to Y$ is a flat, proper morphism of Noetherian schemes of finite type over $k$, with $Y$ integral. If the generic fiber is irreducible and has Krull dimension one, then for every closed point $y$ of $Y$, the fiber over its residue field $\kappa(y)$ is connected.

## Scope notes

The ground field $k$ is arbitrary. The schemes are over Spec (of k), with structure maps s y and f ≫ s y for $Y$ and $X$ respectively. Finite type means locally of finite type and quasi compact for each structure map. Noetherian, flat, proper and integral use scheme predicates. The generic point is generic point of the integral base, and a closed point is a point whose singleton is closed. Every fiber is fiber over the point's residue field. Irreducibility, Krull dimension and connectedness are measured on the underlying topological space of that fiber by irreducible space, topological krull dim and connected space.

The following material from the source is outside the formal statement. The geometric connectedness variant and the follow-up about a geometrically connected generic fiber over an algebraically closed ground field, both discussed in the comments.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030008/mo-201016) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/189871)

## Verification

Accepted by the official LeftToSolve checker at pin `5eb2c39a6551e03a2752f9f06c87e88d4c88fa6e`. The [Lean statement](statement.lean) has SHA-256 `16abd0c8ee4088c1026fdd2a00623d2c0fef35a99fd7f9f6db35a0d8b098c61c`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-201016)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
