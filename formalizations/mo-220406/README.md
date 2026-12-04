# Is C∞(M, ℝ) an ind-(smooth manifold)?: formal statement

[Source problem](https://mathoverflow.net/questions/220406) (2015)

For an arbitrary object $M$ of the stated category of smooth manifolds and smooth maps, the problem is “Is the presheaf $S \mapsto C^\infty(S \times M,\mathbb{R})$ on $\mathrm{Man}$ isomorphic to a filtered direct limit of representable functors?

## What the formal statement says

In the category of finite-dimensional, second-countable Hausdorff smooth real manifolds without boundary and smooth maps, fix any object $M$. The presheaf sending $S$ to $C^\infty(S\times M,\mathbb R)$, with pullback along $f\times\mathrm{id}_M$ for each smooth map $f\colon S\to T$, is isomorphic to a small filtered colimit of representable presheaves.

## Scope notes

Each object has a dimension in ℕ and a a system of compatible local charts modelled on Euclidean space ℝ (Fin dim). The model with corners is the boundaryless 𝓡 dim, and the real line uses 𝓘(ℝ, ℝ). The regularity ∞ means smooth in compatible manifold charts and cont m diff map. T2Space and second countable topology impose the stated separation and countability conditions. Compactness, connectedness and nonemptiness are unrestricted. Carriers and presheaf values live in Type. Second countability and Hausdorffness allow representatives on subsets of a space of binary sequences. The presheaf uses the product charted space and pulls back by $f \times \mathrm{id}_M$ on arrows. ind object asks for a small filtered diagram of manifolds whose Yoneda image has the given presheaf as a colimit.

The following material from the source is outside the formal statement. The separate answer suggested in dimension zero, the proposed strategy involving an infinite-dimensional manifold, or the observations in the comments.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030002/mo-220406) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174586)

## Verification

Accepted by the official LeftToSolve checker at pin `02a2fe94f68c9268c0dc6c08bf564692fc7954ce`. The [Lean statement](statement.lean) has SHA-256 `ac7ec351938ec8d58cd9db7d5907b8bb9865886b5c24f29d5b3fed065643a42a`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-220406)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
