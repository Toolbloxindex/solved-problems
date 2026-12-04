# Subset of ℝ with equal Fourier, Hausdorff and Minkowski dimensions: formal statement

[Source problem](https://mathoverflow.net/questions/371960) (2020)

The problem asks for a real set whose Fourier, Hausdorff and Minkowski dimensions all equal the prescribed real number s. The asking sentence is “for an arbitrary $0\leq s\le1$, can we find a subset of $\mathbb R$ so that all three dimensions are equal?

## What the formal statement says

For every real $s\in[0,1]$, there exists a nonempty bounded Borel set $A\subseteq\mathbb R$ whose Fourier, Hausdorff, lower Minkowski and upper Minkowski dimensions all equal $s$. The Fourier dimension here is the supremum of the exponents $t\in[0,1]$ for which some Borel probability measure with topological support contained in $A$ has Fourier transform bounded by $O(|\xi|^{-t/2})$ as $|\xi|\to\infty$.

## Scope notes

The witness is a subset of the usual metric real line, with its Borel measurable structure. The Fourier dimension of a Borel set is the real least upper bound of the exponents t in [0, 1] attained by Borel probability measures with topological support contained in the set. Decay is a big-O bound by |ξ|^(-t/2) as |ξ| tends to infinity over real frequencies. characteristic function uses the positive phase and angular frequencies, which give the same decay exponents as the negative phase and ordinary frequencies. Hausdorff dimension is dim h, with the prescribed real dimension embedded in the extended nonnegative reals. Minkowski dimension is the common lower and upper dimension of a nonempty bounded set, expressed by the limit of one minus the ratio of the logarithm of the Lebesgue length of its open r-thickening to log r as r tends to zero through (0, 1).

The following material from the source is outside the formal statement. The two background pairwise existence facts and the assertions in the answer's Baire category and random construction argument.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030004/mo-371960) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175360)

## Verification

Accepted by the official LeftToSolve checker at pin `30f8cd6e5011349a91d3a1f51b09dfb5d17eb7ac`. The [Lean statement](statement.lean) has SHA-256 `f2e22ed06fe876052d08e468bbc25064a03e4e960da193417344a41b12e79fc1`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-371960)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
