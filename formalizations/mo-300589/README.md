# Singular compactness for stationary reflection?: formal statement

[Source problem](https://mathoverflow.net/questions/300589) (2018)

The claim is that failure of bounded weak reflection at every specified finite aleph stage implies failure at ℵ_{ω+1} with bound ℵ_ω. The catalogue asks Suppose $\neg WRP([\aleph_{n+1}]^\omega, <\aleph_{n})$ for all $n\in \omega, n\geq 2$, can we conclude $\neg WRP([\aleph_{\omega+1}]^\omega, <\aleph_\omega)$?

## What the formal statement says

A family in $[W]^\omega$, the set of countably infinite subsets of $W$, is stationary if it meets every inclusion-cofinal subfamily closed under unions of increasing sequences indexed by the natural numbers. Suppose that for each integer $n\ge 2$ there is a stationary $S_n\subseteq[\aleph_{n+1}]^\omega$ whose trace on $[W]^\omega$ is nonstationary for every $\omega_1\subseteq W\subseteq\aleph_{n+1}$ with $|W|<\aleph_n$. Then there is a stationary $S\subseteq[\aleph_{\omega+1}]^\omega$ whose trace on $[W]^\omega$ is nonstationary for every $\omega_1\subseteq W\subseteq\aleph_{\omega+1}$ with $|W|<\aleph_\omega$.

## Scope notes

The finite index is a natural number, cast to Ordinal for aleph. The limit index is the ordinal omega0 and its successor is omega0 + 1. All cardinal and ordinal parameters share a universe. A cardinal λ is represented by the type of its initial ordinal λ.ord. The required inclusion of ω₁ means that the subset contains every element whose ordinal rank is below omega 1. Subset inclusion is non-strict. The members of [W]^ω are subsets of W of cardinality aleph0. A club in [W]^ω is cofinal under inclusion and closed under unions of increasing sequences indexed by ℕ. Stationarity means meeting every such club. Reflection of S to W tests the trace S ∩ [W]^ω for stationarity in [W]^ω. The size of W is the cardinality of its subtype, with a strict upper bound. The ambient cardinals in the implication are regular successors at least ℵ₂.

The following material from the source is outside the formal statement. The introductory equivalence with the ordinary weak reflection principle, the observation about each fixed finite bound at ℵ_{ω+1}, and the negative answer for ordinary stationary reflection on ordinals of cofinality ω.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174157)

## Verification

Accepted by the official LeftToSolve checker at pin `729ec0329c72abbb63fde811255498a4f044705a`. The [Lean statement](statement.lean) has SHA-256 `e7a5166aa9f00753b6efa67047e2096e71014f659ffdf8bd3f419825ec1feb2a`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-300589)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
