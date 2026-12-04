# Series with sparse Fourier support vanishing on an interval: formal statement

[Source problem](https://mathoverflow.net/questions/487650) (2025)

Let $A \subseteq \mathbb R$ be discrete with $\limsup_{r \to \infty}|A \cap [-r,r]|/(2r)=0$, and let $(c_a)_{a\in A}$ belong to $\ell^2(A)$. If the series $$ S(x) = \sum_{a \in A} c_a e^{iax} $$ satisfies $S(x) = 0$ for all $x$ in some interval $I$, does it follow that $c_a=0$ for all $a$?

## What the formal statement says

Let $A ⊆ ℝ$ be discrete with $\limsup_{r\to\infty}|A∩[-r,r]|/(2r)=0$, counting an infinite intersection as infinite, and let $(c_a)_{a∈A}$ be square-summable complex coefficients. Suppose the exponential series sums to a tempered distribution, in the sense that the net of finite partial sums converges when paired by integration against each Schwartz function. If that distribution annihilates every Schwartz function compactly supported in some open interval $(l,u)$ with $l<u$, then $c_a=0$ for every $a∈A$.

## Scope notes

Frequencies and radii are real and coefficients are complex, indexed by the subtype of $A$ with discrete topology for its subspace topology. The counting intervals are closed and centered at zero. The limsup is taken at infinity on the positive reals using limsup and encard converted to ENNReal. An infinite intersection counts as infinite. Square summability uses Memℓp with exponent 2. Following the author's comment, the sum is a tempered distribution. For each complex schwartz map, has sum expresses convergence of the net of finite partial sums paired by Lebesgue integration. The term exp uses the phase $iax$. Vanishing is tested on all Schwartz functions whose topological support tsupport is compact and contained in an open interval with finite real endpoints $l < u$. Every interval of positive length contains such an open subinterval.

The following material from the source is outside the formal statement. The pointwise and separation variants in the comments, and the answer's sufficient condition involving uniform upper density and discussion of Paley–Wiener completeness.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030004/mo-487650) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174474)

## Verification

Accepted by the official LeftToSolve checker at pin `36a041b3e7f468d3f31bfc715db6fed494db4ae2`. The [Lean statement](statement.lean) has SHA-256 `13353b94c7ccc87b4749d14608882e54b40986e3229b1b5fbf787e8596328e69`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-487650)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
