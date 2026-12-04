# A robust version of Harper's theorem: formal statement

[Source problem](https://mathoverflow.net/questions/391380) (2021)

For a family of subsets of the binary $n$-cube with cardinalities $k$, assume the radius-$r$ neighborhood is within a polynomial factor of the minimum $V(k,r)$, that $r = \Omega(n)$, and that the neighborhood has at most $2^{0.99n}$ points. Can we say that at least $99\%$ of the points of $S$ are contained in a union of $2^{o(n)}$ Hamming balls of radius $r_{\min}+o(n)$?

## What the formal statement says

Let $S_n\subseteq\{0,1\}^n$ and let $r_n$ be nonnegative integer radii, with $N_{r_n}(S_n)$ denoting the closed Hamming neighborhood. Suppose that for all sufficiently large $n$, $r_n\ge cn$ for a fixed $c>0$ and $|N_{r_n}(S_n)|$ is at most both $2^{0.99n}$ and $Cn^d$ times the minimum radius-$r_n$ neighborhood size among subsets of the cube with cardinality $|S_n|$, for fixed $C>0$ and an integer $d\ge0$. Then there are sequences $a_n=o(n)$ and nonnegative integers $b_n=o(n)$ such that for all sufficiently large $n$, at least 99% of $S_n$ can be covered by at most $2^{a_n}$ closed Hamming balls of radius $\rho_n+b_n$, where $\rho_n$ is the smallest radius of a ball containing at least $|S_n|$ vertices.

## Scope notes

The dimension tends to infinity over ℕ. Points are functions the Boolean tuples of length n and subsets are Finsets. Radii, cardinalities, and the added radius are natural numbers. Balls are closed and use hamming dist. The two minima use min in with a greatest element adjoined ℕ; for a cardinality in the cube each minimum is finite. Ball volume is computed at the all-zero point, and the least qualifying radius lies in 0, …, n. The polynomial factor is an eventual bound $C n^d$ with positive real $C$ and natural $d$, and the linear lower bound on $r$ uses a positive real coefficient. The neighborhood volume bound and the covering requirements are eventual. Exponents of $2$ are real, and the covering exponent and the cast of the added radius satisfy little-o at at top. The number of balls is bounded above by the exponential of the covering exponent, and coverage is counted by intersecting the union with $S$.

The following material from the source is outside the formal statement. Harper's minimization theorem, the cited stability results, and the variant in UPD2 that omits the polynomial-factor hypothesis.

## Status

Proved elsewhere · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175505) · [Upstream proof](https://github.com/lefttosolve2/open-math-agents/blob/7f5e0bbdd1037c502ba75c1568f45719830447b6/proofs/mo-391380.lean)

## Verification

Accepted by the official LeftToSolve checker at pin `54fc7a37e3c5a8f6df224f8a77c9b6e056732655`. The [Lean statement](statement.lean) has SHA-256 `9666908c9589dcdedd419ddd7458cca46e32e7cd551e18d0a50aa66eb7e28a5f`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-391380)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
