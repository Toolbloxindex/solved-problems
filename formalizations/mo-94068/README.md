# Definite integral of $\zeta(s)$ over the critical strip: formal statement

[Source problem](https://mathoverflow.net/questions/94068) (2012)

Could it be proven that it only exists for $\sigma=\frac12$?” Every zero of $f(s)=\int_s^{1-s}\zeta(x)\,\mathrm{d}x$ in the open critical strip has real part $\frac12$.

## What the formal statement says

The statement formalizes the following problem. Could it be proven that it only exists for $\sigma=\frac12$?” Every zero of $f(s)=\int_s^{1-s}\zeta(x)\,\mathrm{d}x$ in the open critical strip has real part $\frac12$.

## Scope notes

The variable $s$ is complex, with $\sigma=s.\mathrm{re}$ and arbitrary real imaginary part. The open strip is $0<\sigma<1$. The contour stays within the strip and is parameterized by the straight segment $s+u(1-2s)$ for real $0\le u\le1$, oriented from $s$ to $1-s$. The definition uses riemann zeta and the real interval integral of the complex-valued pullback, including the complex derivative factor $1-2s$.

The following material from the source is outside the formal statement. The numerical location and existence of the reported nonreal zero, the behavior of $|f|$, the separate observation $f(1/2)=0$, and the comments about primitives, derivatives, zeros outside the strip, and the corresponding integral for the eta function and its series.

## Status

Proved by us · [Proof page](https://www.tomdco.com/proofs/v0.0.202612030005/mo-94068) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175213)

## Verification

Accepted by the official LeftToSolve checker at pin `45efdc56fc44555d2faaaef9a2e8ad783008b1d0`. The [Lean statement](statement.lean) has SHA-256 `f3fc4955d6c2d855b95be1520d5abdd042414578dc8a2098f166dc96943f213e`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-94068)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
