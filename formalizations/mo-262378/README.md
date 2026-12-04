# Hilbert transform: formal statement

[Source problem](https://mathoverflow.net/questions/262378) (2017)

The Hilbert transform on the real line is given by the sign Fourier multiplier. Bazin asks *are there some boundedness results of $\mathscr H$ from $L^p$ to $L^q$ for some values of $p,q\in (0,1)$?*.

## What the formal statement says

There exist exponents $0<p,q<1$, a complex-linear map $T:L^p(\mathbb R)\to L^q(\mathbb R)$ on complex-valued spaces with Lebesgue measure, and a finite constant $C\ge 0$ such that $\|Tu\|_q\le C\|u\|_p$ for every $u\in L^p(\mathbb R)$. For every $u\in L^p(\mathbb R)\cap L^2(\mathbb R)$, the output $Tu$ agrees almost everywhere with the $L^2$ function whose Fourier transform is $\operatorname{sgn}(\xi)\widehat u(\xi)$.

## Scope notes

The spaces are complex-valued lp spaces on ℝ with Lebesgue measure. The strict bounds on the extended nonnegative real exponents select the real interval (0, 1). Boundedness means a complex-linear extension to all of Lp at exponent p with values in Lp at exponent q. One finite nonnegative constant bounds the output the extended Lp norm by that constant times the input the extended Lp norm. Agreement on the entire input intersection with L² uses almost-everywhere equality and L² Fourier transform with forward exponential $e^{-2\pi i x\xi}$. The multiplier is sign coerced to ℂ. With this Fourier convention the printed principal-value kernel has the opposite overall sign, which gives the same boundedness problem.

The following material from the source is outside the formal statement. The background operator identities and bounds, the principal-value representation, and the source comments about nonexistence and interpolation.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030006/mo-262378) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/179787)

## Verification

Accepted by the official LeftToSolve checker at pin `f72518fbcad44c33a6729ac6e0298dc086929c4f`. The [Lean statement](statement.lean) has SHA-256 `aa385ef849dc7907ef98eaf2870c4d80280a7fcd46081294ef81931a62b5e16e`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-262378)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
