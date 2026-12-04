# Boundedness of χ_({fₙ = 0}) in the BV norm: formal statement

[Source problem](https://mathoverflow.net/questions/355109) (2020)

For a sequence uniformly bounded in $H^2(\Omega) \cap C^0(\bar\Omega)$ on a smooth bounded domain of dimension at most three, assume that its terms are nonnegative almost everywhere and that the zero-set indicators have a weak-* limit in $L^\infty(\Omega)$. The problem asks: I want to know whether the characteristic functions of the zero level sets $$\chi_{\{f_n=0\}}(x) = \begin{cases} 1 : f_n(x)=0\\ 0 : f_n(x) \neq 0 \end{cases}$$ are such that $\chi_{\{f_n=0\}}$ is bounded uniformly in $n$ in the BV space.

## What the formal statement says

Let $\Omega$ be a smooth bounded domain in $\mathbb R^d$ with $1\le d\le 3$, and let $(f_n)$ be a sequence of real functions continuous on $\overline\Omega$, uniformly bounded in both $H^2(\Omega)$ and the supremum norm on $\overline\Omega$, and nonnegative almost everywhere on $\Omega$. If the indicators of their pointwise zero sets converge weak-* in $L^\infty(\Omega)$, then each indicator belongs to $L^1(\Omega)$ and a single finite constant bounds all their relative BV norms, the sum of the $L^1$ norm and the variation tested by compactly supported $C^1$ vector fields in $\Omega$ of pointwise norm at most one.

## Scope notes

The ambient space is real Euclidean space indexed by the d indices starting at zero for a fixed positive natural dimension d. The sequence has natural indices, independently of d. A domain is nonempty, connected, and open, and smoothness means that its boundary admits local smooth defining functions with nonzero derivative. Functions are real-valued ambient representatives whose restriction to the closure is continuous. All norms, almost-everywhere conditions, and integrals over the open domain use restricted Lebesgue measure, apart from the pointwise supremum norm over the closure. The $H^2$ norm uses the extended Lp norm and the $L^2$ distributional partials through order two, counting each mixed multi-index once. Weak-* convergence is tested against every $L^1(\Omega)$ function. The indicator is indicator of the pointwise zero set. The relative BV norm is the $L^1$ norm plus the divergence-test variation in the problem, with an extended nonnegative real supremum and a finite uniform bound.

The following material from the source is outside the formal statement. The coarea-formula reduction as a separate assertion, and the comment about closed sets as zero sets of smooth functions.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030003/mo-355109) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175038)

## Verification

Accepted by the official LeftToSolve checker at pin `626694c9938f27c244754d8781bde856508feeb4`. The [Lean statement](statement.lean) has SHA-256 `b851048b1984818f80ee4200269567315831a316d98532daaa0218da74441431`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-355109)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
