# Shelah’s representation theorem: existence of scales: formal statement

[Source problem](https://mathoverflow.net/questions/456603) (2023)

Suppose that $\lambda>\aleph_\omega$ is a singular cardinal of countable cofinality. Can one always find an increasing sequence of successor cardinals $\langle\delta_n\rangle_{n<\omega}$, cofinal in $\lambda$, and a scale $\langle f_\alpha\rangle_{\alpha<\lambda^+}$ relative to the sequence $\langle\delta_n\rangle_{n<\omega}$?

## What the formal statement says

For every singular cardinal $\lambda>\aleph_\omega$ of cofinality $\aleph_0$, there is a strictly increasing sequence $(\delta_n)_{n<\omega}$ of successor cardinals below and cofinal in $\lambda$. Identifying cardinals with their initial ordinals, there are functions $f_\alpha\in\prod_{n<\omega}\delta_n$ for $\alpha<\lambda^+$ such that $f_\alpha(n)<f_\beta(n)$ for all sufficiently large $n$ whenever $\alpha<\beta$, and every $g$ in the product satisfies $g(n)<f_\alpha(n)$ for all sufficiently large $n$ for some $\alpha<\lambda^+$.

## Scope notes

The statement is universe-polymorphic in Cardinal and Ordinal. It uses aleph omega0 for $\aleph_\omega$, singular for singularity, and cof of the initial ordinal for cardinal cofinality. The coordinates are indexed by ℕ, starting at zero. The sequence of cardinals takes values in iio lam, is strictly increasing (strict mono), consists of cardinal successors (succ), and has cofinal range (cofinal) in that interval. Both the product coordinates and the scale indices are ordinals in iio of the respective initial ordinals, obtained via ord. The scale is strictly increasing and cofinal for the strict eventual pointwise order, with cutoff n < m as in the source.

The following material from the source is outside the formal statement. The introductory representation theorem for regular cardinals and the comments about weakly compact cardinals and Jónsson cardinals.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174704)

## Verification

Accepted by the official LeftToSolve checker at pin `0e34eefa35fb5930241526bb4568441f7629c25b`. The [Lean statement](statement.lean) has SHA-256 `3650ea585e53c33952383e5ef22065b72153619d3a40c861f4e450fab467413b`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-456603)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
