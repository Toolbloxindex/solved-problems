# Singular locus of absolute hypersurface rings: formal statement

[Source problem](https://mathoverflow.net/questions/489156) (2025)

Let $(S,\mathfrak n)$ be a regular local ring and let $0\neq x \in \mathfrak n^2$. Is the singular locus of $S/xS$ always Zariski closed?

## What the formal statement says

For every commutative regular local ring $S$ with maximal ideal $\mathfrak n$ and every nonzero $x∈\mathfrak n^2$, put $R=S/xS$. The primes $\mathfrak p$ for which $R_{\mathfrak p}$ fails to be a regular local ring form a Zariski-closed subset of $\operatorname{Spec}R$.

## Scope notes

Rings are commutative with identity and may live in any universe. regular local ring expresses regularity both for $S$ and for the local rings at points of the quotient spectrum. The ideal $\mathfrak n$ is maximal ideal S, its square is the ordinary ideal power, and $xS$ is the ideal spanned by the singleton $\{x\}$. The singular locus consists of all prime ideals of the quotient at which the localization (at prime) is not a regular local ring. Closedness is closed for the Zariski topology on prime spectrum of the quotient.

The following material from the source is outside the formal statement. The ambient closed immersion and the equivalent description via second symbolic powers. The comments also discuss factoriality, reduction to irreducible elements, specialization, $J$-2 rings, G-rings, and formal hypersurfaces.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030006/mo-489156) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/189369)

## Verification

Accepted by the official LeftToSolve checker at pin `932b53b19e1b13f5009a8e46442ebf901253ec7f`. The [Lean statement](statement.lean) has SHA-256 `aed42e64044538102cf6aa79041f46352fd81d2413ef7b92964d055eae08722a`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-489156)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
