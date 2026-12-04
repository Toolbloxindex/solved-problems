# Dimension of the critical set of a p-harmonic function: formal statement

[Source problem](https://mathoverflow.net/questions/401577) (2021)

Let $\Omega\subset\mathbb{R}^n$ be a smooth domain and let $u\in W^{1,p}(\Omega)$ be a non-constant $p$-harmonic function for some $1<p<n$. Its critical set is $\Sigma(u)=\{x\in\Omega\mid\nabla u(x)=0\}$.

## What the formal statement says

For every smooth domain $\Omega\subseteq\mathbb R^n$, every real $p$ with $1<p<n$, and every nonconstant weakly $p$-harmonic function with a $C^1$ representative $u$ on $\Omega$ and $u,\nabla u\in L^p(\Omega)$, the set $\{x\in\Omega:\nabla u(x)=0\}$ has Hausdorff dimension at most $n-2$. The weak equation requires the integral pairing of $|\nabla u|^{p-2}\nabla u$ with the gradient of every smooth compactly supported test function in $\Omega$ to vanish, with the flux set to zero where $\nabla u=0$. The formal claim is the upper bound for functions with a continuously differentiable representative.

## Scope notes

The ambient space is Euclidean space ℝ (the n indices starting at zero) for a natural number n, and p is real. A smooth domain is a nonempty connected open set locally given at each boundary point by the negative side of a smooth real defining function with nonzero differential. Write u for the locally $C^1$ representative of the weak solution, as supplied by the regularity recalled in the problem. The function and its classical gradient are both membership in the stated Lp space for Lebesgue volume restricted to the domain, expressing $W^{1,p}$ for that representative. The $p$-Laplace equation is the weak integral identity against smooth real test functions with compact support in the domain. The flux is defined to be zero at zero gradient. Nonconstancy means that two points of the domain have different values. gradient defines the pointwise critical set and dim h gives its Hausdorff dimension in the ambient Euclidean metric, with dimension zero for the empty set. The real number $n-2$ is viewed in the extended nonnegative reals. The range $1<p<n$ ensures $n\ge2$.

The following material from the source is outside the formal statement. The general request for the dimension and references, the regularity results, the known planar and linear cases as separate claims, and the lower-bound observation in the edit.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/179988)

## Verification

Accepted by the official LeftToSolve checker at pin `eda1a0ce0937cf0fb1484583727b1279dd7ceb45`. The [Lean statement](statement.lean) has SHA-256 `f575166f4d0e4529d928da9ac5126f9b137e8649de4c92775e00b85cab88d614`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-401577)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
