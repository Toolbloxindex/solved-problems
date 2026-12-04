# Extending an embedding with trivial normal bundle: formal statement

[Source problem](https://mathoverflow.net/questions/392011) (2021)

Let $M^{m}$ and $N^{n}$ be $C^{\infty}$ compact manifold with boundary (eventually $\emptyset$) and let $j:M \to N$ be an embedding such that the normal bundle of the embedding $\nu(j)$ is trivial. Let $i$:$M \to \mathbb{R}^{r+m}$ be an other embedding with a sufficiently large $r$ then there exist an embedding $\iota: N \to \mathbb{R}^{r+n}$ such that $\iota \vert_{M} = i$.

## What the formal statement says

For any compact Hausdorff second-countable smooth manifolds $M^m$ and $N^n$ with possibly empty boundary and any smooth embedding $j:M\to N$ with smoothly trivial normal bundle, there is a threshold $r_0\in\mathbb N$ depending only on $M$, $N$, and $j$. For every integer $r\ge r_0$ and every smooth embedding $i:M\to\mathbb R^{r+m}$, there is a smooth embedding $\iota:N\to\mathbb R^{r+n}$ such that, at each $x\in M$, the first $r+m$ coordinates of $\iota(j(x))$ are $i(x)$ and all remaining coordinates are zero.

## Scope notes

The dimensions and the stable-range parameter are natural numbers, and Euclidean spaces are Euclidean space ℝ (the d indices starting at zero). The compact manifolds are Hausdorff and second countable, with a system of compatible local charts and compatible manifold charts of order ∞. Positive dimensions use Euclidean half-space model, which also allows charts in its interior, and dimension zero uses the Euclidean point. A smooth embedding is a smoothness in manifold charts topological embedding with injective mfderiv at every point. Triviality of the quotient normal bundle is expressed by a smooth frame along j in the tangent bundle of N whose span complements the derivative image. The threshold for r is chosen after M, N, and j and applies to every r at or above it and every qualifying i. Restriction is evaluated as ι (j x) for each x : M, and the target of i is included in the first coordinates of the larger Euclidean space by padding with zeros.

The following material from the source is outside the formal statement. the request for a proof reference, the application to a boundary (B,f) structure, the comments on Whitney embedding, density, and isotopy extension, and the variants involving omission of the triviality hypothesis or a pullback identification of normal bundles.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030008/mo-392011) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/189369)

## Verification

Accepted by the official LeftToSolve checker at pin `0e92283d9a6d87f2b4bd373251c062fa05d8c4d2`. The [Lean statement](statement.lean) has SHA-256 `e22663e467897c5d30910a4f6a80754146df34ba6d0fae43600867b85e20dbc6`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-392011)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
