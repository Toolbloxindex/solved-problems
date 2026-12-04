# Optimal lower bound on the volume of balls under a Sobolev inequality: formal statement

[Source problem](https://mathoverflow.net/questions/396410) (2021)

The problem assumes that a complete non-compact Riemannian manifold of dimension at least three satisfies the stated Sobolev inequality for every smooth compactly supported real function with the optimal Euclidean constant in that dimension. It asks “Is it true that $$ \mathrm {Vol} (B(x,r) ) \, \geq \, \mathrm{V}(r) $$ where $B(x,r)$, $x \in M$, is a ball of radius $r >0$ in $M$ and $\mathrm{V}(r)$ is the volume of a ball of radius $r$ in $\mathbb{R}^n$?

## What the formal statement says

Let $M$ be a complete, noncompact, second-countable smooth Riemannian manifold without boundary of dimension $n\ge3$, with Riemannian volume $dv$. Suppose $\bigl(\int_M |f|^{2n/(n-2)}\,dv\bigr)^{(n-2)/n}\le C\int_M |\nabla f|^2\,dv$ for every smooth compactly supported real $f$, where $C>0$ is the least constant for which the corresponding inequality holds on $\mathbb R^n$. Then for every $x\in M$ and every $r>0$, the open Riemannian ball of radius $r$ at $x$ has volume at least that of the open Euclidean $n$-ball of radius $r$.

## Scope notes

The dimension is a natural number and the radius, functions, exponents and Sobolev constant are real. The manifold is smooth, second countable and without boundary, modeled on Euclidean space ℝ (the n indices starting at zero). riemannian manifold ties the extended metric to the smooth Riemannian metric on the tangent bundle. The extended metric allows infinite distance between components and supplies completeness and the open balls. The Borel volume measure has density given in each chart by the square root of the determinant of the metric matrix in the coordinate basis. The squared gradient norm is the squared dual norm of the manifold differential. The integrals are real Bochner integrals and real powers use rpow. The Euclidean benchmark is the volume of the open ball centered at zero for Euclidean Lebesgue measure. The optimal constant is the least real constant satisfying the Euclidean inequality.

The formal statement covers the source problem under these conventions.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030006/mo-396410) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/183797)

## Verification

Accepted by the official LeftToSolve checker at pin `80a0ac0b7cecf059cad9285cd92c964c7230b99b`. The [Lean statement](statement.lean) has SHA-256 `071d2f5156101ea0704c8ecab64a7ad735d826d80a46e71e01b039213710a3c2`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-396410)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
