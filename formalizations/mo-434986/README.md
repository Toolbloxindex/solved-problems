# On Fredholm alternative for Neumann conditions: formal statement

[Source problem](https://mathoverflow.net/questions/434986) (2022)

For a bounded Lipschitz domain $\Omega$ in $\mathbb{R}^n$, a forcing term $f \in L^2(\Omega)$, and a Neumann Laplacian eigenvalue $\mu$, the problem concerns the equation $-\Delta u = \mu u + f$ with homogeneous Neumann boundary conditions. Is it true that a weak solution in $H^1(\Omega)$ exists if and only if $f$ is perpendicular to any eigenfunction of $\mu$?

## What the formal statement says

For every bounded Lipschitz domain $\Omega\subset\mathbb R^n$ with $n\ge 1$, every real $f\in L^2(\Omega)$, and every weak Neumann eigenvalue $\mu$, there exists $u\in H^1(\Omega)$ satisfying $\int_\Omega \nabla u\cdot\nabla v=\int_\Omega(\mu u+f)v$ for all $v\in H^1(\Omega)$ if and only if $f$ is $L^2$-orthogonal to every weak Neumann eigenfunction at $\mu$. These eigenfunctions are the nonzero $L^2$ classes in $H^1(\Omega)$ satisfying the same variational identity with zero forcing.

## Scope notes

The ambient space is real Euclidean space of arbitrary positive dimension, indexed by d : ℕ with dimension d + 1. A bounded Lipschitz domain is a bounded connected open set that is locally a strict epigraph at each boundary point in a translated orthonormal chart. The chart uses a ball, and the graph is Lipschitz on the horizontal ball of the same radius. volume restricted to the domain supplies Lebesgue measure for the integrals and Lp ℝ 2, whose elements are classes modulo equality almost everywhere. The coordinatewise weak first derivatives are square-integrable and defined by testing against smooth functions with compact support in the domain. The weak Neumann equation uses all of $H^1(\Omega)$ as its test space. An eigenfunction is a solution with zero forcing and nonzero $L^2$ class. Perpendicularity uses real $L^2$ inner product.

The following material from the source is outside the formal statement. The Dirichlet analogue, the second Green identity, and the general compact-resolvent operator assertion from the comment.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030005/mo-434986) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/181093)

## Verification

Accepted by the official LeftToSolve checker at pin `a3cea8972f84085790ed73999643eb4d5a060e7a`. The [Lean statement](statement.lean) has SHA-256 `d8e2d139ecf0deaa41d336fcf2d6d7031adc0d2a1bcfdd12e0bae268ab35bf7f`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-434986)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
