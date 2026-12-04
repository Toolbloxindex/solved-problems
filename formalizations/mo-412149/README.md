# Smooth solutions to the Neumann problem defined on the closure of the domain: formal statement

[Source problem](https://mathoverflow.net/questions/412149) (2021)

The problem asks: "Does the Neumann-problem for the Laplace equation on a smooth bounded domain $\Omega \subset \mathbb{R}^{3}$ with smooth boundary data $g$ such that \begin{equation} \int_{\partial \Omega}g \, d \sigma = 0 \end{equation} have a solution in $C^{\infty}(\overline{\Omega})$?" The solution must extend smoothly to an open neighborhood of the closure.

## What the formal statement says

For every nonempty connected bounded open set $\Omega\subset\mathbb R^3$ with smooth boundary, take any real boundary data $g$ that locally extend smoothly, are integrable with respect to surface area, and have surface integral zero. There exists a real function $u$ smooth on an open neighborhood of $\overline\Omega$, harmonic on $\Omega$, and satisfying $\partial_\nu u=g$ at every boundary point for the outward unit normal $\nu$.

## Scope notes

The ambient space is Euclidean space ℝ (the 3 indices starting at zero) and the functions are real-valued. A domain is a nonempty connected open set. Boundedness is boundedness, and smoothness of the domain is given by local smooth negative sublevel sets with nonvanishing boundary gradients. Boundary data are represented by ambient functions whose traces on frontier Ω locally agree with smooth functions. Euclidean surface area is normalized two-dimensional Hausdorff measure restricted to frontier Ω. The zero integral is a set integral with integrability explicit. The solution is represented by its extension, which is cont diff on ℝ ∞ on an open neighborhood of closure Ω. The equation uses Euclidean Laplacian on Ω. The Neumann condition uses fderiv on frontier Ω in the direction of each local defining function's outward gradient, with its positive norm moved to the data side of the equation.

The following material from the source is outside the formal statement. The exterior-domain problem and the request for references.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174578)

## Verification

Accepted by the official LeftToSolve checker at pin `31c30ca6899c6dd1a66b267570edeed880b662a1`. The [Lean statement](statement.lean) has SHA-256 `51551708f85e853873d302316ce3409f7794df8b1aecc6c73ad77a310bbf5970`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-412149)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
