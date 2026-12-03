# Is this Beppo-Levi curl space a Banach space?: formal statement

[Source problem](https://mathoverflow.net/questions/386287) (2021)

The claim is that the quotient of locally square-integrable real vector fields with square-integrable distributional curl by gradients of locally $H^1$ real potentials is a Banach space under the displayed norm. My problem is whether or not this is a Banach space equipped with the norm: $$\| [\mathbf u] \|_V = \left( \int_{\mathbb R^3} |\operatorname{curl} \mathbf u|^2 \right)^{1/2}. $$.

## What the formal statement says

The claim is that the quotient of locally square-integrable real vector fields with square-integrable distributional curl by gradients of locally $H^1$ real potentials is a Banach space under the displayed norm. My problem is whether or not this is a Banach space equipped with the norm: $$\| [\mathbf u] \|_V = \left( \int_{\mathbb R^3} |\operatorname{curl} \mathbf u|^2 \right)^{1/2}. $$.

## Scope notes

Space and vector values are Euclidean ℝ³ with coordinates indexed by the 3 indices starting at zero in the order 0, 1, 2 and with the standard orientation. The curl cycles through these indices modulo 3. All integrals use Lebesgue volume. Local square integrability uses membership in the stated Lp space of exponent 2 on every compact restriction. Global square integrability uses the almost-everywhere classes of Lp of exponent 2. Distributional derivatives are tested against all scalar smooth compactly supported test functions on the whole space, with partials in the coordinate basis. A locally $H^1$ potential is locally square integrable with a locally square-integrable weak gradient. The quotient is represented by the gradient cosets as sets of fields, so almost-everywhere equal representatives give the same coset. The real normed-space structure uses the quotient zero, addition and scalar multiplication, and completeness is complete space for its norm uniformity.

The following material from the source is outside the formal statement. The proposed Poincaré argument and regularity observation for distributional potentials, the divergence condition on a limit of curls and its distributional vector potential, and the proposed convergence of representatives in local $L^2$.

## Status

Proved by us · [Proof page](https://www.tomdco.com/proofs/v0.0.202612030007/mo-386287) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/183797)

## Verification

Accepted by the official LeftToSolve checker at pin `6ca9cc378a4738392d94fd80020c0c2f87e321ca`. The [Lean statement](statement.lean) has SHA-256 `9368532bb92744ce7a30049a17354e0b19ef8cba69be237ec56c58826986ae63`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-386287)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
