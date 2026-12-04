# Analytic continuation of a biholomorphic automorphism on an irreducible bounded symmetric domain: formal statement

[Source problem](https://mathoverflow.net/questions/478504) (2024)

Can we extend $\phi$ analytically on a neighbourhood of $\overline \Omega$ ?” For every positive dimension and every biholomorphic automorphism of the domain defined by the two type IV inequalities, there is a complex analytic map on an open neighbourhood of the closure that agrees with the automorphism on the domain.

## What the formal statement says

For each positive integer $n$, consider the explicit type IV domain $\Omega\subseteq\mathbb C^n$ defined by $r(z)<1$ and $1-2r(z)+|\sum_i z_i^2|^2>0$, where $r(z)=\sum_i|z_i|^2$. Every biholomorphic automorphism of this domain agrees on $\Omega$ with a holomorphic map into $\mathbb C^n$ defined on an open neighborhood of $\overline\Omega$.

## Scope notes

The dimension is a positive ℕ, with the n indices starting at zero indexing the n coordinates of the ℂ-valued tuples of length n. The real number Q(z, bar z) is represented by the sum of the coordinate squared moduli, and |Q(z, z)|² by norm sq. The displayed inequalities define the domain for all positive dimensions. The ambient topology is the product topology. maps of one set into the other and inv on express that the map and its inverse restrict to mutually inverse self-maps of the domain, and analytic on nhd ℂ expresses complex analyticity of each map on the domain and of the extension on an open set. The closure is ambient, and the extension takes values in the ambient complex coordinate space.

The following material from the source is outside the formal statement. The background assertions about continuous extension, analytic extension for Euclidean unit balls, and Cartan domains as Banach unit balls.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030008/mo-478504) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/183797)

## Verification

Accepted by the official LeftToSolve checker at pin `5944580668901f05890813d961f9bf7d36df96f3`. The [Lean statement](statement.lean) has SHA-256 `c6d6a92d2111ee894d0bea98b574407dc5357e41275192913bf2b07d8bfdbb63`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-478504)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
