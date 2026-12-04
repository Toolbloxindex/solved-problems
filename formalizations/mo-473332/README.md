# A ℤ₂-equivariant map from n-torus to 2-sphere that is null-homotopic is ℤ₂-homotopic to a non-surjective map?: formal statement

[Source problem](https://mathoverflow.net/questions/473332) (2024)

For a $\mathbb{Z}_2$-equivariant map $f: (S^1)^n \rightarrow S^2$, the problem is “Is it true that if $f$ is null-homotopic, then $f$ is $\mathbb{Z}_2$-homotopic to a non-surjective map from $n$-torus to $2$-sphere?

## What the formal statement says

For every natural number $n$, equip $(S^1)^n$ with simultaneous negation of its circle coordinates and $S^2$ with the antipodal action. Every continuous equivariant map $(S^1)^n\to S^2$ that is null-homotopic in the ordinary sense admits a homotopy through equivariant maps to a map whose image omits a point of $S^2$.

## Scope notes

The dimension $n$ ranges over $\mathbb{N}$. The torus is the product of unit circle in $\mathbb{C}$ indexed by the n indices starting at zero with its product topology. The 2-sphere is the unit metric sphere in real Euclidean 3-space with its subspace topology. The nonidentity element of $\mathbb{Z}_2$ acts by simultaneous coordinatewise negation on the torus and by negation on the sphere. Maps are continuous maps, ordinary null-homotopy is nullhomotopic, and an equivariant homotopy is a homotopy whose slices at every time in the real unit interval are equivariant. Non-surjectivity is the negation of surjective.

The following material from the source is outside the formal statement. The withdrawn suggestion in the comments that dimension rules out surjectivity for $n=1$.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174622)

## Verification

Accepted by the official LeftToSolve checker at pin `e26322f602db05ee63eb5fc67dc7343af1391b23`. The [Lean statement](statement.lean) has SHA-256 `991bbffe786a6b354d08f92928fc1fa8f43897e1ce5b33ae8716aa594ae1ee9f`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-473332)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
