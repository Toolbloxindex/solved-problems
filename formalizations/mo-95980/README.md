# Topological invariance for formally étale morphisms: formal statement

[Source problem](https://mathoverflow.net/questions/95980) (2012)

The problem asks whether pullback along a closed immersion of locally noetherian schemes that is a homeomorphism on underlying spaces, or more generally along a universal homeomorphism, induces an equivalence on formally étale schemes over the bases. Is a "topological invariance result" as above also true for the categories of formally étale $X_0$- and $X$-schemes?

## What the formal statement says

Let $f:X_0\to X$ be either a universal homeomorphism or a closed immersion between locally Noetherian schemes that induces a homeomorphism on underlying spaces. The full categories of formally étale schemes over $X$ and over $X_0$ are equivalent by a functor from the former to the latter whose composite with inclusion into the slice over $X_0$ is naturally isomorphic to pullback along $f$ after inclusion into the slice over $X$.

## Scope notes

Schemes range over Scheme.{u} for arbitrary u. The closed immersion case uses locally noetherian on both schemes and homeomorph on the map of underlying spaces. The universal homeomorphism case uses universally with homeomorph, for all scheme base changes. Formal étaleness is tested by formally etale on section maps for pairs of affine opens, via affine locally. The categories are full subcategories of the corresponding slice categories, with no finiteness hypothesis on the objects. The equivalence's forward functor, followed by inclusion in the slice over the new base, is naturally isomorphic to inclusion in the original slice followed by pullback.

The following material from the source is outside the formal statement. The known invariance equivalence for étale schemes cited from SGA1, and the comments' observations about finite presentation, full faithfulness for nilpotent thickenings, and descent for étale schemes.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030007/mo-95980) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/189871)

## Verification

Accepted by the official LeftToSolve checker at pin `b0a5109225bb11b3f611a5b4b4b05cfd95dc84b1`. The [Lean statement](statement.lean) has SHA-256 `8a664216313a46b56c44c4aa04c8ca5ec61d03f1c31055baef78b3d51f3ead71`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-95980)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
