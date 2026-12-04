# Are there CW structures on homotopy limits of CW maps?: formal statement

[Source problem](https://mathoverflow.net/questions/137614) (2013)

Is there any hope whatsoever of imposing a (nice) CW structure on the homotopy limit of a dual diagram?” For every cellular map g : X → Y of finite CW complexes, the specified subspace of pairs (x, γ) with γ(0) = g(x) admits a CW structure.

## What the formal statement says

For every cellular map $g:X\to Y$ between finite Hausdorff CW complexes, the mapping path space $\{(x,\gamma)\in X\times C([0,1],Y):\gamma(0)=g(x)\}$ admits a CW structure. The result concerns this specific homotopy-limit construction, with the subspace topology from the product and the compact-open topology on the path space.

## Scope notes

The input CW structures are cw complex on the whole of each Hausdorff space, with finite requiring finitely many cells in total. A cellular map is a continuous map preserving the skeleta in every natural-number dimension, starting at dimension zero. Paths are continuous maps from the real unit interval with the compact-open topology on the map space. The space of pairs has the subtype topology from the product. The conclusion asks for a cw complex on the whole of this space with that topology. The parenthetical “nice” imposes no extra condition.

The following material from the source is outside the formal statement. The mapping cylinder claim, the suggested subcomplex construction from a CW structure on the full path space, the CW homotopy type of the space of pairs, models using path classes, or factorization through a CW complex by a fibration.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030002/mo-137614) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174125)

## Verification

Accepted by the official LeftToSolve checker at pin `cc9e6d05829cd5a6b662f0a1c0a0d333c17a654f`. The [Lean statement](statement.lean) has SHA-256 `348f6ced5eb7e51ca52c69193430a1d219fb875f53d25b6dc8e4cd3c8e147dcf`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-137614)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
