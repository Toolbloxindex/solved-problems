# Torsion-free quasi-coherent sheaves: formal statement

[Source problem](https://mathoverflow.net/questions/68787) (2011)

For an integral scheme $X$, let ${\cal K}_X$ be the quasi-coherent sheaf of rational functions. Is any torsion free qusai-coherent injective sheaf of the form $\oplus_{I}{\cal K}_X$ for some index set $I$?

## What the formal statement says

Let $X$ be an integral scheme and let $\mathcal K_X$ be its sheaf of rational functions, obtained by pushing forward the structure sheaf of the spectrum of the generic stalk. If a quasi-coherent $\mathcal O_X$-module $\mathcal F$ is injective in the category of quasi-coherent modules and its sections over each nonempty open $U$ are torsion-free over $\mathcal O_X(U)$, then $\mathcal F$ is isomorphic as an $\mathcal O_X$-module to $\bigoplus_{i\in I}\mathcal K_X$ for some possibly empty index set $I$.

## Scope notes

Scheme and integral model integral schemes. Quasi-coherent modules form the full subcategory of modules defined by quasicoherent, and injectivity is injective in that subcategory. Torsion-freeness means torsion free for the section module over the section ring on every nonempty open. The rational-function sheaf is the pushforward of the structure module along the canonical map from the spectrum of the generic stalk. It is the sheaf determined on the nonempty affine basis by the fraction fields of the section rings. Its section module on the empty open is zero. The direct sum is the coproduct in modules, with isomorphism as an $\mathcal O_X$-module. Schemes, coefficient modules, and index types use the same arbitrary universe u. The index type may be empty.

The following material from the source is outside the formal statement. The introductory classification of injective modules over a domain and the answer's locally Noetherian classification by injective hulls, including its support and generic-summand assertions.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030005/mo-68787) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175589)

## Verification

Accepted by the official LeftToSolve checker at pin `e21678e8f58e2600d74727ebe0f254ac11adf466`. The [Lean statement](statement.lean) has SHA-256 `fbd2eac3234e6506a584beb4b857f8c00e81fe7d3a051996be8dddfc522ce3a2`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-68787)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
