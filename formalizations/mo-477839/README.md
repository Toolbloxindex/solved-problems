# A non-normal scheme with infinitely generated Picard group: formal statement

[Source problem](https://mathoverflow.net/questions/477839) (2024)

The problem asks for a scheme of finite type over an absolutely finitely generated field of characteristic zero that satisfies Serre's condition $R_1$, fails $S_2$, and has a Picard group that is not finitely generated. The asking sentence is "Is there a known example?

## What the formal statement says

There exist a field $K$ finitely generated over ℚ and a finite-type $K$-scheme $X$ whose local rings of Krull dimension at most one are all regular. At some point the local ring has depth less than the minimum of two and its Krull dimension, so $X$ fails Serre's condition $S_2$, and the Picard group of $X$ is not finitely generated.

## Scope notes

The base field is generated as a field over its prime field $\mathbb{Q}$, using fg for the top intermediate field. Finite type means a quasi-compact, locally finite-type morphism to the spectrum of the base field. At each point, ring krull dim gives the local dimension and regular local ring gives regularity for $R_1$. For $S_2$, the stalk must have a regular sequence in its maximal ideal for each natural length at most both two and the local dimension. Picard classes are isomorphism classes of tensor-invertible modules. Their tensor product is the sheafification of the presheaf tensor product. Finite generation uses a family indexed by the n indices starting at zero for some natural number n. Finite words use those generators and their tensor inverses, and the empty word represents the structure sheaf.

The following material from the source is outside the formal statement. Finiteness for normal schemes, the cuspidal cubic's Picard group, and the Picard group computations proposed in the comments.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030004/mo-477839) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175206)

## Verification

Accepted by the official LeftToSolve checker at pin `a17dbac027b4b183f7cc345239255dc47df7cd46`. The [Lean statement](statement.lean) has SHA-256 `3ef026f65dbc1e20784c5e157b25a545f64bfa205fe354f8099f941cde21eb85`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-477839)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
