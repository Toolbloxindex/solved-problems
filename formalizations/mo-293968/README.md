# Support of étale sheaves: formal statement

[Source problem](https://mathoverflow.net/questions/293968) (2018)

Let $X$ be a scheme, $i : Z \to X$ a closed immersion of codimension at least $2$, and $j : U \to X$ its open complement. For étale sheaves $A$ on $U$ and $B$ on $Z$, set $C := j_*(A) \otimes_{\mathbf{Z}} i_*(B)$.

## What the formal statement says

For every closed immersion $i\colon Z\to X$ such that $\dim\mathcal O_{X,i(z)}\geq 2$ for every $z\in Z$, let $j\colon U\hookrightarrow X$ be its open complement. For every abelian sheaf $A$ on the small étale site of $U$ and $B$ on that of $Z$, the sheafification of the pointwise tensor product $j_*A\otimes_{\mathbb Z}i_*B$ is the zero sheaf on the small étale site of $X$.

## Scope notes

The complement is the open subscheme on the set-theoretic complement of the image of $i$. The codimension bound requires the local ring of $X$ at every point of that image to have Krull dimension at least $2$, with no points to check when $Z$ is empty. The small étale site is small etale topology. Coefficients are abelian groups, modeled as module cat over the universe lift of the integers in the same universe as the schemes' points. Direct images use precomposition by base change on the small étale sites. The tensor is the sheafification of the pointwise tensor over the integers. Zero means zero.

The following material from the source is outside the formal statement. The comments discuss the constant-sheaf example for a dense open in an irreducible regular scheme, including possible nonvanishing in codimension at least $2$.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030006/mo-293968) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/182916)

## Verification

Accepted by the official LeftToSolve checker at pin `f0abc0bc9d3521c4da73461468700c87d498b791`. The [Lean statement](statement.lean) has SHA-256 `5b64716e458287918b6bc40520e60c04adc9b3cfd99be63d6798f700cd245685`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-293968)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
