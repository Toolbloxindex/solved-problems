# Push-out and non-reduced schemes: formal statement

[Source problem](https://mathoverflow.net/questions/140363) (2013)

Let $X$ be a non-reduced scheme with smooth reduction $X_\mathrm{red}$, let $Z$ be reduced, and let $f:X_\mathrm{red} \to Z$ be proper. The problem asks: In other words does there exist a scheme $W$ along with morphisms from $X, Z$ to $W$ such that $$\begin{array}{lcr} X_\mathrm{red}&\to&X\\ \downarrow & \square &\downarrow\\ Z &\to &W\end{array}$$is a Cartesian diagram and $W$ satisfies the universal property of push-out?

## What the formal statement says

For every nonreduced scheme $X$ over $\mathbb C$ with smooth reduction $X_{\mathrm{red}}$, every reduced $\mathbb C$-scheme $Z$, and every proper $\mathbb C$-morphism $f:X_{\mathrm{red}}\to Z$, there exist a scheme $W$ and morphisms $X\to W$ and $Z\to W$. Together with $f$ and the canonical immersion $X_{\mathrm{red}}\hookrightarrow X$, these maps form a square that is both a pushout and a pullback in the category of schemes.

## Scope notes

The input schemes and morphisms are over the complex numbers, as clarified by the author. The base is the spectrum of the universe lift of complex field. The reduction is closed subscheme of the nilradical ideal sheaf, with its canonical immersion and induced structure map. Smoothness refers to that structure map. Reducedness and properness use scheme predicates. The square uses pullback and pushout in the category of schemes. The pushout property induces the structure map on the witness, and pullbacks over the base are computed in schemes.

The following material from the source is outside the formal statement. the comment's general observation that a cocartesian square can fail to be Cartesian.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030017/mo-140363) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/189719)

## Verification

Accepted by the official LeftToSolve checker at pin `5c9306217bb1098bfa83cf9af575cf7b779c7899`. The [Lean statement](statement.lean) has SHA-256 `298f09c9f14f61cd3868ace5b8ca305b7fa53e001ff717df54687e1d3fff9d1c`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-140363)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
