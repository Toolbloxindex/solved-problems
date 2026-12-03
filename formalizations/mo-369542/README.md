# Tor and inverse images: formal statement

[Source problem](https://mathoverflow.net/questions/369542) (2020)

Let $X$ and $Y$ be schemes over $\mathbb C$, let $E$ and $F$ be coherent sheaves on $X$ and $Y$ respectively, and let $p$ and $q$ be the projections from their product over $\mathbb C$. Is it always true that $\text{Tor}^i(p^*(E),q^*(F))=0$ for $i>0$ ?

## What the formal statement says

The statement formalizes the following problem. Let $X$ and $Y$ be schemes over $\mathbb C$, let $E$ and $F$ be coherent sheaves on $X$ and $Y$ respectively, and let $p$ and $q$ be the projections from their product over $\mathbb C$. Is it always true that $\text{Tor}^i(p^*(E),q^*(F))=0$ for $i>0$ ?

## Scope notes

A scheme over $\mathbb C$ is a Scheme with a morphism to Spec of the complex field, universe-lifted to the schemes' universe. The product over that base is the categorical pullback. Coherent sheaves are quasi-coherent structure-sheaf modules whose sections on each affine open form a finite module with finitely generated relations for every map from a finite free module. Inverse images use pullback. Tor has natural-number homological degree. Tor-sheaf vanishing is expressed stalkwise using zero of Tor in the category of modules over the structure sheaf's local ring at each point of the product.

The following material from the source is outside the formal statement. The comment’s affine freeness and resolution argument, and its references to more general Tor independence.

## Status

Proved by us · [Proof page](https://www.tomdco.com/proofs/v0.0.202612030005/mo-369542) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/182916)

## Verification

Accepted by the official LeftToSolve checker at pin `d15b31e16988e13d56de4e1264ea5dc501e9214f`. The [Lean statement](statement.lean) has SHA-256 `897777ceaea0c2fc936101f937a0fedbca0ca9812c2e412a782060e764ffbb01`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-369542)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
