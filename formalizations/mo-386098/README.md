# Increasing a nowhere dense set in 𝔈c: formal statement

[Source problem](https://mathoverflow.net/questions/386098) (2021)

Let $X$ be a closed nowhere dense subset of the complete Erdos space $$\mathfrak E_{\mathrm{c}}=\{x\in \ell^2:x_n\notin \mathbb Q\text{ for all }n<\omega\}.$$ Can you always find a closed nowhere dense set $Y\subset \mathfrak E_{\mathrm{c}}$ such that • $X\subset Y$, • $X$ is nowhere dense in $Y$, and • $Y$ is homeomorphic to $\mathfrak E_{\mathrm{c}}$?

## What the formal statement says

Let $\mathfrak E_{\mathrm{c}}$ be the subspace of real $\ell^2$ consisting of sequences with every coordinate irrational, with the topology induced by the $\ell^2$ norm. Every closed nowhere dense subset $X$ of this space is contained in a closed nowhere dense subset $Y$ homeomorphic to $\mathfrak E_{\mathrm{c}}$, with $X$ nowhere dense in the subspace topology of $Y$.

## Scope notes

The ambient real sequence space is the square-summable real sequence space with its norm topology. Coordinates run over all ℕ, starting at zero. Complete Erdős space is the subtype whose coordinates are Irrational reals, with the induced topology. closed and nowhere density on X and Y refer to this space. Nowhere density of X in Y is nowhere density of the preimage of X under the subtype inclusion of Y, with Y carrying its induced topology. Inclusion is written ⊆. Both inclusions are proper since complete Erdős space is nonempty, Y is homeomorphic to it, and each included set is nowhere dense in its containing space. Homeomorphism is the existence of a Homeomorph.

The formal statement covers the source problem under these conventions.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030005/mo-386098) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/188930)

## Verification

Accepted by the official LeftToSolve checker at pin `f5765016fa2ae250e2bc8478d0816911813d85fe`. The [Lean statement](statement.lean) has SHA-256 `e66accdd9ca9228386e2f68f5b9caf7506c540e8035d61ccb2a5bb6a9cd817f3`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-386098)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
