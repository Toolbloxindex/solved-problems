# Global functions on a flat proper family: formal statement

[Source problem](https://mathoverflow.net/questions/325296) (2019)

Let $R$ be an integral domain. Let $f:X\rightarrow \mathrm{Spec}\,R$ be a flat proper morphism of schemes.

## What the formal statement says

The statement formalizes the following problem. Let $R$ be an integral domain. Let $f:X\rightarrow \mathrm{Spec}\,R$ be a flat proper morphism of schemes. Is it possible that $O_X(X)$ is not a flat $R$-module?

## Scope notes

The domain is a bundled commutative ring R with domain R, and R and X use the same universe level. The affine spectrum is Spec R and morphism flatness and properness are flat and proper. The global functions are the sections over the top open of X. Their scalar action is induced by the inverse of Scheme.ΓSpecIso R followed by the pullback on global sections f.app top. The predicate flat on this composite expresses flatness of the resulting R-module.

The following material from the source is outside the formal statement. The comments' special-case remarks about normal Noetherian bases and geometrically reduced fibers over Noetherian bases, and their conditional square-zero construction.

## Status

Proved by us · [Proof page](https://www.tomdco.com/proofs/v0.0.202612030004/mo-325296) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175170)

## Verification

Accepted by the official LeftToSolve checker at pin `387892fa717485d53d66d5f912184a0a254cbdf7`. The [Lean statement](statement.lean) has SHA-256 `fb03e1d541aaa9625ca6848593522e6a72fa400bcd356f53f3e668245ef7f85f`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-325296)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
