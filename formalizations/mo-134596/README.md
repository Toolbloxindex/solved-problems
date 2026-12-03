# fpqc, formal smoothness: formal statement

[Source problem](https://mathoverflow.net/questions/134596) (2013)

For schemes X and Y over a field k, the claim is that Y is formally smooth over k if X is formally smooth over k and the k-morphism f from X to Y is fpqc and formally smooth. The problem asks, “let $f:X\rightarrow Y$ a fpqc morphism such that $f$ is formally smooth and $X$ formally smooth, do we have $Y$ formally smooth?

## What the formal statement says

The statement formalizes the following problem. For schemes X and Y over a field k, the claim is that Y is formally smooth over k if X is formally smooth over k and the k-morphism f from X to Y is fpqc and formally smooth. The problem asks, “let $f:X\rightarrow Y$ a fpqc morphism such that $f$ is formally smooth and $X$ formally smooth, do we have $Y$ formally smooth?

## Scope notes

The field k, the schemes, and the commutative test rings use a common universe. A k-scheme has a structure map to spectrum of k, and f commutes with these structure maps. An fpqc morphism is flat, surjective, and quasi-compact in sense. Formal smoothness of a morphism means having the categorical right lifting property against affine square-zero closed immersions, presented by spectra of surjective commutative ring maps with square-zero kernel. For a k-scheme this property applies to its structure map.

The following material from the source is outside the formal statement. The local projectivity of the sheaf of differentials, the descent of projectivity used to obtain it, and the reformulation via the vanishing of the first cotangent homology sheaf.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/183797)

## Verification

Accepted by the official LeftToSolve checker at pin `3232ab30ecb22c139cfa0421e7a9b2a5b647c517`. The [Lean statement](statement.lean) has SHA-256 `05c64c246f255742672f6ac04ff5c7c79c58462154689f2bc91a704878a73eb0`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-134596)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
