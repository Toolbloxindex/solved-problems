# Preservation of regularity when inverting morphisms: formal statement

[Source problem](https://mathoverflow.net/questions/143277) (2013)

Starting with a regular category, having a right calculus of fractions in it, is the resulting category of fractions regular?

## What the formal statement says

If $\mathcal C$ is a regular category and the class of morphisms $W$ admits a right calculus of fractions, then $\mathcal C[W^{-1}]$ is regular. Here regularity consists of finite limits, a factorization of every morphism as a regular epimorphism followed by a monomorphism, and stability of regular epimorphisms under arbitrary pullback.

## Scope notes

The category has arbitrary object and morphism universes. Regularity means having all finite limits, admitting a regular epimorphism followed by a monomorphism as a factorization of each morphism, and having regular epimorphisms stable under pullback along arbitrary morphisms. supplies has finite limits, regular epi (being a coequalizer of a parallel pair), has factorization, monomorphisms, and stable under base change. The denominators form an arbitrary morphism property W satisfying has right calculus of fractions, with fractions represented by spans whose leg to the source lies in W. The category of fractions is localization.

The following material from the source is outside the formal statement. The accompanying request for references.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030005/mo-143277) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/182916)

## Verification

Accepted by the official LeftToSolve checker at pin `4e0c3e3b4ce372e6ae494bbbe50de2420942f2e5`. The [Lean statement](statement.lean) has SHA-256 `64ed0d24fc86443b5aba51446bc1cf3ead24227119ce342a4ea89013bde7d2dd`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-143277)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
