# Is every Tannakian category equivalent to a Tannakian subcategory of a hereditary Tannakian category?: formal statement

[Source problem](https://mathoverflow.net/questions/498243) (2025)

Let $\mathcal{T}$ be a Tannakian category. Is it true that we can always find a hereditary Tannakian category $\mathcal{T}'$ such that $\mathcal{T}$ is equivalent (as a Tannakian category) to a Tannakian subcategory of $\mathcal{T}'$?

## What the formal statement says

Over any field $k$, every Tannakian category admits a fully faithful, exact, $k$-linear symmetric strong monoidal functor into a Tannakian category over $k$ whose Ext groups vanish in every degree at least two. The essential image of the functor is closed under subobjects and quotients in the target.

## Scope notes

The base field is arbitrary and is shared by the two categories. A Tannakian category is a rigid abelian symmetric monoidal category with bilinear tensor product over the base field, with scalar endomorphisms of its unit, and with an exact faithful linear symmetric strong monoidal fibre functor to finite-dimensional vector spaces over a field extension. fg module cat models those vector spaces. Exactness for additive functors is preservation of finite limits and colimits. A hereditary abelian category has vanishing Ext in all natural-number degrees at least two, expressed by has projective dimension le at one for every object. Equivalence to a Tannakian subcategory is expressed by a fully faithful exact linear symmetric strong monoidal functor whose essential image is closed under subobjects and quotients. The categories and fields are universe-polymorphic. The ambient category takes the maximum of the base field, source object and source morphism universes for its object and morphism types. The extension field for a fibre functor and its vector space carriers take the maximum of the base field and the corresponding category's object and morphism universes.

The following material from the source is outside the formal statement. The neutral-case construction with a free prounipotent group, the suggested free-group representation approach, the proposed preservation of Ext¹ between semisimple objects, the suggested criterion involving the unipotent radical, and the speculation involving H².

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030022/mo-498243) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174222)

## Verification

Accepted by the official LeftToSolve checker at pin `8b828d48679f816f32c6571ebec2fba5dd11de0c`. The [Lean statement](statement.lean) has SHA-256 `04cb5f9fb306009fdbdce6f0e8e6c6abd054bd3d8c98ff2211bdbb407fc28f20`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-498243)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
