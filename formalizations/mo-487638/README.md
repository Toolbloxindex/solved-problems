# Central character and K-type: formal statement

[Source problem](https://mathoverflow.net/questions/487638) (2025)

Let two irreducible unitary representations of a connected semisimple Lie group with finite center have the same central character and the same multiplicities for all irreducible representations of a maximal compact subgroup. The catalogue asks the following problem.

## What the formal statement says

Let $G$ be a connected, Hausdorff, second-countable semisimple real Lie group with finite center, let $K$ be a maximal compact subgroup, and let $π$ and $η$ be strongly continuous irreducible unitary representations on nonzero complex Hilbert spaces. Suppose the center of the universal enveloping algebra of the complexified Lie algebra acts by the same scalar character in both differentiated representations on smooth vectors, and for every finite-dimensional irreducible unitary representation $τ$ of $K$, the spaces of $K$-intertwiners from $τ$ into the two restrictions have equal complex dimension. Then there is a unitary isomorphism intertwining $η$ and $π$ as representations of $G$.

## Scope notes

The Lie group is a Hausdorff, second-countable smooth manifold without boundary, modelled on a complete finite-dimensional real normed vector space. Semisimplicity is expressed by the vanishing radical of real group Lie algebra. The infinitesimal character uses the center of universal enveloping algebra of the complexified Lie algebra. The action is on smooth vectors and is specified on real Lie algebra generators by the differential at the identity of the orbit map. Unitary dual elements are represented by strongly continuous actions on nonzero complex Hilbert spaces with no proper nonzero closed invariant subspace. The subgroup K has the subspace topology and is maximal by inclusion among compact subgroups of G, as clarified in the source comment. Its irreducible K-types are represented on finite-dimensional complex Hilbert spaces, using unitary representatives. Multiplicities are complex module ranks of intertwining spaces for the restriction to K. Linear maps from a finite-dimensional K-type are continuous. The conclusion uses unitary intertwining equivalence.

The following material from the source is outside the formal statement. The introductory assertion that every irreducible unitary representation has a central character. The hypotheses use central characters through their scalar action on smooth vectors.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/173949)

## Verification

Accepted by the official LeftToSolve checker at pin `6ba7b04b90d22877b6b23e98a2ccf8538837580e`. The [Lean statement](statement.lean) has SHA-256 `db8c18435243d84affb21c654d7b70a6f08800b352fb12760c45ffa6e7555960`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-487638)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
