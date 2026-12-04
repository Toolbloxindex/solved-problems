# What is the pro-algebraic completion of the free semigroup on one generator?: formal statement

[Source problem](https://mathoverflow.net/questions/83769) (2011)

Is it true that the underlying semigroup of the pro-algebraic completion of $\mathbb N^+$ can be described as $\mathbb N^+\sqcup G$ where $G$ is the pro-algebraic completion of the additive group of integers, where adding an element of $\mathbb N^+$ to an element of $G$ is done by first identifying an element of $\mathbb N^+$ with its copy in $\mathbb Z\subseteq G$? The proposed description is an isomorphism of semigroups, with the original operation on each summand.

## What the formal statement says

Over any algebraically closed field $K$, the pro-algebraic completion of the additive semigroup $\mathbb N_{>0}$ is isomorphic as a semigroup to $\mathbb N_{>0}\sqcup G$, where $G$ is the pro-algebraic group completion of $\mathbb Z$. The completions are inverse limits on $K$-points over all marked affine algebraic semigroups and marked affine algebraic groups, respectively, with regular maps that preserve the markings. Each summand keeps its own addition, and a mixed sum is taken in $G$ after sending the positive integer to its canonical image via $\mathbb Z\to G$.

## Scope notes

The ground field is an arbitrary algebraically closed field, of any characteristic. The additive semigroups of positive naturals ℕ+ and integers ℤ use Multiplicative notation, so multiplication means addition in the problem. Positive naturals start at one. Affine algebraic semigroups are polynomial zero loci in the K-valued tuples of length n for a natural number n, with associative polynomial multiplication. Regular maps have polynomial coordinates. The completion is the inverse limit on ground-field points of all affine algebraic semigroups marked by a semigroup homomorphism from the discrete source, with marking-preserving regular homomorphisms as transitions. Subsemigroup and the locus where the two homomorphisms agree give the compatible families with pointwise multiplication. For the integer completion, the same limit uses only affine algebraic groups, whose inversion is regular. An integer maps to the family obtained by evaluating all markings at that integer. The disjoint union is the disjoint union of the summands, and the mixed products use the canonical image of the corresponding integer in the group summand.

The following material from the source is outside the formal statement. The analogous descriptions for profinite semigroups and free monogenic compact semigroups.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030002/mo-83769) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/173887)

## Verification

Accepted by the official LeftToSolve checker at pin `fdf6236534cb52012ed1dbcaac3180918a2e33e4`. The [Lean statement](statement.lean) has SHA-256 `4fbf2a80424ac300677268adc445ba52c90ac2883fd85a817035535e5a11ffbc`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-83769)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
