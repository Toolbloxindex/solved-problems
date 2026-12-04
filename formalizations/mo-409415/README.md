# A convex version of the small uncountable cardinal 𝔟: formal statement

[Source problem](https://mathoverflow.net/questions/409415) (2021)

For a linearly independent subset $B$ of a separable Banach space $X$, with $|B|<\mathfrak b$, and a countable subset $C$ of $B$, the problem is: Can $B\setminus C$ be covered by countably many compact convex subsets of $X\setminus C$?

## What the formal statement says

In any separable real Banach space $X$, let $B$ be linearly independent with $|B|<\mathfrak b$, where $\mathfrak b$ is the least size of a subset of Baire space that cannot be covered by countably many compact sets. For each countable subset $C$ of $B$, there is a sequence of compact convex subsets of $X\setminus C$ whose union contains $B\setminus C$.

## Scope notes

$\omega^\omega$ is ℕ → ℕ with the product topology of discrete naturals. The bounding number is the infimum of cardinalities of subtypes of this space that admit no countable compact cover. lift places it in the cardinal universe of $B$. Banach spaces are modeled by complete normed real vector spaces in any universe, with separable space for separability. linear independent ℝ is applied to the subtype inclusion of $B$. Countability of $C$ uses countability. Countable covers are indexed by ℕ, with repetition and empty pieces allowed. compact and Convex ℝ are taken in the ambient space for each piece, which must be contained in the complement of $C$. Coverage is containment in the union of the pieces.

The following material from the source is outside the formal statement. The nonconvex Polish-space covering observation, the definition and bounds of $\mathfrak b'$, the reformulation as $\mathfrak b'=\mathfrak b$, and Problem 2.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174900)

## Verification

Accepted by the official LeftToSolve checker at pin `90512db037b3f9424cbb1b766386605be27df940`. The [Lean statement](statement.lean) has SHA-256 `0f8dab0708703f4913508ab3a8045018a9f8e14cde565359fb127bce13fa2cbb`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-409415)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
