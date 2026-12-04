# Picking n so that certain Schur functors of the standard representation of Sₙ are linearly independent: formal statement

[Source problem](https://mathoverflow.net/questions/66311) (2011)

For each natural number $k$, the conjectured least $n$ making the characters of $\mathbb{S}_{\lambda} V_n$ linearly independent is $k$ when $\lambda$ ranges over the partitions of $k$, and $2k$ when $\lambda$ ranges over the partitions of all degrees up to $k$. The problem asks, “Are these patterns correct?

## What the formal statement says

For each $k\ge 0$, consider the characters obtained by applying Schur functors to the full complex permutation representation $\mathbb C^n$ of $S_n$. The least $n\ge 0$ for which these characters are linearly independent over $\mathbb C$ is $k$ when indexed by the partitions of $k$, and $2k$ when indexed by all partitions of sizes from zero through $k$, including the empty partition.

## Scope notes

The indices $k$ and $n$ are natural numbers including zero. The group $S_n$ is permutations (the n indices starting at zero) and $V_n$ is the full complex permutation representation on the coordinate basis indexed by the n indices starting at zero. partition includes the empty partition of zero. Its parts are sorted in nonincreasing order for the Jacobi–Trudi character formula. The degree-$d$ symmetric-power trace counts fixed elements of Sym (the n indices starting at zero) d. Negative degrees in the determinant give zero, and the empty determinant gives one. Characters are complex-valued functions on the group, with complex linear independence expressed by linear independent and least degrees by least.

The formal statement covers the source problem under these conventions.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174989)

## Verification

Accepted by the official LeftToSolve checker at pin `e38b63bd5763876e0cf77cf6c4007c7055d6b241`. The [Lean statement](statement.lean) has SHA-256 `1d0b40a0c6b7e0af00ba24a39c13daf5892c7c4ff80a9f337bf6ef66ad607fdc`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-66311)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
