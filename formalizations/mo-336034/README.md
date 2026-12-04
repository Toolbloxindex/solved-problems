# Variously pointed closed sets: formal statement

[Source problem](https://mathoverflow.net/questions/336034) (2019)

Is there a closed set in Cantor space which is pre-pointable but not pointable?

## What the formal statement says

There is a closed subset $S$ of Cantor space such that each $p\in S$ computes the membership oracle of some prefix-closed binary tree whose infinite branch set is $S$. Every prefix-closed binary tree with branch set $S$ has at least one branch that fails to compute its membership oracle.

## Scope notes

Cantor space is ℕ → Bool with the product of the discrete topologies. A tree is a prefix-closed Set (List Bool) and may have dead ends or be empty. Its branches are the paths whose initial segments of every natural length, including zero, belong to the tree. Closedness is closed. For turing reducible, a path is a total natural-valued oracle returning its bit at the given index, starting at zero. A tree is a total oracle returning its membership bit on natural-number codes for lists of Booleans and zero on invalid codes. Both oracles use zero for false and one for true and are represented as total Part ℕ functions. Reducibility has the tree as its first argument and the path as its second.

The following material from the source is outside the formal statement. The Baire-space example, the finite-set observation for Cantor space, and the measure-theoretic approach from the answer.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030005/mo-336034) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174663)

## Verification

Accepted by the official LeftToSolve checker at pin `81c2ea4debbcf9c787d916e2c4abb94f58495a82`. The [Lean statement](statement.lean) has SHA-256 `bd9b0cf656a8dccb2311ee0cbd0136c0ff06d4ebafd6693e517fd08e39c351c5`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-336034)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
