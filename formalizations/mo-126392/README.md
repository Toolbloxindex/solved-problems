# Recursive presentability of outer automorphism group: formal statement

[Source problem](https://mathoverflow.net/questions/126392) (2013)

Is it possible for a finitely generated, recursively presented group to have a non-recursively presented outer automorphism group? The statement asserts the existence of such a group.

## What the formal statement says

There exists a group $G$ with a presentation on finitely many generators whose relator words form a recursively enumerable set. Its outer automorphism group $\operatorname{Aut}(G)/\operatorname{Inn}(G)$ has no presentation with recursively enumerable relator words on either a finite or a countably infinite generator alphabet.

## Scope notes

A recursive presentation has a recursively enumerable predicate REPred on finite lists of signed generators. The signs are true for a generator and false for its inverse, and words are multiplied in list order in free group. presented group imposes the resulting relators, and multiplicative isomorphisms identifies that group with the presented group. The input group has a presentation on the n indices starting at zero for some n : ℕ, allowing n = 0. In the recursive presentability test for the outer group, the generator alphabet may be the n indices starting at zero or ℕ. The outer group is quotient of mul aut G by the inner automorphisms, expressed as the normal closure of the image of conj. Groups are represented by small types with Group structure.

The following material from the source is outside the formal statement. The universal implication offered as the other answer to the problem, the background realization results for prescribed outer automorphism groups, or the comments' claims about computable presentability and enumeration of automorphisms.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030007/mo-126392) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/183797)

## Verification

Accepted by the official LeftToSolve checker at pin `ecdbbc903022e09897d8cc86d66d3b94aecd89f7`. The [Lean statement](statement.lean) has SHA-256 `e62d60413073de03be45ed11aa1af2c8822549acda123e4e13769d8114caa820`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-126392)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
