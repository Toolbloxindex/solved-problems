# Annihilation in algebras derived from a potential: formal statement

[Source problem](https://mathoverflow.net/questions/312627) (2018)

The problem asks whether a homogeneous potential, twisted or untwisted, of degree at least four over a field can give a Jacobian algebra with a nonzero element killed by left multiplication by each generator. Is it possible that there is a nonzero element $g\in A$ such that $x_ig=0$ for all $1\le i\le n$?

## What the formal statement says

The statement formalizes the following problem. The statement asserts that a homogeneous potential, twisted or untwisted, of degree at least four over a field can give a Jacobian algebra with a nonzero element killed by left multiplication by each generator. Is it possible that there is a nonzero element $g\in A$ such that $x_ig=0$ for all $1\le i\le n$?

## Scope notes

The field has carrier in Type. The generator count n and the relation degree s are natural numbers. The variable x_i with source index i is the generator of free algebra k (the n indices starting at zero) at index i - 1. Exact homogeneous degree means nonzero membership in the span of words of that length, with ordered word products formed using prod. The relations are the homogeneous coefficients obtained by grouping the words of the potential by their first letter. The twist is a k-algebra automorphism with no extra grading condition. The Jacobian algebra is the quotient by the ring congruence of span of the relations. The generators acting on the quotient are their canonical images. The problem quantifies existentially over the field and the potential data, with two generators singled out by the author as the case of main interest.

The formal statement covers the source problem under these conventions.

## Status

Proved by us · [Proof page](https://www.tomdco.com/proofs/v0.0.202612030004/mo-312627) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175573)

## Verification

Accepted by the official LeftToSolve checker at pin `6db6b98e51328604a323e304fd5cdde2d14b65b6`. The [Lean statement](statement.lean) has SHA-256 `97a224de75f0b3debec8d869a40aedda6630c9fccb406cfdce9dd496ce88f68f`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-312627)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
