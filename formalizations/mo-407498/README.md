# Reduce SAT to SAT with at most one satisfying assignment in polynomial time: formal statement

[Source problem](https://mathoverflow.net/questions/407498) (2021)

Is it possible to turn, in polynomial time, a SAT instance into a SAT instance that is unsatisfiable if the original was unsatisfiable and that has exactly one satisfying assignment if the original was satisfiable?

## What the formal statement says

There exists a single deterministic polynomial-time transformation of finite Boolean formulas, with input and output in the same prefix encoding with delimited binary variable identifiers. On every input, the output has zero satisfying assignments if the input is unsatisfiable and exactly one if it is satisfiable, with assignments counted only on variables occurring in the formula being evaluated.

## Scope notes

A SAT instance is a finite Boolean formula with variable identifiers in ℕ, Boolean constants, negation, conjunction and disjunction. An assignment ranges over exactly the variables occurring in the formula and is represented by the finset of identifiers assigned true. The input and output use the same prefix encoding over a fixed finite alphabet, with variable identifiers written in binary, least significant bit first, followed by a delimiter. Zero has an empty bit list. Polynomial time is deterministic and is measured in input symbols using tm2computable in poly time. The output guarantee applies to every input formula.

The following material from the source is outside the formal statement. The randomized reduction with inverse-polynomial success probability mentioned in the problem comment.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174308)

## Verification

Accepted by the official LeftToSolve checker at pin `6e235ef60c6eda226038e53a43595abe1f8640d2`. The [Lean statement](statement.lean) has SHA-256 `2373e6ea9ffa5452d880d8de3e9ec245f54db714ad6f9dbfda8feb6a91d0e421`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-407498)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
