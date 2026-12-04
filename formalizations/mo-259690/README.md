# Semistability of tensor products under automorphisms of tensored vector spaces: formal statement

[Source problem](https://mathoverflow.net/questions/259690) (2017)

The problem assumes that each of two three-factor tensors is semistable for its own product of special linear groups. "Is $x \otimes y \in A \otimes B \otimes C \otimes D \otimes E \otimes F$ also necessarily semistable with respect to the natural action of $\text{SL}(A \otimes D) \times \text{SL}(B \otimes E) \times \text{SL}(C \otimes F)$?

## What the formal statement says

Over any field $K$, let $A,B,C,D,E,F$ be finite-dimensional $K$-vector spaces, and let $x\in A\otimes B\otimes C$ and $y\in D\otimes E\otimes F$ each be semistable for the product of the special linear groups of its three factors. Then $x\otimes y$, regrouped into the three factors $A\otimes D$, $B\otimes E$, and $C\otimes F$, is semistable under the product of their special linear groups. In each case semistability means that over an algebraic closure of $K$, a homogeneous invariant polynomial of strictly positive degree takes a nonzero value at the tensor.

## Scope notes

The base field is arbitrary and the special linear groups act on finite-dimensional vector spaces, including dimension zero. All tensor products are over the base field and are right-associated within each triple. tensor product equivalences pair the factors in the order (A ⊗ D), (B ⊗ E), (C ⊗ F). Semistability is geometric GIT semistability. The coordinates in tensor product of finite bases are extended to the algebraic closure, where the natural action is given by the Kronecker product of the three special linear matrices. A semistable tensor admits a homogeneous invariant multivariate polynomial of strictly positive natural-number degree that is nonzero at its coordinates.

The following material from the source is outside the formal statement. Semistability under the six separate special linear groups, the discussion of one-parameter subgroups and special cases, and the asymptotic slice-rank problem.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175446)

## Verification

Accepted by the official LeftToSolve checker at pin `97ac413e4af3380c9240bbe7ed9db113943f4391`. The [Lean statement](statement.lean) has SHA-256 `8a72bae0a6bc250440ae0b7ddd772ed2064b8c00e96d6c426706b0e3fb172679`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-259690)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
