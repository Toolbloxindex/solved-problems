# Artin/Popescu approximation for (some) big rings: formal statement

[Source problem](https://mathoverflow.net/questions/106928) (2012)

For each prime number $p$, let $A$ be the integral closure of the $p$-adic integers in a fixed algebraic closure of their fraction field, and let $B$ be the $p$-adic completion of $A$. The problem is: Is the map $A \to B$ an inductive limit of smooth morphisms?

## What the formal statement says

For each prime $p$, let $A$ be the integral closure of $\mathbb Z_p$ in an algebraic closure of $\mathbb Q_p$, and let $B$ be the completion of $A$ at the ideal $(p)$. In the category of commutative rings under $A$, the canonical map $A\to B$ is the colimit of a diagram indexed by a small, nonempty filtered category in which every structure map from $A$ is smooth.

## Scope notes

The prime $p$ is a natural number. The p-adic field is Padic p, the fraction field of the p-adic integers p, and the chosen algebraic closure is algebraic closure (Padic p). The ring $A$ is the carrier of the integral closure subalgebra. The ring $B$ is adic completion of $A$ as a module over itself at the principal ideal $(p)$, with its canonical ring and $A$-algebra structures. The completion uses the quotients by the powers $(p)^n$ for $n$ in the natural numbers. The map $A \to B$ is this algebra's structure map. An inductive limit is a colimit indexed by a small, nonempty filtered category, with objects and arrows in lowest type universe. The colimit is taken in the category of commutative rings under $A$, where smoothness of each stage means smooth for its structure map from $A$.

The following material from the source is outside the formal statement. The discussion of excellence and Noetherianity, extensions to other rings, approximation of solutions, and the claims about the cotangent complex and alterations.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030004/mo-106928) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175183)

## Verification

Accepted by the official LeftToSolve checker at pin `ffb72abdd731d6916cafe00b496f141cddb50081`. The [Lean statement](statement.lean) has SHA-256 `c63dfa8fed8d49b2ae02cfd31168eed2c1d545cd4548e459cb554b5e543003df`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-106928)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
