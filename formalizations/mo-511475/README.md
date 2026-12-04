# If I³(F) = 0, is there a central division F-algebra of 2-power index with a non-surjective norm?: formal statement

[Source problem](https://mathoverflow.net/questions/511475) (2026)

The problem asks for an example over some field $F$ of characteristic different from $2$. “Problem.

## What the formal statement says

There exist a field $F$ of characteristic different from two in which every three-fold Pfister form is hyperbolic, and a finite-dimensional central simple $F$-algebra $A$ whose central division representative has degree $2^k$ for some integer $k\ge 0$. For a matrix splitting over an algebraic closure of $F$, some $b\in F^\times$ has image different from the determinant of every $a\in A^\times$ under the splitting, so the reduced norm on units is not surjective.

## Scope notes

The field and algebra carriers are types in a common universe. Characteristic different from $2$ is expressed by $(2 : F) \ne 0$. The condition $I(F)^3=0$ on the fundamental ideal of the Witt ring of nonsingular quadratic forms is expressed by requiring every three-fold Pfister form with parameters in $F^\times$ to be hyperbolic, using quadratic forms and isometries on the eight coordinates indexed by the 8 indices starting at zero. CSA bundles finite-dimensional unital associative $F$-algebras satisfying central and simple ring. The index is the degree of the central division algebra in a matrix presentation of $A$. The degree is the positive square root of the division algebra's dimension over $F$. The exponent in $2^k$ is natural, including zero, and matrix sizes are positive naturals with coordinates indexed by Fin. The reduced norm is the determinant in a matrix splitting over algebraic closure of $F$. Its values on units are compared with the images of units of $F$ in that closure.

The following material from the source is outside the formal statement. The background surjectivity results for fields of $2$-cohomological dimension at most $2$, including the finite extension case, and for algebras of exponent $2$ when $I(F)^3=0$, or the implication from $2$-cohomological dimension at most $2$ to $I(F)^3=0$.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/173985)

## Verification

Accepted by the official LeftToSolve checker at pin `3f83f7371db4e64167d071effff2054b36f2cb86`. The [Lean statement](statement.lean) has SHA-256 `62a74d5ed76d6681a106a1be77ea23f57d97c708873b6e4fc5d1494ff7ef2c09`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-511475)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
