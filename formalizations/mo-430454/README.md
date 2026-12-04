# Cartier divisor that is not a difference of two effective Cartier divisors: formal statement

[Source problem](https://mathoverflow.net/questions/430454) (2022)

I want to find an example of a Noetherian integral scheme $X$ which contains a Cartier divisor that is not linearly equivalent to a difference of two effective Cartier divisors.

## What the formal statement says

There exist a Noetherian integral scheme $X$ and a Cartier divisor $D$ on $X$ such that for every pair of effective Cartier divisors $E,F$ on $X$, the divisor $D-E+F$ is nonprincipal.

## Scope notes

The scheme is in an arbitrary universe and uses Noetherian and integral scheme predicates. Its function field is the stalk at the generic point. A Cartier divisor is a family of classes in the quotients of the nonzero rational functions by the images of the local-ring units, locally represented on an open neighborhood by a single rational function. Effectivity means that at each point the class has a representative in the local ring. Multiplication and division of classes express addition and subtraction of divisors. Linear equivalence allows a single nonzero rational function to multiply the classes at all points. The zero divisor is effective. Being a variety is a preference in the problem.

The following material from the source is outside the formal statement. The suggested proper nonprojective example, the reduction to finding a nontrivial divisor class on that example, and the comments on Cartier divisors, effective divisors, and Picard groups.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030008/mo-430454) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/189330)

## Verification

Accepted by the official LeftToSolve checker at pin `8235b4673dac02575ddfd8512396e49059d712e4`. The [Lean statement](statement.lean) has SHA-256 `211052daa26e4f8946a8dd202c5f15b390d4e6afdd9fccc8a91b10f765f3a389`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-430454)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
