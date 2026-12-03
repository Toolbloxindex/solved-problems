# Is the compositum of all quadratic extensions of the rationals an ample field?: formal statement

[Source problem](https://mathoverflow.net/questions/212906) (2015)

Let $K$ be the compositum of all quadratic extensions of $\mathbb{Q}$. Is there a (geometrically irreducible) smooth variety $V/\mathbb{Q}$ such that $V(K)$ is nonempty and finite?

## What the formal statement says

Let $K$ be the compositum of all quadratic extensions of $\mathbb{Q}$. There is a (geometrically irreducible) smooth variety $V/\mathbb{Q}$ such that $V(K)$ is nonempty and finite.

## Scope notes

The base field is ℚ. Inside algebraic closure ℚ, use adjoin to generate $K$ from every element whose square is rational. A variety is a separated finite-type scheme over Spec ℚ, using Spec of the associated commutative ring object. The ampleness context calls for positive Krull dimension, encoded by topological krull dim on the underlying space. Smoothness and geometric irreducibility are properties of the structure morphism. A $K$-point is a scheme morphism from Spec K whose composite with the structure morphism is the map induced by the field inclusion. Nonempty and Finite apply to the type of all such points.

The following material from the source is outside the formal statement. The characterization in terms of ampleness and the expected answer, the abelian-variety and elliptic-curve cases including the Jarden–Frey result, Pop's problem for the maximal abelian extension, Faltings-type finiteness for extensions unramified outside finitely many primes, problems for other abelian extensions with infinitely many ramified primes, the Fermat-curve and solvable-extension problems, possible applications of elliptic-curve modularity to the totally real compositum, and the comments on heights, the Northcott and Bogomolov properties, and PAC fields.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174148)

## Verification

Accepted by the official LeftToSolve checker at pin `729ec0329c72abbb63fde811255498a4f044705a`. The [Lean statement](statement.lean) has SHA-256 `9b2043ae7d8792f60483f94e5270199dae3eca0b32dbeb2368cfa46a8340eb28`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-212906)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
