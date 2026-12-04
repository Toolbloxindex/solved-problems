# Local units in a family of S₄-extensions: formal statement

[Source problem](https://mathoverflow.net/questions/469657) (2024)

For an integer $a$ with $X^4+aX+1$ irreducible and discriminant $4^4-27a^4=-p$ for a prime $p$, let $L$ be the splitting field. The problem “Is this map injective?” refers to the map from the global units modulo their $p$th powers to the product of the local units modulo their $p$th powers at the primes of $L$ above $p$.

## What the formal statement says

For every integer $a$ and prime $p$ with $4^4-27a^4=-p$ such that $X^4+aX+1$ is irreducible over ℚ, take $L$ to be its splitting field over ℚ. The canonical map from $\mathcal O_L^\times/(\mathcal O_L^\times)^p$ to the product of $\mathcal O_{L_v}^\times/(\mathcal O_{L_v}^\times)^p$ over all primes $v$ above $p$ is injective, where $\mathcal O_{L_v}$ is the valuation ring in the completion at $v$.

## Scope notes

The polynomial and its splitting field are over $\mathbb Q$. The prime $p$ is a natural number and the discriminant equality is in $\mathbb Z$. The global integers are number field ring of integers. The product is indexed by the height-one prime ideals of that ring containing $p$. Each local ring is valuation subring of the completion of $L$ at the corresponding prime, as in the local-unit setting for Mazur's neatness condition. The quotients are multiplicative quotient groups by the ranges of the $p$th-power homomorphisms on the respective unit groups. The map uses the canonical algebra maps on integers and evaluates the induced map on a quotient class using a representative.

The following material from the source is outside the formal statement. the reported injectivity computations for $a=5,21,25$, the reduction to a quartic root field, the claims about the Galois group and ramification, the associated representation and its neatness motivation, and the class group computation mentioned in a comment.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175570)

## Verification

Accepted by the official LeftToSolve checker at pin `a17dbac027b4b183f7cc345239255dc47df7cd46`. The [Lean statement](statement.lean) has SHA-256 `3661bb3df2b3acbae7a0666683e2acf74758940484404965db77f8ddb19e7b6f`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-469657)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
