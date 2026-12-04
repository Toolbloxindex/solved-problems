# Homogeneous polynomial: formal statement

[Source problem](https://mathoverflow.net/questions/195491) (2015)

Can a homogeneous harmonic polynomial mapping $p(x)=(p_1(x),p_2(x),p_3(x))$, $p(0)=0$, of odd degree $m\ge 3$, of the unit ball $B^3$ into $R^3$ be injective. This means that $p_i$ are harmonic polynomials and $p_i(tx)=t^m p_i(x)$ for every $i$.

## What the formal statement says

There exist an odd integer $m\ge 3$ and a polynomial map $P\colon\mathbb R^3\to\mathbb R^3$ whose three coordinate polynomials are homogeneous of degree $m$ and have zero Laplacian, such that $P(0)=0$ and $P$ is injective on the open unit ball.

## Scope notes

The degree is a natural number and the coordinates are indexed by the 3 indices starting at zero. Both copies of real three-space are Euclidean space ℝ (the 3 indices starting at zero). The unit ball is the open Euclidean ball of radius one about zero. Each coordinate is a real multivariate polynomial. Homogeneity is homogeneous, expressed by the total degree of every monomial with nonzero coefficient, and encodes the scaling identity for all real scalars and all real inputs. Harmonicity is vanishing of the polynomial Laplacian, the sum of the three iterated formal partial derivatives in the same variable. Injectivity is inj on for coordinatewise polynomial evaluation on the unit ball.

The following material from the source is outside the formal statement. The comment's suggested restriction to a sphere and projection of the output.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030004/mo-195491) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175009)

## Verification

Accepted by the official LeftToSolve checker at pin `a330f154574d82420b65a3cd814916243cf5455a`. The [Lean statement](statement.lean) has SHA-256 `b314e62298811fe7ecfa9e97f07abc0095d59970b577c309409b375845313488`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-195491)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
