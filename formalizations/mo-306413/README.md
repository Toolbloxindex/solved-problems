# Conic bundles which are rational but with non-rational generic fibres: formal statement

[Source problem](https://mathoverflow.net/questions/306413) (2018)

Over the complex numbers, let $\mathcal{R}_n$ be the set of rational conic bundles over $\mathbb{P}^n$ modulo square equivalence. The problem is “Is the set $\mathcal{R}_n$ uncountable for $n\ge 2$?

## What the formal statement says

For every integer $n\ge 2$, there are uncountably many square-equivalence classes of complex conic bundles over $\mathbb P^n$ with rational total space. The bundles are represented by embeddings of the complex rational function field in $n$ variables into that in $n+1$ variables, with the latter a function field of a smooth conic over the embedded base field. Square equivalence allows commuting complex field automorphisms of the base and total fields, and the family includes generic conics with a point over the base field.

## Scope notes

The dimension $n$ is a natural number with $2 \le n$. The base function field is the fraction field of the multivariate polynomial ring in $n$ variables over $\mathbb{C}$. Rationality of the total space of dimension $n+1$ lets us use the corresponding field in $n+1$ variables. A bundle induces a $\mathbb{C}$-algebra embedding of the base function field into the total function field. Its generic conic can be presented in diagonal coordinates by $y^2 = a x^2 + b$ with $a,b$ nonzero in the base field, $x$ transcendental over the base field, and $x,y$ generating the total field over the image of the base field. Square equivalence is the existence of $\mathbb{C}$-algebra automorphisms of the two function fields that commute with the embeddings. The quotient uses Quot, and uncountability uses Uncountable.

The following material from the source is outside the formal statement. The singleton assertion in dimension one and the proposed constructions using discriminants.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030009/mo-306413) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174849)

## Verification

Accepted by the official LeftToSolve checker at pin `1b7d935b71078a3c644f51d99552481e35387303`. The [Lean statement](statement.lean) has SHA-256 `0adcae3a6e8f3c3c0cd2b70fdc86d752ce2084a445794e9e589de37dad1d3a11`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-306413)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
