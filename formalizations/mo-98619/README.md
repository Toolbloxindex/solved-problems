# Uncountable Lüroth problem: formal statement

[Source problem](https://mathoverflow.net/questions/98619) (2012)

Fix a prime field $F$ and an uncountable collection $X$ of algebraically independent indeterminates over $F$. “Is there an example of a subfield $E$ of $F(X)$ of the same cardinality as $X$ that is not isomorphic to $F(X)$?

## What the formal statement says

For every prime field $F$ and every uncountable set $X$ of independent indeterminates, the rational function field $F(X)$ contains a subfield $E$ of cardinality $|X|$ such that there is no field isomorphism between $E$ and $F(X)$.

## Scope notes

The prime field $F$ is an arbitrary field whose smallest subfield is the whole field. The independent indeterminates are indexed by an arbitrary type $X$ with Uncountable property. The field $F(X)$ is fraction ring (multivariate polynomial X F). The witness is a Subfield of that field. Its cardinality is the cardinality of its underlying subtype, compared with the cardinality of $X$ after lifting the latter to the ambient universe. A field isomorphism is a ring equivalence.

The following material from the source is outside the formal statement. The assertion about copies of $F(X)$ inside same-cardinality subfields, the negative answers to the finite-variable Lüroth problem for $n=2$ and $n=3$, and the 2005 Math Forum history.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030008/mo-98619) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175487)

## Verification

Accepted by the official LeftToSolve checker at pin `b0a5109225bb11b3f611a5b4b4b05cfd95dc84b1`. The [Lean statement](statement.lean) has SHA-256 `28d5c88d5dc9a93b3657370c780ced4ec3e6f4b54c3074d94bab4cf83aa8f0df`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-98619)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
