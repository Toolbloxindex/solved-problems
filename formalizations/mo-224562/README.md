# All subsets Borel: formal statement

[Source problem](https://mathoverflow.net/questions/224562) (2015)

Assume Martin's axiom and the negation of the continuum hypothesis. Suppose every subset of a metric space $X$ is Borel.

## What the formal statement says

Assume Martin’s axiom for families of fewer than continuum many dense sets and assume that the continuum is unequal to $\aleph_1$. In every metric space whose subsets are all Borel, each subset is a countable union of closed sets.

## Scope notes

The statement is universe-polymorphic, with forcing posets, cardinals, and metric spaces in the same universe. In a forcing poset, smaller conditions are stronger. The countable chain condition means that every antichain for the compatibility relation is countability. Conditions are compatible when they have a common lower bound. Dense sets are coinitial, and filters are p filters. Martin's axiom concerns families of dense sets of cardinality strictly less than continuum. The continuum hypothesis is equality of the continuum and aleph 1. The space $X$ carries a metric space structure. Borel sets are measurable set for borel X. The $F_{\sigma}$ property uses the same metric topology, and is expressed by the complement being $G_{\delta}$ via IsGδ.

The following material from the source is outside the formal statement. The introductory fact about sets of reals of size less than the continuum, or the answer's consistency example without the stated axioms.

## Status

Open

## Verification

Accepted by the official LeftToSolve checker at pin `db021c800c80943be20cfbd9412c6466547299fd`. The [Lean statement](statement.lean) has SHA-256 `5790396e2c440bc282ebfdb79b88d66b782c67c1b321fd8962617ca38f67d123`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-224562)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
