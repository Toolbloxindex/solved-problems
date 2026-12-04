# Sierpiński sets and extensions of Lebesgue measure: formal statement

[Source problem](https://mathoverflow.net/questions/209894) (2015)

Suppose every countably generated σ-algebra extending the Borel σ-algebra on [0, 1] admits a measure extending Lebesgue measure. The problem is “Must there exist a Sierpinski set, i.e., an uncountable set of reals all of whose uncountable subsets are Lebesgue non null?

## What the formal statement says

Assume that for each countably generated σ-algebra on the closed real unit interval containing its Borel σ-algebra, some countably additive measure agrees with Lebesgue measure on the Borel sets of the interval. Then there is an uncountable set of reals such that each of its uncountable subsets has strictly positive Lebesgue outer measure.

## Scope notes

’s the closed unit interval is the real subtype [0, 1] with its usual Borel measurable space. countably generated means generation by a countable family of subsets. The order on measurable spaces is inclusion of their measurable sets. trim restricts a measure to the smaller σ-algebra, and volume on the closed unit interval is the induced Lebesgue measure. For arbitrary subsets of ℝ, volume evaluates Lebesgue outer measure. Countable sets include finite sets.

The following material from the source is outside the formal statement. The claims about Carlson’s random-real model and about a total extension of Lebesgue measure via the Gitik–Shelah theorem.

## Status

Open

## Verification

Accepted by the official LeftToSolve checker at pin `53cd1f98150388e770f5cc1231985ab79cc93c8e`. The [Lean statement](statement.lean) has SHA-256 `d60d3960442a3d512debc64b3c057c9e2fdc0da9d1e489b7cec1c863ac0852a8`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-209894)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
