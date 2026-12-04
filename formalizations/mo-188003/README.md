# Cell(J) vs Cof(J) in sSet₍Quillen₎: formal statement

[Source problem](https://mathoverflow.net/questions/188003) (2014)

In other words I suspect that any trivial cofibration is actually a transfinite composition of pushouts of horn inclusions.

## What the formal statement says

Every map of simplicial sets with the left lifting property against all Kan fibrations is a transfinite composite of pushouts of single horn inclusions $\Lambda_i^m\hookrightarrow\Delta^m$, with $m\ge 1$ and $0\le i\le m$. The stages are indexed by a well-order in the universe of the simplicial sets, with a first stage, colimits at limit stages, and the target as the colimit of the whole chain.

## Scope notes

Simplicial sets are SSet.{u} and their maps are natural transformations. A Quillen trivial cofibration is an anodyne extension, represented by anodyne extensions, the left lifting property against Kan fibrations. model category quillen.J consists of the inclusions of the horns of dimension n + 1 for a natural number n, with omitted face indexed by the indices below n + 2. Each successor step is a categorical pushout of one of these inclusions. transfinite compositions.{u} uses well-orders in Type u with a first stage, colimits at limit stages, and a colimit for the whole chain. A chain with one stage allows zero attachments.

The following material from the source is outside the formal statement. The known retract characterization in the problem and the comments about ordinary cofibrations and about counterexamples.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030005/mo-188003) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/182916)

## Verification

Accepted by the official LeftToSolve checker at pin `81c2ea4debbcf9c787d916e2c4abb94f58495a82`. The [Lean statement](statement.lean) has SHA-256 `49d3e7359eefae0fa90587b195596726d94db1240d9586aaa2d6a0802dc11377`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-188003)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
