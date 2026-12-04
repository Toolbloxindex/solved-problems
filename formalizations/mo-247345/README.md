# A variant of Bernstein’s localization principle: formal statement

[Source problem](https://mathoverflow.net/questions/247345) (2016)

The variant concerns a continuous map from the complement of a closed invariant subset of an l-space. If $S^*(q^{-1}(y)\cup Z)^G=S^*(Z)^G$ for all $y\in Y$, can we conclude that $S^*(X)^G=S^*(Z)^G$?

## What the formal statement says

Let $G$ be a locally compact, totally disconnected Hausdorff group acting jointly continuously on a locally compact, totally disconnected Hausdorff space $X$, let $Z$ be a closed $G$-invariant subset of $X$, and let $q:X\setminus Z\to Y$ be continuous into another locally compact, totally disconnected Hausdorff space. Suppose that for every $y\in Y$, the union $q^{-1}(y)\cup Z$ is $G$-invariant and every invariant distribution on it is the pushforward of an invariant distribution on $Z$. Then the invariant distributions on $X$ are exactly the pushforwards of the invariant distributions on $Z$, where distributions are algebraic complex-linear functionals on compactly supported locally constant functions and pushforward is the transpose of restriction.

## Scope notes

An l-space is a locally compact, totally disconnected Hausdorff space. An l-group is a topological group whose underlying space is an l-space. The action is jointly continuous. Complements and fiber unions carry the subspace topology. The fiber unions carry the action induced from $X$, using the fiber invariance implicit in the fixed-distribution notation and in the reference to the original principle. Test functions are the complex linear span of indicators of compact open sets, equivalently the compactly supported locally constant complex functions. Distributions are their algebraic complex linear dual. Invariants are fixed under translation. The copy of $S^*(Z)^G$ in each larger dual is its image under the transpose of restriction to $Z$. The notions are locally compact space, T2Space, totally disconnected space, topological group, a continuous scalar action, maps of one set into the other, span, and dual.

The following material from the source is outside the formal statement. The original localization principle as a separate assertion, and the follow-up asking for additional restrictions on $Z$.

## Status

LeftToSolve PR · [Proof page](https://www.tomdco.com/research/v0.0.202612030003/mo-247345) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174904)

## Verification

Accepted by the official LeftToSolve checker at pin `a7548963352dec640aa42cdd6c400536f5472790`. The [Lean statement](statement.lean) has SHA-256 `8ca5dd8d0ac29c322e63ae88bcefa5d2697739b492b5ccab9286388f40c4dcc2`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-247345)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
