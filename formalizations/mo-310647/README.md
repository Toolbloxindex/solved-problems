# The completeness of spaces of continuous functions with the compact-open topology: formal statement

[Source problem](https://mathoverflow.net/questions/310647) (2018)

For a Tychonoff space $X$, let $C_k(X)$ be the space of all continuous real-valued functions on $X$ with the compact-open topology. Is the space $C_k(X)$ Polish if it is Polishable in the sense that it admits a stronger Polish group topology?

## What the formal statement says

For every Tychonoff space $X$, suppose the additive group of continuous functions $X\to\mathbb R$ under pointwise addition admits a separable, completely metrizable group topology at least as fine as the compact-open topology. Then the compact-open topology on that function space is itself separable and completely metrizable.

## Scope notes

The domain ranges over Tychonoff spaces in any universe, including the empty space. T35Space means completely regular and $T_0$. The functions form continuous map X ℝ, with pointwise addition and the usual topology on the reals. The comparison topology is finer than or equal to compact open and is encoded by the reverse order on topological space. It must be an topological add group topology for the existing pointwise additive group. Both occurrences of Polish use polish space, meaning separable and completely metrizable.

The following material from the source is outside the formal statement. The characterization of Polish $C_k(X)$ via submetrizable hemicompact $k$-spaces, the necessary conditions of submetrizability and hemicompactness for Polishability, and the answer's locally convex variant and follow-up problem.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030003/mo-310647) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174524)

## Verification

Accepted by the official LeftToSolve checker at pin `96d85997473fa2ae2e862f8100f6430de826be5b`. The [Lean statement](statement.lean) has SHA-256 `c9c4632fb16bbadc7ffddca7f39e77ffd3ae37706eb3398bf42c7e2c99754034`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-310647)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
