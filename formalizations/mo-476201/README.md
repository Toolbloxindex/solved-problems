# Topologies on the infinite join: formal statement

[Source problem](https://mathoverflow.net/questions/476201) (2024)

Is the topology on $\lvert \mathcal{C}_{G,\mathbb{N}} \rvert$ really the strong topology? The proposition asks whether, for every topological group, the ordinary geometric realization of the nerve has Milnor's strong topology on the same underlying join points.

## What the formal statement says

For every topological group $G$, the ordinary geometric realization of the nerve $\mathcal C_{G,\mathbb N}$ has Milnor's strong topology on the countable join of copies of $G$. On the space of finitely supported nonnegative weights summing to one with a group label at each positive weight, the quotient topology from all finite simplex charts equals the coarsest topology that makes the weights continuous and each label continuous on the domain where its weight is positive.

## Scope notes

The index space is discrete ℕ, starting at zero. A nondegenerate nerve simplex has strictly decreasing indices and one group label at each index, so its indices are recorded as a Finset ℕ in descending order. Its chart uses real std simplex and the product topology on its group labels. Faces discard zero-weight labels and degeneracies merge repeated identity vertices by adding their weights, so the ordinary quotient topology is presented using the nondegenerate charts. A join point has a zero weight and no label off its support, and a label at every positive weight. Weights take values in [0,1] with its real subspace topology. The strong topology makes the weights continuous and each group coordinate continuous on its positive-weight domain. Topological groups use topological group.

The following material from the source is outside the formal statement. The problem about continuity of the group action, the product comparison for realizations, and comparison of the join topologies after compact generation.

## Status

LeftToSolve PR · [Proof page](https://www.tomdco.com/research/v0.0.202612030003/mo-476201) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174857)

## Verification

Accepted by the official LeftToSolve checker at pin `aae76acadd8b2344bcce0949bcd943f9f7c88fb9`. The [Lean statement](statement.lean) has SHA-256 `5da2bbc3845aeb298b4d1d1be4b60ec2949c12d974036bfebed4c488648d15a0`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-476201)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
