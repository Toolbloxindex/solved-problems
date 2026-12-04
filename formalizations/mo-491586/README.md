# A Silver-type lemma: formal statement

[Source problem](https://mathoverflow.net/questions/491586) (2025)

Let $\mu$ be a singular cardinal of uncountable cofinality and let $\delta<\mu$ be a regular cardinal. Suppose that $$\{\gamma<\mu\mid\delta<\gamma\; \wedge\; \text{cof}(\mathcal{P}_{<\delta}(\gamma),\subseteq)\leq\gamma^+\}$$ is stationary.

## What the formal statement says

Let $μ$ be a singular cardinal of uncountable cofinality and $δ<μ$ a regular cardinal, and write $\mathcal P_{<δ}(θ)$ for the subsets of $θ$ of size strictly below $δ$, ordered by inclusion. If the set of initial ordinals of cardinals $γ$ with $δ<γ<μ$ and $\operatorname{cof}(\mathcal P_{<δ}(γ))≤γ^+$ is stationary in the initial ordinal of $μ$, then $\operatorname{cof}(\mathcal P_{<δ}(μ))≤μ^+$.

## Scope notes

The parameters μ, δ and γ are cardinals in one arbitrary universe. Singular and regular cardinals use infinite-cardinal conventions. Uncountable cofinality means that the ordinal cofinality of the initial ordinal of μ exceeds ℵ₀. For a cardinal θ, subsets of θ are sets of elements of θ.ord.to type. The subsets of cardinality less than ν form a poset under inclusion, and cof takes the least cardinality of a cofinal subset of this poset. A superscript plus denotes the cardinal successor succ. Stationarity is stationary on the ordinals below μ.ord with their inherited order. Each candidate γ is represented there by γ.ord.

The formal statement covers the source problem under these conventions.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030009/mo-491586) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/189516)

## Verification

Accepted by the official LeftToSolve checker at pin `5c9306217bb1098bfa83cf9af575cf7b779c7899`. The [Lean statement](statement.lean) has SHA-256 `72d83fc85e04b0908da3e07a4fe6117c3947a0eb57889461298af6fbb61cd31a`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-491586)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
