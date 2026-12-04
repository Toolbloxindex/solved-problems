# Large “computably un-simplifiable” computable well-orderings: formal statement

[Source problem](https://mathoverflow.net/questions/349186) (2019)

Is there any computable well-ordering $X$ such that there are $X$-unsimplifiable computable well-orderings of ordertype arbitrarily large below $\omega_1^{CK}$? Here $A$ is $X$-unsimplifiable when no computable well-ordering of strictly smaller order type admits a computable winning Duplicator strategy against $A$ in the game with clock $X$.

## What the formal statement says

There is a single computable well-order $X$ such that for every ordinal $\beta<\omega_1^{\mathrm{CK}}$ there is a computable well-order $A$ with $\beta<\operatorname{otp}(A)<\omega_1^{\mathrm{CK}}$, where the Church–Kleene ordinal is the supremum of computable order types. Against any computable well-order $B$ of strictly smaller order type than $A$, Duplicator has no total computable winning strategy in the game clocked by $X$. In each round Challenger picks a clock value below all earlier ones and an element from either order, and a winning strategy must legally reply in the opposite order at every reachable challenge and preserve equality and strict order among the paired elements at every reachable terminal history.

## Scope notes

A presentation has a computable subset of the natural numbers as its domain and a computable strict comparison on that domain, encoded by total Boolean functions. The domains may be empty or finite. Computable, well order and type express computability, well-ordering and order type. The Church–Kleene ordinal is the supremum of the order types of these presentations. Arbitrarily large below it means strictly above each ordinal bound below it and still strictly below it. Each round records Challenger's clock value, a Boolean selecting one of the two domains, Challenger's element, and Duplicator's response on the opposite side. The Boolean tag distinguishes the domains even when their natural-number codes overlap. Histories store completed rounds with the newest first. The clock moves strictly below every previous clock value. Duplicator's total computable response function takes the history and current challenge, and must give a legal response at every reachable legal challenge. At a terminal history the paired tuples must agree on all equalities and strict comparisons.

The following material from the source is outside the formal statement. The suggested sufficient bound on the order type of $X$, the variant allowing arbitrary Duplicator strategies, and the finite-order observations in the comments.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030003/mo-349186) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174790)

## Verification

Accepted by the official LeftToSolve checker at pin `5218b5290e6307a6eb6123c447b27d639775d9ac`. The [Lean statement](statement.lean) has SHA-256 `7f3f270937bc996f9c9f8dbb9983bb0fd497f030ecc654289d45cab59ff4caad`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-349186)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
