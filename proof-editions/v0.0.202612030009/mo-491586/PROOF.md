# A Silver-type lemma

For a singular cardinal of uncountable cofinality and a regular cardinal below it, a stationary set of the stated successor-cardinal bounds implies the corresponding bound at the singular cardinal.

## Proof

Let $\mu$ be singular of uncountable cofinality and let $\delta<\mu$ be regular. Assume the cardinals below $\mu$ where the cofinality bound holds are stationary. If $\delta\leq\operatorname{cf}(\mu)$, every subset of size less than $\delta$ is bounded in $\mu$. A union of local cofinal families gives the required bound. Otherwise use a cofinal ladder through $\mu$ and code the small subsets by their intersections with ladder intervals. The stationary local bounds give a sparse family of codes: the club and pressing-down steps control the number of different prefixes before each stage. Taking envelopes and collecting the resulting extensions gives a family of at most $\mu^+$ small subsets cofinal under inclusion.

The official LeftToSolve checker verified the [complete Lean proof](https://github.com/Toolbloxindex/solved-problems/tree/v0.0.202612030009/results/mo-491586) at revision `5c9306217bb1098bfa83cf9af575cf7b779c7899`. Found with AI assistance and verified in Lean 4. [Source problem](https://mathoverflow.net/questions/491586).
