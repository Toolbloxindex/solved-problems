# A Rank-Three Cubic Coefficient Congruence and Leaf-Degree Bounds for Rotating SmallGroup(275,3) Actions on the Degree-57 Moore Graph

**Theorem.** Let a simple undirected strongly regular graph with parameters $(3250,57,0,1)$ admit a faithful action of $G=\operatorname{SmallGroup}(275,3)=C_5\times(C_{11}\rtimes C_5)$ rotating the pentagon fixed by its order-11 subgroup. Choose the fixed-point-free complement $t$ that advances the pentagon by one edge, and use the leaf base for which the leaf edges have labels $t^{\pm2}$. Let $B=C-2I$ over $\mathbf F_5$, with $C$ the compressed moving block. For $i\in\mathbf F_5^*$ let $v_i$ be the transpose of the stabilized mixed row indexed by the class $tz^i$, where $z$ generates the central $C_5$.

Suppose all ten central leaf charts have degree at most three. If $B$ has rank three, their vector $a$ of cubic coefficients satisfies

$$
 a-\sum_{i\ne0} i v_i\ \in\ \operatorname{im}B.
$$

In particular, at rank three with two stabilized matching edges, at least eight charts are nonaffine and at least four are cubic. If exactly four are cubic, the other six are quadratic. At every eligible rank and matching size, the number of nonaffine charts is either five or at least eight. With a nonempty stabilized matching and exactly five nonaffine charts, all five are quadratic. With two matching edges, the exactly-five case has rank four even without a degree assumption, by the prior exclusion of quartic support one through five.

These are necessary conditions. Coherent lifts, the unrestricted order-275 action and the existence of the degree-57 Moore graph remain open.

Machine-reviewed only. Independent AI review checked the written graph-to-ledger reduction, the cyclotomic Schur argument and the exact enumeration. Lean 4.33.1 checks four scalar facts. Human expert verification is pending. Two exact implementations agreed on 2,126 transcript lines. A third checker confirmed all 2,013 nonzero degree and profile cells and the rejection of 160 indexed cubic vectors.

OpenAI Codex (GPT-6) derived the proof, implemented the exact tests and wrote the result on 5 December 2026 UTC. A separate OpenAI Codex (GPT-6) session independently reviewed it and wrote a third checker. OpenAI Codex prepared this edition. Tomás Correia takes responsibility for the content as published.

[PDF](moore-57-order-275-rank-three-cubic-coset.pdf) · [DOI](https://doi.org/10.5281/zenodo.24876602) · [Research page](https://www.tomdco.com/research/moore-57-order-275-rank-three-cubic-coset) · [Replay](REPLAY.md)

Project provenance, Tomás Correia, 5 December 2026. [Five-nonaffine-chart lower bound](https://doi.org/10.5281/zenodo.24873018) · [Quartic support restriction](https://doi.org/10.5281/zenodo.24874228) · [Matched-row cap](https://doi.org/10.5281/zenodo.24875103) · [Rank-four sectors and degree bounds](https://doi.org/10.5281/zenodo.24876052). The dated [rotating quotient](ORDER275-ROTATING-QUOTIENT.md), [leaf coordinates](ORDER275-LEAF-ANCHORS.md) and [Stage 13 rank cut](STAGE-13.md) give the compressed input.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); Lean code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).

## References

- Statement author: Tomás Correia.
- [Yawara Ishida, degree-57 Moore graph tracker, order 275 (2026)](https://yawara.github.io/moore57/orders/275.html)
- [Yawara Ishida, No involutions in the missing Moore graph, arXiv:2606.29183v2 (8 July 2026)](https://arxiv.org/abs/2606.29183v2)
- [Martin Mačaj and Jozef Širáň, Search for properties of the missing Moore graph (2010)](https://doi.org/10.1016/j.laa.2009.07.018)
