# Three Doubles per Matched Row, Quartic Support Zero or at Least Six with Two Edges, and Ranks Three and Four at Supports Four and Five with One Edge in the Rotating SmallGroup(275,3) Action on the Degree-57 Moore Graph

**Theorem.** Let a simple undirected strongly regular graph with parameters $(3250,57,0,1)$ admit a faithful action of $G=\operatorname{SmallGroup}(275,3)=C_5\times(C_{11}\rtimes C_5)$ rotating the pentagon fixed by the order-11 subgroup $K$. Write $H=K\times Z$ with $Z=C_5$. Choose the fixed-point-free complement $t$ that advances the pentagon by one edge, and use the leaf base with internal labels $t^{\pm2}$.

1. In each **matched** stabilized row of the compressed orbit matrix, the mixed entries $V_{ib}$ into one $H$-phase of a regular far orbit are at most two. The row has exactly three entries equal to two, three equal to one, and four equal to zero. The three pairs of labels in the double columns have absolute central differences $0,1,2$ in some order.
2. Write $q$ for the ten-vector of quartic coefficients of the central leaf charts in these coordinates and $B=C-2I$ over $\mathbf F_5$, with $C$ the compressed moving block. If the stabilized matching has **two edges**, either $q=0$ or $q$ has support **at least six**. If the matching has **one edge**, support four requires $\operatorname{rank} B=3$ and support five requires $\operatorname{rank} B=4$.

In particular, exactly five nonaffine charts with two stabilized matching edges would all have degree at most three. The conclusions apply to both displacement profiles and every multiplier of $t$ on $K$. The unrestricted action and the degree-57 Moore graph remain open. [Ishida's order-275 tracker](https://yawara.github.io/moore57/orders/275.html) · [Earlier quartic restriction](https://doi.org/10.5281/zenodo.24874228)

These necessary conditions cover both displacement profiles and every multiplier of the complement on the order-11 subgroup. The unrestricted action and existence of the degree-57 Moore graph remain open.

Machine-reviewed only. Independent AI review checked the written reduction and the finite enumeration. Lean 4.33.1 checks the difference-bin lemma and support tests on 19 literal bases. The graph reduction, exhaustive ledger generation and correspondence with the Lean input are outside Lean coverage. Human expert verification is pending. The independent check covers 91 rank-eligible matrices. The cap leaves ten one-edge matrices and nine two-edge matrices.

OpenAI Codex (GPT-6) derived the proof, implemented the exact checks and wrote the result on 5 December 2026 UTC. A separate OpenAI Codex session independently reviewed the proof and replayed the finite checks. OpenAI Codex prepared this edition. Tomás Correia takes responsibility for the content as published.

[PDF](moore-57-order-275-matched-rows.pdf) · [DOI](https://doi.org/10.5281/zenodo.24875103) · [Research page](https://www.tomdco.com/research/moore-57-order-275-matched-rows) · [Replay](REPLAY.md)

Project provenance, Tomás Correia, 5 December 2026. [Rotating leaf constraints](https://doi.org/10.5281/zenodo.24867715) · [Five-nonaffine-chart lower bound](https://doi.org/10.5281/zenodo.24873018) · [Earlier quartic support restriction](https://doi.org/10.5281/zenodo.24874228). The dated [rotating quotient](ORDER275-ROTATING-QUOTIENT.md) and [Stage 13 rank cut](STAGE-13.md) give the compressed input.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); Lean code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).

## References

- Statement author: Tomás Correia.
- [Yawara Ishida, degree-57 Moore graph tracker, order 275 (2026)](https://yawara.github.io/moore57/orders/275.html)
- [Yawara Ishida, No involutions in the missing Moore graph, arXiv:2606.29183v2 (8 July 2026)](https://arxiv.org/abs/2606.29183v2)
- [Martin Mačaj and Jozef Širáň, Search for properties of the missing Moore graph (2010)](https://doi.org/10.1016/j.laa.2009.07.018)
