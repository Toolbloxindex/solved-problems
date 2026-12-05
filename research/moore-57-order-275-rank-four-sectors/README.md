# Rank-Four Rotating SmallGroup(275,3) Actions on the Degree-57 Moore Graph Force Mixed Rows into im(C−2I) and Restrict Chart Degrees When Quartics Are Absent

**Theorem.** Let a simple undirected strongly regular graph with parameters $(3250,57,0,1)$ admit a faithful action of $G=\operatorname{SmallGroup}(275,3)=C_5\times(C_{11}\rtimes C_5)$ rotating the pentagon fixed by the order-11 subgroup $K$. Write $z$ for a generator of the central $C_5$. Choose the fixed-point-free complement $t$ that advances the pentagon by one edge, and the leaf base for which the leaf edges have labels $t^{\pm2}$. Let $B=C-2I$ over $\mathbf F_5$, with $C$ the compressed moving block and $V$ the mixed block. Assume $\operatorname{rank} B=4$.

1. Every row of $V$, regarded as a column, belongs to $\operatorname{im}B$. One of the eight compressed rank-four matrices left by the matched-row cap is impossible, irrespective of the degrees of the leaf charts.
2. If all ten central leaf charts have degree at most three, either exactly **five** are nonaffine and all five are quadratic, or **at least eight** are nonaffine and at least six are cubic. In the five-quadratic case, one stabilized matching edge requires the displacement-85 profile. With two matching edges, the new inverse-form test leaves precisely the two endpoints of one matching edge as candidates for the displacement-85 class, with the edge determined by the matrix and the squared quadratic coefficients. The displacement-125 profile passes this test in the two-edge case.

These are necessary conditions. Rank three, the remaining rank-four patterns, the unrestricted action and the existence of the degree-57 Moore graph remain open.

Machine-reviewed only. Independent AI review checked the written graph reduction and exact enumeration. Lean 4.33.1 checks scalar identities and the literal residue witness. The graph-to-ledger and cyclotomic arguments and the general enumeration are outside Lean coverage. Human expert verification is pending. The independent enumeration reproduced 617 transcript lines from 134 matrices. A separate join checked 4,800 five-quadratic placements.

OpenAI Codex (GPT-6) derived the proof, implemented the exact tests and wrote the result on 5 December 2026 UTC. A separate OpenAI Codex (GPT-6) session independently reviewed it and wrote a third checker. OpenAI Codex prepared this edition. Tomás Correia takes responsibility for the content as published.

[PDF](moore-57-order-275-rank-four-sectors.pdf) · [DOI](https://doi.org/10.5281/zenodo.24876052) · [Research page](https://www.tomdco.com/research/moore-57-order-275-rank-four-sectors) · [Replay](REPLAY.md)

Project provenance, Tomás Correia, 5 December 2026. [Five-nonaffine-chart lower bound](https://doi.org/10.5281/zenodo.24873018) · [Earlier quartic support restriction](https://doi.org/10.5281/zenodo.24874228) · [Matched-row cap](https://doi.org/10.5281/zenodo.24875103). The dated [rotating quotient](ORDER275-ROTATING-QUOTIENT.md), [leaf coordinates](ORDER275-LEAF-ANCHORS.md) and [Stage 13 rank cut](STAGE-13.md) give the compressed input.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); Lean code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).

## References

- Statement author: Tomás Correia.
- [Yawara Ishida, degree-57 Moore graph tracker, order 275 (2026)](https://yawara.github.io/moore57/orders/275.html)
- [Yawara Ishida, No involutions in the missing Moore graph, arXiv:2606.29183v2 (8 July 2026)](https://arxiv.org/abs/2606.29183v2)
- [Martin Mačaj and Jozef Širáň, Search for properties of the missing Moore graph (2010)](https://doi.org/10.1016/j.laa.2009.07.018)
