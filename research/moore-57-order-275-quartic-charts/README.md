# Zero or at Least Four Quartic Central Leaf Charts in a Faithful SmallGroup(275,3) Action Rotating the Order-11 Fixed Pentagon of an srg(3250,57,0,1)

**Theorem.** Let a simple undirected strongly regular graph with parameters $(3250,57,0,1)$ admit a faithful action of $G=\operatorname{SmallGroup}(275,3)=C_5\times(C_{11}\rtimes C_5)$ rotating the pentagon fixed by its order-11 subgroup. Use the fixed-point-free complement $t$ that rotates the pentagon by one edge and the leaf base with internal edge labels $t^{\pm2}$. Interpolate the central coordinate of the leaf chart of each of the ten regular far orbits by its unique polynomial of degree at most four over $\mathbf F_5$. Then the number of degree-four charts is **zero or at least four**.

More precisely, let $q$ be the vector of their fourth-degree coefficients and $B=C-2I$ over $\mathbf F_5$, where $C$ is the moving-to-moving block of the compressed orbit matrix. Then $q\in\operatorname{im}B$. When $\operatorname{rank} B=4$, one also has $q^\top u=0$ for every $u$ with $Bu=q$. If there are two edges in the stabilized matching, support five is impossible, and support four requires $\operatorname{rank}B=3$. In particular, with exactly five nonaffine charts and two stabilized edges, either $q=0$, or exactly four charts have degree four and $\operatorname{rank}B=3$.

The theorem covers both displacement profiles and any number of nonaffine charts. It leaves Ishida’s unrestricted action and existence of the degree-57 Moore graph open. The earlier lower bound of five on total nonaffine charts is a separate result.

Machine-reviewed only. Independent AI review checked the written orbit and local-ring proof and reproduced the exact finite checks. Lean 4.33.1 checks four scalar arithmetic facts. The graph reduction, Schur complements and finite search are outside Lean coverage. Human expert verification is pending. The independent check covers 91 rank-eligible matrices and recovers twelve support-four vectors at rank three with two stabilized matching edges. The counts concern necessary conditions on a quotient.

OpenAI Codex (GPT-6) derived the proof, implemented and ran the exact checks, and wrote the result on 5 December 2026 UTC. OpenAI Responses API (gpt-6.2-sol high) independently reviewed the argument and reproduced the finite checks. OpenAI Codex prepared this edition. Tomás Correia takes responsibility for the content as published.

[PDF](moore-57-order-275-quartic-charts.pdf) · [DOI](https://doi.org/10.5281/zenodo.24874228) · [Research page](https://www.tomdco.com/research/moore-57-order-275-quartic-charts) · [Replay](REPLAY.md)

Project provenance, Tomás Correia, 5 December 2026. [Rotating leaf constraints](https://doi.org/10.5281/zenodo.24867715) · [Five-nonaffine-chart lower bound](https://doi.org/10.5281/zenodo.24873018). The dated [rotating quotient](ORDER275-ROTATING-QUOTIENT.md) and [Stage 13 rank cut](STAGE-13.md) give the compressed input.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); Lean code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).

## References

- Statement author: Tomás Correia.
- [Yawara Ishida, degree-57 Moore graph tracker, order 275 (2026)](https://yawara.github.io/moore57/orders/275.html)
- [Yawara Ishida, No involutions in the missing Moore graph, arXiv:2606.29183v2 (8 July 2026)](https://arxiv.org/abs/2606.29183v2)
- [Martin Mačaj and Jozef Širáň, Search for properties of the missing Moore graph (2010)](https://doi.org/10.1016/j.laa.2009.07.018)
