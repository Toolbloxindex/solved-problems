# Exactly Four Nonaffine Central Leaf Charts Force an Empty Stabilized Matching in a Faithful SmallGroup(275,3) Action on an srg(3250,57,0,1) Rotating the C11-Fixed Pentagon

**Theorem.** Let a simple undirected strongly regular graph with parameters $(3250,57,0,1)$ admit a faithful action of $G=C_5\times(C_{11}\rtimes C_5)=\operatorname{SmallGroup}(275,3)$ rotating the pentagon fixed by its order-11 subgroup. Use the [rotating quotient](ORDER275-ROTATING-QUOTIENT.md) and [central leaf charts](ORDER275-NONAFFINE-CHARTS.md). If exactly four of the ten regular far orbits have nonaffine central leaf charts, then the stabilized matching $X$ is empty. In particular, using the project's [earlier four-chart bound](https://doi.org/10.5281/zenodo.24868573), a nonempty $X$ requires at least five nonaffine central leaf charts. The case of exactly four with $X=0$, the group-action problem, and the existence of the graph remain unresolved.

The four-chart case with an empty matching, the unrestricted rotating action, and the existence of the degree-57 Moore graph remain open.

Machine-reviewed only. Independent AI review checked the written reduction and reproduced the exact finite checks. Lean 4.33.1 checks four finite arithmetic facts. Human expert review and an end-to-end Lean proof are pending. The two-edge case leaves 32 placements before the final balance test. Both the one-edge and two-edge cases leave zero after all tests.

OpenAI gpt-6.2-sol high via the Responses API produced the derivation, search code, checks and write-up on 5 December 2026 UTC. A separate session of the same model independently reviewed the argument and reproduced the finite checks. OpenAI Codex prepared this edition. Tomás Correia takes responsibility for the content as published.

[PDF](moore-57-order-275-four-chart-matching.pdf) · [DOI](https://doi.org/10.5281/zenodo.24869909) · [Research page](https://www.tomdco.com/research/moore-57-order-275-four-chart-matching) · [Replay](REPLAY.md)

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); Lean code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).

## References

- Statement author: Tomás Correia.
- [Yawara Ishida, Moore (57, 2) tracker, order 275 (2026)](https://yawara.github.io/moore57/orders/275.html)
- [Yawara Ishida, No involutions in the missing Moore graph, arXiv:2606.29183v2 (8 July 2026)](https://arxiv.org/abs/2606.29183v2)
- [Martin Mačaj and Jozef Širáň, Search for properties of the missing Moore graph (2010)](https://doi.org/10.1016/j.laa.2009.07.018)
- [Tomás Correia, Four-chart lower bound (5 December 2026, project provenance)](https://doi.org/10.5281/zenodo.24868573)
