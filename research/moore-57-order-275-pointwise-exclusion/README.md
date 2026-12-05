# No Faithful SmallGroup(275,3) Action on an srg(3250,57,0,1) Fixes the C11-Fixed Pentagon Pointwise

**Theorem.** Let $\Gamma$ be a simple undirected strongly regular graph with parameters $(3250,57,0,1)$, and let $G=Z\times(K\rtimes\langle t\rangle)\cong\operatorname{SmallGroup}(275,3)$, with $Z=C_5$, $K=C_{11}$ and $t$ of order five acting nontrivially on $K$. There is no faithful action of $G$ on $\Gamma$ that fixes the $K$-fixed pentagon pointwise. Thus a faithful action of this type would act on that pentagon by rotations with kernel $H=ZK$.

The rotating action and the existence of the degree-57 Moore graph remain open. The proof combines a written graph reduction with exact finite enumeration.

Machine-reviewed only. Independent AI review found no gap in the written argument and reproduced the finite step. Lean 4.33.1 checks conditional local deductions. The graph reduction and exhaustion are checked by written argument and exact computation. Human expert review is pending. The independent checker exhausted 159 canonical mixed blocks. None of the 146 blocks with a column sum of one or two completed. The other 13 completed and passed all six constraints.

OpenAI Codex (GPT-6 family) developed the proof, code and exposition on 5 December 2026 UTC. A separate OpenAI Responses API session (gpt-6.2-sol high) reviewed the argument and implemented an independent checker. OpenAI Codex prepared and verified this edition. Tomás Correia takes responsibility for the content as published.

[PDF](moore-57-order-275-pointwise-exclusion.pdf) · [DOI](https://doi.org/10.5281/zenodo.24866417) · [Research page](https://www.tomdco.com/research/moore-57-order-275-pointwise-exclusion) · [Replay](REPLAY.md)

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); Lean code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).

## References

- Yawara Ishida, order-275 tracker and problem context. Tomás Correia, statement author for this result.
- [Yawara Ishida, Moore (57, 2) tracker, order 275 (2026)](https://yawara.github.io/moore57/orders/275.html)
- [Yawara Ishida, No involutions in the missing Moore graph, arXiv:2606.29183v2 (8 July 2026), Lemma 2.2](https://arxiv.org/abs/2606.29183v2)
- [Martin Mačaj and Jozef Širáň, Search for properties of the missing Moore graph (2010), Lemma 5, Proposition 8 and §10](https://doi.org/10.1016/j.laa.2009.07.018)
- [Cristina Dalfó, A survey on the missing Moore graph (2019), Proposition 5.3](https://doi.org/10.1016/j.laa.2018.12.035)
