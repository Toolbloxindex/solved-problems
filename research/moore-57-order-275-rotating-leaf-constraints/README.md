# Rotating SmallGroup(275,3) Actions on an srg(3250,57,0,1) Have Leaf Pair Conjugate to t^±2 and Exclude Equal Anchors with Affine Central Charts

**Theorem.** Let $\Gamma$ be a simple undirected $\mathrm{srg}(3250,57,0,1)$ with a faithful action of $G=Z\times(K\rtimes C_5)=\operatorname{SmallGroup}(275,3)$, where $Z=\langle z\rangle=C_5$, $K=C_{11}$, and the action rotates the $K$-fixed pentagon $F$. Write $H=ZK$, use additive coordinates $\mathbf F_{11}\times\mathbf F_5$ on $H$, and take the order-five fixed-point-free complement representative $t$ which moves $F$ by one edge. Conjugation by $t$ on $K$ is multiplication by $\mu$ of order five. Use the stabilized far $H$-rows $U_i$ ($i\in\mathbf F_5^*$) and the ten regular far $G$-orbits of the [rotating quotient reduction](ORDER275-ROTATING-QUOTIENT.md).

1. With a suitable base leaf $y_0$, the two neighbors of $y_0$ in the leaf $G$-orbit are $t^{\pm2}y_0$. Thus the leaf inverse pair belongs to the fixed-point-free complement class (and its inverse), not to a class that fixes a pentagon. In particular the Stage 10 leaf parameter $h$ is zero, in **both** displacement profiles.
2. Choose leaf charts based at $y_s=t^s y_0$ and a representative $x_i\in U_i$ fixed by $tz^i$. Let $(k_i,c_i)$ be the coordinate of the unique neighbor of $x_i$ in the leaf chart at $s=0$. In each regular far orbit $b$, choose a representative $w_b$, and write $f_b(s)=(\kappa_b(s),c_b(s))$ for the coordinate of its neighbor in leaf chart $s$. **It is impossible that the four $k_i$ are all equal and all ten functions $c_b\colon\mathbf F_5\to\mathbf F_5$ are affine.** Equality of the four $k_i$ includes the all-zero case. Affineness is in the cyclic order of the pentagon, i.e. $c_b(s)=a_b s+d_b$ for some $a_b,d_b\in\mathbf F_5$.

Both displacement profiles, the unrestricted rotating action, and the existence of the degree-57 Moore graph remain open.

Machine-reviewed only. Lean 4.33.1 checks the conditional modular sum. The graph reduction and exhaustive finite tests were checked by written argument and exact computation, with independent AI review. Human expert review is pending. The compressed search yields 54 mixed blocks. Zero common anchors fail in all 78 reduced residue cases. Nonzero common anchors fail the corrected moment and slope tests.

OpenAI Responses API (gpt-6.2-sol high) derived the result, wrote code and exposition, and ran exact checks on 5 December 2026 UTC. A separate OpenAI Codex (GPT-6) session independently reviewed the proof, corrected the nonzero-anchor argument, and reproduced the finite tests. OpenAI Codex prepared this edition. Tomás Correia takes responsibility for the content as published.

[PDF](moore-57-order-275-rotating-leaf-constraints.pdf) · [DOI](https://doi.org/10.5281/zenodo.24867715) · [Research page](https://www.tomdco.com/research/moore-57-order-275-rotating-leaf-constraints) · [Replay](REPLAY.md)

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); Lean code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).

## References

- Statement author: Tomás Correia.
- [Yawara Ishida, Moore (57, 2) tracker, order 275 (2026)](https://yawara.github.io/moore57/orders/275.html)
- [Yawara Ishida, No involutions in the missing Moore graph, arXiv:2606.29183v2 (8 July 2026)](https://arxiv.org/abs/2606.29183v2)
- [Martin Mačaj and Jozef Širáň, Search for properties of the missing Moore graph (2010)](https://doi.org/10.1016/j.laa.2009.07.018)
- [Tomás Correia, Pointwise order-275 exclusion (5 December 2026, project provenance)](https://doi.org/10.5281/zenodo.24866417)
