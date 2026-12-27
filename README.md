# Extremal von Neumann and Renyi entropies of graphs: resolution of conjectures of Dairyko et al.

This Lean 4.37.0-rc1 formalization proves the core theorems resolving Conjectures 1.2, 1.3, and 3.3 and Proposition 4.1 of M. Dairyko, L. Hogben, J. C.-H. Lin, J. Lockhart, D. Roberson, S. Severini, and M. Young (*Linear Algebra Appl.* 521, 2017, 240-253; `arXiv:1609.00420`) for the trace-normalized combinatorial Laplacian density matrix $\rho(G) = L(G)/(2m)$.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25074860](https://doi.org/10.5281/zenodo.25074860) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/dairyko-hogben-lin-graph-entropies/verify/lean4) · [MIT license](LICENSE)

## Statements

For a simple graph $G$ on `Fin n` with combinatorial Laplacian eigenvalues $\mu_0 \ge \dots \ge \mu_{n-1} = 0$ and density eigenvalues $p_i = \mu_i / (2m)$, [Challenge.lean](Challenge.lean) defines `graphVNEntropy`, `graphRenyiEntropy`, `graphMinEntropy`, `starGraph`, `pathGraph`, `pineappleGraph`, `spanningTreeCount`, `addEdgeGraph`, `regEffRes`, and `k23Graph`.

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `main_conjecture1_3_trees` | For every tree $T$ on $n \ge 3$ vertices, $H_\alpha(K_{1,n-1}) \le H_\alpha(T) \le H_\alpha(P_n)$ with equality iff isomorphic, across all real $\alpha \in (0, 2]$ (including $\alpha = 1$), all integer $k \ge 2$, and $\alpha = \infty$. |
| `main_conjecture3_3_ge_two_and_inf` | For every connected graph $G$ on $n \ge 3$ vertices, $H_\alpha(K_{1,n-1}) \le H_\alpha(G)$ for all $\alpha \ge 2$ and at $\alpha = \infty$, with equality iff $G \cong K_{1,n-1}$. |
| `main_conjecture3_3_kirchhoff_and_sparse` | For every $\alpha > 0$, any connected graph with spanning-tree count $\tau(G) \ge (m/(n-1))^{n-1}$ satisfies $H_\alpha(K_{1,n-1}) \le H_\alpha(G)$ with equality iff $G \cong K_{1,n-1}$, unconditionally covering all unicyclic ($n \ge 3$) and bicyclic ($n \ge 4$) connected graphs. |
| `main_conjecture3_3_disproof_open_unit_interval` | For every $\alpha \in (0, 1)$, some connected pineapple graph $\mathrm{Pin}(k, r)$ satisfies $H_\alpha(\mathrm{Pin}(k, r)) < H_\alpha(K_{1,k+r-1})$, with explicit $n = 13$ witnesses $\mathrm{Pin}(6, 7)$, $\mathrm{Pin}(5, 8)$, and $\mathrm{Pin}(7, 6)$ near $0^+$. |
| `main_rank_one_stieltjes_and_prop4_1` | Exact rank-one Stieltjes edge-addition formulas across $(0, 1)$, $\alpha = 1$ (nonnegative Holevo deficit), and $(1, 2)$, plus Dairyko et al. Proposition 4.1: $S(K_{2,3} + e) < S(K_{2,3})$. |

## Scope

All five theorems are proved from first principles using only `[propext, Classical.choice, Quot.sound]`. Non-integer $\alpha \in (2, \infty)$ for trees, and general connected or arbitrary-$n$ threshold graphs outside the Kirchhoff threshold on $[1, 2)$, remain outside the claimed scope.

## Verification

```bash
lake build Challenge Solution
lake comparator --config=comparator-dairyko-hogben-lin-graph-entropies.json
```
