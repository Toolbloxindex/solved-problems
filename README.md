# A Configuration LP Integrality Gap of 13/4 for the Santa Claus Problem

Whenever a positive threshold $T > 0$ is feasible for the Configuration Linear Program (CLP) of the restricted max-min fair allocation (Santa Claus) problem on finite player and item sets with nonnegative item values, there exist pairwise disjoint desired item subsets $A_p \subseteq R_p$ with $v(A_p) \ge \frac{4}{13} T$ for every player $p$. This proves that the CLP integrality gap is at most $13/4 = 3.25$, improving the $17/5 = 3.4$ upper bound of Boehmer and Huang by $3/20 = 0.15$.

The three exported statements cover Theorem 1, Proposition 7.1, and the 4-player gap-2 witness of the v2.0 preprint. All topological and homological prerequisites (augmented real simplicial homology, topological transversal criterion, Meshulam's edge inequality, and the weighted Hodge-Laplacian incidence bound) are proved from scratch inside [`SantaClaus134`](SantaClaus134.lean). The result is existential and yields neither a polynomial-time approximation algorithm nor a gap lower bound above $2$.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25384559](https://doi.org/10.5281/zenodo.25384559) · [Original Lean 4.37.0-rc1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/santa-claus-clp-gap-13-4/verify/lean4) · [MIT license](LICENSE)

## Statements

For finite sets of players $P$ and items $R$, nonnegative item values $v : R \to \mathbb{R}_{\ge 0}$, and desired subsets $R_p \subseteq R$, a threshold $T > 0$ is CLP-feasible (`CLPFeasible R_p v T`) if there exist nonnegative weights $x_{pC}$ on configurations $C \subseteq R_p$ with $v(C) \ge T$ such that every player has total configuration weight at least $1$ and every item has total configuration weight at most $1$. An integral allocation of value $\tau$ (`HasIntegralAllocation R_p v τ`) consists of pairwise disjoint subsets $A_p \subseteq R_p$ with $v(A_p) \ge \tau$ for every $p \in P$.

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `santa_claus_clp_gap_13_4` | For any finite $P, R$, nonnegative $v$, desired sets $R_p$, and $T > 0$, `CLPFeasible R_p v T` implies `HasIntegralAllocation R_p v ((4 / 13) * T)`. |
| `santa_claus_six_row_lp_optimal` | Every nonnegative feasible solution $(a,b,c,u,d,x)$ of the six-row factor-revealing LP satisfies $x \ge 1/4$, with all six constraints tight at $(9/8, 17/16, 1, 1/2, 3/8, 1/4)$, giving gap $3 + 1/4 = 13/4$ and improvement $17/5 - 13/4 = 3/20$. |
| `santa_claus_gap2_witness` | There exists a 4-player, 6-item nonnegative instance that is CLP-feasible at $T = 2$, admits an integral allocation of value $1$, and admits no integral allocation of value strictly above $1$. |

Inside the library, [`Topology.lean`](SantaClaus134/Topology.lean) builds real augmented simplicial homology, the topological transversal criterion, Meshulam's edge inequality, and the weighted Hodge-Laplacian incidence bound; [`Phases.lean`](SantaClaus134/Phases.lean) and [`ProductLemma.lean`](SantaClaus134/ProductLemma.lean) prove the discounted three-phase stopping lemmas, the Cartesian Product Lemma, and the residual value bound; [`TheoremMain.lean`](SantaClaus134/TheoremMain.lean) completes the unified six-case configuration pricing argument; and [`FarkasLP.lean`](SantaClaus134/FarkasLP.lean) certifies the Farkas dual and gap-2 witness.

## Local verification

The project pins Lean `v4.37.0-rc1` and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With dependencies available, run:

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=1 nice -n 12 lake build Challenge Solution
```

[`Challenge.lean`](Challenge.lean) imports only Mathlib and states the three theorems with `by sorry` placeholders for comparison. [`Solution.lean`](Solution.lean) imports [`SantaClaus134`](SantaClaus134.lean), proves all three statements without `sorry`, and prints the axiom dependencies of each theorem. The [Comparator configuration](comparator-santa-claus-13-4.json) permits only `propext`, `Classical.choice`, and `Quot.sound`.
