# Disproof of the Cranston-West MED decomposition conjecture for cubic graphs

A MED decomposition of a 3-regular graph $G$ partitions $E(G)$ into a matching $G_1$, a union $G_2$ of vertex-disjoint even cycles, and a subgraph $G_3$ of pairwise vertex-disjoint 6-vertex double-stars whose combined leaf set is independent in $G$ (Cranston and West, *SIAM J. Discrete Math.* **23**(2), 2009, Definition 4). Conjecture 9 of Cranston and West asserted that every 2-connected graph with maximum degree 3 admits a MED decomposition. This formalization disproves Conjecture 9 even for 3-connected simple 3-regular graphs, constructing counterexamples of every even order $n \ge 22$, certifying the explicit 22-vertex counterexample $G_{22}$, proving the exact triangle-covering dichotomy, classifying all $1{,}024$ partial truncations of the Petersen graph, and establishing an infinite family of truncated Isaacs flower snarks.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25062409](https://doi.org/10.5281/zenodo.25062409) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/cranston-west-med-decomposition-cubic-graphs/verify/lean4) · [MIT license](LICENSE)

## Statements

Using Mathlib's `SimpleGraph`, [Challenge.lean](Challenge.lean) defines cubicity (`IsCubic`), 3-connectivity (`Is3Connected`), proper 3-edge-colorability (`HasProper3EdgeColoring`), triangle-covering (`IsTriangleCovering`), MED decomposition (`HasMED`), partial truncation (`partialTrunc`), the Petersen graph (`petGraph`), and the explicit 22-vertex counterexample (`G22`).

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `cranston_west_theorem1_triangle_covering_dichotomy` | Every triangle-covering simple cubic graph $G$ satisfies `HasMED G ↔ HasProper3EdgeColoring G`. |
| `cranston_west_g22_counterexample` | `G22` on `Fin 22` is cubic, 3-connected, triangle-covering, and satisfies `¬ HasMED G22`. |
| `cranston_west_theorem4_pet_partial_truncations` | For every $S \subseteq V(\mathrm{Pet})$, `HasMED (partialTrunc petGraph S) ↔ ¬ petGraph.IsVertexCover S`, with exactly 76 subsets failing MED and 948 admitting MED. |
| `cranston_west_theorem2_all_even_counterexamples` | For every even $n \ge 22$, there exists a 3-connected simple cubic triangle-covering graph on `Fin n` with `¬ HasMED G`. |
| `cranston_west_theorem5_isaacs_min_and_full` | For every odd $k \ge 5$, there exist 3-connected simple cubic graphs on `Fin (8 * k + 2)` and `Fin (12 * k)` admitting no MED decomposition. |

[Basic.lean](CranstonWestMED/Basic.lean) defines MED decompositions and isomorphism invariance. [TriangleExclusion.lean](CranstonWestMED/TriangleExclusion.lean) proves Lemma 1 and Theorem 1. [Truncation.lean](CranstonWestMED/Truncation.lean) proves Proposition 1, partial-truncation properties (Lemma 2), off-center lifting (Lemma 3), and disjoint triangles (Lemma 4(b)). [PetersenAndMinimal.lean](CranstonWestMED/PetersenAndMinimal.lean) proves `G22`, Theorem 4, and Theorem 2. [IsaacsSnarks.lean](CranstonWestMED/IsaacsSnarks.lean) proves Lemma 6 and Theorem 5. [NonVacuity.lean](CranstonWestMED/NonVacuity.lean) certifies non-vacuity controls (`petGraph`, `Tr(K_4)`, Example 10).

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With the dependencies available, run

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=2 lake build Challenge Solution
lake comparator --config=comparator-cranston-west-med-cubic-graphs.json --inadvisably-no-sandbox
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the five proofs open for comparison. [Solution.lean](Solution.lean) imports the complete [CranstonWestMED](CranstonWestMED.lean) library and prints the axiom dependencies of each proof. The [Comparator configuration](comparator-cranston-west-med-cubic-graphs.json) permits only `propext`, `Classical.choice`, and `Quot.sound`.
