# Quantitative resolution of the Crawford-Kahrl-Nerem-Cummins-Gedeon Conjecture 4.15

Crawford-Kahrl, Nerem, Cummins, and Gedeon (*J. Theor. Biol.* 541, 2022, 111092, Conjecture 4.15) conjectured that the fraction $|\mathcal{U}_n|/|\mathcal{G}_n|$ of $n$-vertex edge-labeled graphs whose expected ancestral distinguishability increases on average after a single vertex duplication tends to $1$ as $n \to \infty$. Across all eight graph models (labeled and unlabeled, undirected and directed, loopless and looped) and every finite label alphabet of size $q \ge 2$, this development proves both:

1. **Quantitative resolution (Theorem 2 & Corollary 1):** For every $n \ge 74$,
   $$1 - \frac{|\mathcal{U}_n|}{|\mathcal{G}_n|} \le B_{\mathrm{lab}}(n, q), \qquad 1 - \frac{|\widetilde{\mathcal{U}}_n|}{|\widetilde{\mathcal{G}}_n|} \le B_{\mathrm{lab}}(n, q) + R_{\mathrm{aut}}(n, q),$$
   both tending to $1$ as $n \to \infty$, with strict pointwise deviation decrease $\Delta(D_d(G)) < \Delta(G)$ for every $G \in \mathcal{U}_n^{\mathrm{pt}}$ and every $d \in V$.
2. **Failure of variable-$p_G$ monotonicity (Theorem 1):** Exact rational decreases on 4-vertex paw ($215/128 \to 209/125$) and 3-vertex looped ($7/4 \to 1093/625$) graphs, a balanced 112-vertex witness ($84115/16384 > 2636516/531441$), and an infinite bipartite family with unbounded additive drop ($\to -\infty$) and multiplicative collapse ($\to 0$).

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25327555](https://doi.org/10.5281/zenodo.25327555) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/crawford-kahrl-gedeon-genetic-network-distinguishability/verify/lean4) · [MIT license](LICENSE)

## Statements

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `crawford_kahrl_gedeon_cor4_12` | CKNCG Corollary 4.12: $D(D_d(G)) \le D(G)$ for all models, orders, alphabets, and vertices. |
| `crawford_kahrl_gedeon_theorem1_counterexamples` | Theorem 1(a)-(c): exact paw and 3-vertex looped decreases, balanced 112-vertex witness, and infinite bipartite additive and multiplicative collapse. |
| `crawford_kahrl_gedeon_theorem2_conjecture_4_15` | Theorem 2: explicit $n \ge 74$ labeled and unlabeled tail bounds and $\lim_{n \to \infty} |\mathcal{U}_n|/|\mathcal{G}_n| = 1$ across all 8 models and every $q \ge 2$. |
| `crawford_kahrl_gedeon_cor1_deviation_decrease` | Corollary 1: pointwise deviation decrease $\Delta(D_d(G)) < \Delta(G)$ for every $G \in \mathcal{U}_n^{\mathrm{pt}}$ and every $d$. |
| `crawford_kahrl_gedeon_nonvacuity_controls` | Concrete non-vacuity checks: CKNCG Fig. 1, exact $n = 2, 3$ censuses ($0/3$ and $12/27$), and sharpness of $n = 74, q = 2$. |

The proof in [CrawfordKahrlGedeon](CrawfordKahrlGedeon.lean) combines the unified graph models and $S_n$-invariance ([Basic.lean](CrawfordKahrlGedeon/Basic.lean)), pairwise edge-disjointness and vertex-deletion alteration ([DisjointnessAndAlteration.lean](CrawfordKahrlGedeon/DisjointnessAndAlteration.lean)), finite Bernoulli-MGF Hoeffding concentration and sharp $n \ge 74$ threshold ([Concentration.lean](CrawfordKahrlGedeon/Concentration.lean)), exact counterexamples and partition-lattice Mobius inversion ([Counterexamples.lean](CrawfordKahrlGedeon/Counterexamples.lean)), Burnside transfer and slot-orbit deficit ([BurnsideAsymmetry.lean](CrawfordKahrlGedeon/BurnsideAsymmetry.lean)), and concrete non-vacuity controls ([NonVacuity.lean](CrawfordKahrlGedeon/NonVacuity.lean)).

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With dependencies available, run:

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=2 lake build Challenge Solution
lake comparator --config=comparator-crawford-kahrl-gedeon-networks.json --inadvisably-no-sandbox
```

[Challenge.lean](Challenge.lean) imports only Mathlib and defines the literal edge-labeled graph ensembles and distinguishability operators. [Solution.lean](Solution.lean) proves all five theorems via `CrawfordKahrlGedeon` and prints their axiom dependencies, strictly within `propext`, `Classical.choice`, and `Quot.sound`.
