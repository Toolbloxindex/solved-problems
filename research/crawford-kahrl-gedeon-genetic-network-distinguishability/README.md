# Quantitative Resolution of the Crawford-Kahrl-Nerem-Cummins-Gedeon Conjecture on Expected Distinguishability under Vertex Duplication

**Author:** Tomás Correia (Independent Researcher, Delft, The Netherlands; ORCID `0009-0002-4052-0142`; `research@tomdco.com`)
**Target Conjecture:** Peter Crawford-Kahrl, Robert R. Nerem, Bree Cummins, and Tomas Gedeon, *Genetic networks encode secrets of their past*, *Journal of Theoretical Biology* **541** (2022), 111092 (`doi:10.1016/j.jtbi.2022.111092`, `arXiv:2107.12352v1`), **Conjecture 4.15** (Section 4.4, Equation (8), p. 9).
**Outcome:** Full Resolution (complete quantitative proof of Conjecture 4.15 across all eight graph models and every finite label alphabet $|L| = q \ge 2$, with explicit finite-$n$ threshold $n \ge 74$, explicit exponential convergence rates, stronger pointwise monotonicity for every vertex duplication, and exact rational counterexamples proving unbounded failure of fixed-probability Lemma B.1 under variable empirical label probabilities $p_G$).

## Overview of Results

Crawford-Kahrl, Nerem, Cummins, and Gedeon (2022) introduced *ancestral distinguishability* $\mathtt{D}(G)$ for edge-labeled biological networks evolving under vertex duplication and edge deletion, proved that $\mathtt{D}(D_d(G)) \le \mathtt{D}(G)$ (Corollary 4.12), and proposed negative distinguishability deviation $\mathtt{D}(G) - \langle \mathtt{D}(G) \rangle$ as a statistical signature of gene duplication. Conjecture 4.15 asserted that the fraction $|\mathcal{U}_n| / |\mathcal{G}_n|$ of $n$-vertex edge-labeled graphs whose expected distinguishability increases on average under a single vertex duplication approaches $1$ as $n \to \infty$.

We prove two complementary main theorems:

1. **Failure of Variable-$p_G$ Monotonicity and Unbounded Collapse (Theorem 1):** Unlike the fixed-probability setting of Lemma B.1 in Crawford-Kahrl et al., under graph-dependent empirical label probabilities $p_G$:
   - Duplicating a single vertex strictly decreases $\langle \mathtt{D} \rangle$ already on the four-vertex paw graph (both undirected and directed, $215/128 \to 209/125$, drop $-123/16000$) and on a three-vertex undirected looped graph ($7/4 \to 1093/625$, drop $-3/2500$).
   - Starting from perfectly balanced binary label frequencies $p_G = (1/2, 1/2)$ on $G = K_6 \sqcup K_{1, 45} \sqcup 30 K_2$, duplicating the star hub $h$ shifts $p_{D_h(G)} = (2/3, 1/3)$ and forces $\langle \mathtt{D}(G) \rangle \ge 84{,}115 / 16{,}384 > 2{,}636{,}516 / 531{,}441 \ge \langle \mathtt{D}(D_h(G)) \rangle$ (a strict change of at most $-0.172902$, i.e., a drop of at least $0.172902$).
   - Along the infinite balanced bipartite family $G_{2^r, r} = K_{2^r, r} \sqcup K_{1, r 2^r}$ ($p_G = (1/2, 1/2) \to p_{D_h(G)} = (2/3, 1/3)$, both undirected and directed), expected distinguishability suffers both an unbounded additive drop ($\to -\infty$) and multiplicative collapse ($\langle \mathtt{D}(D_h(G_{2^r, r})) \rangle / \langle \mathtt{D}(G_{2^r, r}) \rangle \to 0$) as $r \to \infty$.
2. **Quantitative Resolution across All Eight Graph Models (Theorem 2 & Corollary 1):** Across all eight graph models (labeled and unlabeled, undirected and directed, loopless and looped) and every finite label alphabet of size $q \ge 2$, combining pairwise edge-disjointness of external common out-neighbor pairs (Lemma 2), a vertex-deletion alteration inequality $\mathtt{D}(H) \ge |V_H| - |F(H)|$ (Lemma 3), Hoeffding concentration (Lemma 4), uniform collision-probability stability $\gamma(D_d(G)) \le 29/49 < 3/5$ for $n \ge 49$ (Lemma 5), a nine-step finite-$n$ threshold certification for $n \ge 74$ (Lemma 6), and a self-contained Burnside asymmetry bound $R_{\mathrm{aut}}(n, q) = 2 n^2 (q + 1)^{-(n - 2)/2}$ (Lemmas 7 and 8, Proposition 2), we prove for every $n \ge 74$:
   $$1 - \frac{|\mathcal{U}_n|}{|\mathcal{G}_n|} \le B_{\mathrm{lab}}(n, q), \qquad 1 - \frac{|\widetilde{\mathcal{U}}_n|}{|\widetilde{\mathcal{G}}_n|} \le B_{\mathrm{lab}}(n, q) + R_{\mathrm{aut}}(n, q),$$
   where every graph in the certified $1 - O(n^2 e^{-c_q n})$ subset satisfies the strictly stronger pointwise inequalities $\langle \mathtt{D}(D_d(G)) \rangle > n \ge \langle \mathtt{D}(G) \rangle$ and $\Delta(D_d(G)) < \Delta(G)$ for *every* vertex $d \in V$.

**Version:** 2.1 ([Zenodo `10.5281/zenodo.25327555`](https://doi.org/10.5281/zenodo.25327555); previous v2.0: `10.5281/zenodo.25066872`, v1.0: `10.5281/zenodo.25058802`; concept DOI `10.5281/zenodo.25058801`) · [Canonical research page](https://www.tomdco.com/research/crawford-kahrl-gedeon-genetic-network-distinguishability)

## Lean 4.33.1 Formal Verification (v2.0)

Version 2.0 integrates an end-to-end machine-checked Lean 4.33.1 formalization against Mathlib (`10,160` library LOC across 7 files plus `232` audit LOC = `10,392` total LOC, `0` `sorry`, `0` warnings under `-DwarningAsError=true`, `44/44` declarations strictly on `[propext, Classical.choice, Quot.sound]`, `95.37s` clean rebuild), formally verifying CKNCG Corollary 4.12 (`cor4_12_dupVertex_Dnum_le`), Theorem 1(a)-(c) (four-vertex paw and three-vertex looped decreases, balanced $K_6 \sqcup K_{1,45} \sqcup 30 K_2$ witness via algebraic partition-lattice Möbius inversion, and bipartite additive and multiplicative collapse), Lemmas 1-8 and Propositions 1-2 (pairwise edge-disjointness, vertex-deletion alteration, finite Bernoulli-MGF Hoeffding concentration, collision-probability stability, sharp $n \ge 74$ threshold, and Burnside slot-orbit asymmetry bound), Theorem 2 across all eight graph models and every alphabet $q \ge 2$, Corollary 1 pointwise deviation decrease, and all concrete non-vacuity controls.

- [Lean 4 verification (`10,160` LOC)](verify/lean4/) · [Statement check (55 lines)](verify/lean4/STATEMENT_CHECK.md) · [Lean 4 audit report](verify/lean4/VERIFICATION.md)
- Polished v2.1 PDF (16 pages, `amsart`, `687,497` bytes, SHA-256 `e36392eeeeac2160e0674fca42633821b0b0c63f4bc9c011a0397deedf5bf7a3`, placing the bold AI-assistance and verification disclosure prominently at the start of the Page 1 footnote) archived on [Zenodo `25327555`](https://doi.org/10.5281/zenodo.25327555).

## Repository Contents

- `paper.pdf`: Typeset v2.1 standalone preprint (`amsart`, 16 pages).
- `paper.tex`: Complete LaTeX source for v2.1.

- `verify/lean4/`: Complete Lean 4.33.1 formalization (`10,160` library LOC + `232` audit LOC), `STATEMENT_CHECK.md`, and `VERIFICATION.md`.
- `verify/verify_gedeon_distinguishability.py`: Self-contained exact-arithmetic Python verification suite (Python 3 standard library only).
- `VERIFICATION.md`: Complete log and summary of all exact computational certifications and manuscript hygiene checks.

## Reproducing the Verification

```bash
python3 verify/verify_gedeon_distinguishability.py
cd verify/lean4 && lake exe cache get && lake build && lake env lean -DwarningAsError=true scripts/audit_axioms.lean
```
