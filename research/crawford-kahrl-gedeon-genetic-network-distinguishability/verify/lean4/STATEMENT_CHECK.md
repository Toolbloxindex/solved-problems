# Statement Check: Crawford-Kahrl, Nerem, Cummins, and Gedeon (J. Theor. Biol. 541, 2022) Conjecture 4.15

Target: Conjecture 4.15 of Peter Crawford-Kahrl, Robert R. Nerem, Bree Cummins, and Tomas Gedeon, *"Genetic networks encode secrets of their past"*, *Journal of Theoretical Biology* **541** (2022), 111092 (`doi:10.1016/j.jtbi.2022.111092`, `arXiv:2107.12352v1`, Section 4.4, Eq. (8), p. 9), asserting `lim_{n→∞} |U_n| / |G_n| = 1` where `U_n` is the set of `n`-vertex edge-labeled graphs whose expected distinguishability increases on average after a single vertex duplication, together with counterexamples to variable-`p_G` monotonicity and pointwise deviation decrease across all 8 graph models.

## Verbatim Lean 4 Declarations (`CrawfordKahrlGedeon`, standard axioms only)

```lean
inductive GraphModel : Type
  | undirLoopless | undirLooped | dirLoopless | dirLooped
abbrev Slot (m : GraphModel) (n : ℕ) : Type := match m with
  | .undirLoopless => {e : Sym2 (Fin n) // ¬ e.IsDiag} | .undirLooped => Sym2 (Fin n)
  | .dirLoopless   => {e : Fin n × Fin n // e.1 ≠ e.2} | .dirLooped   => Fin n × Fin n
abbrev LGraph (m : GraphModel) (n q : ℕ) : Type := Slot m n → Option (Fin q)
noncomputable def Dnum {m : GraphModel} {n q : ℕ} (G : LGraph m n q) : ℕ := (distGraph G).cliqueNum
noncomputable def empDist {m : GraphModel} {n q : ℕ} (G : LGraph m n q) (a : Fin q) : ℝ := (labelCount G a : ℝ) / ((edgeSet G).card : ℝ)
noncomputable def expectedD {m : GraphModel} {n q : ℕ} (G : LGraph m n q) : ℝ :=
  if (edgeSet G).Nonempty then ∑ lr : {e : Slot m n // e ∈ edgeSet G} → Fin q, relabelProb G lr * (Dnum (relabelGraph G lr) : ℝ) else 1
noncomputable def distDev {m : GraphModel} {n q : ℕ} (G : LGraph m n q) : ℝ := (Dnum G : ℝ) - expectedD G
def inUn {m : GraphModel} {n q : ℕ} (G : LGraph m n q) : Prop :=
  (1 / (n : ℝ)) * ∑ d : Fin n, expectedD (dupVertex G d) - expectedD G > 0
def inUnPt {m : GraphModel} {n q : ℕ} (G : LGraph m n q) : Prop :=
  ∀ d : Fin n, expectedD (dupVertex G d) > (n : ℝ) ∧ (n : ℝ) ≥ expectedD G
abbrev UnlabeledGraph (m : GraphModel) (n q : ℕ) :=
  Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) (LGraph m n q))

theorem cor4_12_dupVertex_Dnum_le {m : GraphModel} {n q : ℕ} (G : LGraph m n q) (d : Fin n) :
    Dnum (dupVertex G d) ≤ Dnum G
theorem theorem1a_minimal_witnesses :
    expectedD pawUndir = 215 / 128 ∧ expectedD (dupVertex pawUndir 0) = 209 / 125 ∧
    expectedD pawDir = 215 / 128 ∧ expectedD (dupVertex pawDir 0) = 209 / 125 ∧
    expectedD looped3v = 7 / 4 ∧ expectedD (dupVertex looped3v 0) = 1093 / 625
theorem theorem1b_balanced_witness :
    empDist balancedG 0 = 1 / 2 ∧ empDist (dupVertex balancedG balancedHub) 0 = 2 / 3 ∧
    (84115 : ℝ) / 16384 ≤ expectedD balancedG ∧ expectedD (dupVertex balancedG balancedHub) ≤ (2636516 : ℝ) / 531441
theorem theorem1c_bipartite_collapse (r : ℕ) (hr : 1 ≤ r) :
    (1 - Real.exp (-1)) * (2 : ℝ) ^ r ≤ expectedD (bipCollapseG r) ∧
    expectedD (dupVertex (bipCollapseG r) (bipHub r)) ≤ 2 * (2 : ℝ) ^ r * Real.exp (-(r : ℝ) / 72) + (max r 4 : ℝ)
theorem theorem1c_bipartite_limits :
    Filter.Tendsto (fun r => expectedD (dupVertex (bipCollapseG r) (bipHub r)) - expectedD (bipCollapseG r)) Filter.atTop Filter.atBot ∧
    Filter.Tendsto (fun r => expectedD (dupVertex (bipCollapseG r) (bipHub r)) / expectedD (bipCollapseG r)) Filter.atTop (nhds 0)
theorem theorem2_quantitative_conjecture415 (m : GraphModel) (q : ℕ) (hq : 2 ≤ q) :
    (∀ n ≥ 74, 1 - (labeledUnCard m n q : ℝ) / (Fintype.card (LGraph m n q) : ℝ) ≤ B_lab n q) ∧
    (∀ n ≥ 74, 1 - (unlabeledUnCard m n q : ℝ) / (Fintype.card (UnlabeledGraph m n q) : ℝ) ≤ B_lab n q + R_aut n q) ∧
    Filter.Tendsto (fun n => (labeledUnCard m n q : ℝ) / (Fintype.card (LGraph m n q) : ℝ)) Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun n => (unlabeledUnCard m n q : ℝ) / (Fintype.card (UnlabeledGraph m n q) : ℝ)) Filter.atTop (nhds 1)
theorem cor1_pointwise_deviation_decrease {m : GraphModel} {n q : ℕ} (G : LGraph m n q) (hpt : inUnPt G) (d : Fin n) :
    distDev (dupVertex G d) < distDev G
```

## Fidelity Map to Published Conjecture & Manuscript

- **Exact published objects (`Basic.lean`):** `GraphModel`, `Slot`, `LGraph`, `dupVertex` (`D_d(G)`), `Distinguishable`, `Dnum` (`D(G)`), `empDist` (`p_G`), `expectedD` (`⟨D(G)⟩` under i.i.d. empirical relabeling), `distDev` (`Δ(G)`), `inUn` (`U_n`), `inUnPt` (`U_n^pt`), `S_n`-invariance (`UnlabeledGraph`), and CKNCG Corollary 4.12 (`cor4_12_dupVertex_Dnum_le`) match Section 4 of Crawford-Kahrl et al. (2022) verbatim.
- **Counterexamples to variable-`p_G` monotonicity (Theorem 1(a)-(c), `Counterexamples.lean`):** Exact rational decreases on 4-vertex paw (`215/128 > 209/125`) and 3-vertex looped (`7/4 > 1093/625`) witnesses, balanced binary witness `K_6 ⊔ K_{1,45} ⊔ 30 K_2` (`84115/16384 > 2636516/531441`) via algebraic `K_6` partition-lattice Möbius inversion, and bipartite collapse family `K_{2^r, r} ⊔ K_{1, r 2^r}` (`→ -∞` additive, `→ 0` multiplicative).
- **Quantitative resolution across all 8 models & Corollary 1 (`DisjointnessAndAlteration.lean`, `Concentration.lean`, `BurnsideAsymmetry.lean`):** Pairwise edge-disjointness (Lemma 2), vertex-deletion alteration (Lemma 3, Prop. 1), finite Bernoulli-MGF Hoeffding concentration `B_lab(n, q)` (Lemmas 1, 4, 5, 6; sharp `n ≥ 74`), Burnside transfer + slot-orbit deficit `R_aut(n, q)` (Lemmas 7, 8, Prop. 2), full Theorem 2 (`labeled` + `unlabeled` for all 4 `GraphModel`s, `q ≥ 2`), and pointwise `distDev (dupVertex G d) < distDev G` (Corollary 1).
- **Non-vacuity controls (`NonVacuity.lean`):** CKNCG Fig. 1 (`control1_fig1_ckncg`), exact `n = 2, 3` censuses (`0/3`, `12/27`, `control2_small_order_censuses`), sharp `n = 74, q = 2` check (`control3_sharp_threshold_74`), explicit `r = 6` collapse (`control4_bipartite_r6_witness`), and combined theorem `crawford_kahrl_gedeon_conjecture_4_15`.
