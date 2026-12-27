module

public import CrawfordKahrlGedeon

/-!
# Quantitative resolution of the Crawford-Kahrl-Nerem-Cummins-Gedeon Conjecture 4.15

This module proves the five theorems matching `Challenge.lean`, backed by the complete
`CrawfordKahrlGedeon` formalization of [the manuscript](https://doi.org/10.5281/zenodo.25327555).
-/

@[expose] public section

open CrawfordKahrlGedeon

/-- CKNCG Corollary 4.12: vertex duplication never increases distinguishability. -/
theorem crawford_kahrl_gedeon_cor4_12 {m : GraphModel} {n q : ℕ}
    (G : LGraph m n q) (d : Fin n) :
    Dnum (dupVertex G d) ≤ Dnum G :=
  cor4_12_dupVertex_Dnum_le G d

/-- Theorem 1(a)-(c): failure of variable-`p_G` monotonicity and unbounded bipartite collapse. -/
theorem crawford_kahrl_gedeon_theorem1_counterexamples :
    (expectedD pawUndir = 215 / 128 ∧ expectedD (dupVertex pawUndir 0) = 209 / 125 ∧
      expectedD pawDir = 215 / 128 ∧ expectedD (dupVertex pawDir 0) = 209 / 125 ∧
      expectedD looped3v = 7 / 4 ∧ expectedD (dupVertex looped3v 0) = 1093 / 625) ∧
    (∃ (G : LGraph .undirLoopless 112 2) (h : Fin 112),
      empDist G 0 = 1 / 2 ∧ empDist (dupVertex G h) 0 = 2 / 3 ∧
      (84115 : ℝ) / 16384 ≤ expectedD G ∧
      expectedD (dupVertex G h) ≤ (2636516 : ℝ) / 531441 ∧
      expectedD (dupVertex G h) < expectedD G) ∧
    (∃ (N : ℕ → ℕ) (G : ∀ r, LGraph .undirLoopless (N r) 2) (h : ∀ r, Fin (N r)),
      (∀ r : ℕ, 1 ≤ r →
        (1 - Real.exp (-1)) * (2 : ℝ) ^ r ≤ expectedD (G r) ∧
        expectedD (dupVertex (G r) (h r)) ≤
          2 * (2 : ℝ) ^ r * Real.exp (-(r : ℝ) / 72) + (max r 4 : ℝ)) ∧
      Filter.Tendsto (fun r => expectedD (dupVertex (G r) (h r)) - expectedD (G r))
        Filter.atTop Filter.atBot ∧
      Filter.Tendsto (fun r => expectedD (dupVertex (G r) (h r)) / expectedD (G r))
        Filter.atTop (nhds 0)) := by
  refine ⟨theorem1a_minimal_witnesses, ?_, ?_⟩
  · refine ⟨balancedG, balancedHub, theorem1b_balanced_witness.1, theorem1b_balanced_witness.2.1,
      theorem1b_balanced_witness.2.2.1, theorem1b_balanced_witness.2.2.2, ?_⟩
    linarith [theorem1b_balanced_witness.2.2.1, theorem1b_balanced_witness.2.2.2]
  · exact ⟨bipVertCount, bipCollapseG, bipHub,
      fun r hr => theorem1c_bipartite_collapse r hr,
      theorem1c_bipartite_limits.1, theorem1c_bipartite_limits.2⟩

/-- Theorem 2: quantitative resolution of Conjecture 4.15 across all 8 graph models. -/
theorem crawford_kahrl_gedeon_theorem2_conjecture_4_15 (m : GraphModel) (q : ℕ) (hq : 2 ≤ q) :
    (∀ n ≥ 74, 1 - (labeledUnCard m n q : ℝ) / (Fintype.card (LGraph m n q) : ℝ) ≤ B_lab n q) ∧
    (∀ n ≥ 74, 1 - (unlabeledUnCard m n q : ℝ) / (Fintype.card (UnlabeledGraph m n q) : ℝ) ≤
      B_lab n q + R_aut n q) ∧
    Filter.Tendsto (fun n => (labeledUnCard m n q : ℝ) / (Fintype.card (LGraph m n q) : ℝ))
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun n => (unlabeledUnCard m n q : ℝ) / (Fintype.card (UnlabeledGraph m n q) : ℝ))
      Filter.atTop (nhds 1) :=
  theorem2_quantitative_conjecture415 m q hq

/-- Corollary 1: pointwise distinguishability deviation decrease on `U_n^pt`. -/
theorem crawford_kahrl_gedeon_cor1_deviation_decrease {m : GraphModel} {n q : ℕ}
    (G : LGraph m n q) (hpt : inUnPt G) (d : Fin n) :
    distDev (dupVertex G d) < distDev G :=
  cor1_pointwise_deviation_decrease G hpt d

/-- Concrete non-vacuity controls (CKNCG Fig. 1, small-order censuses, sharp `n = 74` threshold). -/
theorem crawford_kahrl_gedeon_nonvacuity_controls :
    (Distinguishable fig1Graph 0 1 ∧ Distinguishable fig1Graph 1 2 ∧
      ¬ Distinguishable fig1Graph 0 2 ∧ Dnum fig1Graph = 2 ∧
      (edgeSet (dupVertex fig1Graph 1)).card = 8 ∧
      ¬ Distinguishable (dupVertex fig1Graph 1) 1 3 ∧ Dnum (dupVertex fig1Graph 1) = 2) ∧
    (Fintype.card (LGraph .undirLoopless 2 2) = 3 ∧ labeledUnCard .undirLoopless 2 2 = 0 ∧
      Fintype.card (LGraph .undirLoopless 3 2) = 27 ∧ labeledUnCard .undirLoopless 3 2 = 12) ∧
    (c0_val 74 2 = 16 ∧
      ((75 : ℕ).choose 2 : ℝ) * (3 / 5 : ℝ) ^ 16 < 1 ∧
      1 < ((74 : ℕ).choose 2 : ℝ) * (3 / 5 : ℝ) ^ 15) :=
  ⟨control1_fig1_ckncg, control2_small_order_censuses, control3_sharp_threshold_74⟩

#print axioms crawford_kahrl_gedeon_cor4_12
#print axioms crawford_kahrl_gedeon_theorem1_counterexamples
#print axioms crawford_kahrl_gedeon_theorem2_conjecture_4_15
#print axioms crawford_kahrl_gedeon_cor1_deviation_decrease
#print axioms crawford_kahrl_gedeon_nonvacuity_controls
