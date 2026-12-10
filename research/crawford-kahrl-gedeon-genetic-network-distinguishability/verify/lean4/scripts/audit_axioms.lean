import CrawfordKahrlGedeon

/-!
# Independent Audit Script: Quantitative Resolution of Crawford-Kahrl et al. Conjecture 4.15

Verifies exact theorem signatures, concrete non-vacuity controls, and Lean 4 kernel axiom
dependencies across every headline theorem, non-vacuity control, and core supporting lemma in all
6 library submodules of `CrawfordKahrlGedeon`.
Every checked declaration must depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

namespace CrawfordKahrlGedeon.Audit

open scoped BigOperators

-- ============================================================================
-- 1. Headline Theorems & Concrete Non-Vacuity Controls
-- ============================================================================

#print axioms CrawfordKahrlGedeon.crawford_kahrl_gedeon_conjecture_4_15
#print axioms CrawfordKahrlGedeon.cor4_12_dupVertex_Dnum_le
#print axioms CrawfordKahrlGedeon.theorem1a_minimal_witnesses
#print axioms CrawfordKahrlGedeon.theorem1b_balanced_witness
#print axioms CrawfordKahrlGedeon.theorem1c_bipartite_collapse
#print axioms CrawfordKahrlGedeon.theorem1c_bipartite_limits
#print axioms CrawfordKahrlGedeon.theorem2_quantitative_conjecture415
#print axioms CrawfordKahrlGedeon.cor1_pointwise_deviation_decrease

#print axioms CrawfordKahrlGedeon.control1_fig1_ckncg
#print axioms CrawfordKahrlGedeon.control2_small_order_censuses
#print axioms CrawfordKahrlGedeon.control3_sharp_threshold_74
#print axioms CrawfordKahrlGedeon.control4_bipartite_r6_witness

-- ============================================================================
-- 2. Core Supporting Lemmas Across All Submodules
-- ============================================================================

-- Basic
#print axioms CrawfordKahrlGedeon.card_LGraph
#print axioms CrawfordKahrlGedeon.Dnum_smul
#print axioms CrawfordKahrlGedeon.expectedD_smul
#print axioms CrawfordKahrlGedeon.inUn_smul
#print axioms CrawfordKahrlGedeon.inUnPt_smul
#print axioms CrawfordKahrlGedeon.inUn_of_inUnPt

-- DisjointnessAndAlteration (Lemmas 2, 3, Proposition 1)
#print axioms CrawfordKahrlGedeon.lemma2_common_nb_and_disjoint
#print axioms CrawfordKahrlGedeon.lemma3_alteration_inequality
#print axioms CrawfordKahrlGedeon.pair_indist_prob_le
#print axioms CrawfordKahrlGedeon.prop1_deterministic_typical
#print axioms CrawfordKahrlGedeon.prop1_inUnPt

-- Concentration (Lemmas 1, 4, 5, 6, Bernoulli-MGF Hoeffding)
#print axioms CrawfordKahrlGedeon.bernoulli_mgf_le
#print axioms CrawfordKahrlGedeon.hoeffding_bin_upper
#print axioms CrawfordKahrlGedeon.hoeffding_bin_lower
#print axioms CrawfordKahrlGedeon.hoeffding_bin_two_sided
#print axioms CrawfordKahrlGedeon.lemma1_edge_increment
#print axioms CrawfordKahrlGedeon.lemma4_hoeffding_concentration
#print axioms CrawfordKahrlGedeon.lemma5_uniform_collision_bound
#print axioms CrawfordKahrlGedeon.lemma6_sharp_threshold
#print axioms CrawfordKahrlGedeon.inUnPt_of_events
#print axioms CrawfordKahrlGedeon.labeled_quantitative_bound

-- Counterexamples (K_6 algebraic engine and bipartite row-distinctness)
#print axioms CrawfordKahrlGedeon.k6_expectedD_exact
#print axioms CrawfordKahrlGedeon.k6_expectedD_half
#print axioms CrawfordKahrlGedeon.k6_expected_max4_third
#print axioms CrawfordKahrlGedeon.expected_distinct_rows_eq
#print axioms CrawfordKahrlGedeon.expectedDA_half_ge
#print axioms CrawfordKahrlGedeon.expectedDA_third_le
#print axioms CrawfordKahrlGedeon.bipCollapseG_expectedDA_sandwich

-- BurnsideAsymmetry (Lemmas 7, 8, Proposition 2)
#print axioms CrawfordKahrlGedeon.lemma7_burnside_transfer
#print axioms CrawfordKahrlGedeon.card_fixedBy_eq_pow_slotOrbitCount
#print axioms CrawfordKahrlGedeon.lemma8_orbit_deficit
#print axioms CrawfordKahrlGedeon.prop2_asymmetry_bound

-- ============================================================================
-- 3. Explicit Verbatim Headline Signature Checks
-- ============================================================================

/-- Exact signature check: CKNCG Corollary 4.12 pointwise monotonicity `D(D_d(G)) ≤ D(G)`. -/
example {m : GraphModel} {n q : ℕ} (G : LGraph m n q) (d : Fin n) :
    Dnum (dupVertex G d) ≤ Dnum G :=
  cor4_12_dupVertex_Dnum_le G d

/-- Exact signature check: Lemma 1 uniform edge-increment bound `0 ≤ Δ_d(G)/M ≤ 2/(n-1)`. -/
example {m : GraphModel} {n q : ℕ} (hn : 2 ≤ n) (G : LGraph m n q) (d : Fin n) :
    let Δ : ℝ := ((edgeSet (dupVertex G d)).card : ℝ) - ((edgeSet G).card : ℝ)
    0 ≤ Δ / (Fintype.card (Slot m n) : ℝ) ∧
    Δ / (Fintype.card (Slot m n) : ℝ) ≤ 2 / ((n - 1 : ℕ) : ℝ) :=
  lemma1_edge_increment hn G d

/-- Exact signature check: Lemma 2 common-neighbor preservation and pairwise edge-disjointness. -/
example {m : GraphModel} {n q : ℕ} (G : LGraph m n q) (d : Fin n) :
    (∀ u v : Fin n, u ≠ v →
      (extCommonOutNb G u v).map Fin.castSuccEmb ⊆
        extCommonOutNb (dupVertex G d) u.castSucc v.castSucc) ∧
    (∀ u : Fin n, u ≠ d →
      (extCommonOutNb G u d).map Fin.castSuccEmb ⊆
        extCommonOutNb (dupVertex G d) u.castSucc (Fin.last n)) ∧
    (extCommonOutNb (dupVertex G d) d.castSucc (Fin.last n) =
      (nonLoopOutNb G d).map Fin.castSuccEmb) ∧
    (∀ u v : Fin (n + 1), u ≠ v → PairwiseEdgeDisjoint (dupVertex G d) u v) :=
  lemma2_common_nb_and_disjoint G d

/-- Exact signature check: Lemma 3 vertex-deletion alteration inequality. -/
example {m : GraphModel} {n q : ℕ} (hn : 1 ≤ n) (H : LGraph m n q) :
    (n : ℤ) - (indistPairs H).card ≤ (Dnum H : ℤ) :=
  lemma3_alteration_inequality hn H

/-- Exact signature check: Proposition 1 deterministic typical-graph criterion. -/
example {m : GraphModel} {n q : ℕ} (hn : 2 ≤ n)
    (G : LGraph m n q) (c0 : ℕ) (hc0 : 1 ≤ c0) (γ0 : ℝ) (hγ0 : 0 < γ0) (hγ1 : γ0 < 1)
    (hT1 : ∀ u v : Fin n, u ≠ v → c0 ≤ (extCommonOutNb G u v).card)
    (hT2 : ∀ d : Fin n, c0 ≤ (nonLoopOutNb G d).card)
    (hT3 : ∀ d : Fin n, collisionProb (dupVertex G d) ≤ γ0) :
    ∀ d : Fin n, ((n + 1 : ℕ) : ℝ) - ((n + 1).choose 2 : ℝ) * γ0 ^ c0 ≤
      expectedD (dupVertex G d) :=
  prop1_deterministic_typical hn G c0 hc0 γ0 hγ0 hγ1 hT1 hT2 hT3

/-- Exact signature check: Lemma 4 Hoeffding concentration bound `B_lab(n, q)`. -/
example (m : GraphModel) (n q : ℕ) (hn : 3 ≤ n) (hq : 2 ≤ q) :
    (badEventCard m n q : ℝ) / (Fintype.card (LGraph m n q) : ℝ) ≤ B_lab n q :=
  lemma4_hoeffding_concentration m n q hn hq

/-- Exact signature check: Lemma 5 uniform collision bound `γ(D_d(G)) ≤ 29 / 49`. -/
example {m : GraphModel} {n q : ℕ} (hn : 49 ≤ n) (hq : 2 ≤ q)
    (G : LGraph m n q) (hE3 : InEventE3 G) (d : Fin n) :
    collisionProb (dupVertex G d) ≤ 29 / 49 :=
  lemma5_uniform_collision_bound hn hq G hE3 d

/-- Exact signature check: Lemma 6 exact threshold `n ≥ 74`. -/
example (n q : ℕ) (hn : 74 ≤ n) (hq : 2 ≤ q) :
    ((n + 1).choose 2 : ℝ) * ((3 : ℝ) / 5) ^ (c0_val n q) < 1 :=
  lemma6_sharp_threshold n q hn hq

/-- Exact signature check: Theorem 1(a) minimal 4-vertex paw and 3-vertex looped witnesses. -/
example :
    expectedD pawUndir = 215 / 128 ∧ expectedD (dupVertex pawUndir 0) = 209 / 125 ∧
    expectedD pawDir = 215 / 128 ∧ expectedD (dupVertex pawDir 0) = 209 / 125 ∧
    expectedD looped3v = 7 / 4 ∧ expectedD (dupVertex looped3v 0) = 1093 / 625 :=
  theorem1a_minimal_witnesses

/-- Exact signature check: Theorem 1(b) balanced 112-vertex witness `K_6 ⊔ K_{1,45} ⊔ 30 K_2`. -/
example :
    empDist balancedG 0 = 1 / 2 ∧ empDist (dupVertex balancedG balancedHub) 0 = 2 / 3 ∧
    (84115 : ℝ) / 16384 ≤ expectedD balancedG ∧
    expectedD (dupVertex balancedG balancedHub) ≤ (2636516 : ℝ) / 531441 :=
  theorem1b_balanced_witness

/-- Exact signature check: Theorem 1(c) quantitative bipartite collapse bounds. -/
example (r : ℕ) (hr : 1 ≤ r) :
    (1 - Real.exp (-1)) * (2 : ℝ) ^ r ≤ expectedD (bipCollapseG r) ∧
    expectedD (dupVertex (bipCollapseG r) (bipHub r)) ≤
      2 * (2 : ℝ) ^ r * Real.exp (-(r : ℝ) / 72) + (max r 4 : ℝ) :=
  theorem1c_bipartite_collapse r hr

/-- Exact signature check: Theorem 1(c) asymptotic bipartite collapse limits. -/
example :
    Filter.Tendsto (fun r => expectedD (dupVertex (bipCollapseG r) (bipHub r)) -
      expectedD (bipCollapseG r)) Filter.atTop Filter.atBot ∧
    Filter.Tendsto (fun r => expectedD (dupVertex (bipCollapseG r) (bipHub r)) /
      expectedD (bipCollapseG r)) Filter.atTop (nhds 0) :=
  theorem1c_bipartite_limits

/-- Exact signature check: Lemma 7 Burnside transfer inequality. -/
example (m : GraphModel) (n q : ℕ)
    (W : Finset (LGraph m n q)) (hW : ∀ π : Equiv.Perm (Fin n), ∀ G, G ∈ W → π • G ∈ W) :
    1 - (unlabeledCount W : ℝ) / (Fintype.card (UnlabeledGraph m n q) : ℝ) ≤
      (1 - (W.card : ℝ) / (Fintype.card (LGraph m n q) : ℝ)) +
      ∑ π ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
        (fixedCount m n q π : ℝ) / (Fintype.card (LGraph m n q) : ℝ) :=
  lemma7_burnside_transfer m n q W hW

/-- Exact signature check: Lemma 8 edge-slot orbit deficit bound across all 4 models. -/
example (m : GraphModel) (n : ℕ) (hn : 2 ≤ n) (π : Equiv.Perm (Fin n)) (hπ : π ≠ 1) :
    ((π.support.card * (n - 2) : ℕ) : ℝ) / 4 ≤
      (Fintype.card (Slot m n) : ℝ) - (slotOrbitCount m n π : ℝ) :=
  lemma8_orbit_deficit m n hn π hπ

/-- Exact signature check: Proposition 2 explicit asymmetry tail bound `R_aut(n, q)`. -/
example (m : GraphModel) (n q : ℕ) (hn : 16 ≤ n) (hq : 2 ≤ q) :
    ∑ π ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
      (fixedCount m n q π : ℝ) / (Fintype.card (LGraph m n q) : ℝ) ≤ R_aut n q :=
  prop2_asymmetry_bound m n q hn hq

/-- Exact signature check: Theorem 2 quantitative resolution across all 8 graph models. -/
example (m : GraphModel) (q : ℕ) (hq : 2 ≤ q) :
    (∀ n ≥ 74, 1 - (labeledUnCard m n q : ℝ) / (Fintype.card (LGraph m n q) : ℝ) ≤ B_lab n q) ∧
    (∀ n ≥ 74, 1 - (unlabeledUnCard m n q : ℝ) / (Fintype.card (UnlabeledGraph m n q) : ℝ) ≤
      B_lab n q + R_aut n q) ∧
    Filter.Tendsto (fun n => (labeledUnCard m n q : ℝ) / (Fintype.card (LGraph m n q) : ℝ))
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun n => (unlabeledUnCard m n q : ℝ) / (Fintype.card (UnlabeledGraph m n q) : ℝ))
      Filter.atTop (nhds 1) :=
  theorem2_quantitative_conjecture415 m q hq

/-- Exact signature check: Corollary 1 pointwise deviation decrease `Δ(D_d(G)) < Δ(G)`. -/
example {m : GraphModel} {n q : ℕ} (G : LGraph m n q) (hpt : inUnPt G) (d : Fin n) :
    distDev (dupVertex G d) < distDev G :=
  cor1_pointwise_deviation_decrease G hpt d

-- ============================================================================
-- 4. Concrete Non-Vacuity Control Checks
-- ============================================================================

example :
    Distinguishable fig1Graph 0 1 ∧ Distinguishable fig1Graph 1 2 ∧
    ¬ Distinguishable fig1Graph 0 2 ∧ Dnum fig1Graph = 2 ∧
    (edgeSet (dupVertex fig1Graph 1)).card = 8 ∧
    ¬ Distinguishable (dupVertex fig1Graph 1) 1 3 ∧ Dnum (dupVertex fig1Graph 1) = 2 :=
  control1_fig1_ckncg

example :
    Fintype.card (LGraph .undirLoopless 2 2) = 3 ∧ labeledUnCard .undirLoopless 2 2 = 0 ∧
    Fintype.card (LGraph .undirLoopless 3 2) = 27 ∧ labeledUnCard .undirLoopless 3 2 = 12 :=
  control2_small_order_censuses

example :
    c0_val 74 2 = 16 ∧
    ((75 : ℕ).choose 2 : ℝ) * (3 / 5 : ℝ) ^ 16 < 1 ∧
    1 < ((74 : ℕ).choose 2 : ℝ) * (3 / 5 : ℝ) ^ 15 :=
  control3_sharp_threshold_74

example :
    expectedD (dupVertex (bipCollapseG 6) (bipHub 6)) < expectedD (bipCollapseG 6) :=
  control4_bipartite_r6_witness

end CrawfordKahrlGedeon.Audit
