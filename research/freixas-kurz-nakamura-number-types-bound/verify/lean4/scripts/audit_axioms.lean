import FreixasKurzNakamura

/-!
# Independent Audit Script: Resolution & Exponential Disproof of Freixas-Kurz Conjecture 1

Verifies exact theorem signatures, concrete non-vacuity controls, and Lean 4 kernel axiom
dependencies across every headline theorem, non-vacuity control, and core supporting lemma in all
6 library submodules of `FreixasKurzNakamura`.
Every checked declaration must depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

namespace FreixasKurzNakamura.Audit

open scoped BigOperators

-- ============================================================================
-- 1. Headline Theorems & Concrete Non-Vacuity Controls
-- ============================================================================

#print axioms FreixasKurzNakamura.disproof_conjecture1
#print axioms FreixasKurzNakamura.theorem1_1a_complete_upper_bound
#print axioms FreixasKurzNakamura.theorem1_1b_binary_weight_family
#print axioms FreixasKurzNakamura.theorem1_1c_exact_weighted_and_complete
#print axioms FreixasKurzNakamura.prop4_3_no_small_complete
#print axioms FreixasKurzNakamura.theorem1_2a_nu_n_minus_2_bound
#print axioms FreixasKurzNakamura.theorem1_2b_exact_NakS_5_6
#print axioms FreixasKurzNakamura.theorem1_2c_first_separation_t7
#print axioms FreixasKurzNakamura.theorem1_2d_exact_NakS_8_to_22
#print axioms FreixasKurzNakamura.theorem1_3a_dedekind_upper_bound
#print axioms FreixasKurzNakamura.theorem1_3b_dedekind_family
#print axioms FreixasKurzNakamura.theorem1_3c_double_log_bounds

#print axioms FreixasKurzNakamura.control_prop6_t1
#print axioms FreixasKurzNakamura.control_prop6_t2
#print axioms FreixasKurzNakamura.control_prop6_t3
#print axioms FreixasKurzNakamura.control_prop6_t4_n5
#print axioms FreixasKurzNakamura.control_conjecture1_disproof_witnesses
#print axioms FreixasKurzNakamura.control_first_separation_t7
#print axioms FreixasKurzNakamura.control_noncomplete_n4_t4
#print axioms FreixasKurzNakamura.control_nonvacuity_suite

-- ============================================================================
-- 2. Core Supporting Lemmas & Structural Equivalences Across All Submodules
-- ============================================================================

-- Basic
#print axioms FreixasKurzNakamura.SimpleGame.IsWeighted.isComplete
#print axioms FreixasKurzNakamura.SimpleGame.nakamuraNum_eq_top_iff
#print axioms FreixasKurzNakamura.SimpleGame.relabel_numTypes
#print axioms FreixasKurzNakamura.SimpleGame.relabel_nakamuraNum
#print axioms FreixasKurzNakamura.weightedGameNat_isWeighted

-- BinPacking (Lemmas 2.1-2.3)
#print axioms FreixasKurzNakamura.lemma2_1_omissible_partition
#print axioms FreixasKurzNakamura.lemma2_1_bin_packing
#print axioms FreixasKurzNakamura.lemma2_2_desirable_iff_omissible
#print axioms FreixasKurzNakamura.lemma2_2_isNullFree_iff_omissible
#print axioms FreixasKurzNakamura.lemma2_3_r_le_one
#print axioms FreixasKurzNakamura.lemma2_3_n_eq_three

-- BinaryWeightFamily
#print axioms FreixasKurzNakamura.binaryWeightGame_weighted_vf_nf
#print axioms FreixasKurzNakamura.binaryWeightGame_numTypes
#print axioms FreixasKurzNakamura.binaryWeightGame_nakamuraNum

-- CompleteUpperBound
#print axioms FreixasKurzNakamura.exists_sorted_relabel

-- GeneralSimpleGames (Dedekind numbers, Dedekind family, middle-layer bounds)
#print axioms FreixasKurzNakamura.dedekindNum_two
#print axioms FreixasKurzNakamura.dedekindNum_three
#print axioms FreixasKurzNakamura.dedekindGame_properties
#print axioms FreixasKurzNakamura.two_pow_choose_le_dedekindNum
#print axioms FreixasKurzNakamura.two_pow_le_succ_mul_choose_middle

-- ============================================================================
-- 3. Explicit Verbatim Headline Signature Checks
-- ============================================================================

/-- Exact signature check: Lemma 2.1(b) bin-packing equivalence `ν(N, W) = BP(w; Δ)`. -/
example {n : ℕ} (q : ℕ) (w : Fin n → ℕ) (hq : 0 < q) (hle : q ≤ ∑ i, w i)
    (hvf : (weightedGameNat q w hq hle).IsVetoerFree) :
    let Δ := (∑ i, w i) - q
    (weightedGameNat q w hq hle).nakamuraNum = binPackingNum w Δ :=
  lemma2_1_bin_packing q w hq hle hvf

/-- Exact signature check: Lemma 2.2(a) complement characterization of desirability. -/
example {n : ℕ} (G : SimpleGame n) (i j : Fin n) :
    G.Desirable i j ↔
      ∀ C : Finset (Fin n), i ∉ C → j ∉ C → G.omissible (insert i C) → G.omissible (insert j C) :=
  lemma2_2_desirable_iff_omissible G i j

/-- Exact signature check: Lemma 2.3 exact `r ≤ 1` boundary. -/
example {n : ℕ} (hn : 2 ≤ n) (G : SimpleGame n) (hvf : G.IsVetoerFree) :
    (G.nakamuraNum = (n : ℕ∞) → G.numTypes = 1) ∧
    (G.nakamuraNum = ((n - 1 : ℕ) : ℕ∞) → G.numTypes ≤ 3) :=
  lemma2_3_r_le_one hn G hvf

/-- Exact signature check: Exponential disproof of Freixas-Kurz Conjecture 1 for all `t ≥ 5, n ≥ t`. -/
example (n t : ℕ) (ht : 5 ≤ t) (hnt : t ≤ n) :
    ∃ G : SimpleGame n,
      G.IsWeighted ∧ G.IsVetoerFree ∧ G.IsNullFree ∧ G.numTypes = t ∧
      ((n - t + 2 : ℕ) : ℕ∞) < G.nakamuraNum :=
  disproof_conjecture1 n t ht hnt

/-- Exact signature check: Theorem 1.1(a) universal upper bound `t ≤ 2^r + r` for complete games. -/
example {n r : ℕ} (hn : 2 ≤ n) (hr : r ≤ n)
    (G : SimpleGame n) (hc : G.IsComplete) (hvf : G.IsVetoerFree)
    (hnak : G.nakamuraNum = ((n - r : ℕ) : ℕ∞)) :
    G.numTypes ≤ 2 ^ r + r :=
  theorem1_1a_complete_upper_bound hn hr G hc hvf hnak

/-- Exact signature check: Theorem 1.1(b) explicit binary-weight family `W(n, t)`. -/
example (n t : ℕ) (ht : 5 ≤ t) (hnt : t ≤ n) :
    let G := binaryWeightGame n t ht hnt
    G.IsWeighted ∧ G.IsVetoerFree ∧ G.IsNullFree ∧
    G.numTypes = t ∧ G.nakamuraNum = ((n - nakThreshold t : ℕ) : ℕ∞) :=
  theorem1_1b_binary_weight_family n t ht hnt

/-- Exact signature check: Theorem 1.1(c) exact determination of `NakT(n, t) = NakC(n, t)`. -/
example (n t : ℕ) (ht : 5 ≤ t) (hnt : t ≤ n) :
    (∀ G : SimpleGame n, G.IsComplete → G.IsVetoerFree → G.numTypes = t →
      G.nakamuraNum ≤ ((n - nakThreshold t : ℕ) : ℕ∞)) ∧
    (∃ G : SimpleGame n, G.IsWeighted ∧ G.IsVetoerFree ∧ G.IsNullFree ∧ G.numTypes = t ∧
      G.nakamuraNum = ((n - nakThreshold t : ℕ) : ℕ∞)) :=
  theorem1_1c_exact_weighted_and_complete n t ht hnt

/-- Exact signature check: Proposition 4.3 nonexistence of small complete games (`n ≤ t ≤ 4`). -/
example (n t : ℕ) (ht1 : 1 ≤ t) (ht4 : t ≤ 4) (hnt : n ≤ t) :
    ¬ ∃ G : SimpleGame n, G.IsComplete ∧ G.IsVetoerFree ∧ G.numTypes = t :=
  prop4_3_no_small_complete n t ht1 ht4 hnt

/-- Exact signature check: Theorem 1.2(a) exact `ν = n - 2 → t ≤ 7` bound via Hall + Tutte. -/
example {n : ℕ} (hn : 4 ≤ n) (G : SimpleGame n) (hvf : G.IsVetoerFree)
    (hnak : G.nakamuraNum = ((n - 2 : ℕ) : ℕ∞)) :
    G.numTypes ≤ 7 :=
  theorem1_2a_nu_n_minus_2_bound hn G hvf hnak

/-- Exact signature check: Theorem 1.2(b) exact coincidence `NakS(n, t) = n - 2` for `t ∈ {5, 6}`. -/
example (n t : ℕ) (ht5 : 5 ≤ t) (ht6 : t ≤ 6) (hnt : t ≤ n) :
    (∀ G : SimpleGame n, G.IsVetoerFree → G.numTypes = t →
      G.nakamuraNum ≤ ((n - 2 : ℕ) : ℕ∞)) ∧
    (∃ G : SimpleGame n, G.IsWeighted ∧ G.IsVetoerFree ∧ G.IsNullFree ∧ G.numTypes = t ∧
      G.nakamuraNum = ((n - 2 : ℕ) : ℕ∞)) :=
  theorem1_2b_exact_NakS_5_6 n t ht5 ht6 hnt

/-- Exact signature check: Theorem 1.2(c) first strict separation at `t = 7`. -/
example (n : ℕ) (hn : 7 ≤ n) :
    (∀ G : SimpleGame n, G.IsComplete → G.IsVetoerFree → G.numTypes = 7 →
      G.nakamuraNum ≤ ((n - 3 : ℕ) : ℕ∞)) ∧
    (∃ G : SimpleGame n, G.IsVetoerFree ∧ G.IsNullFree ∧ G.numTypes = 7 ∧
      G.nakamuraNum = ((n - 2 : ℕ) : ℕ∞)) :=
  theorem1_2c_first_separation_t7 n hn

/-- Exact signature check: Theorem 1.2(d) exact determination `NakS(n, t) = n - 3` for `8 ≤ t ≤ 22`. -/
example (n t : ℕ) (ht8 : 8 ≤ t) (ht22 : t ≤ 22) (hnt : t ≤ n) :
    (∀ G : SimpleGame n, G.IsVetoerFree → G.numTypes = t →
      G.nakamuraNum ≤ ((n - 3 : ℕ) : ℕ∞)) ∧
    (∃ G : SimpleGame n, G.IsVetoerFree ∧ G.IsNullFree ∧ G.numTypes = t ∧
      G.nakamuraNum = ((n - 3 : ℕ) : ℕ∞)) :=
  theorem1_2d_exact_NakS_8_to_22 n t ht8 ht22 hnt

/-- Exact signature check: Theorem 1.3(a) general Dedekind upper bound `t ≤ D(2r) - 1 + 2r`. -/
example {n r : ℕ} (hn : 2 ≤ n) (hr : r ≤ n) (G : SimpleGame n) (hvf : G.IsVetoerFree)
    (hnak : G.nakamuraNum = ((n - r : ℕ) : ℕ∞)) :
    G.numTypes ≤ dedekindNum (2 * r) - 1 + 2 * r :=
  theorem1_3a_dedekind_upper_bound hn hr G hvf hnak

/-- Exact signature check: Theorem 1.3(b) explicit Dedekind family `G_S(n, t, r)`. -/
example (n t r : ℕ) (hr : 2 ≤ r)
    (ht1 : 2 * r + 1 ≤ t) (ht2 : t ≤ dedekindNum r - 1 + r) (hnt : t ≤ n) :
    ∃ G : SimpleGame n,
      G.IsVetoerFree ∧ G.IsNullFree ∧ G.numTypes = t ∧
      G.nakamuraNum = ((n - r : ℕ) : ℕ∞) :=
  theorem1_3b_dedekind_family n t r hr ht1 ht2 hnt

/-- Exact signature check: Theorem 1.3(c) explicit double-logarithmic bounds for `t ≥ 16`. -/
example (n t : ℕ) (ht : 16 ≤ t) (hnt : t ≤ n)
    (r : ℕ) (hopt_ub : ∀ G : SimpleGame n, G.IsVetoerFree → G.numTypes = t →
      G.nakamuraNum ≤ ((n - r : ℕ) : ℕ∞))
    (hopt_ach : ∃ G : SimpleGame n, G.IsVetoerFree ∧ G.numTypes = t ∧
      G.nakamuraNum = ((n - r : ℕ) : ℕ∞)) :
    (1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 t) - 1 / 2 < (r : ℝ) ∧
    (r : ℝ) ≤ (Nat.ceil (Real.logb 2 (Real.logb 2 t) +
      Real.logb 2 (Real.logb 2 (Real.logb 2 t))) + 2 : ℕ) :=
  theorem1_3c_double_log_bounds n t ht hnt r hopt_ub hopt_ach

-- ============================================================================
-- 4. Concrete Non-Vacuity Control Checks
-- ============================================================================

example :
    (let G5 := binaryWeightGame 5 5 (by omega) (by omega)
     binaryWeights 5 5 (by omega) = ![1, 2, 11, 10, 9] ∧
     (∑ i : Fin 5, binaryWeights 5 5 (by omega) i) - 3 * 2 ^ nakThreshold 5 = 21 ∧
     G5.IsWeighted ∧ G5.IsVetoerFree ∧ G5.IsNullFree ∧
     G5.numTypes = 5 ∧ G5.nakamuraNum = (3 : ℕ∞) ∧ ((2 : ℕ) : ℕ∞) < G5.nakamuraNum) ∧
    (let G6 := binaryWeightGame 6 6 (by omega) (by omega)
     binaryWeights 6 6 (by omega) = ![1, 2, 11, 10, 12, 9] ∧
     (∑ i : Fin 6, binaryWeights 6 6 (by omega) i) - 3 * 2 ^ nakThreshold 6 = 33 ∧
     G6.IsWeighted ∧ G6.IsVetoerFree ∧ G6.IsNullFree ∧
     G6.numTypes = 6 ∧ G6.nakamuraNum = (4 : ℕ∞) ∧ ((2 : ℕ) : ℕ∞) < G6.nakamuraNum) ∧
    (let G7 := binaryWeightGame 7 7 (by omega) (by omega)
     binaryWeights 7 7 (by omega) = ![1, 2, 4, 23, 22, 20, 17] ∧
     (∑ i : Fin 7, binaryWeights 7 7 (by omega) i) - 3 * 2 ^ nakThreshold 7 = 65 ∧
     G7.IsWeighted ∧ G7.IsVetoerFree ∧ G7.IsNullFree ∧
     G7.numTypes = 7 ∧ G7.nakamuraNum = (4 : ℕ∞) ∧ ((2 : ℕ) : ℕ∞) < G7.nakamuraNum) :=
  control_conjecture1_disproof_witnesses

example :
    let G := dedekindGame 7 7 2 (by omega) (by omega) (by rw [dedekindNum_two]) (by omega)
    G.IsVetoerFree ∧ G.IsNullFree ∧ G.numTypes = 7 ∧
    G.nakamuraNum = (5 : ℕ∞) ∧ ¬ G.IsComplete ∧
    (∀ H : SimpleGame 7, H.IsComplete → H.IsVetoerFree → H.numTypes = 7 →
      H.nakamuraNum ≤ (4 : ℕ∞)) :=
  control_first_separation_t7

example :
    pathFourGame.IsVetoerFree ∧ pathFourGame.IsNullFree ∧
    pathFourGame.numTypes = 4 ∧ pathFourGame.nakamuraNum = (2 : ℕ∞) ∧
    ¬ pathFourGame.IsComplete :=
  control_noncomplete_n4_t4

example :
    (∃ G : SimpleGame 2, G.IsWeighted ∧ G.IsVetoerFree ∧ G.IsNullFree ∧ G.numTypes = 1 ∧ G.nakamuraNum = (2 : ℕ∞)) ∧
    (∃ G : SimpleGame 3, G.IsWeighted ∧ G.IsVetoerFree ∧ G.numTypes = 2 ∧ G.nakamuraNum = (2 : ℕ∞)) ∧
    (∃ G : SimpleGame 4, G.IsWeighted ∧ G.IsVetoerFree ∧ G.IsNullFree ∧ G.numTypes = 3 ∧ G.nakamuraNum = (3 : ℕ∞)) ∧
    (∃ G : SimpleGame 5, G.IsWeighted ∧ G.IsVetoerFree ∧ G.numTypes = 4 ∧ G.nakamuraNum = (3 : ℕ∞)) ∧
    (∃ G : SimpleGame 5, G.IsWeighted ∧ G.IsVetoerFree ∧ G.IsNullFree ∧ G.numTypes = 5 ∧ G.nakamuraNum = (3 : ℕ∞)) ∧
    (∃ G : SimpleGame 6, G.IsWeighted ∧ G.IsVetoerFree ∧ G.IsNullFree ∧ G.numTypes = 6 ∧ G.nakamuraNum = (4 : ℕ∞)) ∧
    (∃ G : SimpleGame 7, G.IsWeighted ∧ G.IsVetoerFree ∧ G.IsNullFree ∧ G.numTypes = 7 ∧ G.nakamuraNum = (4 : ℕ∞)) ∧
    (∃ G : SimpleGame 7, G.IsVetoerFree ∧ G.IsNullFree ∧ ¬ G.IsComplete ∧ G.numTypes = 7 ∧ G.nakamuraNum = (5 : ℕ∞)) ∧
    (∃ G : SimpleGame 4, G.IsVetoerFree ∧ G.IsNullFree ∧ ¬ G.IsComplete ∧ G.numTypes = 4 ∧ G.nakamuraNum = (2 : ℕ∞)) :=
  control_nonvacuity_suite

end FreixasKurzNakamura.Audit
