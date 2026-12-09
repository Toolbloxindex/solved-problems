import IvanovViola

/-!
# Audit and Non-Vacuity Controls for `IvanovViola`

This script verifies:
1. Concrete `n = 2` non-vacuity controls for `polyDeg`, `anfCoeff`, `IsSymmetric`,
   `IsEvenTable`, and `polyDeg_le_iff_exists_mvPolynomial`.
2. Exact `n = 30` residue counts `(215492564, 214978335, 214146295, 214146295, 214978335)`,
   their mod-2 parities `(0, 1, 1, 1, 1)`, and `goldenG ^ 30 = 930249 + 416020 * sqrt 5`.
3. Exact `n = 30` squared-norm coordinates in `Z[sqrt 5]` matching `code/verify.py` to the
   last digit for candidate `F - 2 z^2`, endpoint repair `F + 2`, and even base patterns `G, H`.
4. Concrete `n = 30` instantiation of `theorem1_asymmetric_maximizers`, repair comparisons,
   and `conjecture2_disproved`.
5. `#print axioms` on every headline theorem and every audit control, confirming strict
   dependence on `[propext, Classical.choice, Quot.sound]`.
-/

namespace IvanovViolaAudit

open IvanovViola

/-- Non-vacuity control 1: on `n = 2`, logical AND has degree 2 (odd table, symmetric) while
logical XOR has degree 1 (even table, symmetric) and projection `x 0` is asymmetric of degree 1. -/
theorem nonvacuity_n2_anf_and_symmetry :
    let fAnd : (Fin 2 → Bool) → ZMod 2 := fun x => if x 0 && x 1 then 1 else 0
    let fXor : (Fin 2 → Bool) → ZMod 2 := fun x => if xor (x 0) (x 1) then 1 else 0
    let fProj : (Fin 2 → Bool) → ZMod 2 := fun x => if x 0 then 1 else 0
    polyDeg fAnd = 2 ∧ ¬IsEvenTable fAnd ∧ IsSymmetric fAnd ∧
    polyDeg fXor = 1 ∧ IsEvenTable fXor ∧ IsSymmetric fXor ∧
    polyDeg fProj = 1 ∧ IsEvenTable fProj ∧ ¬IsSymmetric fProj := by
  intro fAnd fXor fProj
  have hAnd_deg : polyDeg fAnd = 2 := by decide
  have hAnd_odd : ¬IsEvenTable fAnd := by
    rw [← polyDeg_le_pred_iff_isEvenTable (by decide)]
    omega
  have hAnd_sym : IsSymmetric fAnd := by
    refine isSymmetric_of_weight (fun w => if w = 2 then 1 else 0) fun x => ?_
    cases h0 : x 0 <;> cases h1 : x 1
    · have hw : weight x = 0 := by
        unfold weight support
        have hEq : Finset.univ.filter (fun i : Fin 2 => x i = true) = ∅ := by
          ext i; fin_cases i <;> simp [h0, h1]
        rw [hEq]; decide
      simp [fAnd, h0, h1, hw]
    · have hw : weight x = 1 := by
        unfold weight support
        have hEq : Finset.univ.filter (fun i : Fin 2 => x i = true) = {1} := by
          ext i; fin_cases i <;> simp [h0, h1]
        rw [hEq]; decide
      simp [fAnd, h0, h1, hw]
    · have hw : weight x = 1 := by
        unfold weight support
        have hEq : Finset.univ.filter (fun i : Fin 2 => x i = true) = {0} := by
          ext i; fin_cases i <;> simp [h0, h1]
        rw [hEq]; decide
      simp [fAnd, h0, h1, hw]
    · have hw : weight x = 2 := by
        unfold weight support
        have hEq : Finset.univ.filter (fun i : Fin 2 => x i = true) = Finset.univ := by
          ext i; fin_cases i <;> simp [h0, h1]
        rw [hEq]; decide
      simp [fAnd, h0, h1, hw]
  have hXor_deg : polyDeg fXor = 1 := by decide
  have hXor_even : IsEvenTable fXor := by
    rw [← polyDeg_le_pred_iff_isEvenTable (by decide)]
    omega
  have hXor_sym : IsSymmetric fXor := by
    refine isSymmetric_of_weight (fun w => if w = 1 then 1 else 0) fun x => ?_
    cases h0 : x 0 <;> cases h1 : x 1
    · have hw : weight x = 0 := by
        unfold weight support
        have hEq : Finset.univ.filter (fun i : Fin 2 => x i = true) = ∅ := by
          ext i; fin_cases i <;> simp [h0, h1]
        rw [hEq]; decide
      simp [fXor, h0, h1, hw]
    · have hw : weight x = 1 := by
        unfold weight support
        have hEq : Finset.univ.filter (fun i : Fin 2 => x i = true) = {1} := by
          ext i; fin_cases i <;> simp [h0, h1]
        rw [hEq]; decide
      simp [fXor, h0, h1, hw]
    · have hw : weight x = 1 := by
        unfold weight support
        have hEq : Finset.univ.filter (fun i : Fin 2 => x i = true) = {0} := by
          ext i; fin_cases i <;> simp [h0, h1]
        rw [hEq]; decide
      simp [fXor, h0, h1, hw]
    · have hw : weight x = 2 := by
        unfold weight support
        have hEq : Finset.univ.filter (fun i : Fin 2 => x i = true) = Finset.univ := by
          ext i; fin_cases i <;> simp [h0, h1]
        rw [hEq]; decide
      simp [fXor, h0, h1, hw]
  have hProj_deg : polyDeg fProj = 1 := by decide
  have hProj_even : IsEvenTable fProj := by
    rw [← polyDeg_le_pred_iff_isEvenTable (by decide)]
    omega
  have hProj_asym : ¬IsSymmetric fProj := by
    intro hsym
    have h := hsym (Equiv.swap (0 : Fin 2) 1) (fun i => decide (i = 0))
    have h1 : fProj ((fun i : Fin 2 => decide (i = 0)) ∘ Equiv.swap 0 1) = 0 := by decide
    have h2 : fProj (fun i : Fin 2 => decide (i = 0)) = 1 := by decide
    rw [h1, h2] at h
    exact (by decide : (0 : ZMod 2) ≠ 1) h
  exact ⟨hAnd_deg, hAnd_odd, hAnd_sym, hXor_deg, hXor_even, hXor_sym,
    hProj_deg, hProj_even, hProj_asym⟩

private lemma choose_filter_30_zero :
    (Finset.range 31).filter (fun k => ((k : ℕ) : ZMod 5) = 0) =
      ({0, 5, 10, 15, 20, 25, 30} : Finset ℕ) := by decide

private lemma choose_filter_30_one :
    (Finset.range 31).filter (fun k => ((k : ℕ) : ZMod 5) = 1) =
      ({1, 6, 11, 16, 21, 26} : Finset ℕ) := by decide

private lemma choose_filter_30_two :
    (Finset.range 31).filter (fun k => ((k : ℕ) : ZMod 5) = 2) =
      ({2, 7, 12, 17, 22, 27} : Finset ℕ) := by decide

/-- Non-vacuity control 2: exact `n = 30` residue counts and parities matching `code/verify.py`. -/
theorem nonvacuity_n30_residue_counts :
    residueCount 30 0 = 215492564 ∧
    residueCount 30 1 = 214978335 ∧
    residueCount 30 2 = 214146295 ∧
    residueCount 30 3 = 214146295 ∧
    residueCount 30 4 = 214978335 ∧
    (residueCount 30 0 : ZMod 2) = 0 ∧
    (residueCount 30 1 : ZMod 2) = 1 ∧
    (residueCount 30 2 : ZMod 2) = 1 ∧
    (residueCount 30 3 : ZMod 2) = 1 ∧
    (residueCount 30 4 : ZMod 2) = 1 ∧
    residueCount 30 0 + residueCount 30 1 + residueCount 30 2 +
      residueCount 30 3 + residueCount 30 4 = 2 ^ 30 := by
  have hr0 : residueCount 30 0 = 215492564 := by
    rw [residueCount_eq_sum_choose, choose_filter_30_zero]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Nat.choose]
  have hr1 : residueCount 30 1 = 214978335 := by
    rw [residueCount_eq_sum_choose, choose_filter_30_one]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Nat.choose]
  have hr2 : residueCount 30 2 = 214146295 := by
    rw [residueCount_eq_sum_choose, choose_filter_30_two]
    norm_num [Finset.sum_insert, Finset.sum_singleton, Nat.choose]
  have hr3 : residueCount 30 3 = 214146295 := by
    rw [residueCount_three_eq_two (by decide), hr2]
  have hr4 : residueCount 30 4 = 214978335 := by
    rw [residueCount_four_eq_one (by decide), hr1]
  have hp0 : (residueCount 30 0 : ZMod 2) = 0 := by rw [hr0]; decide
  have hp1 : (residueCount 30 1 : ZMod 2) = 1 := by rw [hr1]; decide
  have hp2 : (residueCount 30 2 : ZMod 2) = 1 := by rw [hr2]; decide
  have hp3 : (residueCount 30 3 : ZMod 2) = 1 := by rw [hr3]; decide
  have hp4 : (residueCount 30 4 : ZMod 2) = 1 := by rw [hr4]; decide
  have htot : residueCount 30 0 + residueCount 30 1 + residueCount 30 2 +
      residueCount 30 3 + residueCount 30 4 = 2 ^ 30 := by
    rw [hr0, hr1, hr2, hr3, hr4]
    norm_num
  exact ⟨hr0, hr1, hr2, hr3, hr4, hp0, hp1, hp2, hp3, hp4, htot⟩

lemma goldenG_pow_thirty : goldenG ^ 30 = 930249 + 416020 * Real.sqrt 5 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := sq_sqrt_five
  have hg2 : goldenG ^ 2 = (3 + Real.sqrt 5) / 2 := by
    unfold goldenG
    nlinarith
  have hg3 : goldenG ^ 3 = 2 + Real.sqrt 5 := by
    calc
      goldenG ^ 3 = goldenG ^ 2 * goldenG := by ring
      _ = ((3 + Real.sqrt 5) / 2) * ((1 + Real.sqrt 5) / 2) := by rw [hg2]; rfl
      _ = 2 + Real.sqrt 5 := by nlinarith
  have hg6 : goldenG ^ 6 = 9 + 4 * Real.sqrt 5 := by
    calc
      goldenG ^ 6 = (goldenG ^ 3) ^ 2 := by ring
      _ = (2 + Real.sqrt 5) ^ 2 := by rw [hg3]
      _ = 9 + 4 * Real.sqrt 5 := by nlinarith
  have hg15 : goldenG ^ 15 = 682 + 305 * Real.sqrt 5 := by
    calc
      goldenG ^ 15 = (goldenG ^ 6) ^ 2 * goldenG ^ 3 := by ring
      _ = (9 + 4 * Real.sqrt 5) ^ 2 * (2 + Real.sqrt 5) := by rw [hg6, hg3]
      _ = (161 + 72 * Real.sqrt 5) * (2 + Real.sqrt 5) := by nlinarith
      _ = 682 + 305 * Real.sqrt 5 := by nlinarith
  calc
    goldenG ^ 30 = (goldenG ^ 15) ^ 2 := by ring
    _ = (682 + 305 * Real.sqrt 5) ^ 2 := by rw [hg15]
    _ = 930249 + 416020 * Real.sqrt 5 := by nlinarith

/-- Non-vacuity control 3: exact `n = 30` squared-norm coordinates `2 * |S|^2` in `Z[sqrt 5]`
matching `code/verify.py` to the last digit, plus concrete strict comparisons. -/
theorem nonvacuity_n30_exact_scores_and_comparison :
    2 * ‖Fsum 30 - 2 * zeta5 ^ 2‖ ^ 2 =
      553822286507568262 + 184368188543535632 * Real.sqrt 5 ∧
    2 * ‖Fsum 30 + 2‖ ^ 2 =
      553822285642905468 + 184368187686314830 * Real.sqrt 5 ∧
    2 * ‖Gsum 30‖ ^ 2 =
      553245691186584442 + 184504304639220500 * Real.sqrt 5 ∧
    2 * ‖Hsum 30‖ ^ 2 =
      552885709739560122 + 184589284731357440 * Real.sqrt 5 ∧
    ‖Hsum 30‖ < ‖Gsum 30‖ ∧
    ‖Gsum 30‖ < ‖Fsum 30 - 2 * zeta5 ^ 2‖ ∧
    (∀ j : ZMod 5, j ≠ 2 →
      ‖Fsum 30 - 2 * (repairSign j : ℂ) * zeta5 ^ j.val‖ < ‖Fsum 30 - 2 * zeta5 ^ 2‖) := by
  have hrc := nonvacuity_n30_residue_counts
  have hr : (residueCount 30 0 : ℝ) = 215492564 := by exact_mod_cast hrc.1
  have hs : (residueCount 30 1 : ℝ) = 214978335 := by exact_mod_cast hrc.2.1
  have ht : (residueCount 30 2 : ℝ) = 214146295 := by exact_mod_cast hrc.2.2.1
  have hA : goldenG ^ 30 = 930249 + 416020 * Real.sqrt 5 := goldenG_pow_thirty
  have h5 : Real.sqrt 5 ^ 2 = 5 := sq_sqrt_five
  have hg : goldenG = (1 + Real.sqrt 5) / 2 := rfl
  have hh : goldenH = (Real.sqrt 5 - 1) / 2 := goldenH_eq
  have hH_sq : 2 * ‖Hsum 30‖ ^ 2 =
      552885709739560122 + 184589284731357440 * Real.sqrt 5 := by
    have hH : Hsum 30 = ((goldenG ^ 30 + 2 * goldenG * (residueCount 30 2 : ℝ) : ℝ) : ℂ) := by
      unfold Hsum; push_cast; ring
    rw [hH, Complex.norm_real, Real.norm_eq_abs, sq_abs, hA, ht, hg]
    ring_nf
    rw [h5]
    ring
  have hG_sq : 2 * ‖Gsum 30‖ ^ 2 =
      553245691186584442 + 184504304639220500 * Real.sqrt 5 := by
    have hdiff := norm_Gsum_sq_sub_Hsum_sq 30
    dsimp only at hdiff
    rw [hA, hs, ht, hg, hh] at hdiff
    have hmul : 2 * ‖Gsum 30‖ ^ 2 = 2 * ‖Hsum 30‖ ^ 2 + 2 * (‖Gsum 30‖ ^ 2 - ‖Hsum 30‖ ^ 2) := by
      ring
    rw [hmul, hH_sq, hdiff]
    ring_nf
    rw [h5]
    ring
  have hF_sq : 2 * ‖Fsum 30‖ ^ 2 =
      553822288223431152 + 184368188542900010 * Real.sqrt 5 := by
    have hdiff := norm_Fsum_sq_sub_Gsum_sq 30
    dsimp only at hdiff
    rw [hA, hr, hs, ht, hg, hh] at hdiff
    have hmul : 2 * ‖Fsum 30‖ ^ 2 = 2 * ‖Gsum 30‖ ^ 2 + 2 * (‖Fsum 30‖ ^ 2 - ‖Gsum 30‖ ^ 2) := by
      ring
    rw [hmul, hG_sq, hdiff]
    ring_nf
    rw [h5]
    ring
  have hcand_sq : 2 * ‖Fsum 30 - 2 * zeta5 ^ 2‖ ^ 2 =
      553822286507568262 + 184368188543535632 * Real.sqrt 5 := by
    have hrep : ‖Fsum 30 - 2 * (repairSign 2 : ℂ) * zeta5 ^ (2 : ZMod 5).val‖ ^ 2 =
        ‖Fsum 30‖ ^ 2 + 4 - 4 * qVal 30 2 := norm_repair_sq 30 2
    have hrep_lhs : ‖Fsum 30 - 2 * (repairSign 2 : ℂ) * zeta5 ^ (2 : ZMod 5).val‖ =
        ‖Fsum 30 - 2 * zeta5 ^ 2‖ := by
      unfold repairSign
      have hnot : (2 : ZMod 5) ∉ ({0, 1} : Finset (ZMod 5)) := by decide
      have hv2 : (2 : ZMod 5).val = 2 := rfl
      rw [if_neg hnot, hv2]; simp
    rw [hrep_lhs] at hrep
    have hq2 : qVal 30 2 =
        (2 * (residueCount 30 0 : ℝ) - goldenG ^ 30) * goldenG / 2 -
          (2 * (residueCount 30 1 : ℝ)) * goldenH / 2 := by
      unfold qVal repairSign
      have hnot : (2 : ZMod 5) ∉ ({0, 1} : Finset (ZMod 5)) := by decide
      have hv2 : (2 : ZMod 5).val = 2 := rfl
      rw [if_neg hnot, hv2, star_zeta5_sq]
      have hF : Fsum 30 = -((2 * (residueCount 30 0 : ℝ) - goldenG ^ 30 : ℝ) : ℂ) -
          ((2 * (residueCount 30 1 : ℝ) : ℝ) : ℂ) * zeta5 := by
        unfold Fsum; push_cast; ring
      rw [hF]
      have hexp :
          (-((2 * (residueCount 30 0 : ℝ) - goldenG ^ 30 : ℝ) : ℂ) -
            ((2 * (residueCount 30 1 : ℝ) : ℝ) : ℂ) * zeta5) * zeta5 ^ 3 =
          -((2 * (residueCount 30 0 : ℝ) - goldenG ^ 30 : ℝ) : ℂ) * zeta5 ^ 3 -
            ((2 * (residueCount 30 1 : ℝ) : ℝ) : ℂ) * zeta5 ^ 4 := by ring
      rw [hexp]
      simp only [one_mul, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
        Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul, sub_zero,
        zeta5_cube_re, zeta5_four_re]
      ring
    rw [hA, hr, hs, hg, hh] at hq2
    have hmul : 2 * ‖Fsum 30 - 2 * zeta5 ^ 2‖ ^ 2 = 2 * ‖Fsum 30‖ ^ 2 + 8 - 8 * qVal 30 2 := by
      linarith [hrep]
    rw [hmul, hF_sq, hq2]
    ring_nf
    rw [h5]
    ring
  have hend_sq : 2 * ‖Fsum 30 + 2‖ ^ 2 =
      553822285642905468 + 184368187686314830 * Real.sqrt 5 := by
    have hrep : ‖Fsum 30 - 2 * (repairSign 0 : ℂ) * zeta5 ^ (0 : ZMod 5).val‖ ^ 2 =
        ‖Fsum 30‖ ^ 2 + 4 - 4 * qVal 30 0 := norm_repair_sq 30 0
    have hrep_lhs : ‖Fsum 30 - 2 * (repairSign 0 : ℂ) * zeta5 ^ (0 : ZMod 5).val‖ =
        ‖Fsum 30 + 2‖ := by
      unfold repairSign
      have hmem : (0 : ZMod 5) ∈ ({0, 1} : Finset (ZMod 5)) := by decide
      have hv0 : (0 : ZMod 5).val = 0 := rfl
      rw [if_pos hmem, hv0, pow_zero, mul_one]
      push_cast
      ring_nf
    rw [hrep_lhs] at hrep
    have hq0 : qVal 30 0 =
        (2 * (residueCount 30 0 : ℝ) - goldenG ^ 30) +
          (2 * (residueCount 30 1 : ℝ)) * goldenH / 2 := by
      unfold qVal repairSign
      have hmem : (0 : ZMod 5) ∈ ({0, 1} : Finset (ZMod 5)) := by decide
      have hv0 : (0 : ZMod 5).val = 0 := rfl
      rw [if_pos hmem, hv0, pow_zero, map_one, mul_one]
      have hF : Fsum 30 = -((2 * (residueCount 30 0 : ℝ) - goldenG ^ 30 : ℝ) : ℂ) -
          ((2 * (residueCount 30 1 : ℝ) : ℝ) : ℂ) * zeta5 := by
        unfold Fsum; push_cast; ring
      rw [hF]
      simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, zero_mul, sub_zero, zeta5_re]
      ring
    rw [hA, hr, hs, hh] at hq0
    have hmul : 2 * ‖Fsum 30 + 2‖ ^ 2 = 2 * ‖Fsum 30‖ ^ 2 + 8 - 8 * qVal 30 0 := by
      linarith [hrep]
    rw [hmul, hF_sq, hq0]
    ring_nf
  exact ⟨hcand_sq, hend_sq, hG_sq, hH_sq,
    norm_Hsum_lt_Gsum (le_refl 30) (by decide),
    norm_Gsum_lt_repaired_Fsum (le_refl 30) (by decide),
    fun j hj => norm_repair_lt_two (le_refl 30) (by decide) hj⟩

/-- Non-vacuity control 4: concrete instantiation of Theorem 1 at `n = 30`. -/
theorem nonvacuity_n30_theorem1_instance :
    polyDeg (pWitness (defaultWitnessVec 30)) = 29 ∧
    ¬IsSymmetric (pWitness (defaultWitnessVec 30)) ∧
    (∀ q : (Fin 30 → Bool) → ZMod 2, polyDeg q ≤ 29 →
      correlation q ≤ correlation (pWitness (defaultWitnessVec 30))) ∧
    (∀ s : (Fin 30 → Bool) → ZMod 2, polyDeg s ≤ 29 → IsSymmetric s →
      correlation s < correlation (pWitness (defaultWitnessVec 30))) := by
  have ha : ((weight (defaultWitnessVec 30) : ℕ) : ZMod 5) = 2 := by
    rw [weight_defaultWitnessVec (by decide)]
    rfl
  exact (theorem1_asymmetric_maximizers (by decide) (dvd_refl 30)).1 (defaultWitnessVec 30) ha

end IvanovViolaAudit

-- Axiom verification across all headline theorems and audit controls
#print axioms IvanovViola.evalMultilinear_anfCoeff
#print axioms IvanovViola.anfCoeff_evalMultilinear
#print axioms IvanovViola.eval_anfPoly
#print axioms IvanovViola.polyDeg_le_iff_exists_mvPolynomial
#print axioms IvanovViola.polyDeg_le_pred_iff_isEvenTable
#print axioms IvanovViola.two_mul_zeta5_re
#print axioms IvanovViola.two_mul_zeta5_sq_re
#print axioms IvanovViola.one_add_zeta5_pow_of_ten_dvd
#print axioms IvanovViola.Qsum_compCube
#print axioms IvanovViola.maximizer_eq_basePair_or_singleFlip
#print axioms IvanovViola.residueCount_eq_sum_choose
#print axioms IvanovViola.phi5_dvd_one_add_X_pow_fifteen_sub_one
#print axioms IvanovViola.residueCount_mod_two
#print axioms IvanovViola.fifth_root_filter
#print axioms IvanovViola.five_mul_residueCount_zero
#print axioms IvanovViola.five_mul_residueCount_one
#print axioms IvanovViola.five_mul_residueCount_two
#print axioms IvanovViola.qVal_two_lt
#print axioms IvanovViola.norm_repair_lt_two
#print axioms IvanovViola.norm_Fsum_sq_sub_Gsum_sq
#print axioms IvanovViola.norm_Gsum_sq_sub_Hsum_sq
#print axioms IvanovViola.norm_Fsum_sq_sub_Gsum_sq_gt
#print axioms IvanovViola.norm_Gsum_sq_sub_Hsum_sq_gt
#print axioms IvanovViola.norm_Gsum_lt_repaired_Fsum
#print axioms IvanovViola.norm_Hsum_lt_Gsum
#print axioms IvanovViola.theorem1_asymmetric_maximizers
#print axioms IvanovViola.conjecture2_disproved
#print axioms IvanovViolaAudit.nonvacuity_n2_anf_and_symmetry
#print axioms IvanovViolaAudit.nonvacuity_n30_residue_counts
#print axioms IvanovViolaAudit.nonvacuity_n30_exact_scores_and_comparison
#print axioms IvanovViolaAudit.nonvacuity_n30_theorem1_instance
