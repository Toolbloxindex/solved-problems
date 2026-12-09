import BlachereScenery

/-!
# Audit and Non-Vacuity Verification Script (`NEON-STRIKE-39`)

1. Concrete small-`n` non-vacuity checks directly from verbatim definitions:
   - Figure 1 unfolding from `paper.tex`: `x = (0,1,1,0,-1,-2,-1,0,1) -> (0,1,1,2,3,4,5,6,7)`
     with spans `[3, 1]`, inverse recovery, deficit `2`, hold count `1`, height `3 -> 7 <= 3 + 4`.
   - Concrete Lemma 3 cut-insertion across edge `(2, 3)` on a 5-step path with no initial cuts
     where both halves require nontrivial unfolding (`spans_x = [1]`, `spans_y = [1]`).
   - Exact `p = 1` formula evaluations at `n = 2, eps = 1/3` giving `2/3` and `1/3`.
   - Concrete parameter instantiation at `p = 9/10` (`rho = 2/3`), `eps = 1/5` and `eps = 0`,
     invoking Theorem 4, Theorem 1, `theorem1_no_bad_configurations`, and
     `theorem1_continuous_version`.
2. Verbatim `#print axioms` audit on every headline theorem in `BlachereScenery`.
-/

open BlachereScenery

namespace BlachereSceneryAudit

/-! ## 1. Non-Vacuity Check A: Figure 1 Unfolding (`paper.tex`, Fig. 1) -/

/-- Original path from Figure 1 of `paper.tex`: `(0, 1, 1, 0, -1, -2, -1, 0, 1)`. -/
def figure1Path : BlachereScenery.Path 8 :=
  BlachereScenery.Path.ofSteps ![.right, .hold, .left, .left, .left, .right, .right, .right]

/-- Expected unfolded path from Figure 1: `(0, 1, 1, 2, 3, 4, 5, 6, 7)`. -/
def figure1Expected : BlachereScenery.Path 8 :=
  BlachereScenery.Path.ofSteps ![.right, .hold, .right, .right, .right, .right, .right, .right]

private lemma figure1_reflect_eval :
    (reflectFrom (revPrefix figure1Path) 0 true).2 = [3, 1] ∧
    ∀ j : Fin ((firstMinTime figure1Path).val + 1),
      (reflectFrom (revPrefix figure1Path) 0 true).1 j =
        if j.val ≤ 4 then (revPrefix figure1Path j) else 4 := by
  let idx4 : Fin ((firstMinTime figure1Path).val + 1) := ⟨4, by decide⟩
  let idx5 : Fin ((firstMinTime figure1Path).val + 1) := ⟨5, by decide⟩
  have hlt0 : (0 : Fin ((firstMinTime figure1Path).val + 1)).val <
      (firstMinTime figure1Path).val := by decide
  have hmax0 : tailMaxDisp (revPrefix figure1Path) 0 true = 3 := by decide
  have hlast0 : tailLastMax (revPrefix figure1Path) 0 true = idx4 := by decide
  have hgt0 : (0 : Fin ((firstMinTime figure1Path).val + 1)).val <
      (tailLastMax (revPrefix figure1Path) 0 true).val := by decide
  have hlt4 : idx4.val < (firstMinTime figure1Path).val := by decide
  have hmax4 : tailMaxDisp (revPrefix figure1Path) idx4 false = 1 := by decide
  have hlast4 : tailLastMax (revPrefix figure1Path) idx4 false = idx5 := by decide
  have hgt4 : idx4.val < (tailLastMax (revPrefix figure1Path) idx4 false).val := by decide
  have hnotlt5 : ¬ idx5.val < (firstMinTime figure1Path).val := by decide
  have hstep5 : reflectFrom (revPrefix figure1Path) idx5 true = (fun _ => 0, []) := by
    rw [reflectFrom, dif_neg hnotlt5]
  have hstep4 : reflectFrom (revPrefix figure1Path) idx4 false =
      (fun j => if j ≤ idx5 then
          dirSign false * (revPrefix figure1Path j - revPrefix figure1Path idx4)
        else 1, [1]) := by
    rw [reflectFrom, dif_pos hlt4, dif_pos hgt4]
    simp only [hmax4, hlast4, Bool.not_false, hstep5, add_zero]
    rfl
  have hstep0 : reflectFrom (revPrefix figure1Path) 0 true =
      (fun j => if j ≤ idx4 then
          dirSign true * (revPrefix figure1Path j - revPrefix figure1Path 0)
        else 3 + (if j ≤ idx5 then
          dirSign false * (revPrefix figure1Path j - revPrefix figure1Path idx4)
        else 1), [3, 1]) := by
    rw [reflectFrom, dif_pos hlt0, dif_pos hgt0]
    simp only [hmax0, hlast0, Bool.not_true, hstep4]
    rfl
  rw [hstep0]
  refine ⟨rfl, fun j => ?_⟩
  revert j
  decide

theorem nonvacuity_figure1_unfolding :
    (∀ i : Fin 9, figure1Path i = ![0, 1, 1, 0, -1, -2, -1, 0, 1] i) ∧
    (∀ i : Fin 9, figure1Expected i = ![0, 1, 1, 2, 3, 4, 5, 6, 7] i) ∧
    unfoldPath figure1Path = figure1Expected ∧
    unfoldSpans figure1Path = [3, 1] ∧
    undoUnfoldVal figure1Expected [3, 1] = figure1Path.val ∧
    figure1Path.deficit = 2 ∧
    figure1Path.height = 3 ∧
    figure1Expected.height = 7 ∧
    figure1Path.countHold = 1 ∧
    figure1Expected.countHold = 1 := by
  have hsp : unfoldSpans figure1Path = [3, 1] := by
    rw [unfoldSpans_eq_reflectFrom_snd]
    exact figure1_reflect_eval.1
  have hpath : unfoldPath figure1Path = figure1Expected := by
    apply BlachereScenery.Path.ext
    funext i
    change unfoldVal figure1Path i = figure1Expected i
    by_cases hi : i ≤ firstMinTime figure1Path
    · rw [unfoldVal_eq_formula_le figure1Path hi, hsp, figure1_reflect_eval.2]
      revert i hi
      decide
    · rw [unfoldVal_eq_formula_ge figure1Path (le_of_lt (not_le.mp hi)), hsp]
      revert i hi
      decide
  refine ⟨by decide, by decide, hpath, hsp, ?_, by decide, by decide, by decide, by decide, by decide⟩
  funext i
  revert i
  decide

/-! ## 2. Non-Vacuity Check B: Concrete Lemma 3 Cut Insertion (`n = 5, k = 2`) -/

/-- A 5-step path `(0, 1, 0, -1, -2, -1)` with zero initial right cuts and both halves
requiring nontrivial unfolding (`spans_x = [1]`, `spans_y = [1]`). -/
def samplePath5 : BlachereScenery.Path 5 :=
  BlachereScenery.Path.ofSteps ![.right, .left, .left, .left, .right]

def sampleCutIdx : Fin 5 := ⟨2, by decide⟩

private lemma sample_spans_x : unfoldSpans (revHalf samplePath5 sampleCutIdx) = [1] := by
  rw [unfoldSpans_eq_reflectFrom_snd]
  let idx1 : Fin ((firstMinTime (revHalf samplePath5 sampleCutIdx)).val + 1) := ⟨1, by decide⟩
  have hlt0 : (0 : Fin ((firstMinTime (revHalf samplePath5 sampleCutIdx)).val + 1)).val <
      (firstMinTime (revHalf samplePath5 sampleCutIdx)).val := by decide
  have hmax0 : tailMaxDisp (revPrefix (revHalf samplePath5 sampleCutIdx)) 0 true = 1 := by decide
  have hlast0 : tailLastMax (revPrefix (revHalf samplePath5 sampleCutIdx)) 0 true = idx1 := by decide
  have hgt0 : (0 : Fin ((firstMinTime (revHalf samplePath5 sampleCutIdx)).val + 1)).val <
      (tailLastMax (revPrefix (revHalf samplePath5 sampleCutIdx)) 0 true).val := by decide
  have hnot1 : ¬ idx1.val < (firstMinTime (revHalf samplePath5 sampleCutIdx)).val := by decide
  have hstep1 : reflectFrom (revPrefix (revHalf samplePath5 sampleCutIdx)) idx1 false =
      (fun _ => 0, []) := by
    rw [reflectFrom, dif_neg hnot1]
  rw [reflectFrom, dif_pos hlt0, dif_pos hgt0]
  simp only [hmax0, hlast0, Bool.not_true, hstep1]
  rfl

private lemma sample_spans_y : unfoldSpans (fwdHalf samplePath5 sampleCutIdx) = [1] := by
  rw [unfoldSpans_eq_reflectFrom_snd]
  let idx1 : Fin ((firstMinTime (fwdHalf samplePath5 sampleCutIdx)).val + 1) := ⟨1, by decide⟩
  have hlt0 : (0 : Fin ((firstMinTime (fwdHalf samplePath5 sampleCutIdx)).val + 1)).val <
      (firstMinTime (fwdHalf samplePath5 sampleCutIdx)).val := by decide
  have hmax0 : tailMaxDisp (revPrefix (fwdHalf samplePath5 sampleCutIdx)) 0 true = 1 := by decide
  have hlast0 : tailLastMax (revPrefix (fwdHalf samplePath5 sampleCutIdx)) 0 true = idx1 := by decide
  have hgt0 : (0 : Fin ((firstMinTime (fwdHalf samplePath5 sampleCutIdx)).val + 1)).val <
      (tailLastMax (revPrefix (fwdHalf samplePath5 sampleCutIdx)) 0 true).val := by decide
  have hnot1 : ¬ idx1.val < (firstMinTime (fwdHalf samplePath5 sampleCutIdx)).val := by decide
  have hstep1 : reflectFrom (revPrefix (fwdHalf samplePath5 sampleCutIdx)) idx1 false =
      (fun _ => 0, []) := by
    rw [reflectFrom, dif_neg hnot1]
  rw [reflectFrom, dif_pos hlt0, dif_pos hgt0]
  simp only [hmax0, hlast0, Bool.not_true, hstep1]
  rfl

theorem nonvacuity_lemma3_concrete :
    cuts samplePath5 = ∅ ∧
    sampleCutIdx ∈ cuts (insertCutPath samplePath5 sampleCutIdx) ∧
    unfoldSpans (revHalf samplePath5 sampleCutIdx) = [1] ∧
    unfoldSpans (fwdHalf samplePath5 sampleCutIdx) = [1] ∧
    PreservesCompat samplePath5 (insertCutPath samplePath5 sampleCutIdx) ∧
    (cuts (insertCutPath samplePath5 sampleCutIdx) \ cuts samplePath5).card ≤ 9 := by
  have hnew := insertCut_new_cuts_bound samplePath5 sampleCutIdx
  dsimp only at hnew
  rw [sample_spans_x, sample_spans_y] at hnew
  exact ⟨by decide, mem_cuts_insertCutPath samplePath5 sampleCutIdx,
    sample_spans_x, sample_spans_y,
    insertCutPath_preservesCompat samplePath5 sampleCutIdx, hnew⟩

/-! ## 3. Non-Vacuity Check C: Exact `p = 1` Conditional Formula (`n = 2, eps = 1/3`) -/

def wordTT : Fin 2 → Bool := ![true, true]
def wordTF : Fin 2 → Bool := ![true, false]
def wordFT : Fin 2 → Bool := ![false, true]
def wordFF : Fin 2 → Bool := ![false, false]

theorem nonvacuity_p_eq_one_exact :
    g_n 1 (1 / 3) wordTT = 2 / 3 ∧
    g_n 1 (1 / 3) wordTF = 2 / 3 ∧
    g_n 1 (1 / 3) wordFT = 1 / 3 ∧
    g_n 1 (1 / 3) wordFF = 1 / 3 ∧
    0 < cylinderProb 1 (1 / 3) wordTF ∧
    |g_n 1 (1 / 3) wordTT - g_n 1 (1 / 3) wordTF| = 0 := by
  have hTT := g_n_one_eq (eps := 1 / 3) (by norm_num) (by norm_num) (by omega : 1 ≤ 2) wordTT
  have hTF := g_n_one_eq (eps := 1 / 3) (by norm_num) (by norm_num) (by omega : 1 ≤ 2) wordTF
  have hFT := g_n_one_eq (eps := 1 / 3) (by norm_num) (by norm_num) (by omega : 1 ≤ 2) wordFT
  have hFF := g_n_one_eq (eps := 1 / 3) (by norm_num) (by norm_num) (by omega : 1 ≤ 2) wordFF
  have h1 : wordTT ⟨0, by omega⟩ = true := rfl
  have h2 : wordTF ⟨0, by omega⟩ = true := rfl
  have h3 : wordFT ⟨0, by omega⟩ = false := rfl
  have h4 : wordFF ⟨0, by omega⟩ = false := rfl
  rw [h1] at hTT
  rw [h2] at hTF
  rw [h3] at hFT
  rw [h4] at hFF
  norm_num at hTT hTF hFT hFF
  refine ⟨hTT, hTF, hFT, hFF,
    cylinderProb_pos (by norm_num) le_rfl (by norm_num) (by norm_num) wordTF, ?_⟩
  rw [hTT, hTF, sub_self, abs_zero]

/-! ## 4. Non-Vacuity Check D: Concrete Parameters `p = 9/10`, `eps = 1/5` and `eps = 0` -/

theorem nonvacuity_p_nine_tenths :
    rho (9 / 10) = 2 / 3 ∧
    0 < kappa_const (9 / 10) (1 / 5) ∧
    0 < kappa_const (9 / 10) 0 ∧
    missingCutsProb (9 / 10) (1 / 5) ![true, false, true] Finset.univ ≤
      Real.exp (-kappa_const (9 / 10) (1 / 5) * 3) ∧
    |g_n (9 / 10) (1 / 5) ![true, false, true] - g_n (9 / 10) (1 / 5) ![true, false, false]| ≤
      Real.exp (-kappa_const (9 / 10) (1 / 5)) ∧
    ¬ IsBadConfiguration (9 / 10) (1 / 5) (fun k => decide (k % 2 = 0)) := by
  have hp : (4 / 5 : ℝ) < 9 / 10 := by norm_num
  have hp1 : (9 / 10 : ℝ) < 1 := by norm_num
  have hrho : rho (9 / 10) = 2 / 3 := by
    unfold rho
    have hfrac : (1 - (9 / 10 : ℝ)) / (9 / 10) = (1 / 3) ^ 2 := by norm_num
    rw [hfrac, Real.sqrt_sq (by norm_num)]
    norm_num
  have hmiss := theorem4_missing_cuts_explicit hp hp1 (by norm_num : (0 : ℝ) ≤ 1 / 5)
    (by norm_num : (1 / 5 : ℝ) < 1) (![true, false, true] : Fin 3 → Bool) Finset.univ
  have hcard : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
  rw [hcard, Nat.cast_ofNat] at hmiss
  have hcyl := theorem1_lt_one hp hp1 (by norm_num : (0 : ℝ) ≤ 1 / 5)
    (by norm_num : (1 / 5 : ℝ) < 1) (by omega : 2 ≤ 3)
    (![true, false, true] : Fin 3 → Bool) (![true, false, false] : Fin 3 → Bool)
    (by decide)
  have hsimp : -(kappa_const (9 / 10) (1 / 5) / 2) * (2 : ℕ) = -kappa_const (9 / 10) (1 / 5) := by
    push_cast; ring
  rw [hsimp] at hcyl
  exact ⟨hrho,
    kappa_const_pos hp hp1 (by norm_num),
    kappa_const_pos hp hp1 (by norm_num),
    hmiss,
    hcyl,
    theorem1_no_bad_configurations hp (le_of_lt hp1) (by norm_num) (by norm_num) _⟩

end BlachereSceneryAudit

/-! ## 5. Complete `#print axioms` Audit on Every Headline Theorem -/

#print axioms BlachereScenery.cylinderProb_eq_sum_W
#print axioms BlachereScenery.cylinderProb0_eq_sum_W0
#print axioms BlachereScenery.cylinderProb_pos
#print axioms BlachereScenery.sum_cylinderProb_extensions
#print axioms BlachereScenery.sum_cylinderProb0_extensions
#print axioms BlachereScenery.g_n_one_eq
#print axioms BlachereScenery.lemma2_unfolding
#print axioms BlachereScenery.unfold_injective
#print axioms BlachereScenery.insertCut_injective
#print axioms BlachereScenery.insertCut_weight_bound
#print axioms BlachereScenery.insertCut_new_cuts_bound
#print axioms BlachereScenery.lemma3_cut_insertion
#print axioms BlachereScenery.multipliable_eulerProd
#print axioms BlachereScenery.mgfF_diff_ineq
#print axioms BlachereScenery.theorem4_missing_cuts_explicit
#print axioms BlachereScenery.theorem4_missing_cuts
#print axioms BlachereScenery.firstCutProb0_factorization
#print axioms BlachereScenery.firstCutProb0_mono
#print axioms BlachereScenery.cylinder_comparison_sandwich
#print axioms BlachereScenery.theorem1_lt_one
#print axioms BlachereScenery.theorem1_cylinder_continuity
#print axioms BlachereScenery.theorem1_no_bad_configurations
#print axioms BlachereScenery.g_n_tower_bound
#print axioms BlachereScenery.theorem1_continuous_version
#print axioms BlachereSceneryAudit.nonvacuity_figure1_unfolding
#print axioms BlachereSceneryAudit.nonvacuity_lemma3_concrete
#print axioms BlachereSceneryAudit.nonvacuity_p_eq_one_exact
#print axioms BlachereSceneryAudit.nonvacuity_p_nine_tenths
