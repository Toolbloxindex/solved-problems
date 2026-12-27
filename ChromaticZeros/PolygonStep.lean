module

public import ChromaticZeros.SecondOrder
public import ChromaticZeros.PolygonHelpers

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace ChromaticZeros

open Finset BigOperators
open scoped Classical

/-! ## Scaled real bin parameters and normalization geometry -/

/-- Scaled `x = xnum / xden` in ℝ (`1/C` continuously, `d/ρ_Δ` discretely). -/
noncomputable def binXReal (b : BinSpec) : ℝ :=
  (binXNum b : ℝ) / (binXDen b : ℝ)

/-- Scaled `a = b.a / S` in ℝ. -/
noncomputable def binAReal (b : BinSpec) : ℝ :=
  (b.a : ℝ) / (scaleS : ℝ)

/-- Scaled `L = b.limit / S` in ℝ. -/
noncomputable def binLReal (b : BinSpec) : ℝ :=
  (b.limit : ℝ) / (scaleS : ℝ)

/-- Scaled cutoff `T = b.endIdx / b.n` in ℝ. -/
noncomputable def binTReal (b : BinSpec) : ℝ :=
  (b.endIdx : ℝ) / (b.n : ℝ)

/-- Scaled secant factor `σ = binSecant b / S` in ℝ. -/
noncomputable def binSecantReal (b : BinSpec) : ℝ :=
  (binSecant b : ℝ) / (scaleS : ℝ)

/-- Scaled ratio cap `U_* = binUmax b / S` in ℝ. -/
noncomputable def binUmaxReal (b : BinSpec) : ℝ :=
  (binUmax b : ℝ) / (scaleS : ℝ)

lemma hiRat_ge_real (num den : ℤ) (hden : 0 < den) :
    (num : ℝ) / (den : ℝ) ≤ ((hiRat num den : ℤ) : ℝ) / (scaleS : ℝ) := by
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hS := scaleS_pos
  have hc := real_le_cdiv (num * scaleS) den hden
  unfold hiRat
  rw [le_div_iff₀ hS]
  calc (num : ℝ) / (den : ℝ) * (scaleS : ℝ)
      = ((num * scaleS : ℤ) : ℝ) / (den : ℝ) := by push_cast; ring
    _ ≤ ((cdiv (num * scaleS) den : ℤ) : ℝ) := hc

lemma intPow_cast (a : ℤ) : ∀ n : ℕ, ((intPow a n : ℤ) : ℝ) = ((a : ℝ)) ^ n
  | 0 => by simp [intPow]
  | n + 1 => by simp [intPow, pow_succ', intPow_cast a n]

lemma intPow_pos {a : ℤ} (ha : 0 < a) : ∀ n : ℕ, 0 < intPow a n
  | 0 => by simp [intPow]
  | n + 1 => mul_pos ha (intPow_pos ha n)

lemma BinData.hxReal_pos {b : BinSpec} (B : BinData b) : 0 < binXReal b :=
  div_pos (by exact_mod_cast B.hxnum_pos) (by exact_mod_cast B.hxden_pos)

lemma BinData.haReal_pos {b : BinSpec} (B : BinData b) : 0 < binAReal b :=
  div_pos (by exact_mod_cast B.ha0) scaleS_pos

lemma BinData.hLReal_ge_one {b : BinSpec} (B : BinData b) : 1 ≤ binLReal b := by
  unfold binLReal
  rw [one_le_div scaleS_pos]
  exact_mod_cast B.hlimit

lemma BinData.hTReal_nonneg {b : BinSpec} (B : BinData b) : 0 ≤ binTReal b :=
  div_nonneg (Nat.cast_nonneg _) (by exact_mod_cast B.hn_pos.le)

lemma projDir_neg (φ : ℝ) (w : ℂ) : projDir φ (-w) = -projDir φ w := by
  have h1 : (-w : ℂ) = ((-1 : ℝ) : ℂ) * w := by push_cast; ring
  rw [h1, projDir_ofReal_mul]; ring

lemma zipWith_getD_eq {α : Type*} (f : α → α → α) (xs ys : List α) (d : α)
    {m : ℕ} (hm1 : m < xs.length) (hm2 : m < ys.length) :
    (List.zipWith f xs ys).getD m d = f (xs.getD m d) (ys.getD m d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith,
    List.getElem?_eq_getElem hm1, List.getElem?_eq_getElem hm2, Option.getD_some]

lemma map_getD_eq {α β : Type*} (f : α → β) (xs : List α) (d1 : α) (d2 : β)
    {m : ℕ} (hm : m < xs.length) :
    (xs.map f).getD m d2 = f (xs.getD m d1) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hm, Option.map_some, Option.getD_some]

lemma BinData.humax_pos {b : BinSpec} (B : BinData b) : 0 < binUmax b := by
  have hsec_ge1 := B.hsecant_ge_one
  have hsec_pos : (0 : ℝ) < (binSecant b : ℝ) := by
    have h := scaleS_pos; have h1 := (one_le_div h).mp hsec_ge1; linarith
  have hsecZ : 0 < binSecant b := by exact_mod_cast hsec_pos
  have hmax_pos : 0 < maxInt scaleS (listMax (b.table.getD b.n [])) := by
    rw [maxInt_eq]; exact lt_of_lt_of_le (by decide : (0 : ℤ) < scaleS) (le_max_left _ _)
  unfold binUmax mulUp
  have hprod : (0 : ℝ) < ((maxInt scaleS (listMax (b.table.getD b.n [])) * binSecant b : ℤ) : ℝ) / (scaleS : ℝ) :=
    div_pos (by exact_mod_cast mul_pos hmax_pos hsecZ) scaleS_pos
  have hc := real_le_cdiv (maxInt scaleS (listMax (b.table.getD b.n [])) * binSecant b) scaleS (by decide)
  exact_mod_cast lt_of_lt_of_le hprod hc

lemma BinData.humaxReal_pos {b : BinSpec} (B : BinData b) : 0 < binUmaxReal b :=
  div_pos (by exact_mod_cast B.humax_pos) scaleS_pos

lemma BinData.hsecant_pos {b : BinSpec} (B : BinData b) : 0 < binSecant b := by
  have hsec_ge1 := B.hsecant_ge_one
  have hS := scaleS_pos
  have hpos : (0 : ℝ) < (binSecant b : ℝ) := by
    have h1 := (one_le_div hS).mp hsec_ge1; linarith
  exact_mod_cast hpos

lemma BinData.humaxReal_ge_one {b : BinSpec} (B : BinData b) : 1 ≤ binUmaxReal b := by
  have hmax_ge : (1 : ℝ) ≤ (maxInt scaleS (listMax (b.table.getD b.n [])) : ℝ) / (scaleS : ℝ) := by
    rw [one_le_div scaleS_pos, maxInt_eq]
    exact_mod_cast le_max_left scaleS (listMax (b.table.getD b.n []))
  have hsec_ge := B.hsecant_ge_one
  calc (1 : ℝ) ≤ ((maxInt scaleS (listMax (b.table.getD b.n [])) : ℝ) / (scaleS : ℝ)) *
          ((binSecant b : ℝ) / (scaleS : ℝ)) := by nlinarith
    _ ≤ ((mulUp (maxInt scaleS (listMax (b.table.getD b.n []))) (binSecant b) : ℤ) : ℝ) / (scaleS : ℝ) :=
        mul_le_mulUp_real _ _

lemma BinData.hc2_ge {b : BinSpec} (B : BinData b) :
    (binXReal b) ^ 2 / (binAReal b) ^ 2 ≤ ((binC2 b : ℤ) : ℝ) / (scaleS : ℝ) := by
  have hS := scaleS_pos
  have hdenZ : 0 < binXDen b * binXDen b * b.a * b.a :=
    mul_pos (mul_pos (mul_pos B.hxden_pos B.hxden_pos) B.ha0) B.ha0
  have hc := real_le_cdiv (binXNum b * binXNum b * scaleS * scaleS * scaleS)
    (binXDen b * binXDen b * b.a * b.a) hdenZ
  have hxden_ne : (binXDen b : ℝ) ≠ 0 := by exact_mod_cast B.hxden_pos.ne'
  have ha_ne : (b.a : ℝ) ≠ 0 := by exact_mod_cast B.ha0.ne'
  unfold binXReal binAReal binC2
  calc ((binXNum b : ℝ) / (binXDen b : ℝ)) ^ 2 / ((b.a : ℝ) / (scaleS : ℝ)) ^ 2
      = (((binXNum b * binXNum b * scaleS * scaleS * scaleS : ℤ) : ℝ) /
          ((binXDen b * binXDen b * b.a * b.a : ℤ) : ℝ)) / (scaleS : ℝ) := by
          push_cast; field_simp [hxden_ne, ha_ne, hS.ne']
    _ ≤ ((cdiv (binXNum b * binXNum b * scaleS * scaleS * scaleS)
            (binXDen b * binXDen b * b.a * b.a) : ℤ) : ℝ) / (scaleS : ℝ) :=
        div_le_div_of_nonneg_right hc hS.le

lemma BinData.hsmall_le {b : BinSpec} (B : BinData b) :
    ((binSmall b : ℤ) : ℝ) / (scaleS : ℝ) ≤ (binXReal b) ^ 2 / (binUmaxReal b) ^ 2 := by
  have hS := scaleS_pos
  have hdenZ : 0 < binXDen b * binXDen b * binUmax b * binUmax b :=
    mul_pos (mul_pos (mul_pos B.hxden_pos B.hxden_pos) B.humax_pos) B.humax_pos
  have hf := fdiv_le_real (binXNum b * binXNum b * scaleS * scaleS * scaleS)
    (binXDen b * binXDen b * binUmax b * binUmax b) hdenZ
  have hxden_ne : (binXDen b : ℝ) ≠ 0 := by exact_mod_cast B.hxden_pos.ne'
  have hu_ne : (binUmax b : ℝ) ≠ 0 := by exact_mod_cast B.humax_pos.ne'
  unfold binXReal binUmaxReal binSmall
  calc ((fdiv (binXNum b * binXNum b * scaleS * scaleS * scaleS)
          (binXDen b * binXDen b * binUmax b * binUmax b) : ℤ) : ℝ) / (scaleS : ℝ)
      ≤ (((binXNum b * binXNum b * scaleS * scaleS * scaleS : ℤ) : ℝ) /
          ((binXDen b * binXDen b * binUmax b * binUmax b : ℤ) : ℝ)) / (scaleS : ℝ) :=
        div_le_div_of_nonneg_right hf hS.le
    _ = ((binXNum b : ℝ) / (binXDen b : ℝ)) ^ 2 / ((binUmax b : ℝ) / (scaleS : ℝ)) ^ 2 := by
        push_cast; field_simp [hxden_ne, hu_ne, hS.ne']

lemma curv_mul_le {b : BinSpec} (B : BinData b) {r1 r2 : ℝ}
    (hr1_lo : binAReal b ≤ r1) (hr1_hi : r1 ≤ binUmaxReal b)
    (hr2_lo : binAReal b ≤ r2) (hr2_hi : r2 ≤ binUmaxReal b) (v : ℤ) :
    ((binXReal b) ^ 2 / (r1 * r2)) * ((v : ℝ) / (scaleS : ℝ)) ≤
      ((mulUp (if v ≥ 0 then binC2 b else binSmall b) v : ℤ) : ℝ) / (scaleS : ℝ) := by
  have ha0 := B.haReal_pos
  have hu0 := B.humaxReal_pos
  have hr1_pos : 0 < r1 := lt_of_lt_of_le ha0 hr1_lo
  have hr2_pos : 0 < r2 := lt_of_lt_of_le ha0 hr2_lo
  have hx2_nn : 0 ≤ (binXReal b) ^ 2 := sq_nonneg _
  split_ifs with hv
  · have hvR : (0 : ℝ) ≤ (v : ℝ) / (scaleS : ℝ) := div_nonneg (by exact_mod_cast hv) scaleS_pos.le
    have hprod_lo : (binAReal b) ^ 2 ≤ r1 * r2 := by rw [sq]; exact mul_le_mul hr1_lo hr2_lo ha0.le hr1_pos.le
    have hrat : (binXReal b) ^ 2 / (r1 * r2) ≤ (binXReal b) ^ 2 / (binAReal b) ^ 2 :=
      div_le_div_of_nonneg_left hx2_nn (sq_pos_of_pos ha0) hprod_lo
    calc ((binXReal b) ^ 2 / (r1 * r2)) * ((v : ℝ) / (scaleS : ℝ))
        ≤ ((binC2 b : ℝ) / (scaleS : ℝ)) * ((v : ℝ) / (scaleS : ℝ)) :=
          mul_le_mul_of_nonneg_right (hrat.trans B.hc2_ge) hvR
      _ ≤ ((mulUp (binC2 b) v : ℤ) : ℝ) / (scaleS : ℝ) := mul_le_mulUp_real _ _
  · have hvR : (v : ℝ) / (scaleS : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (le_of_lt (not_le.mp hv))) scaleS_pos.le
    have hprod_hi : r1 * r2 ≤ (binUmaxReal b) ^ 2 := by
      rw [sq]; exact mul_le_mul hr1_hi hr2_hi hr2_pos.le hu0.le
    have hrat : (binXReal b) ^ 2 / (binUmaxReal b) ^ 2 ≤ (binXReal b) ^ 2 / (r1 * r2) :=
      div_le_div_of_nonneg_left hx2_nn (mul_pos hr1_pos hr2_pos) hprod_hi
    calc ((binXReal b) ^ 2 / (r1 * r2)) * ((v : ℝ) / (scaleS : ℝ))
        ≤ ((binSmall b : ℝ) / (scaleS : ℝ)) * ((v : ℝ) / (scaleS : ℝ)) :=
          mul_le_mul_of_nonpos_right (B.hsmall_le.trans hrat) hvR
      _ ≤ ((mulUp (binSmall b) v : ℤ) : ℝ) / (scaleS : ℝ) := mul_le_mulUp_real _ _

/-! ## Normalization and phase-rotation identities -/

lemma scale_div_q_eq {b : BinSpec} {q : ℂ} (hq : q ≠ 0) {θ scale : ℝ}
    (hz : ((‖q‖ : ℂ) / q) = Complex.exp (Complex.I * (θ : ℂ)))
    (hscale : scale / ‖q‖ = binXReal b) :
    (scale : ℂ) / q = (binXReal b : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
  have hqn : (‖q‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hq)
  rw [← hz, ← hscale]
  push_cast
  field_simp [hq, hqn]

lemma projDir_neg_scale_div_q_le_linStep {b : BinSpec} (B : BinData b) {q : ℂ} (hq : q ≠ 0)
    {θ scale : ℝ} (hz : ((‖q‖ : ℂ) / q) = Complex.exp (Complex.I * (θ : ℂ)))
    (hscale : scale / ‖q‖ = binXReal b)
    (hθ1 : binAngle b.left ≤ θ) (hθ2 : θ ≤ binAngle b.right)
    {k : ℕ} (hk : k < b.m) :
    projDir (gridDir b k) (-(scale : ℂ) / q) ≤
      (((binLinStep b).getD k 0 : ℝ) / (scaleS : ℝ)) * (b.n : ℝ) := by
  have hsq := scale_div_q_eq hq hz hscale
  have hneg : -(scale : ℂ) / q = ((binXReal b : ℂ)) * Complex.exp (Complex.I * ((θ + Real.pi : ℝ) : ℂ)) := by
    rw [neg_div, hsq]
    have hexp : Complex.exp (Complex.I * ((θ + Real.pi : ℝ) : ℂ)) = -Complex.exp (Complex.I * (θ : ℂ)) := by
      push_cast; rw [mul_add, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]; ring
    rw [hexp]; ring
  rw [hneg, projDir_ofReal_mul]
  have hproj_exp : projDir (gridDir b k) (Complex.exp (Complex.I * ((θ + Real.pi : ℝ) : ℂ))) =
      Real.cos (θ + Real.pi - gridDir b k) := by
    have h1 := projDir_rot_mul (gridDir b k) (θ + Real.pi) 1
    rw [mul_one, projDir_one] at h1
    rw [mul_comm Complex.I _, h1, ← Real.cos_neg]; congr 1; ring
  rw [hproj_exp]
  set kh : ℤ := Int.ofNat k * gridStep b
  have hlo : (((b.left - kh + halfTurnP : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) ≤ θ + Real.pi - gridDir b k := by
    unfold binAngle at hθ1; unfold gridDir
    have hP := halfTurnP_pos.ne'
    have hcast : ((b.left - kh + halfTurnP : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ) =
        (b.left : ℝ) * Real.pi / (halfTurnP : ℝ) + Real.pi -
        ((k : ℝ) * (gridStep b : ℝ) * Real.pi / (halfTurnP : ℝ)) := by
      dsimp [kh]; push_cast; field_simp [hP]; ring
    rw [hcast]; simp only [Int.cast_natCast]; linarith
  have hhi : θ + Real.pi - gridDir b k ≤ (((b.right - kh + halfTurnP : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) := by
    unfold binAngle at hθ2; unfold gridDir
    have hP := halfTurnP_pos.ne'
    have hcast : ((b.right - kh + halfTurnP : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ) =
        (b.right : ℝ) * Real.pi / (halfTurnP : ℝ) + Real.pi -
        ((k : ℝ) * (gridStep b : ℝ) * Real.pi / (halfTurnP : ℝ)) := by
      dsimp [kh]; push_cast; field_simp [hP]; ring
    rw [hcast]; simp only [Int.cast_natCast]; linarith
  have hcm := cos_le_cosMax (b.left - kh + halfTurnP) (b.right - kh + halfTurnP) _ hlo hhi
  set cm := cosMax (b.left - kh + halfTurnP) (b.right - kh + halfTurnP)
  have hget : (binLinStep b).getD k 0 = cdiv (cdiv (binXNum b * cm) (binXDen b)) (Int.ofNat b.n) := by
    unfold binLinStep; simp [List.getD_eq_getElem?_getD, hk, kh, cm]
  rw [hget]
  have h1 := real_le_cdiv (binXNum b * cm) (binXDen b) B.hxden_pos
  have h2 := real_le_cdiv (cdiv (binXNum b * cm) (binXDen b)) (Int.ofNat b.n) (Int.natCast_pos.mpr B.hn_pos)
  have hnR : (0 : ℝ) < (b.n : ℝ) := by exact_mod_cast B.hn_pos
  have hS := scaleS_pos
  calc binXReal b * Real.cos (θ + Real.pi - gridDir b k)
      ≤ binXReal b * ((cm : ℝ) / (scaleS : ℝ)) := mul_le_mul_of_nonneg_left hcm B.hxReal_pos.le
    _ = (((binXNum b * cm : ℤ) : ℝ) / (binXDen b : ℝ)) / (scaleS : ℝ) := by
        unfold binXReal; push_cast; ring
    _ ≤ ((cdiv (binXNum b * cm) (binXDen b) : ℤ) : ℝ) / (scaleS : ℝ) :=
        div_le_div_of_nonneg_right h1 hS.le
    _ = (((cdiv (binXNum b * cm) (binXDen b) : ℤ) : ℝ) / (b.n : ℝ)) / (scaleS : ℝ) * (b.n : ℝ) := by
        field_simp [hnR.ne', hS.ne']
    _ ≤ (((cdiv (cdiv (binXNum b * cm) (binXDen b)) (Int.ofNat b.n) : ℤ) : ℝ) / (scaleS : ℝ)) * (b.n : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ hnR.le
        exact div_le_div_of_nonneg_right (by simpa using h2) hS.le

lemma neg_projDir_neg_scale_div_q_le_slope {b : BinSpec} (B : BinData b) {q : ℂ} (hq : q ≠ 0)
    {θ scale : ℝ} (hz : ((‖q‖ : ℂ) / q) = Complex.exp (Complex.I * (θ : ℂ)))
    (hscale : scale / ‖q‖ = binXReal b)
    (hθ1 : binAngle b.left ≤ θ) (hθ2 : θ ≤ binAngle b.right) :
    -projDir (binAngle b.p) (-(scale : ℂ) / q) ≤ ((binSlope b : ℤ) : ℝ) / (scaleS : ℝ) := by
  have hsq := scale_div_q_eq hq hz hscale
  have hneg : -projDir (binAngle b.p) (-(scale : ℂ) / q) = projDir (binAngle b.p) ((scale : ℂ) / q) := by
    rw [neg_div, projDir_neg, neg_neg]
  rw [hneg, hsq, projDir_ofReal_mul]
  have hproj_exp : projDir (binAngle b.p) (Complex.exp (Complex.I * (θ : ℂ))) =
      Real.cos (θ - binAngle b.p) := by
    have h1 := projDir_rot_mul (binAngle b.p) θ 1
    rw [mul_one, projDir_one] at h1
    rw [mul_comm Complex.I _, h1, ← Real.cos_neg]; congr 1; ring
  rw [hproj_exp]
  have hlo : (((b.left - b.p : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) ≤ θ - binAngle b.p := by
    unfold binAngle at hθ1 ⊢
    have heq : ((b.left - b.p : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ) =
        (b.left : ℝ) * Real.pi / (halfTurnP : ℝ) - (b.p : ℝ) * Real.pi / (halfTurnP : ℝ) := by
      push_cast; ring
    rw [heq]; linarith
  have hhi : θ - binAngle b.p ≤ (((b.right - b.p : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) := by
    unfold binAngle at hθ2 ⊢
    have heq : ((b.right - b.p : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ) =
        (b.right : ℝ) * Real.pi / (halfTurnP : ℝ) - (b.p : ℝ) * Real.pi / (halfTurnP : ℝ) := by
      push_cast; ring
    rw [heq]; linarith
  have hcm := cos_le_cosMax (b.left - b.p) (b.right - b.p) _ hlo hhi
  have hcm_le : Real.cos (θ - binAngle b.p) ≤
      ((maxInt 0 (cosMax (b.left - b.p) (b.right - b.p)) : ℤ) : ℝ) / (scaleS : ℝ) := by
    refine hcm.trans (div_le_div_of_nonneg_right ?_ scaleS_pos.le)
    rw [maxInt_eq]; exact_mod_cast le_max_right 0 _
  have hcm_nn : (0 : ℝ) ≤ ((maxInt 0 (cosMax (b.left - b.p) (b.right - b.p)) : ℤ) : ℝ) / (scaleS : ℝ) := by
    apply div_nonneg _ scaleS_pos.le
    rw [maxInt_eq]; exact_mod_cast le_max_left 0 (cosMax (b.left - b.p) (b.right - b.p))
  have hxhi : binXReal b ≤ ((hiRat (binXNum b) (binXDen b) : ℤ) : ℝ) / (scaleS : ℝ) :=
    hiRat_ge_real (binXNum b) (binXDen b) B.hxden_pos
  unfold binSlope
  calc binXReal b * Real.cos (θ - binAngle b.p)
      ≤ binXReal b * (((maxInt 0 (cosMax (b.left - b.p) (b.right - b.p)) : ℤ) : ℝ) / (scaleS : ℝ)) :=
        mul_le_mul_of_nonneg_left hcm_le B.hxReal_pos.le
    _ ≤ (((hiRat (binXNum b) (binXDen b) : ℤ) : ℝ) / (scaleS : ℝ)) *
        (((maxInt 0 (cosMax (b.left - b.p) (b.right - b.p)) : ℤ) : ℝ) / (scaleS : ℝ)) :=
        mul_le_mul_of_nonneg_right hxhi hcm_nn
    _ ≤ ((mulUp (hiRat (binXNum b) (binXDen b)) (maxInt 0 (cosMax (b.left - b.p) (b.right - b.p))) : ℤ) : ℝ) / (scaleS : ℝ) :=
        mul_le_mulUp_real _ _

lemma projDir_pairCurv_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {p : V → V → ℝ} {b : BinSpec} {q : ℂ} (hq : q ≠ 0)
    {θ scale : ℝ} (hz : ((‖q‖ : ℂ) / q) = Complex.exp (Complex.I * (θ : ℂ)))
    (hscale : scale / ‖q‖ = binXReal b)
    (S : Finset V) (i j : V) (A : V → ℝ)
    (hR1 : delRatio G p q S i ≠ 0) (hR2 : delRatio G p q (S.erase i) j ≠ 0) (α : ℝ) :
    projDir α (pairCurv G p q scale S i j A) =
      ((binXReal b) ^ 2 / (‖delRatio G p q S i‖ * ‖delRatio G p q (S.erase i) j‖)) *
        projDir (α + Complex.arg (delRatio G p q S i) + Complex.arg (delRatio G p q (S.erase i) j) - 2 * θ)
          (fieldQ G p q ((S.erase i).erase j) (fieldOr (fieldOr A (nbhdField p i)) (nbhdField p j))) := by
  set R1 := delRatio G p q S i
  set R2 := delRatio G p q (S.erase i) j
  set Q := fieldQ G p q ((S.erase i).erase j) (fieldOr (fieldOr A (nbhdField p i)) (nbhdField p j))
  have hsq := scale_div_q_eq hq hz hscale
  have hsq2 : (scale : ℂ) ^ 2 / q ^ 2 = ((binXReal b : ℂ) ^ 2) * Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) := by
    calc (scale : ℂ) ^ 2 / q ^ 2 = ((scale : ℂ) / q) ^ 2 := by ring
      _ = ((binXReal b : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ 2 := by rw [hsq]
      _ = (binXReal b : ℂ) ^ 2 * (Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))) := by ring
      _ = (binXReal b : ℂ) ^ 2 * Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
  have hpol1 : R1 = (‖R1‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg R1 : ℂ)) := by
    have h := (Complex.norm_mul_exp_arg_mul_I R1).symm
    rwa [mul_comm (Complex.arg R1 : ℂ) Complex.I] at h
  have hpol2 : R2 = (‖R2‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg R2 : ℂ)) := by
    have h := (Complex.norm_mul_exp_arg_mul_I R2).symm
    rwa [mul_comm (Complex.arg R2 : ℂ) Complex.I] at h
  have hn1 : (‖R1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hR1)
  have hn2 : (‖R2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hR2)
  have hpc : pairCurv G p q scale S i j A =
      (((binXReal b) ^ 2 / (‖R1‖ * ‖R2‖) : ℝ) : ℂ) *
        (Complex.exp (((2 * θ - Complex.arg R1 - Complex.arg R2 : ℝ) : ℂ) * Complex.I) * Q) := by
    have hpc0 : pairCurv G p q scale S i j A = ((scale : ℂ) ^ 2 / q ^ 2) * Q / (R1 * R2) := rfl
    rw [hpc0, hsq2]
    conv_lhs => rw [hpol1, hpol2]
    have hexp_div : Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) /
        (Complex.exp (Complex.I * (Complex.arg R1 : ℂ)) * Complex.exp (Complex.I * (Complex.arg R2 : ℂ))) =
        Complex.exp (((2 * θ - Complex.arg R1 - Complex.arg R2 : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_sub]; congr 1; push_cast; ring
    have he1 := Complex.exp_ne_zero (Complex.I * (Complex.arg R1 : ℂ))
    have he2 := Complex.exp_ne_zero (Complex.I * (Complex.arg R2 : ℂ))
    push_cast
    calc (binXReal b : ℂ) ^ 2 * Complex.exp (Complex.I * (2 * (θ : ℂ))) * Q /
            ((‖R1‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg R1 : ℂ)) *
              ((‖R2‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg R2 : ℂ))))
        = ((binXReal b : ℂ) ^ 2 / ((‖R1‖ : ℂ) * (‖R2‖ : ℂ))) *
            ((Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) /
              (Complex.exp (Complex.I * (Complex.arg R1 : ℂ)) * Complex.exp (Complex.I * (Complex.arg R2 : ℂ)))) * Q) := by
            push_cast; field_simp [hn1, hn2, he1, he2]
      _ = ((binXReal b : ℂ) ^ 2 / ((‖R1‖ : ℂ) * (‖R2‖ : ℂ))) *
            (Complex.exp (((2 * θ - Complex.arg R1 - Complex.arg R2 : ℝ) : ℂ) * Complex.I) * Q) := by
            rw [hexp_div]
      _ = _ := by push_cast; rfl
  rw [hpc, projDir_ofReal_mul, projDir_rot_mul]
  congr 2; ring

/-! ## Unpacking `computeTailParams` (continuous and discrete) -/

lemma tail_continuous_spec {b : BinSpec} (B : BinData b) (hd0 : b.d = 0) :
    B.tail = (List.range (2 * b.n + 1)).map (fun i => mulUp b.limit (expUp (Int.ofNat i) (Int.ofNat b.n))) ∧
    2 * binXReal b ≤ (B.need0 : ℝ) / (scaleS : ℝ) ∧
    binXReal b * Real.exp 1 ≤ (B.need1 : ℝ) / (scaleS : ℝ) := by
  have htp := B.htail_eq
  unfold computeTailParams at htp
  simp only [hd0, lt_self_iff_false, ↓reduceIte, seqListInt_eq, seqInt_eq, Option.some.injEq,
    Prod.mk.injEq] at htp
  obtain ⟨htail, hneed0, hneed1⟩ := htp
  refine ⟨htail.symm, ?_, ?_⟩
  · rw [← hneed0]
    have h := hiRat_ge_real (2 * binXNum b) (binXDen b) B.hxden_pos
    unfold binXReal; push_cast at h; rw [← mul_div_assoc]; exact h
  · rw [← hneed1]
    have hx := hiRat_ge_real (binXNum b) (binXDen b) B.hxden_pos
    have hexp := exp_le_expUp 1 1 (by decide) (by decide) (by decide)
    have hexp1 : Real.exp 1 ≤ ((expUp 1 1 : ℤ) : ℝ) / (scaleS : ℝ) := by simpa using hexp
    have hexp_nn : (0 : ℝ) ≤ ((expUp 1 1 : ℤ) : ℝ) / (scaleS : ℝ) :=
      le_trans (Real.exp_pos 1).le hexp1
    calc binXReal b * Real.exp 1
        ≤ binXReal b * (((expUp 1 1 : ℤ) : ℝ) / (scaleS : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp1 B.hxReal_pos.le
      _ ≤ (((hiRat (binXNum b) (binXDen b) : ℤ) : ℝ) / (scaleS : ℝ)) *
          (((expUp 1 1 : ℤ) : ℝ) / (scaleS : ℝ)) :=
          mul_le_mul_of_nonneg_right hx hexp_nn
      _ ≤ ((mulUp (hiRat (binXNum b) (binXDen b)) (expUp 1 1) : ℤ) : ℝ) / (scaleS : ℝ) :=
          mul_le_mulUp_real _ _

lemma contM_le_tail {b : BinSpec} (B : BinData b) (hd0 : b.d = 0) {i : ℕ} (hi : i ≤ 2 * b.n) :
    contM (binLReal b) (binTReal b) (((b.endIdx + i : ℕ) : ℝ) / (b.n : ℝ)) ≤
      ((B.tail.getD i 0 : ℤ) : ℝ) / (scaleS : ℝ) := by
  have htail := (tail_continuous_spec B hd0).1
  have hnR : (0 : ℝ) < (b.n : ℝ) := by exact_mod_cast B.hn_pos
  have hL0 : 0 ≤ binLReal b := le_trans zero_le_one B.hLReal_ge_one
  have hdiff : ((b.endIdx + i : ℕ) : ℝ) / (b.n : ℝ) - binTReal b = (i : ℝ) / (b.n : ℝ) := by
    unfold binTReal; push_cast; ring
  have hM : contM (binLReal b) (binTReal b) (((b.endIdx + i : ℕ) : ℝ) / (b.n : ℝ)) =
      binLReal b * Real.exp ((i : ℝ) / (b.n : ℝ)) := by
    unfold contM; rw [hdiff, max_eq_right (div_nonneg (Nat.cast_nonneg i) hnR.le)]
  rw [hM, htail]
  have hi_lt : i < 2 * b.n + 1 := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi_lt,
    Option.map_some, Option.getD_some]
  have hexp := exp_le_expUp (Int.ofNat i) (Int.ofNat b.n) (Int.natCast_nonneg i)
    (by change (i : ℤ) ≤ 2 * (b.n : ℤ); omega) (Int.natCast_pos.mpr B.hn_pos)
  simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at hexp
  calc binLReal b * Real.exp ((i : ℝ) / (b.n : ℝ))
      ≤ ((b.limit : ℝ) / (scaleS : ℝ)) * (((expUp (Int.ofNat i) (Int.ofNat b.n) : ℤ) : ℝ) / (scaleS : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp hL0
    _ ≤ ((mulUp b.limit (expUp (Int.ofNat i) (Int.ofNat b.n)) : ℤ) : ℝ) / (scaleS : ℝ) :=
        mul_le_mulUp_real _ _

lemma tail_discrete_spec {b : BinSpec} (B : BinData b) (hd2 : 2 ≤ b.d) (hdn : b.d = b.n)
    {q : ℂ} (hq_norm : ‖q‖ = (b.rnum : ℝ) / (b.rden : ℝ)) :
    let dI : ℤ := Int.ofNat b.d
    let dm1 : ℤ := dI - 1
    let r : ℝ := 1 / ‖q‖
    let bStep : ℝ := 1 / ((b.d : ℝ) - 1)
    let b1 : ℝ := (r / bStep) * (1 + bStep) ^ b.d
    let δ : ℝ := min (bStep / (1 + bStep)) (1 - b1 / (binAReal b * (1 + bStep)))
    let b0 : ℝ := b1 - δ * r * ∑ j ∈ Finset.Ico 1 b.d, (1 + bStep) ^ j
    B.tail = (List.range (2 * b.n + 1)).map (fun i => cdiv (b.limit * intPow dI i) (intPow dm1 i)) ∧
    0 < δ ∧ b0 ≤ (B.need0 : ℝ) / (scaleS : ℝ) ∧ b1 ≤ (B.need1 : ℝ) / (scaleS : ℝ) := by
  intro dI dm1 r bStep b1 δ b0
  have hd_pos : 0 < b.d := by omega
  have htp := B.htail_eq
  unfold computeTailParams at htp
  simp only [hd_pos, ↓reduceIte, seqListInt_eq, seqInt_eq] at htp
  set powD := intPow dI (b.d - 1)
  set powDm1 := intPow dm1 (b.d - 1)
  set tnum := binXNum b * powD
  set tden := binXDen b * powDm1
  set deltaNum2 := tden * b.a * dI - tnum * dm1 * scaleS
  set deltaNum1 := tden * b.a
  have hdn2_pos : 0 < deltaNum2 := by
    by_contra hle
    have hle' : deltaNum2 ≤ 0 := not_lt.mp hle
    simp only [hle', ↓reduceIte, reduceCtorEq] at htp
  have hnotle : ¬ deltaNum2 ≤ 0 := not_le.mpr hdn2_pos
  simp only [hnotle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at htp
  obtain ⟨htail, hneed0, hneed1⟩ := htp
  have hdR : (2 : ℝ) ≤ (b.d : ℝ) := by exact_mod_cast hd2
  have hdm1_pos : (0 : ℝ) < (b.d : ℝ) - 1 := by linarith
  have hdR_pos : (0 : ℝ) < (b.d : ℝ) := by linarith
  have hrnumR : (0 : ℝ) < (b.rnum : ℝ) := by exact_mod_cast B.hrnum
  have hrdenR : (0 : ℝ) < (b.rden : ℝ) := by exact_mod_cast B.hrden
  have h1b : 1 + bStep = (b.d : ℝ) / ((b.d : ℝ) - 1) := by
    dsimp [bStep]; field_simp [hdm1_pos.ne']; ring
  have hq_pos : 0 < ‖q‖ := by rw [hq_norm]; exact div_pos hrnumR hrdenR
  have hx_eq : binXReal b = (b.d : ℝ) * r := by
    have hne : (b.d == 0) = false := by simp [show b.d ≠ 0 by omega]
    unfold binXReal binXNum binXDen; rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp [r]; rw [hq_norm]; push_cast; field_simp [hrnumR.ne', hrdenR.ne']
  have hpowD_cast : (powD : ℝ) = (b.d : ℝ) ^ (b.d - 1) := by
    dsimp [powD, dI]; rw [intPow_cast]; simp
  have hpowDm1_cast : (powDm1 : ℝ) = ((b.d : ℝ) - 1) ^ (b.d - 1) := by
    dsimp [powDm1, dm1, dI]; rw [intPow_cast]; push_cast; rfl
  have hpowDm1_pos : 0 < powDm1 := intPow_pos (by dsimp [dm1, dI]; omega) _
  have htden_pos : 0 < tden := mul_pos B.hxden_pos hpowDm1_pos
  have htdenR : (0 : ℝ) < (tden : ℝ) := by exact_mod_cast htden_pos
  have hb1_eq : b1 = (tnum : ℝ) / (tden : ℝ) := by
    dsimp only [b1, tnum, tden]
    rw [h1b]
    dsimp only [bStep]
    have hd_succ : b.d = (b.d - 1) + 1 := by omega
    have hpow_d : ((b.d : ℝ) / ((b.d : ℝ) - 1)) ^ b.d =
        ((b.d : ℝ) / ((b.d : ℝ) - 1)) * ((b.d : ℝ) / ((b.d : ℝ) - 1)) ^ (b.d - 1) := by
      have h1 : ∀ x : ℝ, x ^ b.d = x * x ^ (b.d - 1) := fun x => by
        conv_lhs => rw [hd_succ, pow_succ']
      exact h1 _
    rw [hpow_d, div_pow, ← hpowD_cast, ← hpowDm1_cast]
    have hx' : (binXNum b : ℝ) / (binXDen b : ℝ) = (b.d : ℝ) * r := hx_eq
    have hxden_ne : (binXDen b : ℝ) ≠ 0 := by exact_mod_cast B.hxden_pos.ne'
    have hp_ne : (powDm1 : ℝ) ≠ 0 := by exact_mod_cast hpowDm1_pos.ne'
    have hnum_eq : (binXNum b : ℝ) = (b.d : ℝ) * r * (binXDen b : ℝ) := (div_eq_iff hxden_ne).mp hx'
    push_cast; rw [hnum_eq]
    field_simp [hdm1_pos.ne', hxden_ne, hp_ne]
  have hden_comm_pos : (0 : ℝ) < (tden : ℝ) * (b.a : ℝ) * (b.d : ℝ) :=
    mul_pos (mul_pos htdenR (by exact_mod_cast B.ha0)) hdR_pos
  have hdn1_div : (deltaNum1 : ℝ) / ((tden : ℝ) * (b.a : ℝ) * (b.d : ℝ)) = bStep / (1 + bStep) := by
    dsimp [deltaNum1]; rw [h1b]; dsimp [bStep]
    have ha_ne : (b.a : ℝ) ≠ 0 := by exact_mod_cast B.ha0.ne'
    push_cast; field_simp [htdenR.ne', ha_ne, hdR_pos.ne', hdm1_pos.ne']
  have hdn2_div : (deltaNum2 : ℝ) / ((tden : ℝ) * (b.a : ℝ) * (b.d : ℝ)) =
      1 - b1 / (binAReal b * (1 + bStep)) := by
    rw [hb1_eq, h1b]; dsimp [deltaNum2, dm1, dI]; unfold binAReal
    have ha_ne : (b.a : ℝ) ≠ 0 := by exact_mod_cast B.ha0.ne'
    push_cast; field_simp [htdenR.ne', ha_ne, hdR_pos.ne', hdm1_pos.ne', scaleS_pos.ne']
  have hδ_eq : δ = ((min deltaNum1 deltaNum2 : ℤ) : ℝ) / ((tden : ℝ) * (b.a : ℝ) * (b.d : ℝ)) := by
    dsimp [δ]
    rw [← hdn1_div, ← hdn2_div, min_div_div_right hden_comm_pos.le]
    push_cast; rfl
  have hδ_pos : 0 < δ := by
    rw [hδ_eq]
    apply div_pos _ hden_comm_pos
    have hdn1_pos : 0 < deltaNum1 := mul_pos htden_pos B.ha0
    exact_mod_cast lt_min hdn1_pos hdn2_pos
  -- Geometric sum `∑_{j=1}^{d-1} (1 + bStep)^j = d * (powD - powDm1) / powDm1`
  have hgeom : ∑ j ∈ Finset.Ico 1 b.d, (1 + bStep) ^ j =
      (b.d : ℝ) * ((powD : ℝ) - (powDm1 : ℝ)) / (powDm1 : ℝ) := by
    have htel : ∀ k : ℕ, 1 ≤ k →
        bStep * ∑ j ∈ Finset.Ico 1 k, (1 + bStep) ^ j = (1 + bStep) ^ k - (1 + bStep) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hico : Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hico, Finset.sum_insert (by simp), mul_add, ih]
        rw [pow_succ]; ring
    have ht := htel b.d (by omega)
    have hbStep_pos : 0 < bStep := div_pos one_pos hdm1_pos
    have hsum_eq : ∑ j ∈ Finset.Ico 1 b.d, (1 + bStep) ^ j = ((1 + bStep) ^ b.d - (1 + bStep)) / bStep :=
      eq_div_of_mul_eq hbStep_pos.ne' (by linarith)
    rw [hsum_eq, h1b, hpowD_cast, hpowDm1_cast]
    have hd_succ : b.d = (b.d - 1) + 1 := by omega
    have hpow_d : ((b.d : ℝ) / ((b.d : ℝ) - 1)) ^ b.d =
        ((b.d : ℝ) / ((b.d : ℝ) - 1)) * ((b.d : ℝ) / ((b.d : ℝ) - 1)) ^ (b.d - 1) := by
      have h1 : ∀ x : ℝ, x ^ b.d = x * x ^ (b.d - 1) := fun x => by
        conv_lhs => rw [hd_succ, pow_succ']
      exact h1 _
    rw [hpow_d, div_pow]
    dsimp [bStep]
    have hp_ne : ((b.d : ℝ) - 1) ^ (b.d - 1) ≠ 0 := pow_ne_zero _ hdm1_pos.ne'
    field_simp [hdm1_pos.ne', hp_ne]
  have hcommon_pos : 0 < tden * tden * b.a * dI :=
    mul_pos (mul_pos (mul_pos htden_pos htden_pos) B.ha0) (by dsimp [dI]; omega)
  have hb0_eq : b0 = ((tnum * tden * b.a * dI - min deltaNum1 deltaNum2 * binXNum b * (powD - powDm1) : ℤ) : ℝ) /
      ((tden * tden * b.a * dI : ℤ) : ℝ) := by
    dsimp [b0]
    rw [hb1_eq, hδ_eq, hgeom]
    have hx' : (binXNum b : ℝ) / (binXDen b : ℝ) = (b.d : ℝ) * r := hx_eq
    have hxden_ne : (binXDen b : ℝ) ≠ 0 := by exact_mod_cast B.hxden_pos.ne'
    have hr_eq : (b.d : ℝ) * r = (binXNum b : ℝ) / (binXDen b : ℝ) := hx'.symm
    have htden_eq : (tden : ℝ) = (binXDen b : ℝ) * (powDm1 : ℝ) := by dsimp [tden]; push_cast; rfl
    have ha_ne : (b.a : ℝ) ≠ 0 := by exact_mod_cast B.ha0.ne'
    have hpowDm1_ne : (powDm1 : ℝ) ≠ 0 := by exact_mod_cast hpowDm1_pos.ne'
    have hprod_eq : ((min deltaNum1 deltaNum2 : ℤ) : ℝ) / ((tden : ℝ) * (b.a : ℝ) * (b.d : ℝ)) * r *
        ((b.d : ℝ) * ((powD : ℝ) - (powDm1 : ℝ)) / (powDm1 : ℝ)) =
        ((min deltaNum1 deltaNum2 : ℤ) : ℝ) * (binXNum b : ℝ) * ((powD : ℝ) - (powDm1 : ℝ)) /
        ((tden : ℝ) * (tden : ℝ) * (b.a : ℝ) * (b.d : ℝ)) := by
      have hr_val : r = (binXNum b : ℝ) / ((binXDen b : ℝ) * (b.d : ℝ)) := by
        rw [← div_div, ← hr_eq]; field_simp [hdR_pos.ne']
      rw [hr_val]
      have hd1 : (tden : ℝ) = (binXDen b : ℝ) * (powDm1 : ℝ) := htden_eq
      field_simp [htdenR.ne', ha_ne, hdR_pos.ne', hxden_ne, hpowDm1_ne]
      rw [hd1]; ring
    rw [hprod_eq]
    dsimp [dI]; push_cast
    field_simp [htdenR.ne', ha_ne, hdR_pos.ne']
  refine ⟨htail.symm, hδ_pos, ?_, ?_⟩
  · rw [hb0_eq, ← hneed0]
    exact hiRat_ge_real _ _ hcommon_pos
  · rw [hb1_eq, ← hneed1]
    exact hiRat_ge_real _ _ htden_pos

lemma discM_le_tail {b : BinSpec} (B : BinData b) (hd2 : 2 ≤ b.d) (hdn : b.d = b.n)
    {q : ℂ} (hq_norm : ‖q‖ = (b.rnum : ℝ) / (b.rden : ℝ)) {i : ℕ} (hi : i ≤ 2 * b.n) :
    discM (binLReal b) (1 / ((b.d : ℝ) - 1)) b.endIdx (b.endIdx + i) ≤
      ((B.tail.getD i 0 : ℤ) : ℝ) / (scaleS : ℝ) := by
  have htail := (tail_discrete_spec B hd2 hdn hq_norm).1
  have hdR : (2 : ℝ) ≤ (b.d : ℝ) := by exact_mod_cast hd2
  have hdm1_pos : (0 : ℝ) < (b.d : ℝ) - 1 := by linarith
  have h1b : 1 + 1 / ((b.d : ℝ) - 1) = (b.d : ℝ) / ((b.d : ℝ) - 1) := by
    field_simp [hdm1_pos.ne']; ring
  have hM : discM (binLReal b) (1 / ((b.d : ℝ) - 1)) b.endIdx (b.endIdx + i) =
      binLReal b * ((b.d : ℝ) / ((b.d : ℝ) - 1)) ^ i := by
    unfold discM; rw [Nat.add_sub_cancel_left, h1b]
  rw [hM, htail]
  have hi_lt : i < 2 * b.n + 1 := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi_lt,
    Option.map_some, Option.getD_some]
  set dI : ℤ := Int.ofNat b.d
  set dm1 : ℤ := dI - 1
  have hden_pos : 0 < intPow dm1 i := intPow_pos (by dsimp [dm1, dI]; omega) i
  have hc := real_le_cdiv (b.limit * intPow dI i) (intPow dm1 i) hden_pos
  have hpowD : ((intPow dI i : ℤ) : ℝ) = (b.d : ℝ) ^ i := by dsimp [dI]; rw [intPow_cast]; simp
  have hpowDm1 : ((intPow dm1 i : ℤ) : ℝ) = ((b.d : ℝ) - 1) ^ i := by
    dsimp [dm1, dI]; rw [intPow_cast]; push_cast; rfl
  unfold binLReal
  calc ((b.limit : ℝ) / (scaleS : ℝ)) * ((b.d : ℝ) / ((b.d : ℝ) - 1)) ^ i
      = (((b.limit * intPow dI i : ℤ) : ℝ) / ((intPow dm1 i : ℤ) : ℝ)) / (scaleS : ℝ) := by
          rw [div_pow]; push_cast; rw [hpowD, hpowDm1]; ring
    _ ≤ ((cdiv (b.limit * intPow dI i) (intPow dm1 i) : ℤ) : ℝ) / (scaleS : ℝ) :=
          div_le_div_of_nonneg_right hc scaleS_pos.le

/-! ## Unpacking `checkStepsLoop` (continuous and discrete trajectories) -/

lemma curvRowAt_length (b : BinSpec) (B : BinData b) (tail : List Int) (k : Nat) (isRight : Bool) :
    (curvRowAt b (binCo b) tail (binArc2 b) (binC2 b) (binSmall b) k isRight).length = b.m := by
  unfold curvRowAt
  simp only [seqInt_eq, seqListInt_eq]
  split_ifs with hcond
  · simp
  · have hco_len : (binCo b).length = b.m := by unfold binCo; simp
    have htk : k ≤ b.endIdx := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hcond
      omega
    set row := List.zipWith maxInt (binCo b) (b.table.getD k [])
    have hrow_len : row.length = b.m := by
      dsimp only [row]; rw [List.length_zipWith, hco_len, B.hrow_len k htk, min_self]
    have hrow_pos : 0 < row.length := by rw [hrow_len]; exact B.hm_pos
    have hne : (row.length == 0) = false := by simp [hrow_pos.ne']
    have hsw_len : (arcSweep (binArc2 b) row).length = b.m := by
      unfold arcSweep; dsimp only; rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_map]
      split_ifs with h0
      · simp [List.length_zipWith, combinePair, rotateList_length, hrow_len]
      · have hlen0 : 0 < (binArc2 b).insideLen := Nat.pos_of_ne_zero (by simpa using h0)
        have hwm := (windowMax_spec row (binArc2 b).insideLo (binArc2 b).insideLen hrow_pos hlen0).1
        simp [List.length_zipWith, combinePair, rotateList_length, hwm, hrow_len]
    rw [List.length_map, hsw_len]

lemma curvRowAt_indep_of_ne (b : BinSpec) (co tail : List Int) (arc2 : ArcData) (c2 small : Int)
    {k : Nat} (hne : k ≠ b.endIdx) :
    curvRowAt b co tail arc2 c2 small k false = curvRowAt b co tail arc2 c2 small k true := by
  unfold curvRowAt
  have hbeq : (k == b.endIdx) = false := by simp [hne]
  simp [hbeq]

/-! ### Continuous `checkStepsLoop` trajectory (`b.d = 0`) -/

/-- Continuous step state `(prevOpt, deriv, acc)` BEFORE step `j`. -/
def contDA (b : BinSpec) (tail : List Int) : Nat → Option (List Int) × List Int × List Int
  | 0 => (none, List.replicate b.m 0, List.replicate b.m 0)
  | j + 1 =>
    let st := contDA b tail j
    let nI : Int := Int.ofNat b.n
    let k := j + 2 * b.n
    let leftRaw := curvRowAt b (binCo b) tail (binArc2 b) (binC2 b) (binSmall b) k true
    let left := match st.1 with
      | none => leftRaw
      | some pr => List.zipWith maxInt leftRaw pr
    let rNext := curvRowAt b (binCo b) tail (binArc2 b) (binC2 b) (binSmall b) (k + 1) false
    let prev' := List.zipWith maxInt left rNext
    let deriv' := List.zipWith (fun b0 vw => b0 + cdiv vw (2 * nI))
      st.2.1 (List.zipWith (· + ·) left prev')
    let acc' := List.zipWith (fun a0 bc => a0 + cdiv bc (2 * nI))
      st.2.2 (List.zipWith (· + ·) st.2.1 deriv')
    (some prev', deriv', acc')

/-- Left endpoint row `L_j` at step `j` of continuous `checkStepsLoop`. -/
def contLRow (b : BinSpec) (tail : List Int) (j : Nat) : List Int :=
  let leftRaw := curvRowAt b (binCo b) tail (binArc2 b) (binC2 b) (binSmall b) (j + 2 * b.n) true
  match (contDA b tail j).1 with
  | none => leftRaw
  | some pr => List.zipWith maxInt leftRaw pr

/-- Right endpoint row `R_j` at step `j` of continuous `checkStepsLoop`. -/
def contRRow (b : BinSpec) (tail : List Int) (j : Nat) : List Int :=
  List.zipWith maxInt (contLRow b tail j)
    (curvRowAt b (binCo b) tail (binArc2 b) (binC2 b) (binSmall b) (j + 2 * b.n + 1) false)

lemma contDA_lengths {b : BinSpec} (B : BinData b) (tail : List Int) :
    ∀ j : Nat,
      (∀ pr, (contDA b tail j).1 = some pr → pr.length = b.m) ∧
      (contDA b tail j).2.1.length = b.m ∧
      (contDA b tail j).2.2.length = b.m
  | 0 => ⟨fun _ h => by simp [contDA] at h, by simp [contDA], by simp [contDA]⟩
  | j + 1 => by
    obtain ⟨hpr, hd, ha⟩ := contDA_lengths B tail j
    have hL : (contLRow b tail j).length = b.m := by
      unfold contLRow
      cases h1 : (contDA b tail j).1 with
      | none => exact curvRowAt_length b B tail _ true
      | some pr =>
        rw [List.length_zipWith, curvRowAt_length b B tail _ true, hpr pr h1, min_self]
    have hR : (contRRow b tail j).length = b.m := by
      unfold contRRow; rw [List.length_zipWith, hL, curvRowAt_length b B tail _ false, min_self]
    have h1 : (contDA b tail (j + 1)).1 = some (contRRow b tail j) := rfl
    have h2 : (contDA b tail (j + 1)).2.1 =
        List.zipWith (fun b0 vw => b0 + cdiv vw (2 * Int.ofNat b.n))
          (contDA b tail j).2.1 (List.zipWith (· + ·) (contLRow b tail j) (contRRow b tail j)) := rfl
    have h3 : (contDA b tail (j + 1)).2.2 =
        List.zipWith (fun a0 bc => a0 + cdiv bc (2 * Int.ofNat b.n))
          (contDA b tail j).2.2 (List.zipWith (· + ·) (contDA b tail j).2.1 (contDA b tail (j + 1)).2.1) := rfl
    have hd1 : (contDA b tail (j + 1)).2.1.length = b.m := by
      rw [h2, List.length_zipWith, List.length_zipWith, hd, hL, hR, min_self, min_self]
    refine ⟨fun pr h => by rw [h1] at h; injection h with h'; rw [← h']; exact hR, hd1, ?_⟩
    rw [h3, List.length_zipWith, List.length_zipWith, ha, hd, hd1, min_self, min_self]

lemma contLRow_length {b : BinSpec} (B : BinData b) (tail : List Int) (j : Nat) :
    (contLRow b tail j).length = b.m := by
  unfold contLRow
  cases h1 : (contDA b tail j).1 with
  | none => exact curvRowAt_length b B tail _ true
  | some pr =>
    rw [List.length_zipWith, curvRowAt_length b B tail _ true, (contDA_lengths B tail j).1 pr h1, min_self]

lemma contRRow_length {b : BinSpec} (B : BinData b) (tail : List Int) (j : Nat) :
    (contRRow b tail j).length = b.m := by
  unfold contRRow; rw [List.length_zipWith, contLRow_length B tail j, curvRowAt_length b B tail _ false, min_self]

lemma contL_ge_raw {b : BinSpec} (B : BinData b) (tail : List Int) (j : Nat) {m : Nat} (hm : m < b.m) :
    (curvRowAt b (binCo b) tail (binArc2 b) (binC2 b) (binSmall b) (j + 2 * b.n) true).getD m 0 ≤
      (contLRow b tail j).getD m 0 := by
  unfold contLRow
  cases h1 : (contDA b tail j).1 with
  | none => exact le_refl _
  | some pr =>
    have hlen1 := curvRowAt_length b B tail (j + 2 * b.n) true
    have hlen2 := (contDA_lengths B tail j).1 pr h1
    rw [zipWith_getD_eq _ _ _ 0 (by omega) (by omega), maxInt_eq]
    exact le_max_left _ _

lemma contR_ge_raw {b : BinSpec} (B : BinData b) (tail : List Int) (j : Nat) {m : Nat} (hm : m < b.m) :
    (curvRowAt b (binCo b) tail (binArc2 b) (binC2 b) (binSmall b) (j + 2 * b.n + 1) false).getD m 0 ≤
      (contRRow b tail j).getD m 0 := by
  unfold contRRow
  have hlen1 := contLRow_length B tail j
  have hlen2 := curvRowAt_length b B tail (j + 2 * b.n + 1) false
  rw [zipWith_getD_eq _ _ _ 0 (by omega) (by omega), maxInt_eq]
  exact le_max_right _ _

lemma contL_le_contR {b : BinSpec} (B : BinData b) (tail : List Int) (j : Nat) {m : Nat} (hm : m < b.m) :
    (contLRow b tail j).getD m 0 ≤ (contRRow b tail j).getD m 0 := by
  unfold contRRow
  have hlen1 := contLRow_length B tail j
  have hlen2 := curvRowAt_length b B tail (j + 2 * b.n + 1) false
  rw [zipWith_getD_eq _ _ _ 0 (by omega) (by omega), maxInt_eq]
  exact le_max_left _ _

lemma contR_le_contL_succ {b : BinSpec} (B : BinData b) (tail : List Int) (j : Nat) {m : Nat} (hm : m < b.m) :
    (contRRow b tail j).getD m 0 ≤ (contLRow b tail (j + 1)).getD m 0 := by
  have hprev : (contDA b tail (j + 1)).1 = some (contRRow b tail j) := rfl
  unfold contLRow
  rw [hprev]
  have hlen1 := curvRowAt_length b B tail (j + 1 + 2 * b.n) true
  have hlen2 := contRRow_length B tail j
  rw [zipWith_getD_eq _ _ _ 0 (by omega) (by omega), maxInt_eq]
  exact le_max_right _ _

lemma cont_pwlD_pwlJ_le {b : BinSpec} (B : BinData b) (tail : List Int) {m : Nat} (hm : m < b.m) :
    let L : Nat → ℝ := fun j => ((contLRow b tail j).getD m 0 : ℝ) / (scaleS : ℝ)
    let R : Nat → ℝ := fun j => ((contRRow b tail j).getD m 0 : ℝ) / (scaleS : ℝ)
    ∀ j : Nat,
      pwlD b.n L R j ≤ (((contDA b tail j).2.1.getD m 0 : ℤ) : ℝ) / (scaleS : ℝ) ∧
      pwlJ b.n L R j ≤ (((contDA b tail j).2.2.getD m 0 : ℤ) : ℝ) / (scaleS : ℝ) := by
  intro L R j
  have hnR : (0 : ℝ) < (b.n : ℝ) := by exact_mod_cast B.hn_pos
  have hS := scaleS_pos
  have h2nZ : (0 : ℤ) < 2 * Int.ofNat b.n := by
    change (0 : ℤ) < 2 * (b.n : ℤ); have := B.hn_pos; omega
  induction j with
  | zero =>
    have h0 : (List.replicate b.m (0 : Int)).getD m 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, hm]
    simp only [contDA, pwlD, pwlJ, h0, Int.cast_zero, zero_div, le_refl, and_self]
  | succ j ih =>
    obtain ⟨ihD, ihJ⟩ := ih
    obtain ⟨_, hdl, hal⟩ := contDA_lengths B tail j
    have hLl := contLRow_length B tail j
    have hRl := contRRow_length B tail j
    set d_j := (contDA b tail j).2.1.getD m 0
    set a_j := (contDA b tail j).2.2.getD m 0
    set l_j := (contLRow b tail j).getD m 0
    set r_j := (contRRow b tail j).getD m 0
    have hd_succ : (contDA b tail (j + 1)).2.1.getD m 0 = d_j + cdiv (l_j + r_j) (2 * Int.ofNat b.n) := by
      have heq : (contDA b tail (j + 1)).2.1 =
          List.zipWith (fun b0 vw => b0 + cdiv vw (2 * Int.ofNat b.n))
            (contDA b tail j).2.1 (List.zipWith (· + ·) (contLRow b tail j) (contRRow b tail j)) := rfl
      rw [heq]
      have hlr_len : (List.zipWith (· + ·) (contLRow b tail j) (contRRow b tail j)).length = b.m := by
        rw [List.length_zipWith, hLl, hRl, min_self]
      rw [zipWith_getD_eq _ _ _ 0 (by omega) (by omega), zipWith_getD_eq _ _ _ 0 (by omega) (by omega)]
    have ha_succ : (contDA b tail (j + 1)).2.2.getD m 0 =
        a_j + cdiv (d_j + (contDA b tail (j + 1)).2.1.getD m 0) (2 * Int.ofNat b.n) := by
      have heq : (contDA b tail (j + 1)).2.2 =
          List.zipWith (fun a0 bc => a0 + cdiv bc (2 * Int.ofNat b.n))
            (contDA b tail j).2.2 (List.zipWith (· + ·) (contDA b tail j).2.1 (contDA b tail (j + 1)).2.1) := rfl
      rw [heq]
      have hdl1 := (contDA_lengths B tail (j + 1)).2.1
      have hdd_len : (List.zipWith (· + ·) (contDA b tail j).2.1 (contDA b tail (j + 1)).2.1).length = b.m := by
        rw [List.length_zipWith, hdl, hdl1, min_self]
      rw [zipWith_getD_eq _ _ _ 0 (by omega) (by omega), zipWith_getD_eq _ _ _ 0 (by omega) (by omega)]
    have hD_step : pwlD b.n L R (j + 1) ≤ (((contDA b tail (j + 1)).2.1.getD m 0 : ℤ) : ℝ) / (scaleS : ℝ) := by
      rw [hd_succ]; unfold pwlD
      have hc := real_le_cdiv (l_j + r_j) (2 * Int.ofNat b.n) h2nZ
      have hcR : ((l_j : ℝ) + (r_j : ℝ)) / (2 * (b.n : ℝ)) ≤
          ((cdiv (l_j + r_j) (2 * Int.ofNat b.n) : ℤ) : ℝ) := by
        simpa [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hc
      have hlr : (L j + R j) / (2 * (b.n : ℝ)) =
          (((l_j : ℝ) + (r_j : ℝ)) / (2 * (b.n : ℝ))) / (scaleS : ℝ) := by
        dsimp [L, R, l_j, r_j]; ring
      have hc' := div_le_div_of_nonneg_right hcR hS.le
      have hdiv : (((d_j + cdiv (l_j + r_j) (2 * Int.ofNat b.n) : ℤ) : ℝ)) / (scaleS : ℝ) =
          (d_j : ℝ) / (scaleS : ℝ) + ((cdiv (l_j + r_j) (2 * Int.ofNat b.n) : ℤ) : ℝ) / (scaleS : ℝ) := by
        push_cast; rw [add_div]
      rw [hdiv]; linarith
    refine ⟨hD_step, ?_⟩
    rw [ha_succ]; unfold pwlJ
    have hLR : L j ≤ R j := div_le_div_of_nonneg_right (by exact_mod_cast contL_le_contR B tail j hm) hS.le
    have hneg_corr : (L j - R j) / (12 * (b.n : ℝ) ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    set d_j1 := (contDA b tail (j + 1)).2.1.getD m 0
    have hc := real_le_cdiv (d_j + d_j1) (2 * Int.ofNat b.n) h2nZ
    have hcR : ((d_j : ℝ) + (d_j1 : ℝ)) / (2 * (b.n : ℝ)) ≤
        ((cdiv (d_j + d_j1) (2 * Int.ofNat b.n) : ℤ) : ℝ) := by
      simpa [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hc
    have htrap : (pwlD b.n L R j + pwlD b.n L R (j + 1)) / (2 * (b.n : ℝ)) ≤
        (((d_j : ℝ) + (d_j1 : ℝ)) / (2 * (b.n : ℝ))) / (scaleS : ℝ) := by
      have hsum : pwlD b.n L R j + pwlD b.n L R (j + 1) ≤ ((d_j : ℝ) + (d_j1 : ℝ)) / (scaleS : ℝ) := by
        rw [add_div]; linarith
      calc (pwlD b.n L R j + pwlD b.n L R (j + 1)) / (2 * (b.n : ℝ))
          ≤ (((d_j : ℝ) + (d_j1 : ℝ)) / (scaleS : ℝ)) / (2 * (b.n : ℝ)) :=
            div_le_div_of_nonneg_right hsum (by positivity)
        _ = (((d_j : ℝ) + (d_j1 : ℝ)) / (2 * (b.n : ℝ))) / (scaleS : ℝ) := by ring
    have hpwlJ_id : pwlJ b.n L R j + pwlD b.n L R j / (b.n : ℝ) +
          (2 * L j + R j) / (6 * (b.n : ℝ) ^ 2) =
        pwlJ b.n L R j + (pwlD b.n L R j + pwlD b.n L R (j + 1)) / (2 * (b.n : ℝ)) +
          (L j - R j) / (12 * (b.n : ℝ) ^ 2) := by
      have hD1 : pwlD b.n L R (j + 1) = pwlD b.n L R j + (L j + R j) / (2 * (b.n : ℝ)) := rfl
      rw [hD1]; ring
    have hc' := div_le_div_of_nonneg_right hcR hS.le
    have hdiv : (((a_j + cdiv (d_j + d_j1) (2 * Int.ofNat b.n) : ℤ) : ℝ)) / (scaleS : ℝ) =
        (a_j : ℝ) / (scaleS : ℝ) + ((cdiv (d_j + d_j1) (2 * Int.ofNat b.n) : ℤ) : ℝ) / (scaleS : ℝ) := by
      push_cast; rw [add_div]
    rw [hpwlJ_id, hdiv]; linarith

lemma checkStepsLoop_cont_spec {b : BinSpec} (B : BinData b) (hd0 : b.d = 0) :
    ∀ (j : Nat) (cached : Option (List Int)),
      (∀ r, cached = some r → r = curvRowAt b (binCo b) B.tail (binArc2 b) (binC2 b) (binSmall b) (j + 2 * b.n) false) →
      checkStepsLoop b (binCo b) (binLinStep b) B.tail (binArc2 b) (binC2 b) (binSmall b)
        j (contDA b B.tail j).2.1 (contDA b B.tail j).2.2 (contDA b B.tail j).1 cached (b.table.drop (j + 1)) = true →
      ∀ r, j ≤ r → r < b.endIdx → ∀ m < b.m,
        (binCo b).getD m 0 + Int.ofNat (r + 1) * (binLinStep b).getD m 0 +
          maxInt 0 ((contDA b B.tail (r + 1)).2.2.getD m 0) ≤
        (b.table.getD (r + 1) []).getD m 0 := by
  intro j cached hcache hloop r hjr hrE m hm
  have hrec : ∀ (rem : Nat) (j : Nat) (cached : Option (List Int)),
      j + rem = b.endIdx →
      (∀ c, cached = some c → c = curvRowAt b (binCo b) B.tail (binArc2 b) (binC2 b) (binSmall b) (j + 2 * b.n) false) →
      checkStepsLoop b (binCo b) (binLinStep b) B.tail (binArc2 b) (binC2 b) (binSmall b)
        j (contDA b B.tail j).2.1 (contDA b B.tail j).2.2 (contDA b B.tail j).1 cached (b.table.drop (j + 1)) = true →
      ∀ r, j ≤ r → r < b.endIdx → ∀ m < b.m,
        (binCo b).getD m 0 + Int.ofNat (r + 1) * (binLinStep b).getD m 0 +
          maxInt 0 ((contDA b B.tail (r + 1)).2.2.getD m 0) ≤
        (b.table.getD (r + 1) []).getD m 0 := by
    intro rem
    induction rem with
    | zero => intro j _ _ hjE _ _ r hjr hrE; omega
    | succ rem ih =>
      intro j cached hjE hcache hloop r hjr hrE m hm
      have hj_lt : j + 1 < b.table.length := by rw [B.htable_len]; omega
      have hdrop : b.table.drop (j + 1) = (b.table[j + 1]'hj_lt) :: b.table.drop (j + 2) :=
        List.drop_eq_getElem_cons hj_lt
      rw [hdrop] at hloop
      unfold checkStepsLoop at hloop
      simp only [hd0, lt_self_iff_false, ↓reduceIte, seqListInt_eq] at hloop
      -- Show `leftRaw` in `checkStepsLoop` equals `curvRowAt ... (j + 2 * b.n) true`!
      have hloop' : (if !rowLe
          (List.zipWith (fun cf w => cf + maxInt 0 w)
            (List.zipWith (fun u f => u + Int.ofNat (j + 1) * f) (binCo b) (binLinStep b))
            (contDA b B.tail (j + 1)).2.2) (b.table[j + 1]'hj_lt) then false
          else checkStepsLoop b (binCo b) (binLinStep b) B.tail (binArc2 b) (binC2 b) (binSmall b)
            (j + 1) (contDA b B.tail (j + 1)).2.1 (contDA b B.tail (j + 1)).2.2
            (contDA b B.tail (j + 1)).1
            (some (curvRowAt b (binCo b) B.tail (binArc2 b) (binC2 b) (binSmall b) (j + 2 * b.n + 1) false))
            (b.table.drop (j + 2))) = true := by
        by_cases heq : j + 2 * b.n = b.endIdx
        · have hbeq : (j + 2 * b.n == b.endIdx) = true := by simp [heq]
          simp only [hbeq, ↓reduceIte] at hloop
          exact hloop
        · have hbeq : (j + 2 * b.n == b.endIdx) = false := by simp [heq]
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hloop
          cases cached with
          | none => exact hloop
          | some c =>
            have hc_eq : c = curvRowAt b (binCo b) B.tail (binArc2 b) (binC2 b) (binSmall b) (j + 2 * b.n) true := by
              rw [hcache c rfl]
              exact curvRowAt_indep_of_ne b _ _ _ _ _ heq
            rw [hc_eq] at hloop
            exact hloop
      set vals := List.zipWith (fun cf w => cf + maxInt 0 w)
        (List.zipWith (fun u f => u + Int.ofNat (j + 1) * f) (binCo b) (binLinStep b))
        (contDA b B.tail (j + 1)).2.2
      have hrow_ok : rowLe vals (b.table[j + 1]'hj_lt) = true ∧
          checkStepsLoop b (binCo b) (binLinStep b) B.tail (binArc2 b) (binC2 b) (binSmall b)
            (j + 1) (contDA b B.tail (j + 1)).2.1 (contDA b B.tail (j + 1)).2.2
            (contDA b B.tail (j + 1)).1
            (some (curvRowAt b (binCo b) B.tail (binArc2 b) (binC2 b) (binSmall b) (j + 2 * b.n + 1) false))
            (b.table.drop (j + 2)) = true := by
        cases hrl : rowLe vals (b.table[j + 1]'hj_lt) with
        | false => rw [hrl] at hloop'; simp at hloop'
        | true => rw [hrl] at hloop'; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hloop'; exact ⟨rfl, hloop'⟩
      by_cases hrj : r = j
      · subst hrj
        obtain ⟨_, hle⟩ := rowLe_spec vals (b.table[r + 1]'hj_lt) hrow_ok.1
        have hco_l : (binCo b).length = b.m := by unfold binCo; simp
        have hls_l : (binLinStep b).length = b.m := by unfold binLinStep; simp
        have ha_l := (contDA_lengths B B.tail (r + 1)).2.2
        have hvl : vals.length = b.m := by dsimp [vals]; simp [List.length_zipWith, hco_l, hls_l, ha_l]
        have hlem := hle m (by omega)
        have hm1 : m < (List.zipWith (fun u f => u + Int.ofNat (r + 1) * f) (binCo b) (binLinStep b)).length := by
          simp [List.length_zipWith, hco_l, hls_l]; exact hm
        have hget_v : vals.getD m 0 = (binCo b).getD m 0 + Int.ofNat (r + 1) * (binLinStep b).getD m 0 +
            maxInt 0 ((contDA b B.tail (r + 1)).2.2.getD m 0) := by
          dsimp only [vals]
          rw [zipWith_getD_eq _ _ _ 0 hm1 (by omega),
            zipWith_getD_eq (fun u f => u + Int.ofNat (r + 1) * f) (binCo b) (binLinStep b) 0 (by omega) (by omega)]
        have hget_t : (b.table[r + 1]'hj_lt).getD m 0 = (b.table.getD (r + 1) []).getD m 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]
        rw [hget_v, hget_t] at hlem
        exact hlem
      · refine ih (j + 1) (some (curvRowAt b (binCo b) B.tail (binArc2 b) (binC2 b) (binSmall b) (j + 2 * b.n + 1) false))
          (by omega) (fun c hc => by injection hc with hc'; rw [← hc']; congr 1; omega)
          hrow_ok.2 r (by omega) hrE m hm
  exact hrec (b.endIdx - j) j cached (by omega) hcache hloop r hjr hrE m hm

/-! ### Discrete `checkStepsLoop` trajectory (`b.d > 0`) -/

def discLeftRow (b : BinSpec) (tail : List Int) : Nat → List Int
  | 0 => curvRowAt b (binCo b) tail (binArc2 b) (binC2 b) (binSmall b) (2 * b.n) false
  | j + 1 => List.zipWith maxInt
      (curvRowAt b (binCo b) tail (binArc2 b) (binC2 b) (binSmall b) (j + 1 + 2 * b.n) false)
      (discLeftRow b tail j)

def discDerivRow (b : BinSpec) (tail : List Int) : Nat → List Int
  | 0 => List.replicate b.m 0
  | j + 1 => List.zipWith (fun b0 v0 => b0 + cdiv v0 (Int.ofNat b.n))
      (discDerivRow b tail j) (discLeftRow b tail j)

def discAccRow (b : BinSpec) (tail : List Int) : Nat → List Int
  | 0 => List.replicate b.m 0
  | j + 1 => List.zipWith (fun a0 b0 => a0 + cdiv b0 (Int.ofNat b.n))
      (discAccRow b tail j) (discDerivRow b tail j)

lemma discLeftRow_length {b : BinSpec} (B : BinData b) (tail : List Int) :
    ∀ j : Nat, (discLeftRow b tail j).length = b.m
  | 0 => curvRowAt_length b B tail (2 * b.n) false
  | j + 1 => by
    unfold discLeftRow
    simp [List.length_zipWith, curvRowAt_length b B tail _ false, discLeftRow_length B tail j]

lemma discDerivRow_length {b : BinSpec} (B : BinData b) (tail : List Int) :
    ∀ j : Nat, (discDerivRow b tail j).length = b.m
  | 0 => by simp [discDerivRow]
  | j + 1 => by
    unfold discDerivRow
    simp [List.length_zipWith, discDerivRow_length B tail j, discLeftRow_length B tail j]

lemma discAccRow_length {b : BinSpec} (B : BinData b) (tail : List Int) :
    ∀ j : Nat, (discAccRow b tail j).length = b.m
  | 0 => by simp [discAccRow]
  | j + 1 => by
    unfold discAccRow
    simp [List.length_zipWith, discAccRow_length B tail j, discDerivRow_length B tail j]

lemma discLeft_ge_raw {b : BinSpec} (B : BinData b) (tail : List Int) (j : Nat) {m : Nat} (hm : m < b.m) :
    (curvRowAt b (binCo b) tail (binArc2 b) (binC2 b) (binSmall b) (j + 2 * b.n) false).getD m 0 ≤
      (discLeftRow b tail j).getD m 0 := by
  cases j with
  | zero => simp [discLeftRow]
  | succ j =>
    unfold discLeftRow
    have h1 := curvRowAt_length b B tail (j + 1 + 2 * b.n) false
    have h2 := discLeftRow_length B tail j
    rw [zipWith_getD_eq _ _ _ 0 (by omega) (by omega), maxInt_eq]
    exact le_max_left _ _

lemma disc_deriv_ge_sum {b : BinSpec} (B : BinData b) (tail : List Int) {m : Nat} (hm : m < b.m) :
    ∀ j : Nat,
      (b.n : ℝ)⁻¹ * ∑ r ∈ Finset.range j, (((discLeftRow b tail r).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ) ≤
        (((discDerivRow b tail j).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ)
  | 0 => by
    have h0 : (List.replicate b.m (0 : Int)).getD m 0 = 0 := by simp [List.getD_eq_getElem?_getD, hm]
    simp only [discDerivRow, Finset.range_zero, Finset.sum_empty, mul_zero, h0, Int.cast_zero, zero_div, le_refl]
  | j + 1 => by
    have ih := disc_deriv_ge_sum B tail hm j
    have hdl := discDerivRow_length B tail j
    have hll := discLeftRow_length B tail j
    have hget : (discDerivRow b tail (j + 1)).getD m 0 =
        (discDerivRow b tail j).getD m 0 + cdiv ((discLeftRow b tail j).getD m 0) (Int.ofNat b.n) := by
      change (List.zipWith (fun b0 v0 => b0 + cdiv v0 (Int.ofNat b.n))
        (discDerivRow b tail j) (discLeftRow b tail j)).getD m 0 = _
      rw [zipWith_getD_eq _ _ _ 0 (by omega) (by omega)]
    rw [Finset.sum_range_succ, mul_add, hget]
    have hc := real_le_cdiv ((discLeftRow b tail j).getD m 0) (Int.ofNat b.n) (Int.natCast_pos.mpr B.hn_pos)
    have hc' : (b.n : ℝ)⁻¹ * (((discLeftRow b tail j).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ) ≤
        ((cdiv ((discLeftRow b tail j).getD m 0) (Int.ofNat b.n) : ℤ) : ℝ) / (scaleS : ℝ) := by
      have h1 := div_le_div_of_nonneg_right hc scaleS_pos.le
      calc (b.n : ℝ)⁻¹ * (((discLeftRow b tail j).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ)
          = ((((discLeftRow b tail j).getD m 0 : ℤ) : ℝ) / (b.n : ℝ)) / (scaleS : ℝ) := by ring
        _ = ((((discLeftRow b tail j).getD m 0 : ℤ) : ℝ) / ((Int.ofNat b.n : ℤ) : ℝ)) / (scaleS : ℝ) := by
              simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
        _ ≤ _ := h1
    push_cast; rw [add_div]
    linarith [show (b.n : ℝ)⁻¹ * ((((discLeftRow b tail j).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ)) =
        (b.n : ℝ)⁻¹ * (((discLeftRow b tail j).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ) by ring]

lemma disc_acc_ge_sum {b : BinSpec} (B : BinData b) (tail : List Int) {m : Nat} (hm : m < b.m) :
    ∀ k : Nat,
      ((b.n : ℝ) ^ 2)⁻¹ * ∑ r ∈ Finset.range (k - 1),
        ((k - 1 - r : ℕ) : ℝ) * (((discLeftRow b tail r).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ) ≤
        (((discAccRow b tail k).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ) := by
  intro k
  induction k with
  | zero =>
    have h0 : (List.replicate b.m (0 : Int)).getD m 0 = 0 := by simp [List.getD_eq_getElem?_getD, hm]
    simp only [discAccRow, Nat.zero_sub, Finset.range_zero, Finset.sum_empty, mul_zero, h0, Int.cast_zero, zero_div, le_refl]
  | succ k ih =>
    have hal := discAccRow_length B tail k
    have hdl := discDerivRow_length B tail k
    have hget : (discAccRow b tail (k + 1)).getD m 0 =
        (discAccRow b tail k).getD m 0 + cdiv ((discDerivRow b tail k).getD m 0) (Int.ofNat b.n) := by
      change (List.zipWith (fun a0 b0 => a0 + cdiv b0 (Int.ofNat b.n))
        (discAccRow b tail k) (discDerivRow b tail k)).getD m 0 = _
      rw [zipWith_getD_eq _ _ _ 0 (by omega) (by omega)]
    rw [hget]; push_cast; rw [add_div]
    have hc := real_le_cdiv ((discDerivRow b tail k).getD m 0) (Int.ofNat b.n) (Int.natCast_pos.mpr B.hn_pos)
    have hder := disc_deriv_ge_sum B tail hm k
    have hnR : (0 : ℝ) < (b.n : ℝ) := by exact_mod_cast B.hn_pos
    have hstep : ((b.n : ℝ) ^ 2)⁻¹ * ∑ r ∈ Finset.range k,
        (((discLeftRow b tail r).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ) ≤
        ((cdiv ((discDerivRow b tail k).getD m 0) (Int.ofNat b.n) : ℤ) : ℝ) / (scaleS : ℝ) := by
      calc ((b.n : ℝ) ^ 2)⁻¹ * ∑ r ∈ Finset.range k, (((discLeftRow b tail r).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ)
          = (b.n : ℝ)⁻¹ * ((b.n : ℝ)⁻¹ * ∑ r ∈ Finset.range k, (((discLeftRow b tail r).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ)) := by
              ring
        _ ≤ (b.n : ℝ)⁻¹ * ((((discDerivRow b tail k).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ)) :=
              mul_le_mul_of_nonneg_left hder (inv_nonneg.mpr hnR.le)
        _ = ((((discDerivRow b tail k).getD m 0 : ℤ) : ℝ) / ((Int.ofNat b.n : ℤ) : ℝ)) / (scaleS : ℝ) := by
              simp only [Int.ofNat_eq_natCast, Int.cast_natCast]; ring
        _ ≤ ((cdiv ((discDerivRow b tail k).getD m 0) (Int.ofNat b.n) : ℤ) : ℝ) / (scaleS : ℝ) :=
              div_le_div_of_nonneg_right hc scaleS_pos.le
    -- Split the `(k + 1) - 1 = k` sum into `(k - 1)` sum + `range k` sum!
    have hsum_id : ∑ r ∈ Finset.range k,
        ((k - r : ℕ) : ℝ) * (((discLeftRow b tail r).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ) =
        (∑ r ∈ Finset.range (k - 1), ((k - 1 - r : ℕ) : ℝ) * (((discLeftRow b tail r).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ)) +
        (∑ r ∈ Finset.range k, (((discLeftRow b tail r).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ)) := by
      cases k with
      | zero => simp
      | succ k' =>
        simp only [Nat.add_sub_cancel]
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hlast : ((k' + 1 - k' : ℕ) : ℝ) = 1 := by
          have : k' + 1 - k' = 1 := by omega
          rw [this]; simp
        rw [hlast, one_mul]
        have hbody : ∑ x ∈ Finset.range k', (((k' + 1 - x : ℕ) : ℝ) * (((discLeftRow b tail x).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ)) =
            (∑ x ∈ Finset.range k', ((k' - x : ℕ) : ℝ) * (((discLeftRow b tail x).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ)) +
            (∑ x ∈ Finset.range k', (((discLeftRow b tail x).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxk : x < k' := Finset.mem_range.mp hx
          have hsub : k' + 1 - x = (k' - x) + 1 := by omega
          rw [hsub, Nat.cast_add, Nat.cast_one]; ring
        rw [hbody]; ring
    change ((b.n : ℝ) ^ 2)⁻¹ * ∑ r ∈ Finset.range k,
        ((k - r : ℕ) : ℝ) * (((discLeftRow b tail r).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ) ≤ _
    rw [hsum_id, mul_add]
    linarith

lemma checkStepsLoop_disc_spec {b : BinSpec} (B : BinData b) (hd_pos : 0 < b.d) :
    ∀ (j : Nat),
      checkStepsLoop b (binCo b) (binLinStep b) B.tail (binArc2 b) (binC2 b) (binSmall b)
        j (discDerivRow b B.tail j) (discAccRow b B.tail j)
        (if j = 0 then none else some (discLeftRow b B.tail (j - 1))) none (b.table.drop (j + 1)) = true →
      ∀ r, j ≤ r → r < b.endIdx → ∀ m < b.m,
        (binCo b).getD m 0 + Int.ofNat (r + 1) * (binLinStep b).getD m 0 +
          maxInt 0 ((discAccRow b B.tail (r + 1)).getD m 0) ≤
        (b.table.getD (r + 1) []).getD m 0 := by
  have hrec : ∀ (rem : Nat) (j : Nat),
      j + rem = b.endIdx →
      checkStepsLoop b (binCo b) (binLinStep b) B.tail (binArc2 b) (binC2 b) (binSmall b)
        j (discDerivRow b B.tail j) (discAccRow b B.tail j)
        (if j = 0 then none else some (discLeftRow b B.tail (j - 1))) none (b.table.drop (j + 1)) = true →
      ∀ r, j ≤ r → r < b.endIdx → ∀ m < b.m,
        (binCo b).getD m 0 + Int.ofNat (r + 1) * (binLinStep b).getD m 0 +
          maxInt 0 ((discAccRow b B.tail (r + 1)).getD m 0) ≤
        (b.table.getD (r + 1) []).getD m 0 := by
    intro rem
    induction rem with
    | zero => intro j hjE _ r hjr hrE; omega
    | succ rem ih =>
      intro j hjE hloop r hjr hrE m hm
      have hj_lt : j + 1 < b.table.length := by rw [B.htable_len]; omega
      have hdrop : b.table.drop (j + 1) = (b.table[j + 1]'hj_lt) :: b.table.drop (j + 2) :=
        List.drop_eq_getElem_cons hj_lt
      rw [hdrop] at hloop
      unfold checkStepsLoop at hloop
      simp only [hd_pos, ↓reduceIte, seqListInt_eq] at hloop
      have hloop' : (if !rowLe
          (List.zipWith (fun cf w => cf + maxInt 0 w)
            (List.zipWith (fun u f => u + Int.ofNat (j + 1) * f) (binCo b) (binLinStep b))
            (discAccRow b B.tail (j + 1))) (b.table[j + 1]'hj_lt) then false
          else checkStepsLoop b (binCo b) (binLinStep b) B.tail (binArc2 b) (binC2 b) (binSmall b)
            (j + 1) (discDerivRow b B.tail (j + 1)) (discAccRow b B.tail (j + 1))
            (some (discLeftRow b B.tail j)) none (b.table.drop (j + 2))) = true := by
        cases j with
        | zero =>
          simp only [↓reduceIte, zero_add] at hloop
          exact hloop
        | succ j' =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at hloop
          exact hloop
      set vals := List.zipWith (fun cf w => cf + maxInt 0 w)
        (List.zipWith (fun u f => u + Int.ofNat (j + 1) * f) (binCo b) (binLinStep b))
        (discAccRow b B.tail (j + 1))
      have hrow_ok : rowLe vals (b.table[j + 1]'hj_lt) = true ∧
          checkStepsLoop b (binCo b) (binLinStep b) B.tail (binArc2 b) (binC2 b) (binSmall b)
            (j + 1) (discDerivRow b B.tail (j + 1)) (discAccRow b B.tail (j + 1))
            (some (discLeftRow b B.tail j)) none (b.table.drop (j + 2)) = true := by
        cases hrl : rowLe vals (b.table[j + 1]'hj_lt) with
        | false => rw [hrl] at hloop'; simp at hloop'
        | true => rw [hrl] at hloop'; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hloop'; exact ⟨rfl, hloop'⟩
      by_cases hrj : r = j
      · subst hrj
        obtain ⟨_, hle⟩ := rowLe_spec vals (b.table[r + 1]'hj_lt) hrow_ok.1
        have hco_l : (binCo b).length = b.m := by unfold binCo; simp
        have hls_l : (binLinStep b).length = b.m := by unfold binLinStep; simp
        have ha_l := discAccRow_length B B.tail (r + 1)
        have hvl : vals.length = b.m := by dsimp [vals]; simp [List.length_zipWith, hco_l, hls_l, ha_l]
        have hlem := hle m (by omega)
        have hm1 : m < (List.zipWith (fun u f => u + Int.ofNat (r + 1) * f) (binCo b) (binLinStep b)).length := by
          simp [List.length_zipWith, hco_l, hls_l]; exact hm
        have hget_v : vals.getD m 0 = (binCo b).getD m 0 + Int.ofNat (r + 1) * (binLinStep b).getD m 0 +
            maxInt 0 ((discAccRow b B.tail (r + 1)).getD m 0) := by
          dsimp only [vals]
          rw [zipWith_getD_eq _ _ _ 0 hm1 (by omega),
            zipWith_getD_eq (fun u f => u + Int.ofNat (r + 1) * f) (binCo b) (binLinStep b) 0 (by omega) (by omega)]
        have hget_t : (b.table[r + 1]'hj_lt).getD m 0 = (b.table.getD (r + 1) []).getD m 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]
        rw [hget_v, hget_t] at hlem
        exact hlem
      · have hnext : (if j + 1 = 0 then none else some (discLeftRow b B.tail (j + 1 - 1))) =
            some (discLeftRow b B.tail j) := by simp
        refine ih (j + 1) (by omega) (hnext.symm ▸ hrow_ok.2) r (by omega) hrE m hm
  intro j hloop r hjr hrE m hm
  exact hrec (b.endIdx - j) j (by omega) hloop r hjr hrE m hm

/-! ## Lemma 5.2 (Polygon update step: continuous and discrete) -/

section PolygonStepTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper: `fieldOr` of eligible fields stays eligible on `(S.erase i).erase j` and has size `≤ s + 2`. -/
lemma contEligibleField_pairCurv_arg {G : SimpleGraph V} {p : V → V → ℝ} (hp : IsAFWeight G p)
    {B : ℝ} (hB : 0 < B) (hBD : weightedRemDeg G p ≤ B)
    {S : Finset V} {i j : V} (hi : ContEligible p B S i) (hj : ContEligible p B (S.erase i) j)
    {A : V → ℝ} (hA : ContEligibleField p B S A) :
    ContEligibleField p B ((S.erase i).erase j) (fieldOr (fieldOr A (nbhdField p i)) (nbhdField p j)) ∧
    contFieldSize B ((S.erase i).erase j) (fieldOr (fieldOr A (nbhdField p i)) (nbhdField p j)) ≤
      contFieldSize B S A + 2 := by
  set S' := (S.erase i).erase j
  set F := fieldOr (fieldOr A (nbhdField p i)) (nbhdField p j)
  have hS'_sub : S' ⊆ S := (Finset.erase_subset j _).trans (Finset.erase_subset i S)
  have hF_01 : ∀ x ∈ S', 0 ≤ F x ∧ F x ≤ 1 := by
    intro x hx
    have hxS := hS'_sub hx
    have h1 := fieldOr_mem_Icc (B := nbhdField p i) (hA x hxS).1 (hA x hxS).2.1 (hp.nonneg i x) (hp.le_one i x)
    exact fieldOr_mem_Icc (B := nbhdField p j) h1.1 h1.2 (hp.nonneg j x) (hp.le_one j x)
  constructor
  · intro x hx
    refine ⟨(hF_01 x hx).1, (hF_01 x hx).2, fun hpos => ?_⟩
    have hxj : x ≠ j := Finset.ne_of_mem_erase hx
    have hxi : x ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
    by_cases hApos : 0 < A x
    · have hxS := (hA x (hS'_sub hx)).2.2 hApos
      exact contEligible_erase hp (contEligible_erase hp hxS hxi) hxj
    · by_cases hipos : 0 < p i x
      · have hx_i := contEligible_of_pos_weight hp hBD (Finset.mem_of_mem_erase hx) hipos
        exact contEligible_erase hp hx_i hxj
      · have hjpos : 0 < p j x := by
          have hAx0 : A x = 0 := le_antisymm (not_lt.mp hApos) (hA x (hS'_sub hx)).1
          have hp0 : p i x = 0 := le_antisymm (not_lt.mp hipos) (hp.nonneg i x)
          have hFx : F x = p j x := by dsimp [F, fieldOr, nbhdField]; rw [hAx0, hp0]; ring
          linarith
        exact contEligible_of_pos_weight hp hBD hx hjpos
  · -- Size bound `contFieldSize B S' F ≤ contFieldSize B S A + 2`
    have hpoint : ∀ x ∈ S', F x ≤ A x + p i x + p j x := by
      intro x hx
      have hAx := (hA x (hS'_sub hx)).1
      have hpi := hp.nonneg i x
      have hpj := hp.nonneg j x
      have h1 := fieldOr_mem_Icc (B := nbhdField p i) hAx (hA x (hS'_sub hx)).2.1 hpi (hp.le_one i x)
      have h1_nn : 0 ≤ A x + p i x - A x * p i x := h1.1
      dsimp [F, fieldOr, nbhdField]
      nlinarith [mul_nonneg hAx hpi, mul_nonneg h1_nn hpj]
    have hsum : ∑ x ∈ S', F x ≤ ∑ x ∈ S, A x + ∑ x ∈ S, p i x + ∑ x ∈ S.erase i, p j x := by
      calc ∑ x ∈ S', F x
          ≤ ∑ x ∈ S', (A x + p i x + p j x) := Finset.sum_le_sum hpoint
        _ = (∑ x ∈ S', A x) + (∑ x ∈ S', p i x) + (∑ x ∈ S', p j x) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ ≤ (∑ x ∈ S, A x) + (∑ x ∈ S, p i x) + (∑ x ∈ S.erase i, p j x) :=
            add_le_add (add_le_add
              (Finset.sum_le_sum_of_subset_of_nonneg hS'_sub (fun x hx _ => (hA x hx).1))
              (Finset.sum_le_sum_of_subset_of_nonneg hS'_sub (fun x _ _ => hp.nonneg i x)))
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j _) (fun x _ _ => hp.nonneg j x))
    unfold contFieldSize
    have hi2 := hi.2
    have hj2 := hj.2
    have hBinv : 0 < B⁻¹ := inv_pos.mpr hB
    have hmul : B⁻¹ * ∑ x ∈ S', F x ≤ B⁻¹ * ((∑ x ∈ S, A x) + B + B) :=
      mul_le_mul_of_nonneg_left (by linarith) hBinv.le
    calc B⁻¹ * ∑ x ∈ S', F x ≤ B⁻¹ * ((∑ x ∈ S, A x) + B + B) := hmul
      _ = B⁻¹ * ∑ x ∈ S, A x + 2 := by field_simp [hB.ne']; ring

/-- **Lemma 5.2 (Continuous polygon update step)**:
    If `checkBin b = true` with `b.d = 0`, and on all proper induced subgraphs of `S` the polygon
    `Ypwl` and tail cap `contM` hold, and the ratio invariants hold on `S` and `S - i`, then
    `projDir (gridDir b m) (fieldQ G p q S A) ≤ Ypwl b m t` for all eligible `A` of size `t ≤ T`. -/
theorem polygon_step_continuous {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) {b : BinSpec} (B : BinData b) (hd0 : b.d = 0)
    {q : ℂ} (hq : q ≠ 0) {θ Bparam : ℝ}
    (hz : ((‖q‖ : ℂ) / q) = Complex.exp (Complex.I * (θ : ℂ)))
    (hBpos : 0 < Bparam) (hBD : weightedRemDeg G p ≤ Bparam)
    (hscale : Bparam / ‖q‖ = binXReal b)
    (hθ1 : binAngle b.left ≤ θ) (hθ2 : θ ≤ binAngle b.right)
    (S : Finset V)
    (hZ : fieldZ G p q S 0 ≠ 0)
    (hZi : ∀ i, ContEligible p Bparam S i → fieldZ G p q (S.erase i) 0 ≠ 0)
    (hZij : ∀ i, ContEligible p Bparam S i → ∀ k, ContEligible p Bparam (S.erase i) k →
      fieldZ G p q ((S.erase i).erase k) 0 ≠ 0)
    (hR_S : ∀ i, ContEligible p Bparam S i →
      binAngle b.lower ≤ Complex.arg (delRatio G p q S i) ∧
      Complex.arg (delRatio G p q S i) ≤ binAngle b.upper ∧
      binAReal b ≤ ‖delRatio G p q S i‖ ∧ ‖delRatio G p q S i‖ ≤ binUmaxReal b)
    (hR_Si : ∀ i, ContEligible p Bparam S i → ∀ k, ContEligible p Bparam (S.erase i) k →
      binAngle b.lower ≤ Complex.arg (delRatio G p q (S.erase i) k) ∧
      Complex.arg (delRatio G p q (S.erase i) k) ≤ binAngle b.upper ∧
      binAReal b ≤ ‖delRatio G p q (S.erase i) k‖ ∧ ‖delRatio G p q (S.erase i) k‖ ≤ binUmaxReal b)
    (hPoly_sub : ∀ i, ContEligible p Bparam S i → ∀ k, ContEligible p Bparam (S.erase i) k →
      ∀ F, ContEligibleField p Bparam ((S.erase i).erase k) F →
      contFieldSize Bparam ((S.erase i).erase k) F ≤ binTReal b →
      ∀ m < b.m, projDir (gridDir b m) (fieldQ G p q ((S.erase i).erase k) F) ≤
        Ypwl b m (contFieldSize Bparam ((S.erase i).erase k) F))
    (hM_sub : ∀ i, ContEligible p Bparam S i → ∀ k, ContEligible p Bparam (S.erase i) k →
      ∀ F, ContEligibleField p Bparam ((S.erase i).erase k) F →
      ‖fieldQ G p q ((S.erase i).erase k) F‖ ≤
        contM (binLReal b) (binTReal b) (contFieldSize Bparam ((S.erase i).erase k) F)) :
    ∀ A, ContEligibleField p Bparam S A → contFieldSize Bparam S A ≤ binTReal b →
      ∀ m < b.m, projDir (gridDir b m) (fieldQ G p q S A) ≤ Ypwl b m (contFieldSize Bparam S A) := by
  intro A hA htT m hm
  have hnR : (0 : ℝ) < (b.n : ℝ) := by exact_mod_cast B.hn_pos
  have hS := scaleS_pos
  set L : ℕ → ℝ := fun j => ((contLRow b B.tail j).getD m 0 : ℝ) / (scaleS : ℝ)
  set R : ℕ → ℝ := fun j => ((contRRow b B.tail j).getD m 0 : ℝ) / (scaleS : ℝ)
  set fα : ℝ := (((binLinStep b).getD m 0 : ℝ) / (scaleS : ℝ)) * (b.n : ℝ)
  have hfα : projDir (gridDir b m) (-(Bparam : ℂ) / q) ≤ fα :=
    projDir_neg_scale_div_q_le_linStep B hq hz hscale hθ1 hθ2 hm
  -- Step 1: Curvature bound on every cell `j < endIdx`!
  have hcurv : ∀ j < b.endIdx, ∀ s ∈ Set.Icc ((j : ℝ) / (b.n : ℝ)) (((j + 1 : ℕ) : ℝ) / (b.n : ℝ)),
      ∀ i, ContEligible p Bparam S i → ∀ k, ContEligible p Bparam (S.erase i) k →
      ∀ A' : V → ℝ, ContEligibleField p Bparam S A' → contFieldSize Bparam S A' ≤ s →
        projDir (gridDir b m) (pairCurv G p q Bparam S i k A') ≤
          L j + (R j - L j) * ((b.n : ℝ) * s - (j : ℝ)) := by
    intro j hj s hs i hi k hk A' hA' hsA'
    obtain ⟨hF_elig, hF_size⟩ := contEligibleField_pairCurv_arg hp hBpos hBD hi hk hA'
    set F := fieldOr (fieldOr A' (nbhdField p i)) (nbhdField p k)
    set tF := contFieldSize Bparam ((S.erase i).erase k) F
    set R1 := delRatio G p q S i
    set R2 := delRatio G p q (S.erase i) k
    obtain ⟨harg1_lo, harg1_hi, hR1_lo, hR1_hi⟩ := hR_S i hi
    obtain ⟨harg2_lo, harg2_hi, hR2_lo, hR2_hi⟩ := hR_Si i hi k hk
    have hR1_ne : R1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le B.haReal_pos hR1_lo)
    have hR2_ne : R2 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le B.haReal_pos hR2_lo)
    rw [projDir_pairCurv_eq hq hz hscale S i k A' hR1_ne hR2_ne (gridDir b m)]
    set φ' := gridDir b m + Complex.arg R1 + Complex.arg R2 - 2 * θ
    set θs := (b.n : ℝ) * s - (j : ℝ)
    have hθs0 : 0 ≤ θs := by
      have h1 := (div_le_iff₀ hnR).mp hs.1; dsimp [θs]; linarith
    have hθs1 : θs ≤ 1 := by
      have h2 := (le_div_iff₀ hnR).mp hs.2; push_cast at h2; dsimp [θs]; linarith
    have hs0 : 0 ≤ s := le_trans (div_nonneg (Nat.cast_nonneg j) hnR.le) hs.1
    have htF0 : 0 ≤ tF := mul_nonneg (inv_nonneg.mpr hBpos.le)
      (Finset.sum_nonneg fun x hx => (hF_elig x hx).1)
    have htF_le : tF ≤ s + 2 := le_trans hF_size (by linarith)
    set idx := j + 2 * b.n
    have hrawL_le : ((curvRowAt b (binCo b) B.tail (binArc2 b) (binC2 b) (binSmall b) idx true).getD m 0 : ℝ) / (scaleS : ℝ) ≤ L j :=
      div_le_div_of_nonneg_right (by exact_mod_cast contL_ge_raw B B.tail j hm) hS.le
    have hrawR_le : ((curvRowAt b (binCo b) B.tail (binArc2 b) (binC2 b) (binSmall b) (idx + 1) false).getD m 0 : ℝ) / (scaleS : ℝ) ≤ R j :=
      div_le_div_of_nonneg_right (by exact_mod_cast contR_ge_raw B B.tail j hm) hS.le
    have htarget : L j + (R j - L j) * θs = (1 - θs) * L j + θs * R j := by ring
    rw [htarget]
    -- Split on `idx < b.endIdx` vs `b.endIdx ≤ idx`!
    by_cases hidx : idx < b.endIdx
    · -- Inside polygon table: use `projDir_le_arcSweep_combo` on `I = {0, 1}`!
      have htF_T : tF ≤ binTReal b := by
        have hs2 : s + 2 ≤ ((idx + 1 : ℕ) : ℝ) / (b.n : ℝ) := by
          have h2 := hs.2; dsimp [idx]; push_cast
          calc s + 2 ≤ ((j : ℝ) + 1) / (b.n : ℝ) + 2 := by push_cast at h2; linarith
            _ = ((j : ℝ) + 2 * (b.n : ℝ) + 1) / (b.n : ℝ) := by field_simp [hnR.ne']; ring
        have h3 : ((idx + 1 : ℕ) : ℝ) / (b.n : ℝ) ≤ binTReal b :=
          div_le_div_of_nonneg_right (by exact_mod_cast hidx) hnR.le
        linarith
      set row0 := List.zipWith maxInt (binCo b) (b.table.getD idx [])
      set row1 := List.zipWith maxInt (binCo b) (b.table.getD (idx + 1) [])
      have hco_len : (binCo b).length = b.m := by unfold binCo; simp
      have hrow0_len : row0.length = b.m := by
        dsimp only [row0]; rw [List.length_zipWith, hco_len, B.hrow_len idx hidx.le, min_self]
      have hrow1_len : row1.length = b.m := by
        dsimp only [row1]; rw [List.length_zipWith, hco_len, B.hrow_len (idx + 1) hidx, min_self]
      let cFin : Fin 2 → ℝ := fun u => if u = 0 then 1 - θs else θs
      let rFin : Fin 2 → List Int := fun u => if u = 0 then row0 else row1
      have hz_grid : ∀ d < b.m, projDir (gridDir b d) (fieldQ G p q ((S.erase i).erase k) F) ≤
          ∑ u ∈ (Finset.univ : Finset (Fin 2)), cFin u * (((rFin u).getD d 0 : ℝ) / (scaleS : ℝ)) := by
        intro d hd
        rw [Fin.sum_univ_two]; simp only [cFin, rFin, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
        have hpoly := hPoly_sub i hi k hk F hF_elig htF_T d hd
        have hs2_pos : 0 < s + 2 := by linarith
        have hs2_le1 : (idx : ℝ) / (b.n : ℝ) ≤ s + 2 := by
          have h1 := hs.1; dsimp [idx]; push_cast
          calc ((j : ℝ) + 2 * (b.n : ℝ)) / (b.n : ℝ) = (j : ℝ) / (b.n : ℝ) + 2 := by field_simp [hnR.ne']
            _ ≤ s + 2 := by linarith
        have hs2_le2 : s + 2 ≤ ((idx + 1 : ℕ) : ℝ) / (b.n : ℝ) := by
          have h2 := hs.2; dsimp [idx]; push_cast at h2 ⊢
          calc s + 2 ≤ ((j : ℝ) + 1) / (b.n : ℝ) + 2 := by linarith
            _ = ((j : ℝ) + 2 * (b.n : ℝ) + 1) / (b.n : ℝ) := by field_simp [hnR.ne']; ring
        have hs2_T : s + 2 ≤ (b.endIdx : ℝ) / (b.n : ℝ) :=
          hs2_le2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hidx) hnR.le)
        have hch := Ypwl_le_origin_chord B hd htF0 htF_le hs2_pos hs2_T
        have hcell := Ypwl_eq_cell B d idx hidx hs2_le1 hs2_le2
        have hθ_eq : (s + 2) * (b.n : ℝ) - (idx : ℝ) = θs := by
          dsimp [idx, θs]; push_cast; ring
        rw [hθ_eq] at hcell
        have hlam0 : 0 ≤ tF / (s + 2) := div_nonneg htF0 hs2_pos.le
        have hlam1 : 0 ≤ 1 - tF / (s + 2) := sub_nonneg.mpr ((div_le_one hs2_pos).mpr htF_le)
        have hmax_le : (1 - tF / (s + 2)) * Real.cos (gridDir b d) + (tF / (s + 2)) * Ypwl b d (s + 2) ≤
            (1 - θs) * (((row0.getD d 0 : ℤ) : ℝ) / (scaleS : ℝ)) +
            θs * (((row1.getD d 0 : ℤ) : ℝ) / (scaleS : ℝ)) := by
          have hd_t0 : d < (b.table.getD idx []).length := by rw [B.hrow_len idx hidx.le]; exact hd
          have hd_t1 : d < (b.table.getD (idx + 1) []).length := by rw [B.hrow_len (idx + 1) hidx]; exact hd
          have hrow0_d : row0.getD d 0 = max ((binCo b).getD d 0) ((b.table.getD idx []).getD d 0) := by
            dsimp [row0]; rw [zipWith_getD_eq _ _ _ 0 (by omega) hd_t0, maxInt_eq]
          have hrow1_d : row1.getD d 0 = max ((binCo b).getD d 0) ((b.table.getD (idx + 1) []).getD d 0) := by
            dsimp [row1]; rw [zipWith_getD_eq _ _ _ 0 (by omega) hd_t1, maxInt_eq]
          have hr0_c : Real.cos (gridDir b d) ≤ ((row0.getD d 0 : ℤ) : ℝ) / (scaleS : ℝ) :=
            (B.hco_ge_cos hd).trans (div_le_div_of_nonneg_right (by rw [hrow0_d]; exact_mod_cast le_max_left _ _) hS.le)
          have hr1_c : Real.cos (gridDir b d) ≤ ((row1.getD d 0 : ℤ) : ℝ) / (scaleS : ℝ) :=
            (B.hco_ge_cos hd).trans (div_le_div_of_nonneg_right (by rw [hrow1_d]; exact_mod_cast le_max_left _ _) hS.le)
          have hr0_y : Ytilde b idx d ≤ ((row0.getD d 0 : ℤ) : ℝ) / (scaleS : ℝ) :=
            (Ytilde_le_table B idx hd).trans (div_le_div_of_nonneg_right (by rw [hrow0_d]; exact_mod_cast le_max_right _ _) hS.le)
          have hr1_y : Ytilde b (idx + 1) d ≤ ((row1.getD d 0 : ℤ) : ℝ) / (scaleS : ℝ) :=
            (Ytilde_le_table B (idx + 1) hd).trans (div_le_div_of_nonneg_right (by rw [hrow1_d]; exact_mod_cast le_max_right _ _) hS.le)
          set M := (1 - θs) * (((row0.getD d 0 : ℤ) : ℝ) / (scaleS : ℝ)) +
                   θs * (((row1.getD d 0 : ℤ) : ℝ) / (scaleS : ℝ))
          have hcos_M : Real.cos (gridDir b d) ≤ M := by
            have := add_le_add (mul_le_mul_of_nonneg_left hr0_c (by linarith : 0 ≤ 1 - θs))
              (mul_le_mul_of_nonneg_left hr1_c hθs0)
            linarith
          have hy_M : Ypwl b d (s + 2) ≤ M := by
            rw [hcell]
            exact add_le_add (mul_le_mul_of_nonneg_left hr0_y (by linarith : 0 ≤ 1 - θs))
              (mul_le_mul_of_nonneg_left hr1_y hθs0)
          have h1 := add_le_add (mul_le_mul_of_nonneg_left hcos_M hlam1)
            (mul_le_mul_of_nonneg_left hy_M hlam0)
          linarith
        exact (hpoly.trans hch).trans hmax_le
      have hφ1 : (((2 * (b.lower - b.right) + Int.ofNat m * gridStep b : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) ≤ φ' := by
        dsimp [φ']; unfold binAngle at harg1_lo harg2_lo hθ2; unfold gridDir
        have heq : ((2 * (b.lower - b.right) + (m : ℤ) * gridStep b : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ) =
            (m : ℝ) * (gridStep b : ℝ) * Real.pi / (halfTurnP : ℝ) +
            2 * ((b.lower : ℝ) * Real.pi / (halfTurnP : ℝ)) -
            2 * ((b.right : ℝ) * Real.pi / (halfTurnP : ℝ)) := by
          simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_ofNat, Int.cast_natCast]; ring
        change ((2 * (b.lower - b.right) + (m : ℤ) * gridStep b : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ) ≤ _
        rw [heq]; simp only [Int.cast_natCast]; linarith
      have hφ2 : φ' ≤ (((2 * (b.upper - b.left) + Int.ofNat m * gridStep b : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) := by
        dsimp [φ']; unfold binAngle at harg1_hi harg2_hi hθ1; unfold gridDir
        have heq : ((2 * (b.upper - b.left) + (m : ℤ) * gridStep b : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ) =
            (m : ℝ) * (gridStep b : ℝ) * Real.pi / (halfTurnP : ℝ) +
            2 * ((b.upper : ℝ) * Real.pi / (halfTurnP : ℝ)) -
            2 * ((b.left : ℝ) * Real.pi / (halfTurnP : ℝ)) := by
          simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_ofNat, Int.cast_natCast]; ring
        change _ ≤ ((2 * (b.upper - b.left) + (m : ℤ) * gridStep b : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)
        rw [heq]; simp only [Int.cast_natCast]; linarith
      have hlr_arc : 2 * (b.lower - b.right) ≤ 2 * (b.upper - b.left) := by
        have := B.hlower0; have := B.hupper0; have := B.hlr; omega
      have hsw := projDir_le_arcSweep_combo B Finset.univ cFin
        (fun u _ => by fin_cases u <;> simp [cFin] <;> linarith)
        rFin (fun u _ => by fin_cases u <;> simp [rFin, hrow0_len, hrow1_len])
        (2 * (b.lower - b.right)) (2 * (b.upper - b.left)) hlr_arc hz_grid m hm φ' hφ1 hφ2
      rw [Fin.sum_univ_two] at hsw
      simp only [cFin, rFin, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] at hsw
      have hfac_nn : 0 ≤ (binXReal b) ^ 2 / (‖R1‖ * ‖R2‖) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsw hfac_nn
      set sw0 := (arcSweep (binArc2 b) row0).getD m 0
      set sw1 := (arcSweep (binArc2 b) row1).getD m 0
      have hcm0 := curv_mul_le B hR1_lo hR1_hi hR2_lo hR2_hi sw0
      have hcm1 := curv_mul_le B hR1_lo hR1_hi hR2_lo hR2_hi sw1
      have hcurv0_eq : (curvRowAt b (binCo b) B.tail (binArc2 b) (binC2 b) (binSmall b) idx true).getD m 0 =
          mulUp (if sw0 ≥ 0 then binC2 b else binSmall b) sw0 := by
        unfold curvRowAt; simp only [seqInt_eq, seqListInt_eq]
        have hcond : (idx > b.endIdx || (idx == b.endIdx && true)) = false := by
          simp [show ¬ idx > b.endIdx by omega, show idx ≠ b.endIdx by omega]
        rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hsw_len : (arcSweep (binArc2 b) row0).length = b.m := by
          have h := curvRowAt_length b B B.tail idx true
          unfold curvRowAt at h; simp only [seqInt_eq, seqListInt_eq] at h
          rw [hcond] at h; simpa only [Bool.false_eq_true, ↓reduceIte, List.length_map] using h
        exact map_getD_eq (fun v => mulUp (if v ≥ 0 then binC2 b else binSmall b) v)
          (arcSweep (binArc2 b) row0) 0 0 (by omega)
      have hcurv1_eq : (curvRowAt b (binCo b) B.tail (binArc2 b) (binC2 b) (binSmall b) (idx + 1) false).getD m 0 =
          mulUp (if sw1 ≥ 0 then binC2 b else binSmall b) sw1 := by
        unfold curvRowAt; simp only [seqInt_eq, seqListInt_eq]
        have hcond : (idx + 1 > b.endIdx || (idx + 1 == b.endIdx && false)) = false := by
          simp [show ¬ idx + 1 > b.endIdx by omega]
        rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hsw_len : (arcSweep (binArc2 b) row1).length = b.m := by
          have h := curvRowAt_length b B B.tail (idx + 1) false
          unfold curvRowAt at h; simp only [seqInt_eq, seqListInt_eq] at h
          rw [hcond] at h; simpa only [Bool.false_eq_true, ↓reduceIte, List.length_map] using h
        exact map_getD_eq (fun v => mulUp (if v ≥ 0 then binC2 b else binSmall b) v)
          (arcSweep (binArc2 b) row1) 0 0 (by omega)
      rw [hcurv0_eq] at hrawL_le
      rw [hcurv1_eq] at hrawR_le
      calc ((binXReal b) ^ 2 / (‖R1‖ * ‖R2‖)) * projDir φ' (fieldQ G p q ((S.erase i).erase k) F)
          ≤ ((binXReal b) ^ 2 / (‖R1‖ * ‖R2‖)) * ((1 - θs) * ((sw0 : ℝ) / (scaleS : ℝ)) + θs * ((sw1 : ℝ) / (scaleS : ℝ))) := hmul
        _ = (1 - θs) * (((binXReal b) ^ 2 / (‖R1‖ * ‖R2‖)) * ((sw0 : ℝ) / (scaleS : ℝ))) +
            θs * (((binXReal b) ^ 2 / (‖R1‖ * ‖R2‖)) * ((sw1 : ℝ) / (scaleS : ℝ))) := by ring
        _ ≤ (1 - θs) * L j + θs * R j :=
            add_le_add (mul_le_mul_of_nonneg_left (hcm0.trans hrawL_le) (by linarith))
              (mul_le_mul_of_nonneg_left (hcm1.trans hrawR_le) hθs0)
    · -- Tail regime `b.endIdx ≤ idx`: use `contM` + convexity of `Real.exp`!
      have hgeE : b.endIdx ≤ idx := not_lt.mp hidx
      set off := idx - b.endIdx
      have hoff_lt : off < 2 * b.n := by omega
      have hQ_le : projDir φ' (fieldQ G p q ((S.erase i).erase k) F) ≤
          contM (binLReal b) (binTReal b) (s + 2) := by
        calc projDir φ' (fieldQ G p q ((S.erase i).erase k) F)
            ≤ ‖fieldQ G p q ((S.erase i).erase k) F‖ := projDir_le_norm _ _
          _ ≤ contM (binLReal b) (binTReal b) tF := hM_sub i hi k hk F hF_elig
          _ ≤ contM (binLReal b) (binTReal b) (s + 2) :=
              contM_mono _ _ (le_trans zero_le_one B.hLReal_ge_one) htF_le
      have harg_eq : s + 2 - binTReal b =
          (1 - θs) * ((off : ℝ) / (b.n : ℝ)) + θs * (((off + 1 : ℕ) : ℝ) / (b.n : ℝ)) := by
        unfold binTReal
        have hidx_eq : (idx : ℝ) = (b.endIdx : ℝ) + (off : ℝ) := by
          have : idx = b.endIdx + off := by omega
          exact_mod_cast this
        dsimp [θs, idx] at hidx_eq ⊢
        push_cast at hidx_eq ⊢
        field_simp [hnR.ne']
        linarith
      have hM_conv : contM (binLReal b) (binTReal b) (s + 2) ≤
          (1 - θs) * contM (binLReal b) (binTReal b) (((b.endIdx + off : ℕ) : ℝ) / (b.n : ℝ)) +
          θs * contM (binLReal b) (binTReal b) (((b.endIdx + (off + 1) : ℕ) : ℝ) / (b.n : ℝ)) := by
        have hnn_s : 0 ≤ s + 2 - binTReal b := by
          rw [harg_eq]
          exact add_nonneg (mul_nonneg (by linarith) (div_nonneg (Nat.cast_nonneg _) hnR.le))
            (mul_nonneg hθs0 (div_nonneg (Nat.cast_nonneg _) hnR.le))
        have hM1 : contM (binLReal b) (binTReal b) (s + 2) =
            binLReal b * Real.exp ((1 - θs) * ((off : ℝ) / (b.n : ℝ)) + θs * (((off + 1 : ℕ) : ℝ) / (b.n : ℝ))) := by
          unfold contM; rw [max_eq_right hnn_s, harg_eq]
        have hM2 : contM (binLReal b) (binTReal b) (((b.endIdx + off : ℕ) : ℝ) / (b.n : ℝ)) =
            binLReal b * Real.exp ((off : ℝ) / (b.n : ℝ)) := by
          unfold contM binTReal
          have hd : ((b.endIdx + off : ℕ) : ℝ) / (b.n : ℝ) - (b.endIdx : ℝ) / (b.n : ℝ) = (off : ℝ) / (b.n : ℝ) := by
            push_cast; ring
          rw [hd, max_eq_right (div_nonneg (Nat.cast_nonneg _) hnR.le)]
        have hM3 : contM (binLReal b) (binTReal b) (((b.endIdx + (off + 1) : ℕ) : ℝ) / (b.n : ℝ)) =
            binLReal b * Real.exp (((off + 1 : ℕ) : ℝ) / (b.n : ℝ)) := by
          unfold contM binTReal
          have hd : ((b.endIdx + (off + 1) : ℕ) : ℝ) / (b.n : ℝ) - (b.endIdx : ℝ) / (b.n : ℝ) = ((off + 1 : ℕ) : ℝ) / (b.n : ℝ) := by
            push_cast; ring
          rw [hd, max_eq_right (div_nonneg (Nat.cast_nonneg _) hnR.le)]
        rw [hM1, hM2, hM3]
        have hexp_c := convexOn_exp.2 (Set.mem_univ ((off : ℝ) / (b.n : ℝ)))
          (Set.mem_univ (((off + 1 : ℕ) : ℝ) / (b.n : ℝ))) (by linarith : 0 ≤ 1 - θs) hθs0 (by ring)
        simp only [smul_eq_mul] at hexp_c
        have hL0 : 0 ≤ binLReal b := le_trans zero_le_one B.hLReal_ge_one
        have hm := mul_le_mul_of_nonneg_left hexp_c hL0
        linarith
      have ht0 := contM_le_tail B hd0 (by omega : off ≤ 2 * b.n)
      have ht1 := contM_le_tail B hd0 (by omega : off + 1 ≤ 2 * b.n)
      have htl0_nn : 0 ≤ B.tail.getD off 0 := by
        have hpos : (0 : ℝ) < ((B.tail.getD off 0 : ℤ) : ℝ) / (scaleS : ℝ) := by
          have hMpos : 0 < contM (binLReal b) (binTReal b) (((b.endIdx + off : ℕ) : ℝ) / (b.n : ℝ)) := by
            unfold contM; exact mul_pos (lt_of_lt_of_le zero_lt_one B.hLReal_ge_one) (Real.exp_pos _)
          exact lt_of_lt_of_le hMpos ht0
        have h1 : (0 : ℝ) < (B.tail.getD off 0 : ℝ) := (div_pos_iff_of_pos_right scaleS_pos).mp hpos
        exact le_of_lt (by exact_mod_cast h1)
      have htl1_nn : 0 ≤ B.tail.getD (off + 1) 0 := by
        have hpos : (0 : ℝ) < ((B.tail.getD (off + 1) 0 : ℤ) : ℝ) / (scaleS : ℝ) := by
          have hMpos : 0 < contM (binLReal b) (binTReal b) (((b.endIdx + (off + 1) : ℕ) : ℝ) / (b.n : ℝ)) := by
            unfold contM; exact mul_pos (lt_of_lt_of_le zero_lt_one B.hLReal_ge_one) (Real.exp_pos _)
          exact lt_of_lt_of_le hMpos ht1
        have h1 : (0 : ℝ) < (B.tail.getD (off + 1) 0 : ℝ) := (div_pos_iff_of_pos_right scaleS_pos).mp hpos
        exact le_of_lt (by exact_mod_cast h1)
      have hcurv0_eq : (curvRowAt b (binCo b) B.tail (binArc2 b) (binC2 b) (binSmall b) idx true).getD m 0 =
          mulUp (binC2 b) (B.tail.getD off 0) := by
        unfold curvRowAt; simp only [seqInt_eq]
        have hcond : (idx > b.endIdx || (idx == b.endIdx && true)) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_true, beq_iff_eq]; omega
        rw [hcond]; simp only [↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_replicate, hm, Option.getD_some, off]
      have hcurv1_eq : (curvRowAt b (binCo b) B.tail (binArc2 b) (binC2 b) (binSmall b) (idx + 1) false).getD m 0 =
          mulUp (binC2 b) (B.tail.getD (off + 1) 0) := by
        unfold curvRowAt; simp only [seqInt_eq]
        have hcond : (idx + 1 > b.endIdx || (idx + 1 == b.endIdx && false)) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        rw [hcond]
        have hoff1 : idx + 1 - b.endIdx = off + 1 := by omega
        simp only [↓reduceIte, hoff1, List.getD_eq_getElem?_getD, List.getElem?_replicate, hm, Option.getD_some]
      rw [hcurv0_eq] at hrawL_le
      rw [hcurv1_eq] at hrawR_le
      have hcm0 := curv_mul_le B hR1_lo hR1_hi hR2_lo hR2_hi (B.tail.getD off 0)
      have hcm1 := curv_mul_le B hR1_lo hR1_hi hR2_lo hR2_hi (B.tail.getD (off + 1) 0)
      simp only [htl0_nn, ↓reduceIte] at hcm0
      simp only [htl1_nn, ↓reduceIte] at hcm1
      have hfac_nn : 0 ≤ (binXReal b) ^ 2 / (‖R1‖ * ‖R2‖) := by positivity
      have hcomb_tail : projDir φ' (fieldQ G p q ((S.erase i).erase k) F) ≤
          (1 - θs) * (((B.tail.getD off 0 : ℤ) : ℝ) / (scaleS : ℝ)) +
          θs * (((B.tail.getD (off + 1) 0 : ℤ) : ℝ) / (scaleS : ℝ)) :=
        (hQ_le.trans hM_conv).trans (add_le_add (mul_le_mul_of_nonneg_left ht0 (by linarith))
          (mul_le_mul_of_nonneg_left ht1 hθs0))
      calc ((binXReal b) ^ 2 / (‖R1‖ * ‖R2‖)) * projDir φ' (fieldQ G p q ((S.erase i).erase k) F)
          ≤ ((binXReal b) ^ 2 / (‖R1‖ * ‖R2‖)) *
              ((1 - θs) * (((B.tail.getD off 0 : ℤ) : ℝ) / (scaleS : ℝ)) +
               θs * (((B.tail.getD (off + 1) 0 : ℤ) : ℝ) / (scaleS : ℝ))) :=
            mul_le_mul_of_nonneg_left hcomb_tail hfac_nn
        _ = (1 - θs) * (((binXReal b) ^ 2 / (‖R1‖ * ‖R2‖)) * (((B.tail.getD off 0 : ℤ) : ℝ) / (scaleS : ℝ))) +
            θs * (((binXReal b) ^ 2 / (‖R1‖ * ‖R2‖)) * (((B.tail.getD (off + 1) 0 : ℤ) : ℝ) / (scaleS : ℝ))) := by ring
        _ ≤ (1 - θs) * L j + θs * R j :=
            add_le_add (mul_le_mul_of_nonneg_left (hcm0.trans hrawL_le) (by linarith))
              (mul_le_mul_of_nonneg_left (hcm1.trans hrawR_le) hθs0)
  -- Step 2: Locate cell `j < b.endIdx` containing `t = contFieldSize Bparam S A`!
  set t := contFieldSize Bparam S A
  have ht0 : 0 ≤ t := mul_nonneg (inv_nonneg.mpr hBpos.le) (Finset.sum_nonneg fun x hx => (hA x hx).1)
  have hend_pos : 0 < b.endIdx := by have := B.hend3n; have := B.hn2; omega
  set j := min (b.endIdx - 1) ⌊t * (b.n : ℝ)⌋₊
  have hjE : j < b.endIdx := by dsimp [j]; omega
  have hcell1 : (j : ℝ) / (b.n : ℝ) ≤ t := by
    rw [div_le_iff₀ hnR]
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (mul_nonneg ht0 hnR.le))
  have hcell2 : t ≤ ((j + 1 : ℕ) : ℝ) / (b.n : ℝ) := by
    rw [le_div_iff₀ hnR]
    by_cases hfl : ⌊t * (b.n : ℝ)⌋₊ ≤ b.endIdx - 1
    · have : j = ⌊t * (b.n : ℝ)⌋₊ := min_eq_right hfl
      rw [this]; push_cast; exact le_of_lt (Nat.lt_floor_add_one _)
    · have : j = b.endIdx - 1 := min_eq_left (by omega)
      rw [this, Nat.sub_add_cancel hend_pos]
      exact (le_div_iff₀ hnR).mp htT
  have hsec := continuous_second_order_upper hp hq hBpos S A hA (gridDir b m) fα hfα B.hn_pos L R
    hZ hZi hZij hcurv j hjE ⟨hcell1, hcell2⟩
  have hchord := max_zero_pwlJCell_le_chord B.hn_pos
    (fun i => show L i ≤ R i from div_le_div_of_nonneg_right (Int.cast_le.mpr (contL_le_contR B B.tail i hm)) hS.le)
    (fun i => show R i ≤ L (i + 1) from div_le_div_of_nonneg_right (Int.cast_le.mpr (contR_le_contL_succ B B.tail i hm)) hS.le)
    j ⟨hcell1, hcell2⟩
  set θt := (b.n : ℝ) * t - (j : ℝ)
  have hθt0 : 0 ≤ θt := by dsimp [θt]; linarith [(div_le_iff₀ hnR).mp hcell1]
  have hθt1 : θt ≤ 1 := by
    have := (le_div_iff₀ hnR).mp hcell2; push_cast at this; dsimp [θt]; linarith
  -- Step 3: Knot inequalities `cos α_m + (r/n)*fα + max 0 (pwlJ r) ≤ Ytilde b r m` for `r ≤ endIdx`!
  have hsteps_all := checkStepsLoop_cont_spec B hd0 0 none (fun _ h => by simp at h) B.hsteps
  have hknot_bound : ∀ r ≤ b.endIdx,
      Real.cos (gridDir b m) + ((r : ℝ) / (b.n : ℝ)) * fα + max 0 (pwlJ b.n L R r) ≤ Ytilde b r m := by
    intro r hrE
    cases r with
    | zero =>
      rw [Ytilde_zero B hm]; simp [pwlJ]
    | succ r' =>
      have hst := hsteps_all r' (Nat.zero_le _) (by omega) m hm
      have hJ := (cont_pwlD_pwlJ_le B B.tail hm (r' + 1)).2
      have hmax_le : max 0 (pwlJ b.n L R (r' + 1)) ≤
          ((maxInt 0 ((contDA b B.tail (r' + 1)).2.2.getD m 0) : ℤ) : ℝ) / (scaleS : ℝ) := by
        rw [maxInt_eq, Int.cast_max, Int.cast_zero]
        apply max_le (div_nonneg (le_max_left _ _) hS.le)
        exact hJ.trans (div_le_div_of_nonneg_right (le_max_right _ _) hS.le)
      have hstR : ((binCo b).getD m 0 : ℝ) / (scaleS : ℝ) +
          (((r' + 1 : ℕ) : ℝ) / (b.n : ℝ)) * fα +
          ((maxInt 0 ((contDA b B.tail (r' + 1)).2.2.getD m 0) : ℤ) : ℝ) / (scaleS : ℝ) ≤
          (((b.table.getD (r' + 1) []).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ) := by
        have h1 : (((binCo b).getD m 0 + Int.ofNat (r' + 1) * (binLinStep b).getD m 0 +
            maxInt 0 ((contDA b B.tail (r' + 1)).2.2.getD m 0) : ℤ) : ℝ) / (scaleS : ℝ) ≤
            (((b.table.getD (r' + 1) []).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hst) hS.le
        dsimp [fα]
        simp only [Int.cast_add, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast] at h1
        have hlin : (((r' + 1 : ℕ) : ℝ) / (b.n : ℝ)) * (((binLinStep b).getD m 0 : ℝ) / (scaleS : ℝ) * (b.n : ℝ)) =
            ((r' + 1 : ℕ) : ℝ) * ((binLinStep b).getD m 0 : ℝ) / (scaleS : ℝ) := by
          field_simp [hnR.ne', hS.ne']
        rw [hlin]; linarith [show (((binCo b).getD m 0 : ℝ) + ((r' + 1 : ℕ) : ℝ) * ((binLinStep b).getD m 0 : ℝ) +
            ((maxInt 0 ((contDA b B.tail (r' + 1)).2.2.getD m 0) : ℤ) : ℝ)) / (scaleS : ℝ) =
            ((binCo b).getD m 0 : ℝ) / (scaleS : ℝ) + ((r' + 1 : ℕ) : ℝ) * ((binLinStep b).getD m 0 : ℝ) / (scaleS : ℝ) +
            ((maxInt 0 ((contDA b B.tail (r' + 1)).2.2.getD m 0) : ℤ) : ℝ) / (scaleS : ℝ) by ring]
      unfold Ytilde; linarith
  have hk1 := hknot_bound j hjE.le
  have hk2 := hknot_bound (j + 1) hjE
  rw [Ypwl_eq_cell B m j hjE hcell1 hcell2]
  have hθ_comm : t * (b.n : ℝ) - (j : ℝ) = θt := by dsimp [θt]; ring
  rw [hθ_comm]
  have hlin_id : Real.cos (gridDir b m) + t * fα =
      (1 - θt) * (Real.cos (gridDir b m) + ((j : ℝ) / (b.n : ℝ)) * fα) +
      θt * (Real.cos (gridDir b m) + (((j + 1 : ℕ) : ℝ) / (b.n : ℝ)) * fα) := by
    dsimp [θt]; push_cast; field_simp [hnR.ne']; ring
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left hk1 (by linarith : 0 ≤ 1 - θt))
    (mul_le_mul_of_nonneg_left hk2 hθt0)
  linarith

/-- **Lemma 5.2 (Discrete polygon update step)**:
    If `checkBin b = true` with `2 ≤ b.d`, `b.d = b.n`, and on all proper induced subgraphs of `S`
    the discrete polygon `Ytilde` and tail cap `discM` hold, and the ratio invariants hold on `S`
    and `S - i`, then `projDir (gridDir b m) (fieldQ G p q S (indField U)) ≤ Ytilde b U.card m`
    for all binary eligible `U` with `U.card ≤ b.endIdx`. -/
theorem polygon_step_discrete {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) {b : BinSpec} (B : BinData b) (hd2 : 2 ≤ b.d) (hdn : b.d = b.n)
    (hdeg : HasMaxDegLe G (b.d + 1))
    {q : ℂ} (hq : q ≠ 0) {θ : ℝ}
    (hz : ((‖q‖ : ℂ) / q) = Complex.exp (Complex.I * (θ : ℂ)))
    (hq_norm : ‖q‖ = (b.rnum : ℝ) / (b.rden : ℝ))
    (hθ1 : binAngle b.left ≤ θ) (hθ2 : θ ≤ binAngle b.right)
    (S : Finset V)
    (hZ : fieldZ G p q S 0 ≠ 0)
    (hZi : ∀ i, DiscEligible G b.d S i → fieldZ G p q (S.erase i) 0 ≠ 0)
    (hZij : ∀ i, DiscEligible G b.d S i → ∀ k, DiscEligible G b.d (S.erase i) k →
      fieldZ G p q ((S.erase i).erase k) 0 ≠ 0)
    (hR_S : ∀ i, DiscEligible G b.d S i →
      binAngle b.lower ≤ Complex.arg (delRatio G p q S i) ∧
      Complex.arg (delRatio G p q S i) ≤ binAngle b.upper ∧
      binAReal b ≤ ‖delRatio G p q S i‖ ∧ ‖delRatio G p q S i‖ ≤ binUmaxReal b)
    (hR_Si : ∀ i, DiscEligible G b.d S i → ∀ k, DiscEligible G b.d (S.erase i) k →
      binAngle b.lower ≤ Complex.arg (delRatio G p q (S.erase i) k) ∧
      Complex.arg (delRatio G p q (S.erase i) k) ≤ binAngle b.upper ∧
      binAReal b ≤ ‖delRatio G p q (S.erase i) k‖ ∧ ‖delRatio G p q (S.erase i) k‖ ≤ binUmaxReal b)
    (hPoly_sub : ∀ i, DiscEligible G b.d S i → ∀ k, DiscEligible G b.d (S.erase i) k →
      ∀ W : Finset V, DiscEligibleSet G b.d ((S.erase i).erase k) W → W.card ≤ b.endIdx →
      ∀ m < b.m, projDir (gridDir b m) (fieldQ G p q ((S.erase i).erase k) (indField W)) ≤
        Ytilde b W.card m)
    (hM_sub : ∀ i, DiscEligible G b.d S i → ∀ k, DiscEligible G b.d (S.erase i) k →
      ∀ W : Finset V, DiscEligibleSet G b.d ((S.erase i).erase k) W →
      ‖fieldQ G p q ((S.erase i).erase k) (indField W)‖ ≤
        discM (binLReal b) (1 / ((b.d : ℝ) - 1)) b.endIdx W.card) :
    ∀ U : Finset V, DiscEligibleSet G b.d S U → U.card ≤ b.endIdx →
      ∀ m < b.m, projDir (gridDir b m) (fieldQ G p q S (indField U)) ≤ Ytilde b U.card m := by
  intro U hU hU_card m hm
  have hd_pos : 0 < b.d := by omega
  have hS := scaleS_pos
  have hnR : (0 : ℝ) < (b.n : ℝ) := by exact_mod_cast B.hn_pos
  have hscale : (b.d : ℝ) / ‖q‖ = binXReal b := by
    have hne : (b.d == 0) = false := by simp [show b.d ≠ 0 by omega]
    unfold binXReal binXNum binXDen; rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hq_norm]
    have hrnumR : (b.rnum : ℝ) ≠ 0 := by exact_mod_cast B.hrnum.ne'
    have hrdenR : (b.rden : ℝ) ≠ 0 := by exact_mod_cast B.hrden.ne'
    simp only [Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast]; field_simp [hrnumR, hrdenR]
  by_cases hU0 : U.card = 0
  · have hUe : U = ∅ := Finset.card_eq_zero.mp hU0
    have hQ1 : fieldQ G p q S (indField U) = 1 := by
      rw [← fieldQ_zero hZ]; unfold fieldQ; congr 1
      apply fieldZ_depends_on_S; intro v _; simp [indField, hUe]
    rw [hQ1, projDir_one, hU0, Ytilde_zero B hm]
  · set F : ℕ → ℝ := fun r => (((discLeftRow b B.tail r).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ)
    set fα : ℝ := (((binLinStep b).getD m 0 : ℝ) / (scaleS : ℝ)) * (b.n : ℝ)
    have hfα : projDir (gridDir b m) (-(b.d : ℂ) / q) ≤ fα := by
      have h := projDir_neg_scale_div_q_le_linStep B hq hz hscale hθ1 hθ2 hm
      simpa only [Complex.ofReal_natCast] using h
    -- Curvature bound for `r < U.card - 1`, `P.card = r`!
    have hcurv : ∀ r < U.card - 1,
        ∀ i, DiscEligible G b.d S i → ∀ k, DiscEligible G b.d (S.erase i) k →
        ∀ P : Finset V, DiscEligibleSet G b.d ((S.erase i).erase k) P → P.card = r →
          projDir (gridDir b m) (pairCurv G p q (b.d : ℝ) S i k (indField P)) ≤ F r := by
      intro r hr i hi k hk P hP hPcard
      set S' := (S.erase i).erase k
      set Field := fieldOr (fieldOr (indField P) (nbhdField p i)) (nbhdField p k)
      set R1 := delRatio G p q S i
      set R2 := delRatio G p q (S.erase i) k
      obtain ⟨harg1_lo, harg1_hi, hR1_lo, hR1_hi⟩ := hR_S i hi
      obtain ⟨harg2_lo, harg2_hi, hR2_lo, hR2_hi⟩ := hR_Si i hi k hk
      have hR1_ne : R1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le B.haReal_pos hR1_lo)
      have hR2_ne : R2 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le B.haReal_pos hR2_lo)
      rw [projDir_pairCurv_eq hq hz hscale S i k (indField P) hR1_ne hR2_ne (gridDir b m)]
      set φ' := gridDir b m + Complex.arg R1 + Complex.arg R2 - 2 * θ
      -- Expand `Field` via `fieldQ_bernoulli_subset` on `T = P ∪ N_i ∪ N_k ⊆ S'`!
      set T := P ∪ (S'.filter (G.Adj i)) ∪ (S'.filter (G.Adj k))
      have hT_elig : DiscEligibleSet G b.d S' T := by
        refine ⟨?_, fun x hx => ?_⟩
        · intro x hx
          simp only [T, Finset.mem_union, Finset.mem_filter] at hx
          rcases hx with (hxP | hx1) | hx2
          · exact hP.1 hxP
          · exact hx1.1
          · exact hx2.1
        · simp only [T, Finset.mem_union, Finset.mem_filter] at hx
          rcases hx with (hxP | hx1) | hx2
          · exact hP.2 x hxP
          · have hxk : x ≠ k := Finset.ne_of_mem_erase hx1.1
            exact discEligible_erase (discEligible_of_adj_erase hdeg (Finset.mem_of_mem_erase hx1.1) hx1.2) hxk
          · exact discEligible_of_adj_erase hdeg hx2.1 hx2.2
      have hT_card : T.card ≤ r + 2 * b.n := by
        have h1 : (S'.filter (G.Adj i)).card ≤ b.d :=
          (Finset.card_le_card (Finset.filter_subset_filter _
            ((Finset.erase_subset k _).trans (Finset.erase_subset i S)))).trans hi.2
        have h2 : (S'.filter (G.Adj k)).card ≤ b.d :=
          (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset k _))).trans hk.2
        have hu1 := Finset.card_union_le P (S'.filter (G.Adj i))
        have hu2 := Finset.card_union_le (P ∪ S'.filter (G.Adj i)) (S'.filter (G.Adj k))
        have hT_eq : T.card = (P ∪ S'.filter (G.Adj i) ∪ S'.filter (G.Adj k)).card := rfl
        omega
      have hF_supp : ∀ x ∈ S', x ∉ T → Field x = 0 := by
        intro x hx hxT
        have hxP : x ∉ P := fun h => hxT (Finset.mem_union_left _ (Finset.mem_union_left _ h))
        have hxi : ¬ G.Adj i x := fun h => hxT (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h⟩)))
        have hxk : ¬ G.Adj k x := fun h => hxT (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h⟩))
        have h1 : indField P x = 0 := by simp [indField, hxP]
        have h2 : p i x = 0 := hp.zero_of_not_adj i x hxi
        have h3 : p k x = 0 := hp.zero_of_not_adj k x hxk
        dsimp [Field, fieldOr, nbhdField]; rw [h1, h2, h3]; ring
      have hF_01 : ∀ x ∈ T, 0 ≤ Field x ∧ Field x ≤ 1 := by
        intro x _
        have h01 : 0 ≤ indField P x ∧ indField P x ≤ 1 := by
          unfold indField; split_ifs <;> norm_num
        have h1 := fieldOr_mem_Icc (B := nbhdField p i) h01.1 h01.2 (hp.nonneg i x) (hp.le_one i x)
        exact fieldOr_mem_Icc (B := nbhdField p k) h1.1 h1.2 (hp.nonneg k x) (hp.le_one k x)
      have hbern : fieldQ G p q S' Field =
          ∑ W ∈ T.powerset, ((∏ x ∈ T, if x ∈ W then Field x else 1 - Field x : ℝ) : ℂ) *
            fieldQ G p q S' (indField W) := by
        rw [fieldQ_bernoulli_subset hp q S' T hT_elig.1 Field]
        refine Finset.sum_congr rfl fun W hW => ?_
        congr 1; unfold fieldQ
        refine congrArg (· / fieldZ G p q S' 0) ?_
        apply fieldZ_depends_on_S; intro x hx
        have hWT := Finset.mem_powerset.mp hW
        by_cases hxT : x ∈ T
        · simp [indField, hxT]
        · have hxW : x ∉ W := fun h => hxT (hWT h)
          simp [indField, hxT, hxW, hF_supp x hx hxT]
      have hraw_le : ((curvRowAt b (binCo b) B.tail (binArc2 b) (binC2 b) (binSmall b) (r + 2 * b.n) false).getD m 0 : ℝ) / (scaleS : ℝ) ≤ F r :=
        div_le_div_of_nonneg_right (by exact_mod_cast discLeft_ge_raw B B.tail r hm) hS.le
      set idx := r + 2 * b.n
      by_cases hidx : idx ≤ b.endIdx
      · -- Inside table (`idx ≤ endIdx`): bound every `B' ∈ T.powerset` by `row = max(co, table[idx])`!
        set row := List.zipWith maxInt (binCo b) (b.table.getD idx [])
        have hco_len : (binCo b).length = b.m := by unfold binCo; simp
        have hrow_len : row.length = b.m := by
          dsimp only [row]; rw [List.length_zipWith, hco_len, B.hrow_len idx hidx, min_self]
        have hz_grid : ∀ d < b.m, projDir (gridDir b d) (fieldQ G p q S' Field) ≤
            ∑ _u ∈ (Finset.univ : Finset (Fin 1)), (1 : ℝ) * (((row.getD d 0 : ℤ) : ℝ) / (scaleS : ℝ)) := by
          intro d hd
          rw [Fin.sum_univ_one, one_mul, hbern, projDir_sum]
          have hwt_nn : ∀ W ∈ T.powerset, 0 ≤ ∏ x ∈ T, if x ∈ W then Field x else 1 - Field x :=
            fun W _ => bernoulli_weights_nonneg hF_01
          have hsum_w := bernoulli_weights_sum T Field
          calc ∑ W ∈ T.powerset, projDir (gridDir b d)
                (((∏ x ∈ T, if x ∈ W then Field x else 1 - Field x : ℝ) : ℂ) * fieldQ G p q S' (indField W))
              = ∑ W ∈ T.powerset, (∏ x ∈ T, if x ∈ W then Field x else 1 - Field x) *
                  projDir (gridDir b d) (fieldQ G p q S' (indField W)) :=
                Finset.sum_congr rfl fun W _ => projDir_ofReal_mul _ _ _
            _ ≤ ∑ W ∈ T.powerset, (∏ x ∈ T, if x ∈ W then Field x else 1 - Field x) *
                  (((row.getD d 0 : ℤ) : ℝ) / (scaleS : ℝ)) := by
                refine Finset.sum_le_sum fun W hW => mul_le_mul_of_nonneg_left ?_ (hwt_nn W hW)
                have hWT : W ⊆ T := Finset.mem_powerset.mp hW
                have hW_elig : DiscEligibleSet G b.d S' W := ⟨hWT.trans hT_elig.1, fun x hx => hT_elig.2 x (hWT hx)⟩
                have hW_card : W.card ≤ idx := (Finset.card_le_card hWT).trans hT_card
                have hpoly := hPoly_sub i hi k hk W hW_elig (hW_card.trans hidx) d hd
                have hchord : Ytilde b W.card d ≤ max (Ytilde b 0 d) (Ytilde b idx d) := by
                  have hc := Ytilde_le_chord B hd (Nat.zero_le W.card) hW_card hidx
                  simp only [Nat.sub_zero] at hc
                  have hidx_pos : (0 : ℝ) < (idx : ℝ) := by exact_mod_cast (by have := B.hn_pos; omega : 0 < idx)
                  have hadd : ((idx - W.card : ℕ) : ℝ) + (W.card : ℝ) = (idx : ℝ) := by
                    rw [Nat.cast_sub hW_card]; ring
                  have h1 : ((idx - W.card : ℕ) : ℝ) * Ytilde b 0 d + (W.card : ℝ) * Ytilde b idx d ≤
                      (idx : ℝ) * max (Ytilde b 0 d) (Ytilde b idx d) := by
                    calc _ ≤ ((idx - W.card : ℕ) : ℝ) * max (Ytilde b 0 d) (Ytilde b idx d) +
                              (W.card : ℝ) * max (Ytilde b 0 d) (Ytilde b idx d) :=
                            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _))
                              (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _))
                      _ = (idx : ℝ) * max (Ytilde b 0 d) (Ytilde b idx d) := by rw [← add_mul, hadd]
                  exact le_of_mul_le_mul_left (hc.trans h1) hidx_pos
                have hmax_row : max (Ytilde b 0 d) (Ytilde b idx d) ≤ ((row.getD d 0 : ℤ) : ℝ) / (scaleS : ℝ) := by
                  rw [Ytilde_zero B hd]
                  have hd_t : d < (b.table.getD idx []).length := by rw [B.hrow_len idx hidx]; exact hd
                  have hrow_d : row.getD d 0 = max ((binCo b).getD d 0) ((b.table.getD idx []).getD d 0) := by
                    dsimp [row]; rw [zipWith_getD_eq _ _ _ 0 (by omega) hd_t, maxInt_eq]
                  exact max_le
                    ((B.hco_ge_cos hd).trans (div_le_div_of_nonneg_right (by rw [hrow_d]; exact_mod_cast le_max_left _ _) hS.le))
                    ((Ytilde_le_table B idx hd).trans (div_le_div_of_nonneg_right (by rw [hrow_d]; exact_mod_cast le_max_right _ _) hS.le))
                exact (hpoly.trans hchord).trans hmax_row
            _ = (((row.getD d 0 : ℤ) : ℝ) / (scaleS : ℝ)) := by rw [← Finset.sum_mul, hsum_w, one_mul]
        have hφ1 : (((2 * (b.lower - b.right) + Int.ofNat m * gridStep b : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) ≤ φ' := by
          dsimp [φ']; unfold binAngle at harg1_lo harg2_lo hθ2; unfold gridDir
          have heq : ((2 * (b.lower - b.right) + (m : ℤ) * gridStep b : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ) =
              (m : ℝ) * (gridStep b : ℝ) * Real.pi / (halfTurnP : ℝ) +
              2 * ((b.lower : ℝ) * Real.pi / (halfTurnP : ℝ)) -
              2 * ((b.right : ℝ) * Real.pi / (halfTurnP : ℝ)) := by
            simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_ofNat, Int.cast_natCast]; ring
          change ((2 * (b.lower - b.right) + (m : ℤ) * gridStep b : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ) ≤ _
          rw [heq]; simp only [Int.cast_natCast]; linarith
        have hφ2 : φ' ≤ (((2 * (b.upper - b.left) + Int.ofNat m * gridStep b : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) := by
          dsimp [φ']; unfold binAngle at harg1_hi harg2_hi hθ1; unfold gridDir
          have heq : ((2 * (b.upper - b.left) + (m : ℤ) * gridStep b : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ) =
              (m : ℝ) * (gridStep b : ℝ) * Real.pi / (halfTurnP : ℝ) +
              2 * ((b.upper : ℝ) * Real.pi / (halfTurnP : ℝ)) -
              2 * ((b.left : ℝ) * Real.pi / (halfTurnP : ℝ)) := by
            simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_ofNat, Int.cast_natCast]; ring
          change _ ≤ ((2 * (b.upper - b.left) + (m : ℤ) * gridStep b : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)
          rw [heq]; simp only [Int.cast_natCast]; linarith
        have hlr_arc : 2 * (b.lower - b.right) ≤ 2 * (b.upper - b.left) := by
          have := B.hlower0; have := B.hupper0; have := B.hlr; omega
        have hsw := projDir_le_arcSweep_combo B (Finset.univ : Finset (Fin 1)) (fun _ => 1)
          (fun _ _ => zero_le_one) (fun _ => row) (fun _ _ => hrow_len)
          (2 * (b.lower - b.right)) (2 * (b.upper - b.left)) hlr_arc hz_grid m hm φ' hφ1 hφ2
        rw [Fin.sum_univ_one, one_mul] at hsw
        set sw := (arcSweep (binArc2 b) row).getD m 0
        have hcurv_eq : (curvRowAt b (binCo b) B.tail (binArc2 b) (binC2 b) (binSmall b) idx false).getD m 0 =
            mulUp (if sw ≥ 0 then binC2 b else binSmall b) sw := by
          unfold curvRowAt; simp only [seqInt_eq, seqListInt_eq]
          have hcond : (idx > b.endIdx || (idx == b.endIdx && false)) = false := by
            simp [show ¬ idx > b.endIdx by omega]
          rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hsw_len : (arcSweep (binArc2 b) row).length = b.m := by
            have h := curvRowAt_length b B B.tail idx false
            unfold curvRowAt at h; simp only [seqInt_eq, seqListInt_eq] at h
            rw [hcond] at h; simpa only [Bool.false_eq_true, ↓reduceIte, List.length_map] using h
          exact map_getD_eq (fun v => mulUp (if v ≥ 0 then binC2 b else binSmall b) v)
            (arcSweep (binArc2 b) row) 0 0 (by omega)
        rw [hcurv_eq] at hraw_le
        have hfac_nn : 0 ≤ (binXReal b) ^ 2 / (‖R1‖ * ‖R2‖) := by positivity
        exact ((mul_le_mul_of_nonneg_left hsw hfac_nn).trans (curv_mul_le B hR1_lo hR1_hi hR2_lo hR2_hi sw)).trans hraw_le
      · -- Tail regime `idx > b.endIdx`: bound every `W ∈ T.powerset` by `discM ... idx ≤ tail[idx - endIdx] / S`!
        have hgtE : b.endIdx < idx := not_le.mp hidx
        set off := idx - b.endIdx
        have hoff_le : off ≤ 2 * b.n := by omega
        have hidx_eq : b.endIdx + off = idx := by omega
        have hQ_le : projDir φ' (fieldQ G p q S' Field) ≤ ((B.tail.getD off 0 : ℤ) : ℝ) / (scaleS : ℝ) := by
          rw [hbern, projDir_sum]
          have hwt_nn : ∀ W ∈ T.powerset, 0 ≤ ∏ x ∈ T, if x ∈ W then Field x else 1 - Field x :=
            fun W _ => bernoulli_weights_nonneg hF_01
          have hsum_w := bernoulli_weights_sum T Field
          have htail_ge := discM_le_tail B hd2 hdn hq_norm hoff_le
          rw [hidx_eq] at htail_ge
          have hdR : (2 : ℝ) ≤ (b.d : ℝ) := by exact_mod_cast hd2
          have hb_nn : (0 : ℝ) ≤ 1 / ((b.d : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
          calc ∑ W ∈ T.powerset, projDir φ'
                (((∏ x ∈ T, if x ∈ W then Field x else 1 - Field x : ℝ) : ℂ) * fieldQ G p q S' (indField W))
              = ∑ W ∈ T.powerset, (∏ x ∈ T, if x ∈ W then Field x else 1 - Field x) *
                  projDir φ' (fieldQ G p q S' (indField W)) :=
                Finset.sum_congr rfl fun W _ => projDir_ofReal_mul _ _ _
            _ ≤ ∑ W ∈ T.powerset, (∏ x ∈ T, if x ∈ W then Field x else 1 - Field x) *
                  (((B.tail.getD off 0 : ℤ) : ℝ) / (scaleS : ℝ)) := by
                refine Finset.sum_le_sum fun W hW => mul_le_mul_of_nonneg_left ?_ (hwt_nn W hW)
                have hWT : W ⊆ T := Finset.mem_powerset.mp hW
                have hW_elig : DiscEligibleSet G b.d S' W := ⟨hWT.trans hT_elig.1, fun x hx => hT_elig.2 x (hWT hx)⟩
                have hW_card : W.card ≤ idx := (Finset.card_le_card hWT).trans hT_card
                exact ((projDir_le_norm _ _).trans (hM_sub i hi k hk W hW_elig)).trans
                  ((discM_mono (le_trans zero_le_one B.hLReal_ge_one) hb_nn hW_card).trans htail_ge)
            _ = ((B.tail.getD off 0 : ℤ) : ℝ) / (scaleS : ℝ) := by rw [← Finset.sum_mul, hsum_w, one_mul]
        have htl_nn : 0 ≤ B.tail.getD off 0 := by
          have htail_ge := discM_le_tail B hd2 hdn hq_norm hoff_le
          have hdR : (2 : ℝ) ≤ (b.d : ℝ) := by exact_mod_cast hd2
          have hMpos : 0 < discM (binLReal b) (1 / ((b.d : ℝ) - 1)) b.endIdx (b.endIdx + off) := by
            unfold discM; exact mul_pos (lt_of_lt_of_le zero_lt_one B.hLReal_ge_one)
              (pow_pos (by have : (0 : ℝ) < 1 / ((b.d : ℝ) - 1) := div_pos one_pos (by linarith); linarith) _)
          have hpos : (0 : ℝ) < (B.tail.getD off 0 : ℝ) :=
            (div_pos_iff_of_pos_right scaleS_pos).mp (lt_of_lt_of_le hMpos htail_ge)
          exact le_of_lt (by exact_mod_cast hpos)
        have hcurv_eq : (curvRowAt b (binCo b) B.tail (binArc2 b) (binC2 b) (binSmall b) idx false).getD m 0 =
            mulUp (binC2 b) (B.tail.getD off 0) := by
          unfold curvRowAt; simp only [seqInt_eq]
          have hcond : (idx > b.endIdx || (idx == b.endIdx && false)) = true := by
            simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
          rw [hcond]; simp only [↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_replicate, hm, Option.getD_some, off]
        rw [hcurv_eq] at hraw_le
        have hcm := curv_mul_le B hR1_lo hR1_hi hR2_lo hR2_hi (B.tail.getD off 0)
        simp only [htl_nn, ↓reduceIte] at hcm
        have hfac_nn : 0 ≤ (binXReal b) ^ 2 / (‖R1‖ * ‖R2‖) := by positivity
        exact ((mul_le_mul_of_nonneg_left hQ_le hfac_nn).trans hcm).trans hraw_le
    -- Apply `discrete_second_order_upper` and compare with `checkStepsLoop_disc_spec`!
    have hsec := discrete_second_order_upper hp hq hd_pos S U hU (gridDir b m) fα hfα F hZ hZi hZij hcurv
    have hacc := disc_acc_ge_sum B B.tail hm U.card
    have hsteps_all := checkStepsLoop_disc_spec B hd_pos 0 (by simpa [discDerivRow, discAccRow] using B.hsteps)
    have hst := hsteps_all (U.card - 1) (Nat.zero_le _) (by omega) m hm
    have hcard_eq : U.card - 1 + 1 = U.card := by omega
    rw [hcard_eq] at hst
    have hsum_match : ((b.d : ℝ) ^ 2)⁻¹ * ∑ r ∈ Finset.range (U.card - 1),
        ((U.card - 1 - r : ℕ) : ℝ) * F r ≤
        (((discAccRow b B.tail U.card).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ) := by
      rw [hdn]
      have hre : ∑ r ∈ Finset.range (U.card - 1), ((U.card - 1 - r : ℕ) : ℝ) * F r =
          ∑ r ∈ Finset.range (U.card - 1), ((U.card - 1 - r : ℕ) : ℝ) * (((discLeftRow b B.tail r).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ) :=
        Finset.sum_congr rfl fun r _ => by dsimp [F]; ring
      rw [hre]; exact hacc
    have hmax_le : max 0 (((b.d : ℝ) ^ 2)⁻¹ * ∑ r ∈ Finset.range (U.card - 1), ((U.card - 1 - r : ℕ) : ℝ) * F r) ≤
        ((maxInt 0 ((discAccRow b B.tail U.card).getD m 0) : ℤ) : ℝ) / (scaleS : ℝ) := by
      rw [maxInt_eq, Int.cast_max, Int.cast_zero]
      apply max_le (div_nonneg (le_max_left _ _) hS.le)
      exact hsum_match.trans (div_le_div_of_nonneg_right (le_max_right _ _) hS.le)
    have hstR : ((binCo b).getD m 0 : ℝ) / (scaleS : ℝ) +
        ((U.card : ℝ) / (b.d : ℝ)) * fα +
        ((maxInt 0 ((discAccRow b B.tail U.card).getD m 0) : ℤ) : ℝ) / (scaleS : ℝ) ≤
        (((b.table.getD U.card []).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ) := by
      have h1 : (((binCo b).getD m 0 + Int.ofNat U.card * (binLinStep b).getD m 0 +
          maxInt 0 ((discAccRow b B.tail U.card).getD m 0) : ℤ) : ℝ) / (scaleS : ℝ) ≤
          (((b.table.getD U.card []).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hst) hS.le
      dsimp [fα]; rw [hdn]
      simp only [Int.cast_add, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast] at h1
      have hlin : (U.card : ℝ) / (b.n : ℝ) * (((binLinStep b).getD m 0 : ℝ) / (scaleS : ℝ) * (b.n : ℝ)) =
          (U.card : ℝ) * ((binLinStep b).getD m 0 : ℝ) / (scaleS : ℝ) := by
        field_simp [hnR.ne', hS.ne']
      rw [hlin]
      linarith [show (((binCo b).getD m 0 : ℝ) + (U.card : ℝ) * ((binLinStep b).getD m 0 : ℝ) +
          ((maxInt 0 ((discAccRow b B.tail U.card).getD m 0) : ℤ) : ℝ)) / (scaleS : ℝ) =
          ((binCo b).getD m 0 : ℝ) / (scaleS : ℝ) + (U.card : ℝ) * ((binLinStep b).getD m 0 : ℝ) / (scaleS : ℝ) +
          ((maxInt 0 ((discAccRow b B.tail U.card).getD m 0) : ℤ) : ℝ) / (scaleS : ℝ) by ring]
    unfold Ytilde; linarith

end PolygonStepTheorems

end ChromaticZeros
