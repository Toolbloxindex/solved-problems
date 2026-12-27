module

public import IvanovViola.Residues

/-!
# Section 3b: Repair Comparisons `q_j` and Golden-Ratio Norm Bounds

This module formalizes the second half of Section 3 of `PAPER.md`:
1. Exponential bounds for `n >= 30`: `A / T < 1/500`, `B / A < 1/1000`, `A > 400`.
2. Exact formulas for the five repair projections `q_0, ..., q_4` and strict minimality
   of `q_2`, proving that residue-2 flips uniquely maximize the norm among single-bit repairs
   of `F`.
3. Exact algebraic identities for `|F|^2 - |G|^2` and `|G|^2 - |H|^2`.
4. Exact rational margin inequalities proving `|F - 2 z^2| > |G| > |H|` for every `n >= 30`
   with `10 ∣ n` (and in particular every positive multiple of 30).
-/

@[expose] public section


namespace IvanovViola

open scoped BigOperators

section ExponentialBounds

lemma pow_div_two_lt_inv500 {n : ℕ} (hn : 30 ≤ n) :
    goldenG ^ n / (2 : ℝ) ^ n < 1 / 500 := by
  have h1 : goldenG / 2 < 81 / 100 := by linarith [goldenG_lt]
  have h0 : 0 ≤ goldenG / 2 := by linarith [goldenG_pos]
  have hpow1 : (goldenG / 2) ^ n < (81 / 100 : ℝ) ^ n :=
    pow_lt_pow_left₀ h1 h0 (by omega)
  have hpow2 : (81 / 100 : ℝ) ^ n ≤ (81 / 100 : ℝ) ^ 30 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have hnum : (81 / 100 : ℝ) ^ 30 < 1 / 500 := by norm_num
  rw [← div_pow]
  linarith

lemma goldenG_pow_lt_two_pow_div500 {n : ℕ} (hn : 30 ≤ n) :
    goldenG ^ n < (2 : ℝ) ^ n / 500 := by
  have hT : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h := (div_lt_iff₀ hT).mp (pow_div_two_lt_inv500 hn)
  linarith

lemma goldenH_div_goldenG_pow_lt_inv1000 {n : ℕ} (hn : 30 ≤ n) :
    goldenH ^ n / goldenG ^ n < 1 / 1000 := by
  have hsq : (2 : ℝ) < goldenG ^ 2 := by
    have := goldenG_sq
    linarith [goldenG_gt]
  have hratio : goldenH / goldenG < 1 / 2 := by
    rw [goldenH_div_goldenG]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h0 : 0 ≤ goldenH / goldenG := div_nonneg (le_of_lt goldenH_pos) (le_of_lt goldenG_pos)
  have hpow1 : (goldenH / goldenG) ^ n < (1 / 2 : ℝ) ^ n :=
    pow_lt_pow_left₀ hratio h0 (by omega)
  have hpow2 : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ 30 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have hnum : (1 / 2 : ℝ) ^ 30 < 1 / 1000 := by norm_num
  rw [← div_pow]
  linarith

lemma goldenH_pow_lt_goldenG_pow_div1000 {n : ℕ} (hn : 30 ≤ n) :
    goldenH ^ n < goldenG ^ n / 1000 := by
  have hA : (0 : ℝ) < goldenG ^ n := pow_pos goldenG_pos n
  have h := (div_lt_iff₀ hA).mp (goldenH_div_goldenG_pow_lt_inv1000 hn)
  linarith

lemma goldenG_pow_gt_400 {n : ℕ} (hn : 30 ≤ n) :
    (400 : ℝ) < goldenG ^ n := by
  have h1 : (161 / 100 : ℝ) ^ 30 < goldenG ^ 30 :=
    pow_lt_pow_left₀ goldenG_gt (by norm_num) (by decide)
  have h2 : goldenG ^ 30 ≤ goldenG ^ n :=
    pow_le_pow_right₀ (by linarith [goldenG_gt]) hn
  have hnum : (400 : ℝ) < (161 / 100 : ℝ) ^ 30 := by norm_num
  linarith

end ExponentialBounds

section RepairComparisons

/-- The repair projection `q_j = sigma_j * Re(F * star(z^j))`. -/
noncomputable def qVal (n : ℕ) (j : ZMod 5) : ℝ :=
  repairSign j * (Fsum n * starRingEnd ℂ (zeta5 ^ j.val)).re

lemma complex_norm_sub_sq (x y : ℂ) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * (x * starRingEnd ℂ y).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

lemma complex_norm_add_sq (x y : ℂ) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * (x * starRingEnd ℂ y).re := by
  have h := complex_norm_sub_sq x (-y)
  simp only [sub_neg_eq_add, norm_neg, map_neg, mul_neg, Complex.neg_re] at h
  linarith

lemma repairSign_sq (j : ZMod 5) : repairSign j ^ 2 = 1 := by
  unfold repairSign
  split_ifs <;> norm_num

lemma norm_repair_sq (n : ℕ) (j : ZMod 5) :
    ‖Fsum n - 2 * (repairSign j : ℂ) * zeta5 ^ j.val‖ ^ 2 =
      ‖Fsum n‖ ^ 2 + 4 - 4 * qVal n j := by
  rw [complex_norm_sub_sq]
  have hy_norm : ‖(2 : ℂ) * (repairSign j : ℂ) * zeta5 ^ j.val‖ ^ 2 = 4 := by
    rw [norm_mul, norm_mul, norm_pow, norm_zeta5, one_pow, mul_one, Complex.norm_real]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2, mul_pow, Real.norm_eq_abs, sq_abs, repairSign_sq]
    norm_num
  have hre : (Fsum n * starRingEnd ℂ (2 * (repairSign j : ℂ) * zeta5 ^ j.val)).re =
      2 * qVal n j := by
    rw [map_mul, map_mul, Complex.conj_ofReal]
    have h2c : starRingEnd ℂ (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
    rw [h2c]
    have hfac : Fsum n * (2 * (repairSign j : ℂ) * starRingEnd ℂ (zeta5 ^ j.val)) =
        (((2 * repairSign j : ℝ) : ℂ)) * (Fsum n * starRingEnd ℂ (zeta5 ^ j.val)) := by
      push_cast
      ring
    rw [hfac, Complex.re_ofReal_mul]
    unfold qVal
    ring
  rw [hy_norm, hre]
  ring

private lemma Fsum_eq_neg_u_sub_v (n : ℕ) :
    Fsum n =
      -((2 * (residueCount n 0 : ℝ) - goldenG ^ n : ℝ) : ℂ) -
        ((2 * (residueCount n 1 : ℝ) : ℝ) : ℂ) * zeta5 := by
  unfold Fsum
  push_cast
  ring

private lemma u_pos_and_v_gt_u {n : ℕ} (hn : 30 ≤ n) (h10 : 10 ∣ n) :
    let u : ℝ := 2 * (residueCount n 0 : ℝ) - goldenG ^ n
    let v : ℝ := 2 * (residueCount n 1 : ℝ)
    0 < u ∧ u < v := by
  intro u v
  set T : ℝ := (2 : ℝ) ^ n
  set A : ℝ := goldenG ^ n
  set B : ℝ := goldenH ^ n
  have h5r := five_mul_residueCount_zero h10
  have h5s := five_mul_residueCount_one h10
  have hAT : A < T / 500 := goldenG_pow_lt_two_pow_div500 hn
  have hBA : B < A / 1000 := goldenH_pow_lt_goldenG_pow_div1000 hn
  have hApos : 0 < A := pow_pos goldenG_pos n
  have hBpos : 0 < B := pow_pos goldenH_pos n
  have hTpos : 0 < T := by positivity
  have h5u : 5 * u = 2 * T - A + 4 * B := by
    dsimp only [u, T, A, B]
    linarith
  have h5vu : 5 * (v - u) = (1 + 2 * goldenH) * A - 2 * (2 + goldenG) * B := by
    dsimp only [u, v, T, A, B]
    linarith
  have hu_pos : 0 < u := by linarith
  have hvu_pos : 0 < v - u := by
    have h1 : (222 : ℝ) / 100 * A < (1 + 2 * goldenH) * A := by
      have hh := goldenH_gt
      nlinarith
    have h2 : 2 * (2 + goldenG) * B < 8 * (A / 1000) := by
      have hg := goldenG_lt
      nlinarith
    linarith
  exact ⟨hu_pos, by linarith⟩

/-- Exact values of the five repair projections `q_0, ..., q_4` and strict minimality of `q_2`. -/
theorem qVal_two_lt {n : ℕ} (hn : 30 ≤ n) (h10 : 10 ∣ n) {j : ZMod 5} (hj : j ≠ 2) :
    qVal n 2 < qVal n j := by
  set u : ℝ := 2 * (residueCount n 0 : ℝ) - goldenG ^ n
  set v : ℝ := 2 * (residueCount n 1 : ℝ)
  have huv := u_pos_and_v_gt_u hn h10
  have hu_pos : 0 < u := huv.1
  have huv_lt : u < v := huv.2
  have hv_pos : 0 < v := lt_trans hu_pos huv_lt
  have hF : Fsum n = -(u : ℂ) - (v : ℂ) * zeta5 := Fsum_eq_neg_u_sub_v n
  have hq0 : qVal n 0 = u + v * goldenH / 2 := by
    unfold qVal repairSign
    have hmem : (0 : ZMod 5) ∈ ({0, 1} : Finset (ZMod 5)) := by decide
    have hv0 : (0 : ZMod 5).val = 0 := rfl
    rw [ite_eq_left hmem, hv0, pow_zero, map_one, mul_one, hF]
    simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, zero_mul, sub_zero, zeta5_re]
    ring
  have hq1 : qVal n 1 = u * goldenH / 2 + v := by
    unfold qVal repairSign
    have hmem : (1 : ZMod 5) ∈ ({0, 1} : Finset (ZMod 5)) := by decide
    have hv1 : (1 : ZMod 5).val = 1 := rfl
    rw [ite_eq_left hmem, hv1, pow_one, star_zeta5, hF]
    have hexp : (-(u : ℂ) - (v : ℂ) * zeta5) * zeta5 ^ 4 =
        -(u : ℂ) * zeta5 ^ 4 - (v : ℂ) := by
      have hp := zeta5_pow_five
      linear_combination -(v : ℂ) * hp
    rw [hexp]
    simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul, sub_zero, zeta5_four_re]
    ring
  have hq2 : qVal n 2 = u * goldenG / 2 - v * goldenH / 2 := by
    unfold qVal repairSign
    have hmem : (2 : ZMod 5) ∉ ({0, 1} : Finset (ZMod 5)) := by decide
    have hv2 : (2 : ZMod 5).val = 2 := rfl
    rw [ite_eq_right hmem, hv2, star_zeta5_sq, hF]
    have hexp : (-(u : ℂ) - (v : ℂ) * zeta5) * zeta5 ^ 3 =
        -(u : ℂ) * zeta5 ^ 3 - (v : ℂ) * zeta5 ^ 4 := by ring
    rw [hexp]
    simp only [one_mul, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul, sub_zero, zeta5_cube_re,
      zeta5_four_re]
    ring
  have hq3 : qVal n 3 = (u + v) * goldenG / 2 := by
    unfold qVal repairSign
    have hmem : (3 : ZMod 5) ∉ ({0, 1} : Finset (ZMod 5)) := by decide
    have hv3 : (3 : ZMod 5).val = 3 := rfl
    rw [ite_eq_right hmem, hv3, star_zeta5_cube, hF]
    have hexp : (-(u : ℂ) - (v : ℂ) * zeta5) * zeta5 ^ 2 =
        -(u : ℂ) * zeta5 ^ 2 - (v : ℂ) * zeta5 ^ 3 := by ring
    rw [hexp]
    simp only [one_mul, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul, sub_zero, zeta5_sq_re,
      zeta5_cube_re]
    ring
  have hq4 : qVal n 4 = v * goldenG / 2 - u * goldenH / 2 := by
    unfold qVal repairSign
    have hmem : (4 : ZMod 5) ∉ ({0, 1} : Finset (ZMod 5)) := by decide
    have hv4 : (4 : ZMod 5).val = 4 := rfl
    rw [ite_eq_right hmem, hv4, star_zeta5_four, hF]
    have hexp : (-(u : ℂ) - (v : ℂ) * zeta5) * zeta5 =
        -(u : ℂ) * zeta5 - (v : ℂ) * zeta5 ^ 2 := by ring
    rw [hexp]
    simp only [one_mul, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul, sub_zero, zeta5_re, zeta5_sq_re]
    ring
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by
    have hd := zmod5_exhaust 0 j
    simpa using hd
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · rw [hq0, hq2]
    have hg := goldenG_lt
    have hh := goldenH_pos
    nlinarith
  · rw [hq1, hq2]
    have hdiff : u * goldenH / 2 + v - (u * goldenG / 2 - v * goldenH / 2) =
        (1 + goldenH / 2) * v - u / 2 := by
      have := goldenG_sub_goldenH
      nlinarith
    have hh := goldenH_pos
    nlinarith
  · exact False.elim (hj rfl)
  · rw [hq3, hq2]
    have hg := goldenG_pos
    have hh := goldenH_pos
    nlinarith
  · rw [hq4, hq2]
    have hdiff : v * goldenG / 2 - u * goldenH / 2 - (u * goldenG / 2 - v * goldenH / 2) =
        (goldenG + goldenH) * (v - u) / 2 := by ring
    have hg := goldenG_pos
    have hh := goldenH_pos
    nlinarith

/-- Among all single-bit repairs of `F`, strictly those at residue 2 maximize the norm. -/
theorem norm_repair_lt_two {n : ℕ} (hn : 30 ≤ n) (h10 : 10 ∣ n) {j : ZMod 5} (hj : j ≠ 2) :
    ‖Fsum n - 2 * (repairSign j : ℂ) * zeta5 ^ j.val‖ < ‖Fsum n - 2 * zeta5 ^ 2‖ := by
  have hrep2 : ‖Fsum n - 2 * (repairSign 2 : ℂ) * zeta5 ^ (2 : ZMod 5).val‖ =
      ‖Fsum n - 2 * zeta5 ^ 2‖ := by
    unfold repairSign
    have hnot : (2 : ZMod 5) ∉ ({0, 1} : Finset (ZMod 5)) := by decide
    have hv2 : (2 : ZMod 5).val = 2 := rfl
    rw [ite_eq_right hnot, hv2]
    simp
  rw [← hrep2]
  have hsq : ‖Fsum n - 2 * (repairSign j : ℂ) * zeta5 ^ j.val‖ ^ 2 <
      ‖Fsum n - 2 * (repairSign 2 : ℂ) * zeta5 ^ (2 : ZMod 5).val‖ ^ 2 := by
    rw [norm_repair_sq n j, norm_repair_sq n 2]
    linarith [qVal_two_lt hn h10 hj]
  have hnn1 : 0 ≤ ‖Fsum n - 2 * (repairSign j : ℂ) * zeta5 ^ j.val‖ := norm_nonneg _
  have hnn2 : 0 ≤ ‖Fsum n - 2 * (repairSign 2 : ℂ) * zeta5 ^ (2 : ZMod 5).val‖ := norm_nonneg _
  nlinarith

end RepairComparisons

section NormComparisons

private lemma norm_Fsum_sq (n : ℕ) :
    let A : ℝ := goldenG ^ n
    let r : ℝ := residueCount n 0
    let s : ℝ := residueCount n 1
    ‖Fsum n‖ ^ 2 = A ^ 2 - 4 * A * r + 4 * r ^ 2 + 4 * s ^ 2 -
      2 * goldenH * A * s + 4 * goldenH * r * s := by
  intro A r s
  have hF : Fsum n = ((A - 2 * r : ℝ) : ℂ) - ((2 * s : ℝ) : ℂ) * zeta5 := by
    unfold Fsum
    dsimp only [A, r, s]
    push_cast
    ring
  rw [hF, complex_norm_sub_sq]
  have h1 : ‖((A - 2 * r : ℝ) : ℂ)‖ ^ 2 = (A - 2 * r) ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h2 : ‖((2 * s : ℝ) : ℂ) * zeta5‖ ^ 2 = (2 * s) ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_zeta5, mul_one, sq_abs]
  have h3 : (((A - 2 * r : ℝ) : ℂ) * starRingEnd ℂ (((2 * s : ℝ) : ℂ) * zeta5)).re =
      (A - 2 * r) * (2 * s) * (goldenH / 2) := by
    rw [map_mul, Complex.conj_ofReal, star_zeta5]
    have hfac : ((A - 2 * r : ℝ) : ℂ) * (((2 * s : ℝ) : ℂ) * zeta5 ^ 4) =
        (((A - 2 * r) * (2 * s) : ℝ) : ℂ) * zeta5 ^ 4 := by
      push_cast
      ring
    rw [hfac, Complex.re_ofReal_mul, zeta5_four_re]
  rw [h1, h2, h3]
  ring

private lemma norm_Gsum_sq (n : ℕ) :
    let A : ℝ := goldenG ^ n
    let s : ℝ := residueCount n 1
    let t : ℝ := residueCount n 2
    ‖Gsum n‖ ^ 2 = A ^ 2 + 4 * s ^ 2 + 4 * t ^ 2 - 2 * goldenH * A * s +
      2 * goldenG * A * t + 4 * goldenH * s * t := by
  intro A s t
  have hG : Gsum n = (((A : ℝ) : ℂ) - ((2 * s : ℝ) : ℂ) * zeta5) -
      ((2 * t : ℝ) : ℂ) * zeta5 ^ 2 := by
    unfold Gsum
    dsimp only [A, s, t]
    push_cast
    ring
  rw [hG, complex_norm_sub_sq, complex_norm_sub_sq]
  have hA : ‖((A : ℝ) : ℂ)‖ ^ 2 = A ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hs : ‖((2 * s : ℝ) : ℂ) * zeta5‖ ^ 2 = (2 * s) ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_zeta5, mul_one, sq_abs]
  have ht : ‖((2 * t : ℝ) : ℂ) * zeta5 ^ 2‖ ^ 2 = (2 * t) ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_zeta5, one_pow, mul_one, sq_abs]
  have hAs : (((A : ℝ) : ℂ) * starRingEnd ℂ (((2 * s : ℝ) : ℂ) * zeta5)).re =
      A * (2 * s) * (goldenH / 2) := by
    rw [map_mul, Complex.conj_ofReal, star_zeta5]
    have hfac : ((A : ℝ) : ℂ) * (((2 * s : ℝ) : ℂ) * zeta5 ^ 4) =
        ((A * (2 * s) : ℝ) : ℂ) * zeta5 ^ 4 := by push_cast; ring
    rw [hfac, Complex.re_ofReal_mul, zeta5_four_re]
  have hcross :
      ((((A : ℝ) : ℂ) - ((2 * s : ℝ) : ℂ) * zeta5) *
        starRingEnd ℂ (((2 * t : ℝ) : ℂ) * zeta5 ^ 2)).re =
      A * (2 * t) * (-goldenG / 2) - (2 * s) * (2 * t) * (goldenH / 2) := by
    rw [map_mul, Complex.conj_ofReal, star_zeta5_sq]
    have hfac : (((A : ℝ) : ℂ) - ((2 * s : ℝ) : ℂ) * zeta5) * (((2 * t : ℝ) : ℂ) * zeta5 ^ 3) =
        ((A * (2 * t) : ℝ) : ℂ) * zeta5 ^ 3 - (((2 * s) * (2 * t) : ℝ) : ℂ) * zeta5 ^ 4 := by
      push_cast
      ring
    rw [hfac, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      zeta5_cube_re, zeta5_four_re]
  rw [hA, hs, ht, hAs, hcross]
  ring

private lemma norm_Hsum_sq (n : ℕ) :
    let A : ℝ := goldenG ^ n
    let t : ℝ := residueCount n 2
    ‖Hsum n‖ ^ 2 = (A + 2 * goldenG * t) ^ 2 := by
  intro A t
  have hH : Hsum n = ((A + 2 * goldenG * t : ℝ) : ℂ) := by
    unfold Hsum
    dsimp only [A, t]
    push_cast
    ring
  rw [hH, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Exact algebraic identity `|F|^2 - |G|^2 = 4(r - t)(r + t + h s) - A(4 r + 2 g t)`. -/
theorem norm_Fsum_sq_sub_Gsum_sq (n : ℕ) :
    let A : ℝ := goldenG ^ n
    let r : ℝ := residueCount n 0
    let s : ℝ := residueCount n 1
    let t : ℝ := residueCount n 2
    ‖Fsum n‖ ^ 2 - ‖Gsum n‖ ^ 2 =
      4 * (r - t) * (r + t + goldenH * s) - A * (4 * r + 2 * goldenG * t) := by
  intro A r s t
  rw [norm_Fsum_sq n, norm_Gsum_sq n]
  dsimp only [A, r, s, t]
  ring

/-- Exact algebraic identity `|G|^2 - |H|^2 = 4(s - t)(s + g t) - 2 A(h s + g t)`. -/
theorem norm_Gsum_sq_sub_Hsum_sq (n : ℕ) :
    let A : ℝ := goldenG ^ n
    let s : ℝ := residueCount n 1
    let t : ℝ := residueCount n 2
    ‖Gsum n‖ ^ 2 - ‖Hsum n‖ ^ 2 =
      4 * (s - t) * (s + goldenG * t) - 2 * A * (goldenH * s + goldenG * t) := by
  intro A s t
  rw [norm_Gsum_sq n, norm_Hsum_sq n]
  dsimp only [A, s, t]
  have hg2 : goldenG ^ 2 = goldenG + 1 := goldenG_sq
  have hh : goldenH = goldenG - 1 := rfl
  linear_combination -4 * (residueCount n 2 : ℝ) ^ 2 * hg2 +
    4 * (residueCount n 1 : ℝ) * (residueCount n 2 : ℝ) * hh

/-- Rational margin lower bound: `|F|^2 - |G|^2 > (1/100) A T` for `n >= 30`, `10 ∣ n`. -/
theorem norm_Fsum_sq_sub_Gsum_sq_gt {n : ℕ} (hn : 30 ≤ n) (h10 : 10 ∣ n) :
    (1 / 100 : ℝ) * (goldenG ^ n * (2 : ℝ) ^ n) < ‖Fsum n‖ ^ 2 - ‖Gsum n‖ ^ 2 := by
  rw [norm_Fsum_sq_sub_Gsum_sq n]
  set T : ℝ := (2 : ℝ) ^ n
  set A : ℝ := goldenG ^ n
  set B : ℝ := goldenH ^ n
  set r : ℝ := (residueCount n 0 : ℝ)
  set s : ℝ := (residueCount n 1 : ℝ)
  set t : ℝ := (residueCount n 2 : ℝ)
  have h5r := five_mul_residueCount_zero h10
  have h5s := five_mul_residueCount_one h10
  have h5t := five_mul_residueCount_two h10
  have hTpos : 0 < T := by positivity
  have hApos : 0 < A := pow_pos goldenG_pos n
  have hBpos : 0 < B := pow_pos goldenH_pos n
  have hAT : A < T / 500 := goldenG_pow_lt_two_pow_div500 hn
  have hBA : B < A / 1000 := goldenH_pow_lt_goldenG_pow_div1000 hn
  have hBT : B < T / 500000 := by linarith
  have hg1 := goldenG_gt
  have hg2 := goldenG_lt
  have hh1 := goldenH_gt
  have hh2 := goldenH_lt
  have hr_lo : (198 / 1000 : ℝ) * T < r := by linarith
  have hr_hi : r < (202 / 1000 : ℝ) * T := by linarith
  have hs_lo : (198 / 1000 : ℝ) * T < s := by
    have h1 : goldenG * B < 2 * B := by nlinarith
    have h2 : 0 < goldenH * A := by positivity
    linarith
  have ht_lo : (198 / 1000 : ℝ) * T < t := by
    have h1 : goldenG * A < (162 / 100) * A := by nlinarith
    have h2 : 0 < goldenH * B := by positivity
    linarith
  have ht_hi : t < (202 / 1000 : ℝ) * T := by
    have h1 : goldenH * B < B := by nlinarith
    have h2 : 0 < goldenG * A := by positivity
    linarith
  have hrt : (361 / 500 : ℝ) * A < r - t := by
    have h5rt : 5 * (r - t) = (2 + goldenG) * A + (2 - goldenH) * B := by linarith
    have h1 : (361 / 100 : ℝ) * A < (2 + goldenG) * A := by nlinarith
    have h2 : 0 < (2 - goldenH) * B := by nlinarith
    linarith
  have hsum_lo : (261 / 100 : ℝ) * ((198 / 1000 : ℝ) * T) < r + t + goldenH * s := by
    have hhs : (61 / 100 : ℝ) * ((198 / 1000 : ℝ) * T) < goldenH * s := by nlinarith
    linarith
  have hpen_hi : 4 * r + 2 * goldenG * t < (724 / 100 : ℝ) * ((202 / 1000 : ℝ) * T) := by
    have hgt : goldenG * t < (162 / 100 : ℝ) * ((202 / 1000 : ℝ) * T) := by nlinarith
    linarith
  have hmain :
      4 * ((361 / 500 : ℝ) * A) * ((261 / 100 : ℝ) * ((198 / 1000 : ℝ) * T)) <
        4 * (r - t) * (r + t + goldenH * s) := by
    have hp1 : 0 < (361 / 500 : ℝ) * A := by positivity
    have hp2 : 0 < (261 / 100 : ℝ) * ((198 / 1000 : ℝ) * T) := by positivity
    nlinarith
  have hsub : A * (4 * r + 2 * goldenG * t) <
      A * ((724 / 100 : ℝ) * ((202 / 1000 : ℝ) * T)) :=
    mul_lt_mul_of_pos_left hpen_hi hApos
  have hconst : (1 / 100 : ℝ) <
      4 * (361 / 500 : ℝ) * (261 / 100 : ℝ) * (198 / 1000 : ℝ) -
        (724 / 100 : ℝ) * (202 / 1000 : ℝ) := by norm_num
  have hATpos : 0 < A * T := mul_pos hApos hTpos
  nlinarith

/-- Rational margin lower bound: `|G|^2 - |H|^2 > (1/100) A T` for `n >= 30`, `10 ∣ n`. -/
theorem norm_Gsum_sq_sub_Hsum_sq_gt {n : ℕ} (hn : 30 ≤ n) (h10 : 10 ∣ n) :
    (1 / 100 : ℝ) * (goldenG ^ n * (2 : ℝ) ^ n) < ‖Gsum n‖ ^ 2 - ‖Hsum n‖ ^ 2 := by
  rw [norm_Gsum_sq_sub_Hsum_sq n]
  set T : ℝ := (2 : ℝ) ^ n
  set A : ℝ := goldenG ^ n
  set B : ℝ := goldenH ^ n
  set s : ℝ := (residueCount n 1 : ℝ)
  set t : ℝ := (residueCount n 2 : ℝ)
  have h5s := five_mul_residueCount_one h10
  have h5t := five_mul_residueCount_two h10
  have hTpos : 0 < T := by positivity
  have hApos : 0 < A := pow_pos goldenG_pos n
  have hBpos : 0 < B := pow_pos goldenH_pos n
  have hAT : A < T / 500 := goldenG_pow_lt_two_pow_div500 hn
  have hBA : B < A / 1000 := goldenH_pow_lt_goldenG_pow_div1000 hn
  have hBT : B < T / 500000 := by linarith
  have hg1 := goldenG_gt
  have hg2 := goldenG_lt
  have hh1 := goldenH_gt
  have hh2 := goldenH_lt
  have hs_lo : (198 / 1000 : ℝ) * T < s := by
    have h1 : goldenG * B < 2 * B := by nlinarith
    have h2 : 0 < goldenH * A := by positivity
    linarith
  have hs_hi : s < (202 / 1000 : ℝ) * T := by
    have h1 : goldenH * A < A := by nlinarith
    have h2 : 0 < goldenG * B := by positivity
    linarith
  have ht_lo : (198 / 1000 : ℝ) * T < t := by
    have h1 : goldenG * A < (162 / 100) * A := by nlinarith
    have h2 : 0 < goldenH * B := by positivity
    linarith
  have ht_hi : t < (202 / 1000 : ℝ) * T := by
    have h1 : goldenH * B < B := by nlinarith
    have h2 : 0 < goldenG * A := by positivity
    linarith
  have hst : (222 / 500 : ℝ) * ((999 / 1000 : ℝ) * A) < s - t := by
    have h5st : 5 * (s - t) = (goldenG + goldenH) * (A - B) := by linarith
    have h1 : (222 / 100 : ℝ) < goldenG + goldenH := by linarith
    have h2 : (999 / 1000 : ℝ) * A < A - B := by linarith
    have h3 : (222 / 100 : ℝ) * ((999 / 1000 : ℝ) * A) < (goldenG + goldenH) * (A - B) := by
      nlinarith
    linarith
  have hsum_lo : (261 / 100 : ℝ) * ((198 / 1000 : ℝ) * T) < s + goldenG * t := by
    have hgt : (161 / 100 : ℝ) * ((198 / 1000 : ℝ) * T) < goldenG * t := by nlinarith
    linarith
  have hpen_hi : 2 * (goldenH * s + goldenG * t) <
      2 * ((224 / 100 : ℝ) * ((202 / 1000 : ℝ) * T)) := by
    have hhs : goldenH * s < (62 / 100 : ℝ) * ((202 / 1000 : ℝ) * T) := by nlinarith
    have hgt : goldenG * t < (162 / 100 : ℝ) * ((202 / 1000 : ℝ) * T) := by nlinarith
    linarith
  have hmain :
      4 * ((222 / 500 : ℝ) * ((999 / 1000 : ℝ) * A)) * ((261 / 100 : ℝ) * ((198 / 1000 : ℝ) * T)) <
        4 * (s - t) * (s + goldenG * t) := by
    have hp1 : 0 < (222 / 500 : ℝ) * ((999 / 1000 : ℝ) * A) := by positivity
    have hp2 : 0 < (261 / 100 : ℝ) * ((198 / 1000 : ℝ) * T) := by positivity
    nlinarith
  have hsub : 2 * A * (goldenH * s + goldenG * t) <
      A * (2 * ((224 / 100 : ℝ) * ((202 / 1000 : ℝ) * T))) := by
    have hmul := mul_lt_mul_of_pos_left hpen_hi hApos
    linarith
  have hconst : (1 / 100 : ℝ) <
      4 * (222 / 500 : ℝ) * (999 / 1000 : ℝ) * (261 / 100 : ℝ) * (198 / 1000 : ℝ) -
        2 * (224 / 100 : ℝ) * (202 / 1000 : ℝ) := by norm_num
  have hATpos : 0 < A * T := mul_pos hApos hTpos
  nlinarith

/-- Strict norm dominance `|G| < |F - 2 z^2|` for all `n >= 30`, `10 ∣ n`. -/
theorem norm_Gsum_lt_repaired_Fsum {n : ℕ} (hn : 30 ≤ n) (h10 : 10 ∣ n) :
    ‖Gsum n‖ < ‖Fsum n - 2 * zeta5 ^ 2‖ := by
  have hrep_sq : ‖Fsum n‖ ^ 2 - 4 * ‖Fsum n‖ ≤ ‖Fsum n - 2 * zeta5 ^ 2‖ ^ 2 := by
    have hsq := complex_norm_sub_sq (Fsum n) (2 * zeta5 ^ 2)
    have hy : ‖(2 : ℂ) * zeta5 ^ 2‖ ^ 2 = 4 := by
      rw [norm_mul, norm_pow, norm_zeta5, one_pow, mul_one]
      norm_num
    have hre_le : (Fsum n * starRingEnd ℂ (2 * zeta5 ^ 2)).re ≤ 2 * ‖Fsum n‖ := by
      calc
        (Fsum n * starRingEnd ℂ (2 * zeta5 ^ 2)).re
            ≤ ‖Fsum n * starRingEnd ℂ (2 * zeta5 ^ 2)‖ := Complex.re_le_norm _
        _ = ‖Fsum n‖ * ‖(2 : ℂ) * zeta5 ^ 2‖ := by rw [norm_mul, Complex.norm_conj]
        _ = 2 * ‖Fsum n‖ := by
              rw [norm_mul, norm_pow, norm_zeta5, one_pow, mul_one]
              have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
              rw [h2]; ring
    rw [hsq, hy]
    linarith
  have hF_le : ‖Fsum n‖ ≤ (2 : ℝ) ^ n := by
    rw [← Qsum_basePair_zero h10]
    exact norm_Qsum_le _
  have hA400 : (400 : ℝ) < goldenG ^ n := goldenG_pow_gt_400 hn
  have hTpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hloss : 4 * ‖Fsum n‖ < (1 / 100 : ℝ) * (goldenG ^ n * (2 : ℝ) ^ n) := by
    nlinarith
  have hFG := norm_Fsum_sq_sub_Gsum_sq_gt hn h10
  have hsq_lt : ‖Gsum n‖ ^ 2 < ‖Fsum n - 2 * zeta5 ^ 2‖ ^ 2 := by linarith
  have hnn1 : 0 ≤ ‖Gsum n‖ := norm_nonneg _
  have hnn2 : 0 ≤ ‖Fsum n - 2 * zeta5 ^ 2‖ := norm_nonneg _
  nlinarith

/-- Strict norm dominance `|H| < |G|` for all `n >= 30`, `10 ∣ n`. -/
theorem norm_Hsum_lt_Gsum {n : ℕ} (hn : 30 ≤ n) (h10 : 10 ∣ n) :
    ‖Hsum n‖ < ‖Gsum n‖ := by
  have hGH := norm_Gsum_sq_sub_Hsum_sq_gt hn h10
  have hpos : (0 : ℝ) < (1 / 100 : ℝ) * (goldenG ^ n * (2 : ℝ) ^ n) := by
    have hA : 0 < goldenG ^ n := pow_pos goldenG_pos n
    positivity
  have hsq_lt : ‖Hsum n‖ ^ 2 < ‖Gsum n‖ ^ 2 := by linarith
  have hnn1 : 0 ≤ ‖Hsum n‖ := norm_nonneg _
  have hnn2 : 0 ≤ ‖Gsum n‖ := norm_nonneg _
  nlinarith

/-- Combined norm chain `|H| < |G| < |F - 2 z^2|` for all `n >= 30`, `10 ∣ n`. -/
theorem norm_Hsum_lt_repaired_Fsum {n : ℕ} (hn : 30 ≤ n) (h10 : 10 ∣ n) :
    ‖Hsum n‖ < ‖Fsum n - 2 * zeta5 ^ 2‖ :=
  lt_trans (norm_Hsum_lt_Gsum hn h10) (norm_Gsum_lt_repaired_Fsum hn h10)

end NormComparisons

end IvanovViola
