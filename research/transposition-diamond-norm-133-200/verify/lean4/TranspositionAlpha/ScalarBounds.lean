module

public import Mathlib.Analysis.Real.Pi.Bounds
public import TranspositionAlpha.MatrixAnalysis
public import TranspositionAlpha.Bipartite
public import TranspositionAlpha.Reduction
public import TranspositionAlpha.Unitary
public import TranspositionAlpha.Optimality
public import TranspositionAlpha.Quadratic

@[expose] public section

/-!
# Section 6: Elementary Scalar Certificates and Finite-Dimensional Bounds

This module formalizes all of Section 6 of the paper:
* Exact cotangent evaluations `t_3 = √3`, `t_4 = 1 + √2`, `t_5 = √(5 + 2√5)`, `t_6 = 2 + √3`,
  their rational upper enclosures `k_d < k` from Table 2, and `0.63275 < 2 / π < 0.636620`.
* Proposition 6.1 (`prop:scalar-cert`): all five rows of Table 2 (`β(3) < 0.63664`,
  `β(4) < 0.64642`, `β(5) < 0.65164`, `β(6) < 0.65465`, and `∀ d ≥ 2, β(d) < 0.66196`) via
  exact rational convexity certificates `(Q_A, Q_B)` at the split points `b`.
* Proposition 6.2 (`prop:finite-d`): the concave fractional-part bound (6.2), its monotonicity
  in `h`, the `ζ`-strengthening (6.3), and the exact kernel-verified (`decide`, zero
  `native_decide`) adaptive dyadic interval certificates of Table 3 proving
  `β(3) < 0.63275 < 2 / π`, `β(4) < 0.64568`, `β(5) < 0.65122`, and `β(6) < 0.65402`.
-/

namespace TranspositionAlpha

open scoped Matrix MatrixOrder ComplexOrder Kronecker
open Matrix

section ExactCotangentsAndPi

/-- Half-angle identity: `cot(x)^2 = (1 + cos(2x)) / (1 - cos(2x))` when `sin x ≠ 0`. -/
lemma cot_sq_eq_one_add_cos_div {x : ℝ} (hsin : Real.sin x ≠ 0) :
    cot x ^ 2 = (1 + Real.cos (2 * x)) / (1 - Real.cos (2 * x)) := by
  have h1 : 1 + Real.cos (2 * x) = 2 * Real.cos x ^ 2 := by
    rw [Real.cos_two_mul]; ring
  have h2 : 1 - Real.cos (2 * x) = 2 * Real.sin x ^ 2 := by
    rw [Real.cos_two_mul']
    have := Real.sin_sq_add_cos_sq x
    linarith
  rw [cot, div_pow, h1, h2]
  field_simp [hsin]

lemma tVal_three : tVal 3 = Real.sqrt 3 := by
  rw [tVal, cot]
  have harg : Real.pi / (2 * ((3 : ℕ) : ℝ)) = Real.pi / 6 := by norm_num
  rw [harg, Real.cos_pi_div_six, Real.sin_pi_div_six]
  ring

lemma tVal_four : tVal 4 = 1 + Real.sqrt 2 := by
  have harg : Real.pi / (2 * ((4 : ℕ) : ℝ)) = Real.pi / 8 := by norm_num
  have hsin : 0 < Real.sin (Real.pi / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos (Real.pi / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have ht_pos : 0 ≤ tVal 4 := by
    rw [tVal, harg, cot]; exact div_nonneg hcos.le hsin.le
  have hsq : tVal 4 ^ 2 = (1 + Real.sqrt 2) ^ 2 := by
    rw [tVal, harg, cot_sq_eq_one_add_cos_div hsin.ne']
    have h2 : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
    rw [h2, Real.cos_pi_div_four]
    have hden : 1 - Real.sqrt 2 / 2 ≠ 0 := by
      have h2lt : Real.sqrt 2 < 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      linarith
    rw [div_eq_iff hden]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  exact (sq_eq_sq₀ ht_pos (by positivity)).mp hsq

lemma tVal_five : tVal 5 = Real.sqrt (5 + 2 * Real.sqrt 5) := by
  have harg : Real.pi / (2 * ((5 : ℕ) : ℝ)) = Real.pi / 10 := by norm_num
  have hsin : 0 < Real.sin (Real.pi / 10) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos (Real.pi / 10) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have ht_pos : 0 ≤ tVal 5 := by
    rw [tVal, harg, cot]; exact div_nonneg hcos.le hsin.le
  have hsq : tVal 5 ^ 2 = Real.sqrt (5 + 2 * Real.sqrt 5) ^ 2 := by
    rw [tVal, harg, cot_sq_eq_one_add_cos_div hsin.ne', Real.sq_sqrt (by positivity)]
    have h2 : 2 * (Real.pi / 10) = Real.pi / 5 := by ring
    rw [h2, Real.cos_pi_div_five]
    have hden : 1 - (1 + Real.sqrt 5) / 4 ≠ 0 := by
      have h5lt : Real.sqrt 5 < 3 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
      linarith
    rw [div_eq_iff hden]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  exact (sq_eq_sq₀ ht_pos (Real.sqrt_nonneg _)).mp hsq

lemma tVal_six : tVal 6 = 2 + Real.sqrt 3 := by
  have harg : Real.pi / (2 * ((6 : ℕ) : ℝ)) = Real.pi / 12 := by norm_num
  have hsin : 0 < Real.sin (Real.pi / 12) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos (Real.pi / 12) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have ht_pos : 0 ≤ tVal 6 := by
    rw [tVal, harg, cot]; exact div_nonneg hcos.le hsin.le
  have hsq : tVal 6 ^ 2 = (2 + Real.sqrt 3) ^ 2 := by
    rw [tVal, harg, cot_sq_eq_one_add_cos_div hsin.ne']
    have h2 : 2 * (Real.pi / 12) = Real.pi / 6 := by ring
    rw [h2, Real.cos_pi_div_six]
    have hden : 1 - Real.sqrt 3 / 2 ≠ 0 := by
      have h3lt : Real.sqrt 3 < 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
      linarith
    rw [div_eq_iff hden]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  exact (sq_eq_sq₀ ht_pos (by positivity)).mp hsq

lemma kVal_three_lt : kVal 3 < 577351 / 1000000 := by
  rw [kVal, tVal_three]; norm_num
  have h : Real.sqrt 3 < 3 * (577351 / 1000000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

lemma kVal_four_lt : kVal 4 < 603554 / 1000000 := by
  rw [kVal, tVal_four]; norm_num
  have h : Real.sqrt 2 < 4 * (603554 / 1000000 : ℝ) - 1 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

lemma kVal_five_lt : kVal 5 < 615537 / 1000000 := by
  rw [kVal, tVal_five]; norm_num
  have h5 : Real.sqrt 5 < 2236068 / 1000000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h : Real.sqrt (5 + 2 * Real.sqrt 5) < 5 * (615537 / 1000000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  linarith

lemma kVal_six_lt : kVal 6 < 622009 / 1000000 := by
  rw [kVal, tVal_six]; norm_num
  have h : Real.sqrt 3 < 6 * (622009 / 1000000 : ℝ) - 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

lemma two_div_pi_lt : 2 / Real.pi < 636620 / 1000000 := by
  rw [div_lt_iff₀ Real.pi_pos]
  linarith [Real.pi_gt_d6]

lemma lt_two_div_pi_d3 : (63275 / 100000 : ℝ) < 2 / Real.pi := by
  rw [lt_div_iff₀ Real.pi_pos]
  linarith [Real.pi_lt_d6]

lemma kVal_lt_uniform {d : ℕ} (hd : 2 ≤ d) : kVal d < 636620 / 1000000 :=
  (kVal_lt_two_div_pi (by omega)).trans two_div_pi_lt

end ExactCotangentsAndPi

section Proposition61

/-- The cleared quadratic `Q_A(s)` from Proposition 6.1 (branch `ℓ ≤ s`). -/
def quadA (C k s : ℝ) : ℝ :=
  (4 * (C - k) - (4 * C - 3 * k) * s) * (1 - 2 * s) - s * ((2 - 4 * C ^ 2) - s)

/-- Derivative `Q_A'(s)` of `quadA`. -/
def quadA' (C k s : ℝ) : ℝ :=
  (-8 * (C - k) - (4 * C - 3 * k) - (2 - 4 * C ^ 2)) + 2 * (2 * (4 * C - 3 * k) + 1) * s

/-- The cleared quadratic `Q_B(s)` from Proposition 6.1 (branch `ℓ ≤ (1 + s) H_s / r`). -/
noncomputable def quadB (C k s : ℝ) : ℝ :=
  (4 - 2 * s) * (C - k) * (1 - 2 * s) -
    (s + (2 * C - k) * (1 + s) / (4 * C ^ 2)) * ((2 - 4 * C ^ 2) - s)

/-- Derivative `Q_B'(s)` of `quadB`. -/
noncomputable def quadB' (C k s : ℝ) : ℝ :=
  (-10 * (C - k) + (2 * C - k) / (4 * C ^ 2) - (1 + (2 * C - k) / (4 * C ^ 2)) * (2 - 4 * C ^ 2)) +
    2 * (4 * (C - k) + 1 + (2 * C - k) / (4 * C ^ 2)) * s

/-- General scalar convexity exclusion engine for Proposition 6.1 (`prop:scalar-cert`). -/
theorem beta_lt_of_scalar_cert {d : ℕ} (hd : 2 ≤ d) {C k b : ℝ}
    (hk_pos : 0 < k) (hk_lt_C : k < C)
    (hr_gt : (3 / 2 : ℝ) < 4 * C ^ 2) (hr_lt : 4 * C ^ 2 < 2)
    (hkd_lt : kVal d < k)
    (hb_pos : 0 < b) (hb_lt : b < 2 - 4 * C ^ 2)
    (hQA_b : 0 < quadA C k b) (hQB_b : 0 < quadB C k b)
    (hQA'_b : quadA' C k b ≤ 0) (hQB'_b : 0 ≤ quadB' C k b) :
    beta d < C := by
  by_contra hge; push Not at hge
  obtain ⟨opt⟩ := exists_beta_optimizer hd
  obtain ⟨ld⟩ := exists_leadingData hd opt
  have hC_pos : 0 < C := lt_trans hk_pos hk_lt_C
  have hc_sq : 4 * C ^ 2 ≤ 4 * beta d ^ 2 := by nlinarith
  have hc_gt : (3 / 2 : ℝ) < 4 * beta d ^ 2 := lt_of_lt_of_le hr_gt hc_sq
  have ⟨hhs1, _, hhs3⟩ := ld.hs_purity_bounds hd
  have hs_nn : 0 ≤ ld.s := ld.hs_nn
  have hs_le_max : ld.s ≤ 2 - 4 * C ^ 2 := by linarith
  have hs_lt_half : ld.s < 1 / 2 := by linarith
  have h1_2s_pos : 0 < 1 - 2 * ld.s := by linarith
  have hH_ge : ld.h ≤ (2 - 4 * C ^ 2 - ld.s) / (1 - 2 * ld.s) := by
    have h1 := (ld.op_bound_and_h_le hd hc_gt).2
    have h2 : (2 - ld.s - 4 * beta d ^ 2) / (1 - 2 * ld.s) ≤
        (2 - 4 * C ^ 2 - ld.s) / (1 - 2 * ld.s) :=
      div_le_div_of_nonneg_right (by linarith) h1_2s_pos.le
    exact h1.trans h2
  have ⟨hell_min, _⟩ := ld.discrepancy_estimates hd hc_gt
  have hell_le_s : ld.ell ≤ ld.s := hell_min.trans (min_le_left _ _)
  have hell_le_B : ld.ell ≤ (1 + ld.s) * ((2 - 4 * C ^ 2 - ld.s) / (1 - 2 * ld.s)) / (4 * C ^ 2) := by
    have h1 : ld.ell ≤ (1 + ld.s) * ld.h / (4 * beta d ^ 2) := hell_min.trans (min_le_right _ _)
    have h2 : (1 + ld.s) * ld.h / (4 * beta d ^ 2) ≤ (1 + ld.s) * ld.h / (4 * C ^ 2) :=
      div_le_div_of_nonneg_left (mul_nonneg (by linarith) (ld.hh_nn (by omega)))
        (by linarith) hc_sq
    have h3 : (1 + ld.s) * ld.h / (4 * C ^ 2) ≤
        (1 + ld.s) * ((2 - 4 * C ^ 2 - ld.s) / (1 - 2 * ld.s)) / (4 * C ^ 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH_ge (by linarith)) (by linarith)
    exact h1.trans (h2.trans h3)
  -- Replace c, k_d, h by C, k, H_s in Proposition 5.2
  have hquad := ld.quadratic_discrepancy_inequality hd hc_gt
  have hmono : (C - k) * (4 - 2 * ld.s - ld.ell) - C * ld.ell -
      ld.s * ((2 - 4 * C ^ 2 - ld.s) / (1 - 2 * ld.s)) ≤ 0 := by
    have h4s_pos : 0 < 4 - 2 * ld.s - 2 * ld.ell := by linarith
    have h4sl_pos : 0 < 4 - 2 * ld.s - ld.ell := by nlinarith [vecNorm_nonneg ld.z, show ld.ell = vecNorm ld.z ^ 2 from rfl]
    have hstep1 : (C - kVal d) * (4 - 2 * ld.s - ld.ell) - C * ld.ell ≤
        (beta d - kVal d) * (4 - 2 * ld.s - ld.ell) - beta d * ld.ell := by
      have : ((beta d - kVal d) * (4 - 2 * ld.s - ld.ell) - beta d * ld.ell) -
          ((C - kVal d) * (4 - 2 * ld.s - ld.ell) - C * ld.ell) =
          (beta d - C) * (4 - 2 * ld.s - 2 * ld.ell) := by ring
      nlinarith
    have hstep2 : (C - k) * (4 - 2 * ld.s - ld.ell) - C * ld.ell ≤
        (C - kVal d) * (4 - 2 * ld.s - ld.ell) - C * ld.ell := by
      have : ((C - kVal d) * (4 - 2 * ld.s - ld.ell) - C * ld.ell) -
          ((C - k) * (4 - 2 * ld.s - ld.ell) - C * ld.ell) =
          (k - kVal d) * (4 - 2 * ld.s - ld.ell) := by ring
      nlinarith
    have hstep3 : ld.s * ld.h ≤ ld.s * ((2 - 4 * C ^ 2 - ld.s) / (1 - 2 * ld.s)) :=
      mul_le_mul_of_nonneg_left hH_ge hs_nn
    linarith
  have h2Ck_pos : 0 < 2 * C - k := by linarith
  have hQA_le : quadA C k ld.s ≤ 0 := by
    have h1 : (C - k) * (4 - 2 * ld.s - ld.s) - C * ld.s -
        ld.s * ((2 - 4 * C ^ 2 - ld.s) / (1 - 2 * ld.s)) ≤ 0 := by
      have : ((C - k) * (4 - 2 * ld.s - ld.ell) - C * ld.ell) -
          ((C - k) * (4 - 2 * ld.s - ld.s) - C * ld.s) = (2 * C - k) * (ld.s - ld.ell) := by ring
      nlinarith
    have h2 := mul_nonpos_of_nonpos_of_nonneg h1 h1_2s_pos.le
    have hident : ((C - k) * (4 - 2 * ld.s - ld.s) - C * ld.s -
        ld.s * ((2 - 4 * C ^ 2 - ld.s) / (1 - 2 * ld.s))) * (1 - 2 * ld.s) = quadA C k ld.s := by
      simp only [quadA]; field_simp [h1_2s_pos.ne']; ring
    linarith
  have hQB_le : quadB C k ld.s ≤ 0 := by
    let ellB := (1 + ld.s) * ((2 - 4 * C ^ 2 - ld.s) / (1 - 2 * ld.s)) / (4 * C ^ 2)
    have h1 : (C - k) * (4 - 2 * ld.s - ellB) - C * ellB -
        ld.s * ((2 - 4 * C ^ 2 - ld.s) / (1 - 2 * ld.s)) ≤ 0 := by
      have : ((C - k) * (4 - 2 * ld.s - ld.ell) - C * ld.ell) -
          ((C - k) * (4 - 2 * ld.s - ellB) - C * ellB) = (2 * C - k) * (ellB - ld.ell) := by ring
      nlinarith
    have h2 := mul_nonpos_of_nonpos_of_nonneg h1 h1_2s_pos.le
    have hident : ((C - k) * (4 - 2 * ld.s - ellB) - C * ellB -
        ld.s * ((2 - 4 * C ^ 2 - ld.s) / (1 - 2 * ld.s))) * (1 - 2 * ld.s) = quadB C k ld.s := by
      simp only [quadB, ellB]; field_simp [h1_2s_pos.ne', (show 4 * C ^ 2 ≠ 0 by linarith)]; ring
    linarith
  -- Convexity of quadA on [0, b] and quadB on [b, s_max]
  have hQA_taylor : quadA C k ld.s = quadA C k b + quadA' C k b * (ld.s - b) +
      (2 * (4 * C - 3 * k) + 1) * (ld.s - b) ^ 2 := by
    simp only [quadA, quadA']; ring
  have hQB_taylor : quadB C k ld.s = quadB C k b + quadB' C k b * (ld.s - b) +
      (4 * (C - k) + 1 + (2 * C - k) / (4 * C ^ 2)) * (ld.s - b) ^ 2 := by
    simp only [quadB, quadB']; field_simp [show 4 * C ^ 2 ≠ 0 by linarith]; ring
  have hleadA : 0 < 2 * (4 * C - 3 * k) + 1 := by linarith
  have hleadB : 0 < 4 * (C - k) + 1 + (2 * C - k) / (4 * C ^ 2) := by
    have : 0 < (2 * C - k) / (4 * C ^ 2) := div_pos h2Ck_pos (by linarith)
    linarith
  have _ := hb_pos
  have _ := hb_lt
  rcases le_total ld.s b with hle | hge'
  · have hpos : 0 < quadA C k ld.s := by
      rw [hQA_taylor]
      nlinarith only [hQA_b, hQA'_b, hleadA, hle, sq_nonneg (ld.s - b)]
    linarith
  · have hpos : 0 < quadB C k ld.s := by
      rw [hQB_taylor]
      nlinarith only [hQB_b, hQB'_b, hleadB, hge', sq_nonneg (ld.s - b)]
    linarith

/-- **Proposition 6.1 (`prop:scalar-cert`), Table 2 Row 1**: `β(3) < 0.63664`. -/
theorem scalar_cert_d3 : beta 3 < 63664 / 100000 :=
  beta_lt_of_scalar_cert (by omega) (k := 577351 / 1000000) (b := 21522 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) kVal_three_lt
    (by norm_num) (by norm_num)
    (by simp only [quadA]; norm_num) (by simp only [quadB]; norm_num)
    (by simp only [quadA']; norm_num) (by simp only [quadB']; norm_num)

/-- **Proposition 6.1 (`prop:scalar-cert`), Table 2 Row 2**: `β(4) < 0.64642`. -/
theorem scalar_cert_d4 : beta 4 < 64642 / 100000 :=
  beta_lt_of_scalar_cert (by omega) (k := 603554 / 1000000) (b := 16870 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) kVal_four_lt
    (by norm_num) (by norm_num)
    (by simp only [quadA]; norm_num) (by simp only [quadB]; norm_num)
    (by simp only [quadA']; norm_num) (by simp only [quadB']; norm_num)

/-- **Proposition 6.1 (`prop:scalar-cert`), Table 2 Row 3**: `β(5) < 0.65164`. -/
theorem scalar_cert_d5 : beta 5 < 65164 / 100000 :=
  beta_lt_of_scalar_cert (by omega) (k := 615537 / 1000000) (b := 14753 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) kVal_five_lt
    (by norm_num) (by norm_num)
    (by simp only [quadA]; norm_num) (by simp only [quadB]; norm_num)
    (by simp only [quadA']; norm_num) (by simp only [quadB']; norm_num)

/-- **Proposition 6.1 (`prop:scalar-cert`), Table 2 Row 4**: `β(6) < 0.65465`. -/
theorem scalar_cert_d6 : beta 6 < 65465 / 100000 :=
  beta_lt_of_scalar_cert (by omega) (k := 622009 / 1000000) (b := 13621 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) kVal_six_lt
    (by norm_num) (by norm_num)
    (by simp only [quadA]; norm_num) (by simp only [quadB]; norm_num)
    (by simp only [quadA']; norm_num) (by simp only [quadB']; norm_num)

/-- **Proposition 6.1 (`prop:scalar-cert`), Table 2 Row 5**: Uniform scalar bound
`∀ d ≥ 2, β(d) < 0.66196`. -/
theorem scalar_cert_uniform {d : ℕ} (hd : 2 ≤ d) : beta d < 66196 / 100000 :=
  beta_lt_of_scalar_cert hd (k := 636620 / 1000000) (b := 11100 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (kVal_lt_uniform hd)
    (by norm_num) (by norm_num)
    (by simp only [quadA]; norm_num) (by simp only [quadB]; norm_num)
    (by simp only [quadA']; norm_num) (by simp only [quadB']; norm_num)

end Proposition61

section Proposition62Analytic

/-- Two-term concave fractional-part inequality: for `a, b ∈ [0, 1]`,
`{a + b}(1 - {a + b}) ≤ a(1 - a) + b(1 - b)`. -/
lemma fract_add_mul_one_sub_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    Int.fract (a + b) * (1 - Int.fract (a + b)) ≤ a * (1 - a) + b * (1 - b) := by
  by_cases h1 : a + b < 1
  · have hf : Int.fract (a + b) = a + b := Int.fract_eq_self.mpr ⟨by linarith, h1⟩
    rw [hf]; nlinarith
  · push Not at h1
    by_cases h2 : a + b < 2
    · have hf : Int.fract (a + b) = a + b - 1 := by
        have hfl : ⌊a + b⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
        rw [Int.fract, hfl]; norm_num
      rw [hf]; nlinarith
    · push Not at h2
      have ha : a = 1 := by linarith
      have hb : b = 1 := by linarith
      subst ha; subst hb
      have hf : Int.fract ((1 : ℝ) + 1) = 0 := by
        norm_num
      rw [hf]; norm_num

/-- General concave fractional-part lemma: for any finite collection `x_i ∈ [0, 1]`,
`{∑ x_i}(1 - {∑ x_i}) ≤ ∑ x_i(1 - x_i)`. -/
lemma fract_sum_mul_one_sub_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) :
    Int.fract (∑ i ∈ s, x i) * (1 - Int.fract (∑ i ∈ s, x i)) ≤
      ∑ i ∈ s, x i * (1 - x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have ha_mem : a ∈ insert a s := Finset.mem_insert_self a s
      have ⟨ha0, ha1⟩ := hx a ha_mem
      have hs_ih := ih fun i hi => hx i (Finset.mem_insert_of_mem hi)
      let S := ∑ i ∈ s, x i
      let t := Int.fract S
      have ht0 : 0 ≤ t := Int.fract_nonneg S
      have ht1 : t ≤ 1 := (Int.fract_lt_one S).le
      have hfr : Int.fract (x a + S) = Int.fract (x a + t) := by
        have hS : x a + S = (x a + t) + (⌊S⌋ : ℝ) := by
          simp only [t, Int.fract]; ring
        rw [hS, Int.fract_add_intCast]
      rw [hfr]
      have h2 := fract_add_mul_one_sub_le ha0 ha1 ht0 ht1
      linarith

/-- Monotonicity of `u ↦ (1 + s) u - 3 s {u}(1 - {u})` for `0 ≤ s < 1/2`. -/
lemma fract_rhs_monotone {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1 / 2) :
    Monotone (fun u : ℝ => (1 + s) * u - 3 * s * (Int.fract u * (1 - Int.fract u))) := by
  intro u₁ u₂ hle
  have h1 : ∀ u : ℝ,
      (1 + s) * (⌊u⌋ : ℝ) ≤ (1 + s) * u - 3 * s * (Int.fract u * (1 - Int.fract u)) := by
    intro u
    have hu : u = (⌊u⌋ : ℝ) + Int.fract u := (Int.floor_add_fract u).symm
    have hf0 : 0 ≤ Int.fract u := Int.fract_nonneg u
    have hf1 : Int.fract u ≤ 1 := (Int.fract_lt_one u).le
    have hdiff : ((1 + s) * u - 3 * s * (Int.fract u * (1 - Int.fract u))) - (1 + s) * (⌊u⌋ : ℝ) =
        Int.fract u * (1 + s - 3 * s * (1 - Int.fract u)) := by
      linear_combination (1 + s) * hu
    have hpos : 0 ≤ Int.fract u * (1 + s - 3 * s * (1 - Int.fract u)) :=
      mul_nonneg hf0 (by nlinarith)
    linarith
  have h2 : ∀ u : ℝ,
      (1 + s) * u - 3 * s * (Int.fract u * (1 - Int.fract u)) ≤ (1 + s) * ((⌊u⌋ : ℝ) + 1) := by
    intro u
    have hu : u = (⌊u⌋ : ℝ) + Int.fract u := (Int.floor_add_fract u).symm
    have hf0 : 0 ≤ Int.fract u := Int.fract_nonneg u
    have hf1 : Int.fract u ≤ 1 := (Int.fract_lt_one u).le
    have hdiff : (1 + s) * ((⌊u⌋ : ℝ) + 1) -
        ((1 + s) * u - 3 * s * (Int.fract u * (1 - Int.fract u))) =
        (1 - Int.fract u) * (1 + s + 3 * s * Int.fract u) := by
      linear_combination -(1 + s) * hu
    have hpos : 0 ≤ (1 - Int.fract u) * (1 + s + 3 * s * Int.fract u) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith
  have hfl_le : ⌊u₁⌋ ≤ ⌊u₂⌋ := Int.floor_mono hle
  rcases eq_or_lt_of_le hfl_le with heq | hlt
  · have ht1 : Int.fract u₁ = u₁ - (⌊u₁⌋ : ℝ) := rfl
    have ht2 : Int.fract u₂ = u₂ - (⌊u₁⌋ : ℝ) := by rw [Int.fract, heq]
    have htle : Int.fract u₁ ≤ Int.fract u₂ := by linarith
    have hf1 : 0 ≤ Int.fract u₁ := Int.fract_nonneg u₁
    have hf2 : 0 ≤ Int.fract u₂ := Int.fract_nonneg u₂
    have hdiff : ((1 + s) * u₂ - 3 * s * (Int.fract u₂ * (1 - Int.fract u₂))) -
        ((1 + s) * u₁ - 3 * s * (Int.fract u₁ * (1 - Int.fract u₁))) =
        (Int.fract u₂ - Int.fract u₁) * (1 + s - 3 * s * (1 - (Int.fract u₁ + Int.fract u₂))) := by
      have hu1 : u₁ = (⌊u₁⌋ : ℝ) + Int.fract u₁ := (Int.floor_add_fract u₁).symm
      have hu2 : u₂ = (⌊u₁⌋ : ℝ) + Int.fract u₂ := by rw [heq]; exact (Int.floor_add_fract u₂).symm
      linear_combination (1 + s) * hu2 - (1 + s) * hu1
    have hpos : 0 ≤ (Int.fract u₂ - Int.fract u₁) *
        (1 + s - 3 * s * (1 - (Int.fract u₁ + Int.fract u₂))) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith
  · have hstep : (⌊u₁⌋ : ℝ) + 1 ≤ (⌊u₂⌋ : ℝ) := by
      have : ⌊u₁⌋ + 1 ≤ ⌊u₂⌋ := hlt
      exact_mod_cast this
    have hmid : (1 + s) * ((⌊u₁⌋ : ℝ) + 1) ≤ (1 + s) * (⌊u₂⌋ : ℝ) :=
      mul_le_mul_of_nonneg_left hstep (by linarith)
    exact (h2 u₁).trans (hmid.trans (h1 u₂))

/-- **Eq. (6.2) of Proposition 6.2**: Fractional-part sharpening of the `ℓ` upper bound:
`4 β(d)^2 ℓ ≤ (1 + s) h - (3 s / d) {d h}(1 - {d h})`. -/
theorem frac_ell_bound {d : ℕ} (hd : 2 ≤ d) {opt : BetaOptimizer d} (ld : LeadingData opt)
    (hc : (3 / 2 : ℝ) < 4 * beta d ^ 2) :
    4 * beta d ^ 2 * ld.ell ≤
      (1 + ld.s) * ld.h - (3 * ld.s / (d : ℝ)) *
        (Int.fract ((d : ℝ) * ld.h) * (1 - Int.fract ((d : ℝ) * ld.h))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_lt := ld.hs_lt_half hd hc
  have hcubic := ld.trace_R_L_sq_le_cubic hd hc
  have hpoly : ∀ {L : Matrix (Fin d) (Fin d) ℂ} (hL : L.PosSemidef) (hL1 : L ≤ 1),
      (((2 - ld.s : ℝ) : ℂ) • (L * L) - ((1 - 2 * ld.s : ℝ) : ℂ) • (L * L * L)).trace.re ≤
        (1 + ld.s) * L.trace.re -
          3 * ld.s * ∑ i : Fin d, hL.isHermitian.eigenvalues i * (1 - hL.isHermitian.eigenvalues i) := by
    intro L hL hL1
    have hLeig : ∀ i, 0 ≤ hL.isHermitian.eigenvalues i ∧ hL.isHermitian.eigenvalues i ≤ 1 := fun i => by
      refine ⟨hL.eigenvalues_nonneg i, ?_⟩
      have h := (opNorm_le_iff_of_posSemidef hL zero_le_one).mpr (by simpa using hL1)
      rw [opNorm_of_isHermitian hL.isHermitian, pi_norm_le_iff_of_nonneg zero_le_one] at h
      have hi := h i
      rw [Real.norm_eq_abs, abs_of_nonneg (hL.eigenvalues_nonneg i)] at hi
      exact hi
    have hcfc_eq : ((2 - ld.s : ℝ) : ℂ) • (L * L) - ((1 - 2 * ld.s : ℝ) : ℂ) • (L * L * L) =
        cfc (fun x : ℝ => (2 - ld.s) * (x * x) - (1 - 2 * ld.s) * (x * x * x)) L := by
      have h2 : L * L = cfc (fun x : ℝ => x * x) L := by
        conv_lhs => rw [← cfc_id_eq hL.isHermitian]
        rw [cfc_mul_cfc hL.isHermitian]
      have h3 : L * L * L = cfc (fun x : ℝ => x * x * x) L := by
        conv_lhs => rw [h2]; arg 2; rw [← cfc_id_eq hL.isHermitian]
        rw [cfc_mul_cfc hL.isHermitian]
      rw [h3, h2, cfc_smul_eq hL.isHermitian, cfc_smul_eq hL.isHermitian,
        cfc_sub_cfc hL.isHermitian]
    rw [hcfc_eq, trace_cfc_re hL.isHermitian]
    have htr_L : L.trace.re = ∑ i : Fin d, hL.isHermitian.eigenvalues i := by
      have h := congrArg Complex.re hL.isHermitian.trace_eq_sum_eigenvalues
      rw [Complex.re_sum] at h
      simpa using h
    rw [htr_L, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have ⟨h0, h1⟩ := hLeig i
    have hfact : ((1 + ld.s) * hL.isHermitian.eigenvalues i -
        3 * ld.s * (hL.isHermitian.eigenvalues i * (1 - hL.isHermitian.eigenvalues i))) -
        ((2 - ld.s) * (hL.isHermitian.eigenvalues i * hL.isHermitian.eigenvalues i) -
          (1 - 2 * ld.s) * (hL.isHermitian.eigenvalues i * hL.isHermitian.eigenvalues i *
            hL.isHermitian.eigenvalues i)) =
        hL.isHermitian.eigenvalues i * (1 - hL.isHermitian.eigenvalues i) *
          (1 - 2 * ld.s) * (1 - hL.isHermitian.eigenvalues i) := by ring
    have hpos : 0 ≤ hL.isHermitian.eigenvalues i * (1 - hL.isHermitian.eigenvalues i) *
        (1 - 2 * ld.s) * (1 - hL.isHermitian.eigenvalues i) :=
      mul_nonneg (mul_nonneg (mul_nonneg h0 (by linarith)) (by linarith)) (by linarith)
    linarith
  have hE_b := hcubic.1.trans (hpoly ld.hL_E_psd ld.hL_E_le_one)
  have hF_b := hcubic.2.trans (hpoly ld.hL_F_psd ld.hL_F_le_one)
  -- Combine eigenvalues of L_E and L_F on Fin d ⊕ Fin d
  let x : Fin d ⊕ Fin d → ℝ :=
    Sum.elim ld.hL_E_psd.isHermitian.eigenvalues ld.hL_F_psd.isHermitian.eigenvalues
  have hx_range : ∀ idx ∈ (Finset.univ : Finset (Fin d ⊕ Fin d)), 0 ≤ x idx ∧ x idx ≤ 1 := by
    intro idx _
    cases idx with
    | inl i =>
        refine ⟨ld.hL_E_psd.eigenvalues_nonneg i, ?_⟩
        have h := (opNorm_le_iff_of_posSemidef ld.hL_E_psd zero_le_one).mpr (by simpa using ld.hL_E_le_one)
        rw [opNorm_of_isHermitian ld.hL_E_psd.isHermitian, pi_norm_le_iff_of_nonneg zero_le_one] at h
        have hi := h i
        rw [Real.norm_eq_abs, abs_of_nonneg (ld.hL_E_psd.eigenvalues_nonneg i)] at hi
        exact hi
    | inr i =>
        refine ⟨ld.hL_F_psd.eigenvalues_nonneg i, ?_⟩
        have h := (opNorm_le_iff_of_posSemidef ld.hL_F_psd zero_le_one).mpr (by simpa using ld.hL_F_le_one)
        rw [opNorm_of_isHermitian ld.hL_F_psd.isHermitian, pi_norm_le_iff_of_nonneg zero_le_one] at h
        have hi := h i
        rw [Real.norm_eq_abs, abs_of_nonneg (ld.hL_F_psd.eigenvalues_nonneg i)] at hi
        exact hi
  have hx_sum : ∑ idx : Fin d ⊕ Fin d, x idx = (d : ℝ) * ld.h := by
    rw [Fintype.sum_sum_type]
    have htrE : ld.L_E.trace.re = ∑ i : Fin d, ld.hL_E_psd.isHermitian.eigenvalues i := by
      have h := congrArg Complex.re ld.hL_E_psd.isHermitian.trace_eq_sum_eigenvalues
      rw [Complex.re_sum] at h; simpa using h
    have htrF : ld.L_F.trace.re = ∑ i : Fin d, ld.hL_F_psd.isHermitian.eigenvalues i := by
      have h := congrArg Complex.re ld.hL_F_psd.isHermitian.trace_eq_sum_eigenvalues
      rw [Complex.re_sum] at h; simpa using h
    simp only [x, Sum.elim_inl, Sum.elim_inr, ← htrE, ← htrF, LeadingData.h, Matrix.trace_add,
      Complex.add_re]
    field_simp [hd_pos.ne']
  have hconc := fract_sum_mul_one_sub_le Finset.univ x hx_range
  rw [hx_sum, Fintype.sum_sum_type] at hconc
  simp only [x, Sum.elim_inl, Sum.elim_inr] at hconc
  have hsum_ell := ld.ell_le_trace_R_sq.2.2.2
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re] at hsum_ell
  have hdh : ld.L_E.trace.re + ld.L_F.trace.re = (d : ℝ) * ld.h := by
    simp only [LeadingData.h, Matrix.trace_add, Complex.add_re]
    field_simp [hd_pos.ne']
  have hmul := mul_le_mul_of_nonneg_left hsum_ell (by positivity : 0 ≤ 4 * beta d ^ 2 * (d : ℝ))
  rw [mul_add] at hmul
  have hcomb : 4 * beta d ^ 2 * (d : ℝ) * ld.ell ≤
      (1 + ld.s) * ((d : ℝ) * ld.h) -
        3 * ld.s * (Int.fract ((d : ℝ) * ld.h) * (1 - Int.fract ((d : ℝ) * ld.h))) := by
    have h3s : 3 * ld.s * (Int.fract ((d : ℝ) * ld.h) * (1 - Int.fract ((d : ℝ) * ld.h))) ≤
        3 * ld.s * (∑ i : Fin d, ld.hL_E_psd.isHermitian.eigenvalues i *
            (1 - ld.hL_E_psd.isHermitian.eigenvalues i)) +
        3 * ld.s * (∑ i : Fin d, ld.hL_F_psd.isHermitian.eigenvalues i *
            (1 - ld.hL_F_psd.isHermitian.eigenvalues i)) := by
      have := mul_le_mul_of_nonneg_left hconc (by linarith [ld.hs_nn] : 0 ≤ 3 * ld.s)
      linarith
    have hrhs : (1 + ld.s) * ((d : ℝ) * ld.h) =
        (1 + ld.s) * ld.L_E.trace.re + (1 + ld.s) * ld.L_F.trace.re := by
      rw [← mul_add, hdh]
    linarith
  have hdiv : (d : ℝ) * (4 * beta d ^ 2 * ld.ell) ≤
      (d : ℝ) * ((1 + ld.s) * ld.h - (3 * ld.s / (d : ℝ)) *
        (Int.fract ((d : ℝ) * ld.h) * (1 - Int.fract ((d : ℝ) * ld.h)))) := by
    have hrhs : (d : ℝ) * ((1 + ld.s) * ld.h - (3 * ld.s / (d : ℝ)) *
        (Int.fract ((d : ℝ) * ld.h) * (1 - Int.fract ((d : ℝ) * ld.h)))) =
        (1 + ld.s) * ((d : ℝ) * ld.h) -
          3 * ld.s * (Int.fract ((d : ℝ) * ld.h) * (1 - Int.fract ((d : ℝ) * ld.h))) := by
      field_simp [hd_pos.ne']
    rw [hrhs]; linarith
  nlinarith

/-- **Eq. (6.3) of Proposition 6.2**: `ζ`-strengthening of `ℓ`, `(∑ σ_j(z))^2`, and the
quadratic discrepancy inequality for any `0 ≤ ζ ≤ 1` with `ζ^2 ≤ max(0, 1 - d h)`. -/
theorem zeta_strengthened_bounds {d : ℕ} (hd : 2 ≤ d) {opt : BetaOptimizer d}
    (ld : LeadingData opt) {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hζ_sq : ζ ^ 2 ≤ max 0 (1 - (d : ℝ) * ld.h)) :
    ld.ell ≤ (1 - ζ) / (1 + ζ) * ld.s ∧
    traceNorm (matOfVec ld.z) ^ 2 ≤ (d : ℝ) * ld.s * ld.h / (1 + ζ) ^ 2 ∧
    (beta d - kVal d) * (4 - 2 * ld.s - ld.ell) ≤
      beta d * ld.ell + ld.s * ld.h / (1 + ζ) ^ 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1ζ_pos : 0 < 1 + ζ := by linarith
  -- Split on ζ = 0 vs ζ > 0
  by_cases hζ_zero : ζ = 0
  · subst hζ_zero
    simp only [sub_zero, add_zero, div_one, one_mul, one_pow]
    refine ⟨ld.ell_le_s.2.2, ld.trace_D_le_sqrt_mul_trace_L.2.2, ?_⟩
    have hraw := ld.quadratic_discrepancy_raw hd
    have hdisc := ld.trace_D_le_sqrt_mul_trace_L.2.2
    have hdiv : (d : ℝ)⁻¹ * traceNorm (matOfVec ld.z) ^ 2 ≤ ld.s * ld.h := by
      calc (d : ℝ)⁻¹ * traceNorm (matOfVec ld.z) ^ 2
          ≤ (d : ℝ)⁻¹ * ((d : ℝ) * ld.s * ld.h) :=
              mul_le_mul_of_nonneg_left hdisc (inv_nonneg.mpr hd_pos.le)
        _ = ld.s * ld.h := by field_simp [hd_pos.ne']
    linarith
  · have hζ_pos : 0 < ζ := lt_of_le_of_ne hζ0 (Ne.symm hζ_zero)
    have hζ_le_1dh : ζ ^ 2 ≤ 1 - (d : ℝ) * ld.h := by
      rcases le_total 0 (1 - (d : ℝ) * ld.h) with h | h
      · rwa [max_eq_right h] at hζ_sq
      · rw [max_eq_left h] at hζ_sq; nlinarith
    have hdh_eq : ld.L_E.trace.re + ld.L_F.trace.re = (d : ℝ) * ld.h := by
      simp only [LeadingData.h, Matrix.trace_add, Complex.add_re]
      field_simp [hd_pos.ne']
    have hLE_nn : 0 ≤ ld.L_E.trace.re := by
      have hpsd : (ld.L_E - 0).PosSemidef := by simpa [sub_zero] using ld.hL_E_psd
      simpa using trace_re_le_of_le (Matrix.le_iff.mpr hpsd)
    have hLF_nn : 0 ≤ ld.L_F.trace.re := by
      have hpsd : (ld.L_F - 0).PosSemidef := by simpa [sub_zero] using ld.hL_F_psd
      simpa using trace_re_le_of_le (Matrix.le_iff.mpr hpsd)
    -- Per-term strengthening for A ∈ {E, F}
    have hsingle : ∀ {A S_A D_A L_A : Matrix (Fin d) (Fin d) ℂ} {t : ℝ},
        A.PosSemidef → A ≤ opt.R → A.trace = (t : ℂ) → 0 ≤ t →
        S_A.PosSemidef → S_A ≤ sqrtMat opt.R → S_A * S_A = opt.R - A →
        D_A = sqrtMat opt.R - S_A → D_A.PosSemidef →
        L_A = pinvSqrt opt.R * A * pinvSqrt opt.R → L_A.PosSemidef →
        L_A.trace.re ≤ 1 - ζ ^ 2 →
        (1 + ζ) * (D_A * D_A).trace.re ≤ (1 - ζ) * t ∧
        (1 + ζ) * D_A.trace.re ≤ Real.sqrt (t * L_A.trace.re) := by
      intro A S_A D_A L_A t hA hAle hAtr ht_nn hSA hSA_le hSAsq hDA_eq hDA_psd hLA_eq hLA_psd hLA_tr
      have h1z2_nn : 0 ≤ 1 - ζ ^ 2 := by nlinarith
      -- L_A ≤ (1 - ζ^2) • 1 because every eigenvalue of L_A ≥ 0 is ≤ Tr L_A ≤ 1 - ζ^2
      have hLA_le : L_A ≤ ((1 - ζ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
        rw [← opNorm_le_iff_of_posSemidef hLA_psd h1z2_nn, opNorm_of_isHermitian hLA_psd.isHermitian,
          pi_norm_le_iff_of_nonneg h1z2_nn]
        intro i
        rw [Real.norm_eq_abs, abs_of_nonneg (hLA_psd.eigenvalues_nonneg i)]
        have hsum : ∑ j : Fin d, hLA_psd.isHermitian.eigenvalues j = L_A.trace.re := by
          have h := congrArg Complex.re hLA_psd.isHermitian.trace_eq_sum_eigenvalues
          rw [Complex.re_sum] at h; simpa using h.symm
        calc hLA_psd.isHermitian.eigenvalues i
            ≤ ∑ j : Fin d, hLA_psd.isHermitian.eigenvalues j :=
              Finset.single_le_sum (fun j _ => hLA_psd.eigenvalues_nonneg j) (Finset.mem_univ i)
          _ = L_A.trace.re := hsum
          _ ≤ 1 - ζ ^ 2 := hLA_tr
      -- Conjugate by √R: A ≤ (1 - ζ^2) R, hence ζ^2 R ≤ R - A, hence ζ √R ≤ S_A
      have hA_le : A ≤ ((1 - ζ ^ 2 : ℝ) : ℂ) • opt.R := by
        have h1 := posSemidef_conj_le_conj hLA_le (sqrtMat opt.R)
        rw [(sqrtMat_posSemidef opt.hR).isHermitian.eq, hLA_eq,
          sqrtMat_mul_pinvSqrt_conj_eq opt.hR hA hAle, Matrix.mul_smul, Matrix.mul_one,
          Matrix.smul_mul, sqrtMat_mul_self opt.hR] at h1
        exact h1
      have hRA_ge : ((ζ ^ 2 : ℝ) : ℂ) • opt.R ≤ opt.R - A := by
        rw [Matrix.le_iff]
        have h1 := Matrix.le_iff.mp hA_le
        have heq : (opt.R - A) - ((ζ ^ 2 : ℝ) : ℂ) • opt.R =
            ((1 - ζ ^ 2 : ℝ) : ℂ) • opt.R - A := by
          ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
        rwa [heq]
      have hSA_ge : (ζ : ℂ) • sqrtMat opt.R ≤ S_A := by
        have hsq_R : sqrtMat (((ζ ^ 2 : ℝ) : ℂ) • opt.R) = (ζ : ℂ) • sqrtMat opt.R := by
          rw [sqrtMat_smul opt.hR (sq_nonneg ζ), Real.sqrt_sq hζ0]
        have hSA_eq : S_A = sqrtMat (opt.R - A) := (sqrtMat_unique hSA hSAsq).symm
        have hpsd_z : (((ζ ^ 2 : ℝ) : ℂ) • opt.R).PosSemidef :=
          opt.hR.smul (by exact_mod_cast sq_nonneg ζ)
        have hRA_psd : (opt.R - A).PosSemidef := by
          rw [← hSAsq]; have h := Matrix.posSemidef_conjTranspose_mul_self S_A
          rwa [hSA.isHermitian.eq] at h
        have hmono := sqrtMat_mono hpsd_z hRA_psd hRA_ge
        rwa [hsq_R, ← hSA_eq] at hmono
      have hDA_le : D_A ≤ ((1 - ζ : ℝ) : ℂ) • sqrtMat opt.R := by
        rw [Matrix.le_iff]
        have h1 := Matrix.le_iff.mp hSA_ge
        have heq : ((1 - ζ : ℝ) : ℂ) • sqrtMat opt.R - D_A = S_A - (ζ : ℂ) • sqrtMat opt.R := by
          rw [hDA_eq]; ext i j
          simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
        rwa [heq]
      -- Inequality 1: (1 + ζ) Tr(D_A^2) ≤ (1 - ζ) t
      have h1 : (1 + ζ) * (D_A * D_A).trace.re ≤ (1 - ζ) * t := by
        have hD2_le : (D_A * D_A).trace.re ≤ (1 - ζ) * (D_A * sqrtMat opt.R).trace.re := by
          have h := trace_re_mul_le_of_le hDA_psd hDA_le
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero] at h
          exact h
        have hA_exp : A = sqrtMat opt.R * D_A + D_A * sqrtMat opt.R - D_A * D_A := by
          have h2 : A = opt.R - S_A * S_A := by rw [hSAsq]; abel
          rw [hDA_eq]
          conv_lhs => rw [h2, ← sqrtMat_mul_self opt.hR]
          noncomm_ring
        have htr := congrArg Complex.re (congrArg Matrix.trace hA_exp)
        rw [hAtr, Complex.ofReal_re, Matrix.trace_sub, Matrix.trace_add, Complex.sub_re,
          Complex.add_re, Matrix.trace_mul_comm (sqrtMat opt.R) D_A] at htr
        nlinarith
      -- Inequality 2: (1 + ζ) Tr(D_A) ≤ √(t Tr L_A)
      have h2 : (1 + ζ) * D_A.trace.re ≤ Real.sqrt (t * L_A.trace.re) := by
        -- Prove D_A R^{-1/2} D_A ≤ (1 - ζ) D_A by conjugating M := R^{-1/4} D_A R^{-1/4} ≤ (1 - ζ) 1
        let M : Matrix (Fin d) (Fin d) ℂ := pinvFourth opt.R * D_A * pinvFourth opt.R
        have hpf_h : (pinvFourth opt.R)ᴴ = pinvFourth opt.R :=
          (pinvFourth_posSemidef opt.hR).isHermitian.eq
        have hM_psd : M.PosSemidef := by
          simpa [M, hpf_h] using hDA_psd.conjTranspose_mul_mul_same (pinvFourth opt.R)
        have hM_le : M ≤ ((1 - ζ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
          have h1 := posSemidef_conj_le_conj hDA_le (pinvFourth opt.R)
          rw [hpf_h, Matrix.mul_smul, Matrix.smul_mul] at h1
          have hmid : pinvFourth opt.R * sqrtMat opt.R * pinvFourth opt.R = suppProj opt.R := by
            rw [pinvFourth, sqrtMat_eq_cfc opt.hR, suppProj, cfc_mul_cfc opt.hR.isHermitian,
              cfc_mul_cfc opt.hR.isHermitian]
            refine cfc_congr_eigenvalues opt.hR.isHermitian fun i => ?_
            split_ifs with h
            · have hs : 0 < Real.sqrt (Real.sqrt (opt.hR.isHermitian.eigenvalues i)) :=
                Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h)
              have hsq : Real.sqrt (Real.sqrt (opt.hR.isHermitian.eigenvalues i)) *
                  Real.sqrt (Real.sqrt (opt.hR.isHermitian.eigenvalues i)) =
                  Real.sqrt (opt.hR.isHermitian.eigenvalues i) :=
                Real.mul_self_sqrt (Real.sqrt_nonneg _)
              field_simp [hs.ne']; linarith
            · ring
          rw [hmid] at h1
          refine h1.trans ?_
          rw [Matrix.le_iff, ← smul_sub]
          exact (Matrix.le_iff.mp (suppProj_le_one opt.hR)).smul (by exact_mod_cast (show 0 ≤ 1 - ζ by linarith))
        have hM_sq : M * M ≤ ((1 - ζ : ℝ) : ℂ) • M := by
          have hMeig : ∀ i, 0 ≤ hM_psd.isHermitian.eigenvalues i ∧
              hM_psd.isHermitian.eigenvalues i ≤ 1 - ζ := fun i => by
            refine ⟨hM_psd.eigenvalues_nonneg i, ?_⟩
            have h := (opNorm_le_iff_of_posSemidef hM_psd (by linarith)).mpr hM_le
            rw [opNorm_of_isHermitian hM_psd.isHermitian, pi_norm_le_iff_of_nonneg (by linarith)] at h
            have hi := h i
            rw [Real.norm_eq_abs, abs_of_nonneg (hM_psd.eigenvalues_nonneg i)] at hi
            exact hi
          have hMM : M * M = cfc (fun x : ℝ => x * x) M := by
            conv_lhs => rw [← cfc_id_eq hM_psd.isHermitian]
            rw [cfc_mul_cfc hM_psd.isHermitian]
          rw [hMM]
          conv_rhs => arg 2; rw [← cfc_id_eq hM_psd.isHermitian]
          rw [cfc_smul_eq hM_psd.isHermitian]
          exact cfc_le_cfc_of_eigenvalues hM_psd.isHermitian fun i => by nlinarith [hMeig i]
        let R4 : Matrix (Fin d) (Fin d) ℂ := sqrtMat (sqrtMat opt.R)
        have hR4_h : R4ᴴ = R4 := (sqrtMat_posSemidef (sqrtMat_posSemidef opt.hR)).isHermitian.eq
        have hR4_pf : R4 * pinvFourth opt.R = suppProj opt.R ∧
            pinvFourth opt.R * R4 = suppProj opt.R := by
          have hR4_cfc : R4 = cfc (fun x : ℝ => Real.sqrt (Real.sqrt x)) opt.R := by
            have hB : (cfc (fun x : ℝ => Real.sqrt (Real.sqrt x)) opt.R).PosSemidef :=
              cfc_posSemidef opt.hR.isHermitian fun _ => Real.sqrt_nonneg _
            have hsq : cfc (fun x : ℝ => Real.sqrt (Real.sqrt x)) opt.R *
                cfc (fun x : ℝ => Real.sqrt (Real.sqrt x)) opt.R = sqrtMat opt.R := by
              rw [cfc_mul_cfc opt.hR.isHermitian, sqrtMat_eq_cfc opt.hR]
              exact cfc_congr_eigenvalues opt.hR.isHermitian fun _ =>
                Real.mul_self_sqrt (Real.sqrt_nonneg _)
            exact sqrtMat_unique hB hsq
          constructor
          · rw [hR4_cfc, pinvFourth, suppProj, cfc_mul_cfc opt.hR.isHermitian]
            refine cfc_congr_eigenvalues opt.hR.isHermitian fun i => ?_
            split_ifs with h
            · exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h)).ne'
            · ring
          · rw [hR4_cfc, pinvFourth, suppProj, cfc_mul_cfc opt.hR.isHermitian]
            refine cfc_congr_eigenvalues opt.hR.isHermitian fun i => ?_
            split_ifs with h
            · exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h)).ne'
            · ring
        have hDA_le_sR : D_A ≤ sqrtMat opt.R := by
          rw [Matrix.le_iff, hDA_eq, sub_sub_cancel]; exact hSA
        have hDA_supp := ld.suppProj_mul_eq_self_of_le_sqrtR hDA_psd hDA_le_sR
        have hconj := posSemidef_conj_le_conj hM_sq R4
        rw [hR4_h, Matrix.mul_smul, Matrix.smul_mul] at hconj
        have hRHS_eq : R4 * M * R4 = D_A := by
          calc R4 * M * R4 = (R4 * pinvFourth opt.R) * D_A * (pinvFourth opt.R * R4) := by
                simp only [M, Matrix.mul_assoc]
            _ = suppProj opt.R * D_A * suppProj opt.R := by rw [hR4_pf.1, hR4_pf.2]
            _ = D_A := by rw [hDA_supp.1, hDA_supp.2]
        have hLHS_eq : R4 * (M * M) * R4 = D_A * pinvSqrt opt.R * D_A := by
          calc R4 * (M * M) * R4
              = (R4 * pinvFourth opt.R) * D_A * (pinvFourth opt.R * pinvFourth opt.R) * D_A *
                  (pinvFourth opt.R * R4) := by simp only [M, Matrix.mul_assoc]
            _ = (suppProj opt.R * D_A) * pinvSqrt opt.R * (D_A * suppProj opt.R) := by
                  rw [hR4_pf.1, hR4_pf.2, pinvFourth_mul_self opt.hR]; simp only [Matrix.mul_assoc]
            _ = D_A * pinvSqrt opt.R * D_A := by rw [hDA_supp.1, hDA_supp.2]
        rw [hLHS_eq, hRHS_eq] at hconj
        have htr_DpinvD := trace_re_le_of_le hconj
        rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero] at htr_DpinvD
        -- Tr(R^{-1/2} A) = 2 Tr D_A - Tr(D_A R^{-1/2} D_A) ≥ (1 + ζ) Tr D_A
        have hA_exp : A = sqrtMat opt.R * D_A + D_A * sqrtMat opt.R - D_A * D_A := by
          have h2' : A = opt.R - S_A * S_A := by rw [hSAsq]; abel
          rw [hDA_eq]
          conv_lhs => rw [h2', ← sqrtMat_mul_self opt.hR]
          noncomm_ring
        have htr_pinvA : (pinvSqrt opt.R * A).trace.re =
            2 * D_A.trace.re - (D_A * pinvSqrt opt.R * D_A).trace.re := by
          have h1 : pinvSqrt opt.R * A =
              D_A + pinvSqrt opt.R * D_A * sqrtMat opt.R - pinvSqrt opt.R * (D_A * D_A) := by
            rw [hA_exp, Matrix.mul_sub, Matrix.mul_add, ← Matrix.mul_assoc,
              pinvSqrt_mul_sqrtMat opt.hR, hDA_supp.1, Matrix.mul_assoc]
          rw [h1, Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re]
          have h2' : (pinvSqrt opt.R * D_A * sqrtMat opt.R).trace = D_A.trace := by
            rw [Matrix.trace_mul_comm (pinvSqrt opt.R * D_A), ← Matrix.mul_assoc,
              sqrtMat_mul_pinvSqrt opt.hR, hDA_supp.1]
          have h3' : (pinvSqrt opt.R * (D_A * D_A)).trace = (D_A * pinvSqrt opt.R * D_A).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (pinvSqrt opt.R * D_A), Matrix.mul_assoc]
          rw [h2', h3']; ring
        -- Reuse HS Cauchy-Schwarz: Tr(R^{-1/2} A) ≤ √(t Tr L_A)
        have hcs_pinvA : (pinvSqrt opt.R * A).trace.re ≤ Real.sqrt (t * L_A.trace.re) := by
          have hfact : (pinvSqrt opt.R * A).trace =
              (sqrtMat A * (pinvSqrt opt.R * sqrtMat A)).trace := by
            have h1 : (pinvSqrt opt.R * (sqrtMat A * sqrtMat A)).trace =
                (sqrtMat A * (pinvSqrt opt.R * sqrtMat A)).trace := by
              rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (pinvSqrt opt.R * sqrtMat A)]
            rwa [sqrtMat_mul_self hA] at h1
          have hcs : (pinvSqrt opt.R * A).trace.re ≤
              hsNorm (sqrtMat A) * hsNorm (pinvSqrt opt.R * sqrtMat A) := by
            rw [hfact]
            exact (Complex.re_le_norm _).trans (norm_trace_mul_le_hsNorm _ _)
          have hhs1 : hsNorm (sqrtMat A) = Real.sqrt t := by
            have hsq : hsNorm (sqrtMat A) ^ 2 = t := by
              rw [hsNorm_sq_eq_trace_re, (sqrtMat_posSemidef hA).isHermitian.eq, sqrtMat_mul_self hA,
                hAtr, Complex.ofReal_re]
            rw [← Real.sqrt_sq (hsNorm_nonneg _), hsq]
          have hhs2 : hsNorm (pinvSqrt opt.R * sqrtMat A) = Real.sqrt L_A.trace.re := by
            have hsq : hsNorm (pinvSqrt opt.R * sqrtMat A) ^ 2 = L_A.trace.re := by
              rw [hsNorm_sq_eq_trace_re, Matrix.conjTranspose_mul,
                (sqrtMat_posSemidef hA).isHermitian.eq, (pinvSqrt_posSemidef opt.hR).isHermitian.eq]
              congr 1
              calc (sqrtMat A * pinvSqrt opt.R * (pinvSqrt opt.R * sqrtMat A)).trace
                  = (pinvSqrt opt.R * (sqrtMat A * sqrtMat A) * pinvSqrt opt.R).trace := by
                      rw [Matrix.trace_mul_cycle]; simp only [Matrix.mul_assoc]
                _ = L_A.trace := by rw [sqrtMat_mul_self hA, hLA_eq]
            rw [← Real.sqrt_sq (hsNorm_nonneg _), hsq]
          rw [hhs1, hhs2, ← Real.sqrt_mul ht_nn] at hcs
          exact hcs
        linarith
      exact ⟨h1, h2⟩
    have hE := hsingle (D_A := ld.D_E) (L_A := ld.L_E) ld.hE_psd ld.hE_le_R ld.hE_tr ld.he_nn
      ld.hS_E_psd ld.hS_E_le_sqrtR ld.hS_E_sq rfl ld.hD_E_psd rfl ld.hL_E_psd (by linarith)
    have hF := hsingle (D_A := ld.D_F) (L_A := ld.L_F) ld.hF_psd ld.hF_le_R ld.hF_tr ld.hf_nn
      ld.hS_F_psd ld.hS_F_le_sqrtR ld.hS_F_sq rfl ld.hD_F_psd rfl ld.hL_F_psd (by linarith)
    have hell_bound : ld.ell ≤ (1 - ζ) / (1 + ζ) * ld.s := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h1ζ_pos]
      have h3 := ld.ell_le_trace_R_sq.2.2.1
      have hmul := mul_le_mul_of_nonneg_left h3 h1ζ_pos.le
      rw [mul_add] at hmul
      simp only [LeadingData.s]
      linarith [hE.1, hF.1]
    have hz_bound : traceNorm (matOfVec ld.z) ^ 2 ≤ (d : ℝ) * ld.s * ld.h / (1 + ζ) ^ 2 := by
      have htn_le : (1 + ζ) * traceNorm (matOfVec ld.z) ≤
          Real.sqrt (ld.e * ld.L_E.trace.re) + Real.sqrt (ld.f * ld.L_F.trace.re) := by
        have hsub : traceNorm (matOfVec ld.z) ≤ ld.D_E.trace.re + ld.D_F.trace.re := by
          calc traceNorm (matOfVec ld.z) = traceNorm (ld.D_E - ld.D_F) := ld.htraceNorm_z
            _ ≤ traceNorm ld.D_E + traceNorm ld.D_F := traceNorm_sub_le _ _
            _ = ld.D_E.trace.re + ld.D_F.trace.re := by
                  rw [traceNorm_of_posSemidef ld.hD_E_psd, traceNorm_of_posSemidef ld.hD_F_psd]
        have hmul := mul_le_mul_of_nonneg_left hsub h1ζ_pos.le
        rw [mul_add] at hmul
        linarith [hE.2, hF.2]
      have hcs_sq : (Real.sqrt (ld.e * ld.L_E.trace.re) + Real.sqrt (ld.f * ld.L_F.trace.re)) ^ 2 ≤
          (d : ℝ) * ld.s * ld.h := by
        have hsq1 : Real.sqrt (ld.e * ld.L_E.trace.re) ^ 2 = ld.e * ld.L_E.trace.re :=
          Real.sq_sqrt (mul_nonneg ld.he_nn hLE_nn)
        have hsq2 : Real.sqrt (ld.f * ld.L_F.trace.re) ^ 2 = ld.f * ld.L_F.trace.re :=
          Real.sq_sqrt (mul_nonneg ld.hf_nn hLF_nn)
        have ham : 2 * Real.sqrt (ld.e * ld.L_E.trace.re) * Real.sqrt (ld.f * ld.L_F.trace.re) ≤
            ld.e * ld.L_F.trace.re + ld.f * ld.L_E.trace.re := by
          have hprod : Real.sqrt (ld.e * ld.L_E.trace.re) * Real.sqrt (ld.f * ld.L_F.trace.re) =
              Real.sqrt (ld.e * ld.L_F.trace.re) * Real.sqrt (ld.f * ld.L_E.trace.re) := by
            rw [← Real.sqrt_mul (mul_nonneg ld.he_nn hLE_nn),
              ← Real.sqrt_mul (mul_nonneg ld.he_nn hLF_nn)]
            congr 1; ring
          rw [mul_assoc, hprod]
          nlinarith [sq_nonneg (Real.sqrt (ld.e * ld.L_F.trace.re) - Real.sqrt (ld.f * ld.L_E.trace.re)),
            Real.sq_sqrt (mul_nonneg ld.he_nn hLF_nn), Real.sq_sqrt (mul_nonneg ld.hf_nn hLE_nn)]
        have hrhs : (ld.e + ld.f) * (ld.L_E.trace.re + ld.L_F.trace.re) = (d : ℝ) * ld.s * ld.h := by
          rw [hdh_eq]; simp only [LeadingData.s]; ring
        nlinarith [hsq1, hsq2, ham, hrhs]
      have hpow := pow_le_pow_left₀ (mul_nonneg h1ζ_pos.le (traceNorm_nonneg _)) htn_le 2
      rw [mul_pow] at hpow
      rw [le_div_iff₀ (sq_pos_of_pos h1ζ_pos)]
      linarith
    have hquad_bound : (beta d - kVal d) * (4 - 2 * ld.s - ld.ell) ≤
        beta d * ld.ell + ld.s * ld.h / (1 + ζ) ^ 2 := by
      have hraw := ld.quadratic_discrepancy_raw hd
      have hdiv : (d : ℝ)⁻¹ * traceNorm (matOfVec ld.z) ^ 2 ≤ ld.s * ld.h / (1 + ζ) ^ 2 := by
        calc (d : ℝ)⁻¹ * traceNorm (matOfVec ld.z) ^ 2
            ≤ (d : ℝ)⁻¹ * ((d : ℝ) * ld.s * ld.h / (1 + ζ) ^ 2) :=
                mul_le_mul_of_nonneg_left hz_bound (inv_nonneg.mpr hd_pos.le)
          _ = ld.s * ld.h / (1 + ζ) ^ 2 := by field_simp [hd_pos.ne']
      linarith
    exact ⟨hell_bound, hz_bound, hquad_bound⟩

end Proposition62Analytic

section Proposition62Certificates

/-- Pure integer record encoding a single certified dyadic subinterval
`[uLo / Dp * s_max, uHi / Dp * s_max]` for Proposition 6.2. -/
structure IntervalCert where
  uLo : ℕ
  uHi : ℕ
  fl : ℕ
  zN : ℕ
  useA : Bool
  deriving DecidableEq, Repr

/-- Pure-integer verifier for a single dyadic interval certificate (zero division, zero GCD). -/
def checkSingleCert (d cN cD kN kD Dp : ℕ) (cert : IntervalCert) : Bool :=
  let rN : ℤ := 4 * (cN : ℤ) * (cN : ℤ)
  let rD : ℤ := (cD : ℤ) * (cD : ℤ)
  let mN : ℤ := 2 * rD - rN
  let ulo : ℤ := cert.uLo
  let uhi : ℤ := cert.uHi
  let dp : ℤ := Dp
  let di : ℤ := d
  let fl : ℤ := cert.fl
  let zN : ℤ := cert.zN
  let zD : ℤ := 1000000
  let HN : ℤ := (dp - ulo) * mN
  let HD : ℤ := dp * rD - 2 * ulo * mN
  let tN : ℤ := di * HN - fl * HD
  let aN : ℤ := ulo * mN
  let bN : ℤ := uhi * mN
  let sD : ℤ := dp * rD
  let ellN : ℤ :=
    if cert.useA then bN * (zD - zN)
    else rD * (di * (sD + bN) * HN * HD - 3 * aN * tN * (HD - tN))
  let ellD : ℤ :=
    if cert.useA then sD * (zD + zN)
    else rN * di * sD * HD * HD
  let T1 : ℤ := (4 * sD - 2 * bN) * ((cN : ℤ) * (kD : ℤ) - (kN : ℤ) * (cD : ℤ)) *
    HD * (zD + zN) * (zD + zN) * ellD
  let T2 : ℤ := (2 * (cN : ℤ) * (kD : ℤ) - (kN : ℤ) * (cD : ℤ)) *
    sD * HD * (zD + zN) * (zD + zN) * ellN
  let T3 : ℤ := bN * HN * (cD : ℤ) * (kD : ℤ) * zD * zD * ellD
  decide (0 ≤ ulo ∧ ulo < uhi ∧ uhi ≤ dp ∧ 0 < HD ∧
    fl * HD ≤ di * HN ∧ di * HN < (fl + 1) * HD ∧
    0 ≤ zN ∧ zN ≤ zD ∧
    (zN = 0 ∨ zN * zN * HD ≤ zD * zD * (HD - di * HN)) ∧
    0 < ellD ∧ T2 + T3 < T1)

/-- Pure-integer verifier that a list of certificates contiguously covers `[cur, Dp]` and
each certificate passes `checkSingleCert`. -/
def checkCertList (d cN cD kN kD Dp : ℕ) : ℕ → List IntervalCert → Bool
  | cur, [] => decide (cur = Dp)
  | cur, cert :: rest =>
      decide (cert.uLo = cur) &&
      checkSingleCert d cN cD kN kD Dp cert &&
      checkCertList d cN cD kN kD Dp cert.uHi rest

/-- Soundness of a single certified dyadic interval: if `checkSingleCert = true`, then no
optimizer with `β(d) ≥ cN / cD` can have `s ∈ [uLo / Dp * s_max, uHi / Dp * s_max]`. -/
lemma single_cert_sound {d cN cD kN kD Dp : ℕ} (hd : 2 ≤ d)
    (hcD : 0 < cD) (hkD : 0 < kD) (hDp : 0 < Dp)
    (hk_pos : (0 : ℝ) < (kN : ℝ) / (kD : ℝ))
    (hk_lt_C : (kN : ℝ) / (kD : ℝ) < (cN : ℝ) / (cD : ℝ))
    (hr_gt : (3 / 2 : ℝ) < 4 * ((cN : ℝ) / (cD : ℝ)) ^ 2)
    (hr_lt : 4 * ((cN : ℝ) / (cD : ℝ)) ^ 2 < 2)
    (hkd_lt : kVal d < (kN : ℝ) / (kD : ℝ))
    {opt : BetaOptimizer d} (ld : LeadingData opt)
    (hbeta_ge : (cN : ℝ) / (cD : ℝ) ≤ beta d)
    {cert : IntervalCert}
    (hcheck : checkSingleCert d cN cD kN kD Dp cert = true)
    (hs_lo : (cert.uLo : ℝ) / (Dp : ℝ) * (2 - 4 * ((cN : ℝ) / (cD : ℝ)) ^ 2) ≤ ld.s)
    (hs_hi : ld.s ≤ (cert.uHi : ℝ) / (Dp : ℝ) * (2 - 4 * ((cN : ℝ) / (cD : ℝ)) ^ 2)) :
    False := by
  let C : ℝ := (cN : ℝ) / (cD : ℝ)
  let k : ℝ := (kN : ℝ) / (kD : ℝ)
  let r : ℝ := 4 * C ^ 2
  let m : ℝ := 2 - r
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcD_pos : (0 : ℝ) < (cD : ℝ) := Nat.cast_pos.mpr hcD
  have hkD_pos : (0 : ℝ) < (kD : ℝ) := Nat.cast_pos.mpr hkD
  have hDp_pos : (0 : ℝ) < (Dp : ℝ) := Nat.cast_pos.mpr hDp
  have hC_pos : 0 < C := lt_trans hk_pos hk_lt_C
  have hr_pos : 0 < r := by linarith
  have hm_pos : 0 < m := by linarith
  have hm_lt_half : m < 1 / 2 := by linarith
  have hc_sq : r ≤ 4 * beta d ^ 2 := by
    have : C ^ 2 ≤ beta d ^ 2 := by nlinarith
    simp only [r]; linarith
  have hc_gt : (3 / 2 : ℝ) < 4 * beta d ^ 2 := lt_of_lt_of_le hr_gt hc_sq
  -- Extract all checked integer conditions as real inequalities
  unfold checkSingleCert at hcheck
  rw [decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨_, hulo_lt, huhi_le, hHD_pos_i, hfl_lo_i, hfl_hi_i, _, hz_le_i, hz_sq_i,
    hellD_pos_i, hT_lt_i⟩
  let rN_r : ℝ := 4 * (cN : ℝ) * (cN : ℝ)
  let rD_r : ℝ := (cD : ℝ) * (cD : ℝ)
  let mN_r : ℝ := 2 * rD_r - rN_r
  let HN_r : ℝ := ((Dp : ℝ) - (cert.uLo : ℝ)) * mN_r
  let HD_r : ℝ := (Dp : ℝ) * rD_r - 2 * (cert.uLo : ℝ) * mN_r
  let tN_r : ℝ := (d : ℝ) * HN_r - (cert.fl : ℝ) * HD_r
  let aN_r : ℝ := (cert.uLo : ℝ) * mN_r
  let bN_r : ℝ := (cert.uHi : ℝ) * mN_r
  let sD_r : ℝ := (Dp : ℝ) * rD_r
  let zD_r : ℝ := 1000000
  have hrD_pos : 0 < rD_r := by positivity
  have hrN_pos : 0 < rN_r := by
    have : (0 : ℝ) < (cN : ℝ) := by
      have := mul_pos hC_pos hcD_pos
      simpa [C, div_mul_cancel₀ _ hcD_pos.ne'] using this
    positivity
  have hsD_pos : 0 < sD_r := mul_pos hDp_pos hrD_pos
  have hr_eq : r = rN_r / rD_r := by simp only [r, C, rN_r, rD_r]; field_simp [hcD_pos.ne']
  have hm_eq : m = mN_r / rD_r := by simp only [m, mN_r, hr_eq]; field_simp [hrD_pos.ne']
  have hHD_pos : 0 < HD_r := by
    have h := (Int.cast_lt (R := ℝ)).mpr hHD_pos_i
    push_cast at h; exact h
  have hfl_lo : (cert.fl : ℝ) * HD_r ≤ (d : ℝ) * HN_r := by
    have h := (Int.cast_le (R := ℝ)).mpr hfl_lo_i
    push_cast at h; exact h
  have hfl_hi : (d : ℝ) * HN_r < ((cert.fl : ℝ) + 1) * HD_r := by
    have h := (Int.cast_lt (R := ℝ)).mpr hfl_hi_i
    push_cast at h; exact h
  have hz_le : (cert.zN : ℝ) ≤ zD_r := by
    have h := (Int.cast_le (R := ℝ)).mpr hz_le_i
    push_cast at h; exact h
  have huhi_le_r : (cert.uHi : ℝ) ≤ (Dp : ℝ) := by
    have h := (Int.cast_le (R := ℝ)).mpr huhi_le
    push_cast at h; exact h
  have hulo_lt_r : (cert.uLo : ℝ) < (cert.uHi : ℝ) := by
    have h := (Int.cast_lt (R := ℝ)).mpr hulo_lt
    push_cast at h; exact h
  let a : ℝ := (cert.uLo : ℝ) / (Dp : ℝ) * m
  let b : ℝ := (cert.uHi : ℝ) / (Dp : ℝ) * m
  have ha_eq : a = aN_r / sD_r := by
    simp only [a, aN_r, sD_r, hm_eq]; field_simp [hDp_pos.ne', hrD_pos.ne']
  have hb_eq : b = bN_r / sD_r := by
    simp only [b, bN_r, sD_r, hm_eq]; field_simp [hDp_pos.ne', hrD_pos.ne']
  have ha_nn : 0 ≤ a := by positivity
  have hb_le_m : b ≤ m := by
    have h1 : (cert.uHi : ℝ) / (Dp : ℝ) ≤ 1 := (div_le_one hDp_pos).mpr huhi_le_r
    have h2 : (cert.uHi : ℝ) / (Dp : ℝ) * m ≤ 1 * m := mul_le_mul_of_nonneg_right h1 hm_pos.le
    linarith
  have ha_lt_half : a < 1 / 2 := by
    have h1 : (cert.uLo : ℝ) / (Dp : ℝ) ≤ (cert.uHi : ℝ) / (Dp : ℝ) :=
      div_le_div_of_nonneg_right hulo_lt_r.le hDp_pos.le
    have h2 : a ≤ b := mul_le_mul_of_nonneg_right h1 hm_pos.le
    linarith
  have h1_2a_pos : 0 < 1 - 2 * a := by linarith
  have hs_lt_half : ld.s < 1 / 2 := by linarith
  have h1_2s_pos : 0 < 1 - 2 * ld.s := by linarith
  -- Show h ≤ H_cap = (m - a) / (1 - 2 a) = HN_r / HD_r
  let Hcap : ℝ := HN_r / HD_r
  have hHcap_eq : Hcap = (m - a) / (1 - 2 * a) := by
    simp only [Hcap, HN_r, HD_r, hm_eq, ha_eq, aN_r, sD_r]
    field_simp [hHD_pos.ne', hDp_pos.ne', hrD_pos.ne', h1_2a_pos.ne']
  have hh_le_Hcap : ld.h ≤ Hcap := by
    have h1 := (ld.op_bound_and_h_le hd hc_gt).2
    have h2 : (2 - ld.s - 4 * beta d ^ 2) / (1 - 2 * ld.s) ≤ (m - ld.s) / (1 - 2 * ld.s) :=
      div_le_div_of_nonneg_right (by simp only [m]; linarith) h1_2s_pos.le
    have h3 : (m - ld.s) / (1 - 2 * ld.s) ≤ (m - a) / (1 - 2 * a) := by
      rw [div_le_div_iff₀ h1_2s_pos h1_2a_pos]
      have hdiff : (m - a) * (1 - 2 * ld.s) - (m - ld.s) * (1 - 2 * a) =
          (1 - 2 * m) * (ld.s - a) := by ring
      have hprod : 0 ≤ (1 - 2 * m) * (ld.s - a) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    rw [hHcap_eq]
    exact h1.trans (h2.trans h3)
  -- Show ζ = zN / 10^6 is admissible for ld.h
  let ζ : ℝ := (cert.zN : ℝ) / zD_r
  have hζ0 : 0 ≤ ζ := by positivity
  have hζ1 : ζ ≤ 1 := (div_le_one (by norm_num : (0 : ℝ) < zD_r)).mpr hz_le
  have h1ζ_pos : 0 < 1 + ζ := by linarith
  have hζ_sq : ζ ^ 2 ≤ max 0 (1 - (d : ℝ) * ld.h) := by
    rcases hz_sq_i with hz0 | hzle
    · have hζz : ζ = 0 := by
        have : cert.zN = 0 := by omega
        simp [ζ, this]
      rw [hζz, zero_pow two_ne_zero]; exact le_max_left _ _
    · have hzle_r : (cert.zN : ℝ) * (cert.zN : ℝ) * HD_r ≤
          zD_r * zD_r * (HD_r - (d : ℝ) * HN_r) := by
        have h := (Int.cast_le (R := ℝ)).mpr hzle
        push_cast at h
        have hzsq : zD_r * zD_r = (1000000000000 : ℝ) := by norm_num [zD_r]
        rw [hzsq]; exact h
      have h1 : ζ ^ 2 ≤ 1 - (d : ℝ) * Hcap := by
        simp only [ζ, Hcap, sq]
        rw [div_mul_div_comm, le_sub_iff_add_le]
        have h2 : (cert.zN : ℝ) * (cert.zN : ℝ) / (zD_r * zD_r) + (d : ℝ) * (HN_r / HD_r) ≤ 1 := by
          have hden : 0 < zD_r * zD_r * HD_r := by positivity
          rw [← sub_nonneg]
          have heq : 1 - ((cert.zN : ℝ) * (cert.zN : ℝ) / (zD_r * zD_r) + (d : ℝ) * (HN_r / HD_r)) =
              (zD_r * zD_r * (HD_r - (d : ℝ) * HN_r) - (cert.zN : ℝ) * (cert.zN : ℝ) * HD_r) /
                (zD_r * zD_r * HD_r) := by
            field_simp [hHD_pos.ne', (show zD_r ≠ 0 by norm_num : zD_r ≠ 0)]
            ring
          rw [heq]
          exact div_nonneg (by linarith) hden.le
        linarith
      have h2 : 1 - (d : ℝ) * Hcap ≤ 1 - (d : ℝ) * ld.h := by
        have := mul_le_mul_of_nonneg_left hh_le_Hcap hd_pos.le
        linarith
      exact (h1.trans h2).trans (le_max_right _ _)
  -- Apply Eq. (6.3) and Eq. (6.2)
  have ⟨hell_zeta, _, hquad_zeta⟩ := zeta_strengthened_bounds hd ld hζ0 hζ1 hζ_sq
  have hfrac_ell := frac_ell_bound hd ld hc_gt
  -- Compute Int.fract (d * Hcap) = tN_r / HD_r
  have hfl_eq : ⌊(d : ℝ) * Hcap⌋ = (cert.fl : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [Int.cast_natCast]; simp only [Hcap]; rw [mul_div_assoc', le_div_iff₀ hHD_pos]; exact hfl_lo
    · rw [Int.cast_natCast]; simp only [Hcap]; rw [mul_div_assoc', div_lt_iff₀ hHD_pos]; exact hfl_hi
  have ht_eq : Int.fract ((d : ℝ) * Hcap) = tN_r / HD_r := by
    rw [Int.fract, hfl_eq, Int.cast_natCast]
    simp only [Hcap, tN_r]; field_simp [hHD_pos.ne']
  -- Show ld.ell ≤ ell_branch = ellN_r / ellD_r
  let ellN_r : ℝ :=
    if cert.useA then bN_r * (zD_r - (cert.zN : ℝ))
    else rD_r * ((d : ℝ) * (sD_r + bN_r) * HN_r * HD_r - 3 * aN_r * tN_r * (HD_r - tN_r))
  let ellD_r : ℝ :=
    if cert.useA then sD_r * (zD_r + (cert.zN : ℝ))
    else rN_r * (d : ℝ) * sD_r * HD_r * HD_r
  have hellD_pos : 0 < ellD_r := by
    cases hA : cert.useA
    · simp only [ellD_r, hA, Bool.false_eq_true, ↓reduceIte]; positivity
    · simp only [ellD_r, hA, ↓reduceIte]; positivity
  have hell_le_branch : ld.ell ≤ ellN_r / ellD_r := by
    cases hA : cert.useA
    · simp only [ellN_r, ellD_r, hA, Bool.false_eq_true, ↓reduceIte]
      have hmono := fract_rhs_monotone ld.hs_nn hs_lt_half
        (mul_le_mul_of_nonneg_left hh_le_Hcap hd_pos.le)
      have hdiv_mono : (1 + ld.s) * ld.h - (3 * ld.s / (d : ℝ)) *
            (Int.fract ((d : ℝ) * ld.h) * (1 - Int.fract ((d : ℝ) * ld.h))) ≤
          (1 + ld.s) * Hcap - (3 * ld.s / (d : ℝ)) *
            (Int.fract ((d : ℝ) * Hcap) * (1 - Int.fract ((d : ℝ) * Hcap))) := by
        have h1 : (d : ℝ) * ((1 + ld.s) * ld.h - (3 * ld.s / (d : ℝ)) *
            (Int.fract ((d : ℝ) * ld.h) * (1 - Int.fract ((d : ℝ) * ld.h)))) ≤
          (d : ℝ) * ((1 + ld.s) * Hcap - (3 * ld.s / (d : ℝ)) *
            (Int.fract ((d : ℝ) * Hcap) * (1 - Int.fract ((d : ℝ) * Hcap)))) := by
          have hl : (d : ℝ) * ((1 + ld.s) * ld.h - (3 * ld.s / (d : ℝ)) *
              (Int.fract ((d : ℝ) * ld.h) * (1 - Int.fract ((d : ℝ) * ld.h)))) =
              (1 + ld.s) * ((d : ℝ) * ld.h) -
                3 * ld.s * (Int.fract ((d : ℝ) * ld.h) * (1 - Int.fract ((d : ℝ) * ld.h))) := by
            field_simp [hd_pos.ne']
          have hr' : (d : ℝ) * ((1 + ld.s) * Hcap - (3 * ld.s / (d : ℝ)) *
              (Int.fract ((d : ℝ) * Hcap) * (1 - Int.fract ((d : ℝ) * Hcap)))) =
              (1 + ld.s) * ((d : ℝ) * Hcap) -
                3 * ld.s * (Int.fract ((d : ℝ) * Hcap) * (1 - Int.fract ((d : ℝ) * Hcap))) := by
            field_simp [hd_pos.ne']
          rw [hl, hr']; exact hmono
        exact le_of_mul_le_mul_left h1 hd_pos
      have hHcap_nn : 0 ≤ Hcap := le_trans (ld.hh_nn (by omega)) hh_le_Hcap
      have ht_nn : 0 ≤ Int.fract ((d : ℝ) * Hcap) * (1 - Int.fract ((d : ℝ) * Hcap)) :=
        mul_nonneg (Int.fract_nonneg _) (by linarith [Int.fract_lt_one ((d : ℝ) * Hcap)])
      have hsb : (1 + ld.s) * Hcap - (3 * ld.s / (d : ℝ)) *
            (Int.fract ((d : ℝ) * Hcap) * (1 - Int.fract ((d : ℝ) * Hcap))) ≤
          (1 + b) * Hcap - (3 * a / (d : ℝ)) *
            (Int.fract ((d : ℝ) * Hcap) * (1 - Int.fract ((d : ℝ) * Hcap))) := by
        have h1 : (1 + ld.s) * Hcap ≤ (1 + b) * Hcap :=
          mul_le_mul_of_nonneg_right (by linarith) hHcap_nn
        have h2 : (3 * a / (d : ℝ)) * (Int.fract ((d : ℝ) * Hcap) * (1 - Int.fract ((d : ℝ) * Hcap))) ≤
            (3 * ld.s / (d : ℝ)) * (Int.fract ((d : ℝ) * Hcap) * (1 - Int.fract ((d : ℝ) * Hcap))) := by
          apply mul_le_mul_of_nonneg_right _ ht_nn
          exact div_le_div_of_nonneg_right (by linarith) hd_pos.le
        linarith
      have hr_ell : r * ld.ell ≤ (1 + b) * Hcap - (3 * a / (d : ℝ)) *
          (Int.fract ((d : ℝ) * Hcap) * (1 - Int.fract ((d : ℝ) * Hcap))) := by
        have h1 : r * ld.ell ≤ 4 * beta d ^ 2 * ld.ell :=
          mul_le_mul_of_nonneg_right hc_sq (sq_nonneg _)
        exact h1.trans (hfrac_ell.trans (hdiv_mono.trans hsb))
      have heq_B : ((1 + b) * Hcap - (3 * a / (d : ℝ)) *
            (Int.fract ((d : ℝ) * Hcap) * (1 - Int.fract ((d : ℝ) * Hcap)))) / r =
          (rD_r * ((d : ℝ) * (sD_r + bN_r) * HN_r * HD_r - 3 * aN_r * tN_r * (HD_r - tN_r))) /
            (rN_r * (d : ℝ) * sD_r * HD_r * HD_r) := by
        rw [ht_eq]
        simp only [Hcap, ha_eq, hb_eq, hr_eq]
        field_simp [hr_pos.ne', hd_pos.ne', hsD_pos.ne', hHD_pos.ne', hrN_pos.ne', hrD_pos.ne']
      rw [← heq_B, le_div_iff₀ hr_pos]; linarith
    · simp only [ellN_r, ellD_r, hA, ↓reduceIte]
      have h1 : (1 - ζ) / (1 + ζ) * ld.s ≤ (1 - ζ) / (1 + ζ) * b :=
        mul_le_mul_of_nonneg_left hs_hi (div_nonneg (by linarith) h1ζ_pos.le)
      have h2 : (1 - ζ) / (1 + ζ) * b = bN_r * (zD_r - (cert.zN : ℝ)) / (sD_r * (zD_r + (cert.zN : ℝ))) := by
        simp only [ζ, hb_eq]
        field_simp [hsD_pos.ne', (show zD_r ≠ 0 by norm_num : zD_r ≠ 0),
          (show zD_r + (cert.zN : ℝ) ≠ 0 by positivity)]
      exact hell_zeta.trans (h1.trans_eq h2)
  -- Now deduce residual ≤ 0 from hquad_zeta, contradicting T2 + T3 < T1!
  have hres_le0 : (4 - 2 * b) * (C - k) - (2 * C - k) * (ellN_r / ellD_r) -
      b * Hcap / (1 + ζ) ^ 2 ≤ 0 := by
    have h4sl_pos : 0 < 4 - 2 * ld.s - ld.ell := by linarith [ld.ell_le_s.2.2]
    have h4s2l_pos : 0 < 4 - 2 * ld.s - 2 * ld.ell := by linarith [ld.ell_le_s.2.2]
    have hstep1 : (C - k) * (4 - 2 * ld.s - ld.ell) - C * ld.ell ≤
        (beta d - kVal d) * (4 - 2 * ld.s - ld.ell) - beta d * ld.ell := by
      have hdiff : ((beta d - kVal d) * (4 - 2 * ld.s - ld.ell) - beta d * ld.ell) -
          ((C - k) * (4 - 2 * ld.s - ld.ell) - C * ld.ell) =
          (beta d - C) * (4 - 2 * ld.s - 2 * ld.ell) + (k - kVal d) * (4 - 2 * ld.s - ld.ell) := by
        ring
      have hp1 : 0 ≤ (beta d - C) * (4 - 2 * ld.s - 2 * ld.ell) :=
        mul_nonneg (by linarith) h4s2l_pos.le
      have hp2 : 0 ≤ (k - kVal d) * (4 - 2 * ld.s - ld.ell) :=
        mul_nonneg (by linarith) h4sl_pos.le
      linarith
    have hstep2 : (4 - 2 * b) * (C - k) - (2 * C - k) * (ellN_r / ellD_r) ≤
        (C - k) * (4 - 2 * ld.s - ld.ell) - C * ld.ell := by
      have hdiff : ((C - k) * (4 - 2 * ld.s - ld.ell) - C * ld.ell) -
          ((4 - 2 * b) * (C - k) - (2 * C - k) * (ellN_r / ellD_r)) =
          2 * (b - ld.s) * (C - k) + (2 * C - k) * (ellN_r / ellD_r - ld.ell) := by ring
      have hp1 : 0 ≤ 2 * (b - ld.s) * (C - k) :=
        mul_nonneg (by linarith) (by linarith)
      have hp2 : 0 ≤ (2 * C - k) * (ellN_r / ellD_r - ld.ell) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    have hstep3 : ld.s * ld.h / (1 + ζ) ^ 2 ≤ b * Hcap / (1 + ζ) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul hs_hi hh_le_Hcap (ld.hh_nn (by omega)) (by linarith)
    linarith
  -- Cast T2 + T3 < T1 to ℝ and compare with hres_le0 * common_denom
  have hT_lt_r :
      (2 * (cN : ℝ) * (kD : ℝ) - (kN : ℝ) * (cD : ℝ)) *
        sD_r * HD_r * (zD_r + (cert.zN : ℝ)) * (zD_r + (cert.zN : ℝ)) * ellN_r +
      bN_r * HN_r * (cD : ℝ) * (kD : ℝ) * zD_r * zD_r * ellD_r <
      (4 * sD_r - 2 * bN_r) * ((cN : ℝ) * (kD : ℝ) - (kN : ℝ) * (cD : ℝ)) *
        HD_r * (zD_r + (cert.zN : ℝ)) * (zD_r + (cert.zN : ℝ)) * ellD_r := by
    have h := (Int.cast_lt (R := ℝ)).mpr hT_lt_i
    cases hA : cert.useA
    · simp only [hA, Bool.false_eq_true, ↓reduceIte] at h
      simp only [ellN_r, ellD_r, hA, Bool.false_eq_true, ↓reduceIte]
      push_cast at h
      simpa only [rN_r, rD_r, mN_r, HN_r, HD_r, tN_r, aN_r, bN_r, sD_r, zD_r] using h
    · simp only [hA, ↓reduceIte] at h
      simp only [ellN_r, ellD_r, hA, ↓reduceIte]
      push_cast at h
      simpa only [rN_r, rD_r, mN_r, HN_r, HD_r, tN_r, aN_r, bN_r, sD_r, zD_r] using h
  have hden_pos : 0 < (cD : ℝ) * (kD : ℝ) * sD_r * HD_r *
      (zD_r + (cert.zN : ℝ)) * (zD_r + (cert.zN : ℝ)) * ellD_r := by positivity
  have hscaled := mul_nonpos_of_nonpos_of_nonneg hres_le0 hden_pos.le
  have hident : ((4 - 2 * b) * (C - k) - (2 * C - k) * (ellN_r / ellD_r) -
      b * Hcap / (1 + ζ) ^ 2) *
      ((cD : ℝ) * (kD : ℝ) * sD_r * HD_r * (zD_r + (cert.zN : ℝ)) * (zD_r + (cert.zN : ℝ)) * ellD_r) =
      (4 * sD_r - 2 * bN_r) * ((cN : ℝ) * (kD : ℝ) - (kN : ℝ) * (cD : ℝ)) *
        HD_r * (zD_r + (cert.zN : ℝ)) * (zD_r + (cert.zN : ℝ)) * ellD_r -
      ((2 * (cN : ℝ) * (kD : ℝ) - (kN : ℝ) * (cD : ℝ)) *
        sD_r * HD_r * (zD_r + (cert.zN : ℝ)) * (zD_r + (cert.zN : ℝ)) * ellN_r +
      bN_r * HN_r * (cD : ℝ) * (kD : ℝ) * zD_r * zD_r * ellD_r) := by
    simp only [C, k, hb_eq, Hcap, ζ]
    field_simp [hcD_pos.ne', hkD_pos.ne', hsD_pos.ne', hHD_pos.ne', hellD_pos.ne',
      (show zD_r ≠ 0 by norm_num : zD_r ≠ 0),
      (show zD_r + (cert.zN : ℝ) ≠ 0 by positivity)]
    ring
  linarith

/-- Clean strict-tail soundness lemma: covers `[cur / Dp * m, m]`. -/
lemma cert_list_sound_clean {d cN cD kN kD Dp : ℕ} (hd : 2 ≤ d)
    (hcD : 0 < cD) (hkD : 0 < kD) (hDp : 0 < Dp)
    (hk_pos : (0 : ℝ) < (kN : ℝ) / (kD : ℝ))
    (hk_lt_C : (kN : ℝ) / (kD : ℝ) < (cN : ℝ) / (cD : ℝ))
    (hr_gt : (3 / 2 : ℝ) < 4 * ((cN : ℝ) / (cD : ℝ)) ^ 2)
    (hr_lt : 4 * ((cN : ℝ) / (cD : ℝ)) ^ 2 < 2)
    (hkd_lt : kVal d < (kN : ℝ) / (kD : ℝ))
    {opt : BetaOptimizer d} (ld : LeadingData opt)
    (hbeta_ge : (cN : ℝ) / (cD : ℝ) ≤ beta d)
    (certs : List IntervalCert) (cur : ℕ)
    (hcheck : checkCertList d cN cD kN kD Dp cur certs = true)
    (hs_lo : (cur : ℝ) / (Dp : ℝ) * (2 - 4 * ((cN : ℝ) / (cD : ℝ)) ^ 2) ≤ ld.s)
    (hs_hi : ld.s ≤ 2 - 4 * ((cN : ℝ) / (cD : ℝ)) ^ 2)
    (hne : certs ≠ []) :
    False := by
  induction certs generalizing cur with
  | nil => exact hne rfl
  | cons cert rest ih =>
      simp only [checkCertList, Bool.and_eq_true, decide_eq_true_eq] at hcheck
      rcases hcheck with ⟨⟨huLo, hsingle⟩, hrest⟩
      subst huLo
      cases rest with
      | nil =>
          simp only [checkCertList, decide_eq_true_eq] at hrest
          have hDp_pos : (0 : ℝ) < (Dp : ℝ) := Nat.cast_pos.mpr hDp
          have hhi' : ld.s ≤ (cert.uHi : ℝ) / (Dp : ℝ) * (2 - 4 * ((cN : ℝ) / (cD : ℝ)) ^ 2) := by
            rw [hrest, div_self hDp_pos.ne', one_mul]; exact hs_hi
          exact single_cert_sound hd hcD hkD hDp hk_pos hk_lt_C hr_gt hr_lt hkd_lt ld hbeta_ge
            hsingle hs_lo hhi'
      | cons cert2 rest2 =>
          rcases le_total ld.s ((cert.uHi : ℝ) / (Dp : ℝ) * (2 - 4 * ((cN : ℝ) / (cD : ℝ)) ^ 2)) with
            hle | hge
          · exact single_cert_sound hd hcD hkD hDp hk_pos hk_lt_C hr_gt hr_lt hkd_lt ld hbeta_ge
              hsingle hs_lo hle
          · exact ih cert.uHi hrest hge (List.cons_ne_nil _ _)

/-- Master soundness theorem for finite-dimensional dyadic certificates. -/
theorem beta_lt_of_cert_list {d cN cD kN kD Dp : ℕ} (hd : 2 ≤ d)
    (hcD : 0 < cD) (hkD : 0 < kD) (hDp : 0 < Dp)
    (hk_pos : (0 : ℝ) < (kN : ℝ) / (kD : ℝ))
    (hk_lt_C : (kN : ℝ) / (kD : ℝ) < (cN : ℝ) / (cD : ℝ))
    (hr_gt : (3 / 2 : ℝ) < 4 * ((cN : ℝ) / (cD : ℝ)) ^ 2)
    (hr_lt : 4 * ((cN : ℝ) / (cD : ℝ)) ^ 2 < 2)
    (hkd_lt : kVal d < (kN : ℝ) / (kD : ℝ))
    (certs : List IntervalCert) (hne : certs ≠ [])
    (hcheck : checkCertList d cN cD kN kD Dp 0 certs = true) :
    beta d < (cN : ℝ) / (cD : ℝ) := by
  by_contra hge; push Not at hge
  obtain ⟨opt⟩ := exists_beta_optimizer hd
  obtain ⟨ld⟩ := exists_leadingData hd opt
  have hC_pos : 0 < (cN : ℝ) / (cD : ℝ) := lt_trans hk_pos hk_lt_C
  have ⟨hhs1, _, hhs3⟩ := ld.hs_purity_bounds hd
  have hs_lo : ((0 : ℕ) : ℝ) / (Dp : ℝ) * (2 - 4 * ((cN : ℝ) / (cD : ℝ)) ^ 2) ≤ ld.s := by
    simp [ld.hs_nn]
  have hs_hi : ld.s ≤ 2 - 4 * ((cN : ℝ) / (cD : ℝ)) ^ 2 := by nlinarith
  exact cert_list_sound_clean hd hcD hkD hDp hk_pos hk_lt_C hr_gt hr_lt hkd_lt ld hge
    certs 0 hcheck hs_lo hs_hi hne

/-- Exact 15-interval certificate (max depth 11, `Dp = 2^11 = 2048`) for `d = 3`, `C = 0.63275`. -/
def finiteCerts3 : List IntervalCert := [
  ⟨0, 512, 1, 0, true⟩, ⟨512, 768, 1, 0, true⟩, ⟨768, 896, 1, 0, true⟩,
  ⟨896, 960, 1, 0, true⟩, ⟨960, 992, 1, 0, true⟩, ⟨992, 1000, 1, 0, true⟩,
  ⟨1000, 1004, 1, 0, true⟩, ⟨1004, 1005, 1, 0, true⟩, ⟨1005, 1006, 0, 6843, true⟩,
  ⟨1006, 1008, 0, 19147, true⟩, ⟨1008, 1024, 0, 31740, true⟩, ⟨1024, 1152, 0, 78701, true⟩,
  ⟨1152, 1280, 0, 227817, true⟩, ⟨1280, 1536, 0, 326620, true⟩, ⟨1536, 2048, 0, 506899, true⟩
]

/-- Exact 17-interval certificate (max depth 12, `Dp = 2^12 = 4096`) for `d = 4`, `C = 0.64568`. -/
def finiteCerts4 : List IntervalCert := [
  ⟨0, 1024, 1, 0, true⟩, ⟨1024, 1536, 1, 0, true⟩, ⟨1536, 1792, 1, 0, true⟩,
  ⟨1792, 1920, 1, 0, true⟩, ⟨1920, 1984, 1, 0, true⟩, ⟨1984, 2016, 1, 0, true⟩,
  ⟨2016, 2024, 1, 0, true⟩, ⟨2024, 2028, 1, 0, true⟩, ⟨2028, 2030, 1, 0, true⟩,
  ⟨2030, 2031, 1, 0, true⟩, ⟨2031, 2032, 0, 10425, true⟩, ⟨2032, 2048, 0, 18731, true⟩,
  ⟨2048, 2176, 0, 65129, true⟩, ⟨2176, 2304, 0, 191036, true⟩, ⟨2304, 2560, 0, 266249, true⟩,
  ⟨2560, 3072, 0, 383418, true⟩, ⟨3072, 4096, 0, 580601, true⟩
]

/-- Exact 103-interval certificate (max depth 12, `Dp = 2^12 = 4096`) for `d = 5`, `C = 0.65122`. -/
def finiteCerts5 : List IntervalCert := [
  ⟨0, 1024, 1, 0, true⟩, ⟨1024, 1536, 1, 0, true⟩, ⟨1536, 1792, 1, 0, true⟩,
  ⟨1792, 1920, 1, 0, true⟩, ⟨1920, 1952, 1, 0, true⟩, ⟨1952, 1960, 1, 0, true⟩,
  ⟨1960, 1961, 1, 0, true⟩, ⟨1961, 1962, 1, 0, false⟩, ⟨1962, 1963, 1, 0, false⟩,
  ⟨1963, 1964, 1, 0, false⟩, ⟨1964, 1965, 1, 0, false⟩, ⟨1965, 1966, 1, 0, false⟩,
  ⟨1966, 1967, 1, 0, false⟩, ⟨1967, 1968, 1, 0, false⟩, ⟨1968, 1969, 1, 0, false⟩,
  ⟨1969, 1970, 1, 0, false⟩, ⟨1970, 1971, 1, 0, false⟩, ⟨1971, 1972, 1, 0, false⟩,
  ⟨1972, 1973, 1, 0, false⟩, ⟨1973, 1974, 1, 0, false⟩, ⟨1974, 1975, 1, 0, false⟩,
  ⟨1975, 1976, 1, 0, false⟩, ⟨1976, 1977, 1, 0, false⟩, ⟨1977, 1978, 1, 0, false⟩,
  ⟨1978, 1979, 1, 0, false⟩, ⟨1979, 1980, 1, 0, false⟩, ⟨1980, 1981, 1, 0, false⟩,
  ⟨1981, 1982, 1, 0, false⟩, ⟨1982, 1983, 1, 0, false⟩, ⟨1983, 1984, 1, 0, false⟩,
  ⟨1984, 1985, 1, 0, false⟩, ⟨1985, 1986, 1, 0, false⟩, ⟨1986, 1987, 1, 0, false⟩,
  ⟨1987, 1988, 1, 0, false⟩, ⟨1988, 1989, 1, 0, false⟩, ⟨1989, 1990, 1, 0, false⟩,
  ⟨1990, 1991, 1, 0, false⟩, ⟨1991, 1992, 1, 0, false⟩, ⟨1992, 1994, 1, 0, false⟩,
  ⟨1994, 1996, 1, 0, false⟩, ⟨1996, 1998, 1, 0, false⟩, ⟨1998, 2000, 1, 0, false⟩,
  ⟨2000, 2002, 1, 0, false⟩, ⟨2002, 2004, 1, 0, false⟩, ⟨2004, 2006, 1, 0, false⟩,
  ⟨2006, 2008, 1, 0, false⟩, ⟨2008, 2010, 1, 0, false⟩, ⟨2010, 2012, 1, 0, false⟩,
  ⟨2012, 2014, 1, 0, false⟩, ⟨2014, 2016, 1, 0, false⟩, ⟨2016, 2018, 1, 0, false⟩,
  ⟨2018, 2020, 1, 0, false⟩, ⟨2020, 2022, 1, 0, false⟩, ⟨2022, 2024, 1, 0, false⟩,
  ⟨2024, 2026, 1, 0, false⟩, ⟨2026, 2028, 1, 0, false⟩, ⟨2028, 2030, 1, 0, false⟩,
  ⟨2030, 2032, 1, 0, false⟩, ⟨2032, 2034, 1, 0, false⟩, ⟨2034, 2036, 1, 0, false⟩,
  ⟨2036, 2038, 1, 0, false⟩, ⟨2038, 2040, 1, 0, false⟩, ⟨2040, 2044, 1, 0, false⟩,
  ⟨2044, 2048, 1, 0, false⟩, ⟨2048, 2052, 1, 0, false⟩, ⟨2052, 2056, 1, 0, false⟩,
  ⟨2056, 2060, 1, 0, false⟩, ⟨2060, 2064, 1, 0, false⟩, ⟨2064, 2068, 1, 0, false⟩,
  ⟨2068, 2072, 1, 0, false⟩, ⟨2072, 2076, 1, 0, false⟩, ⟨2076, 2080, 1, 0, false⟩,
  ⟨2080, 2084, 1, 0, false⟩, ⟨2084, 2088, 1, 0, false⟩, ⟨2088, 2092, 1, 0, false⟩,
  ⟨2092, 2096, 1, 0, false⟩, ⟨2096, 2100, 1, 0, false⟩, ⟨2100, 2104, 1, 0, false⟩,
  ⟨2104, 2112, 1, 0, false⟩, ⟨2112, 2120, 1, 0, false⟩, ⟨2120, 2128, 1, 0, false⟩,
  ⟨2128, 2136, 1, 0, false⟩, ⟨2136, 2144, 1, 0, false⟩, ⟨2144, 2152, 1, 0, false⟩,
  ⟨2152, 2160, 1, 0, false⟩, ⟨2160, 2168, 1, 0, false⟩, ⟨2168, 2176, 1, 0, false⟩,
  ⟨2176, 2184, 1, 0, false⟩, ⟨2184, 2192, 1, 0, false⟩, ⟨2192, 2208, 1, 0, false⟩,
  ⟨2208, 2224, 1, 0, false⟩, ⟨2224, 2240, 1, 0, false⟩, ⟨2240, 2256, 1, 0, false⟩,
  ⟨2256, 2272, 1, 0, false⟩, ⟨2272, 2288, 1, 0, false⟩, ⟨2288, 2304, 1, 0, false⟩,
  ⟨2304, 2320, 1, 0, false⟩, ⟨2320, 2336, 1, 0, false⟩, ⟨2336, 2368, 0, 44183, false⟩,
  ⟨2368, 2432, 0, 113726, false⟩, ⟨2432, 2560, 0, 188111, true⟩, ⟨2560, 3072, 0, 286968, true⟩,
  ⟨3072, 4096, 0, 550406, true⟩
]

/-- Exact 53-interval certificate (max depth 14, `Dp = 2^14 = 16384`) for `d = 6`, `C = 0.65402`. -/
def finiteCerts6 : List IntervalCert := [
  ⟨0, 4096, 1, 0, true⟩, ⟨4096, 6144, 1, 0, true⟩, ⟨6144, 7168, 1, 0, true⟩,
  ⟨7168, 7424, 1, 0, true⟩, ⟨7424, 7488, 1, 0, true⟩, ⟨7488, 7520, 1, 0, true⟩,
  ⟨7520, 7536, 1, 0, true⟩, ⟨7536, 7538, 1, 0, true⟩, ⟨7538, 7539, 1, 0, true⟩,
  ⟨7539, 7540, 1, 0, true⟩, ⟨7540, 7541, 1, 0, false⟩, ⟨7541, 7542, 1, 0, false⟩,
  ⟨7542, 7543, 1, 0, false⟩, ⟨7543, 7544, 1, 0, false⟩, ⟨7544, 7546, 1, 0, false⟩,
  ⟨7546, 7548, 1, 0, false⟩, ⟨7548, 7550, 1, 0, false⟩, ⟨7550, 7552, 1, 0, false⟩,
  ⟨7552, 7554, 1, 0, false⟩, ⟨7554, 7556, 1, 0, false⟩, ⟨7556, 7560, 1, 0, false⟩,
  ⟨7560, 7564, 1, 0, false⟩, ⟨7564, 7568, 1, 0, false⟩, ⟨7568, 7572, 1, 0, false⟩,
  ⟨7572, 7576, 1, 0, false⟩, ⟨7576, 7584, 1, 0, false⟩, ⟨7584, 7592, 1, 0, false⟩,
  ⟨7592, 7600, 1, 0, false⟩, ⟨7600, 7608, 1, 0, false⟩, ⟨7608, 7616, 1, 0, false⟩,
  ⟨7616, 7632, 1, 0, false⟩, ⟨7632, 7648, 1, 0, false⟩, ⟨7648, 7664, 1, 0, false⟩,
  ⟨7664, 7680, 1, 0, false⟩, ⟨7680, 7712, 1, 0, false⟩, ⟨7712, 7744, 1, 0, false⟩,
  ⟨7744, 7776, 1, 0, false⟩, ⟨7776, 7808, 1, 0, false⟩, ⟨7808, 7872, 1, 0, false⟩,
  ⟨7872, 7936, 1, 0, false⟩, ⟨7936, 8000, 1, 0, false⟩, ⟨8000, 8064, 1, 0, false⟩,
  ⟨8064, 8192, 1, 0, false⟩, ⟨8192, 8320, 1, 0, false⟩, ⟨8320, 8448, 1, 0, false⟩,
  ⟨8448, 8704, 1, 0, false⟩, ⟨8704, 8960, 1, 0, false⟩, ⟨8960, 9216, 1, 0, false⟩,
  ⟨9216, 9728, 1, 0, false⟩, ⟨9728, 10240, 1, 0, false⟩, ⟨10240, 11264, 1, 0, false⟩,
  ⟨11264, 12288, 0, 317249, false⟩, ⟨12288, 16384, 0, 484384, false⟩
]

/-- **Proposition 6.2 (`prop:finite-d`), `d = 3`**: `β(3) < 0.63275 < 2 / π`. -/
theorem finite_bound_d3 : beta 3 < 63275 / 100000 ∧ (63275 / 100000 : ℝ) < 2 / Real.pi := by
  refine ⟨?_, lt_two_div_pi_d3⟩
  have h := beta_lt_of_cert_list (d := 3) (cN := 2531) (cD := 4000)
    (kN := 577351) (kD := 1000000) (Dp := 2048) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa using kVal_three_lt) finiteCerts3 (by decide) (by decide)
  norm_num at h ⊢; exact h

/-- **Proposition 6.2 (`prop:finite-d`), `d = 4`**: `β(4) < 0.64568`. -/
theorem finite_bound_d4 : beta 4 < 64568 / 100000 := by
  have h := beta_lt_of_cert_list (d := 4) (cN := 8071) (cD := 12500)
    (kN := 301777) (kD := 500000) (Dp := 4096) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by have := kVal_four_lt; norm_num at this ⊢; exact this) finiteCerts4 (by decide) (by decide)
  norm_num at h ⊢; exact h

/-- **Proposition 6.2 (`prop:finite-d`), `d = 5`**: `β(5) < 0.65122`. -/
theorem finite_bound_d5 : beta 5 < 65122 / 100000 := by
  have h := beta_lt_of_cert_list (d := 5) (cN := 32561) (cD := 50000)
    (kN := 615537) (kD := 1000000) (Dp := 4096) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa using kVal_five_lt) finiteCerts5 (by decide) (by decide)
  norm_num at h ⊢; exact h

/-- **Proposition 6.2 (`prop:finite-d`), `d = 6`**: `β(6) < 0.65402`. -/
theorem finite_bound_d6 : beta 6 < 65402 / 100000 := by
  have h := beta_lt_of_cert_list (d := 6) (cN := 32701) (cD := 50000)
    (kN := 622009) (kD := 1000000) (Dp := 16384) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa using kVal_six_lt) finiteCerts6 (by decide) (by decide)
  norm_num at h ⊢; exact h

/-- Table 3 certificate counts (`15, 17, 103, 53`). -/
lemma finiteCerts_lengths :
    finiteCerts3.length = 15 ∧ finiteCerts4.length = 17 ∧
    finiteCerts5.length = 103 ∧ finiteCerts6.length = 53 := by
  decide

end Proposition62Certificates

end TranspositionAlpha
