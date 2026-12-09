import WooltortonMabk.Trigonometry

/-!
# Shift Ratio Monotonicity, Shifted Norm Duality, Concavity of F, and Entropy Trade-off

This module builds on `WooltortonMabk.Trigonometry` to establish:

1. Strict monotonicity of the shift ratio `q(ψ) = D(u(ψ)) / sin ψ` on `(0, π)`
   for all even `N ≥ 2` (Lemma 4.1 / Lemma 5).
2. Exact shifted torus operator-norm duality (Proposition 4.2): for every
   `ψ* ∈ (0, π)`, `a = q(ψ*)`, and `z = S δ a`, the torus maximum of
   `‖P(w) - z‖` equals `S (H(u*) - a cos ψ*)`.
3. Smoothness, exact derivative, strict concavity on `[-1, 1]`, and endpoint
   supporting-line duality for the exact parity-score boundary `F(γ)`.
4. Exact correspondence with the Wooltorton-Brown-Colbeck strategy family
   `s_N(φ)` and uniform-output threshold `m_N^* = s_N(0) = F(0)`.
5. Binary and joint Shannon entropy in bits, exact parity chain-rule upper
   bound, and exact equality for parity-uniform Born distributions.
-/

open scoped BigOperators Real ComplexConjugate

namespace WooltortonMabk

-- ============================================================================
-- Section 6: Strict Monotonicity of the Shift Ratio q(ψ) (Lemma 4.1 / Lemma 5)
-- ============================================================================

/-- Derivative expression `D'(u)` for `mabkD N`. -/
noncomputable def mabkD_deriv (N : ℕ) (u : ℝ) : ℝ :=
  (Real.cos u) ^ (N - 1) * (1 - ((N + 1 : ℕ) : ℝ) * (Real.sin u) ^ 2) -
    mabkEta N * (Real.sin u) ^ (N - 1) * (((N + 1 : ℕ) : ℝ) * (Real.cos u) ^ 2 - 1)

lemma hasDerivAt_mabkD_eq (N : ℕ) (hN : 1 ≤ N) (u : ℝ) :
    HasDerivAt (mabkD N) (mabkD_deriv N u) u :=
  hasDerivAt_mabkD N hN u

lemma mabkD_zero (N : ℕ) (hN : 1 ≤ N) : mabkD N 0 = 0 := by
  unfold mabkD
  rw [Real.sin_zero, zero_mul, zero_pow (by omega), mul_zero, sub_zero]

lemma mabkD_pos_of_Ioo (N : ℕ) (hN : 2 ≤ N) {u : ℝ} (h0 : 0 < u) (hhi : u < Real.pi / 4) :
    0 < mabkD N u := by
  unfold mabkD
  have hsin : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hlt : Real.sin u < Real.cos u := by
    have h := abs_sin_lt_cos_of_mem_Ioo (by linarith [Real.pi_pos]) hhi
    rwa [abs_of_pos hsin] at h
  have hpow : (Real.sin u) ^ (N - 1) < (Real.cos u) ^ (N - 1) :=
    pow_lt_pow_left₀ hlt hsin.le (by omega)
  have hcs_split : Real.sin u * (Real.cos u) ^ N = Real.sin u * Real.cos u * (Real.cos u) ^ (N - 1) := by
    cases N with
    | zero => omega
    | succ m => simp [pow_succ]; ring
  have hsc_split : Real.cos u * (Real.sin u) ^ N = Real.sin u * Real.cos u * (Real.sin u) ^ (N - 1) := by
    cases N with
    | zero => omega
    | succ m => simp [pow_succ]; ring
  rw [hcs_split, mul_assoc (mabkEta N), hsc_split]
  have hprod : 0 < Real.sin u * Real.cos u := mul_pos hsin hcos
  rcases mabkEta_eq_one_or_neg_one N with hη | hη
  · rw [hη]; nlinarith
  · rw [hη]; have : 0 < (Real.sin u) ^ (N - 1) := pow_pos hsin _; nlinarith

lemma mabkD_neg_of_Ioo (N : ℕ) (hN : 2 ≤ N) {u : ℝ} (hlo : -(Real.pi / 4) < u) (h0 : u < 0) :
    mabkD N u < 0 := by
  unfold mabkD
  have hsin_neg : Real.sin u < 0 := by
    have h := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -u) (by linarith [Real.pi_pos])
    rw [Real.sin_neg] at h; linarith
  have hcos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hlt : |Real.sin u| < Real.cos u := abs_sin_lt_cos_of_mem_Ioo hlo (by linarith [Real.pi_pos])
  have hpow : |Real.sin u| ^ (N - 1) < (Real.cos u) ^ (N - 1) :=
    pow_lt_pow_left₀ hlt (abs_nonneg _) (by omega)
  have hcs_split : Real.sin u * (Real.cos u) ^ N = Real.sin u * Real.cos u * (Real.cos u) ^ (N - 1) := by
    cases N with
    | zero => omega
    | succ m => simp [pow_succ]; ring
  have hsc_split : Real.cos u * (Real.sin u) ^ N = Real.sin u * Real.cos u * (Real.sin u) ^ (N - 1) := by
    cases N with
    | zero => omega
    | succ m => simp [pow_succ]; ring
  rw [hcs_split, mul_assoc (mabkEta N), hsc_split]
  have habs_term : |mabkEta N * (Real.sin u) ^ (N - 1)| = |Real.sin u| ^ (N - 1) := by
    rw [abs_mul, abs_mabkEta, one_mul, abs_pow]
  have hbound : mabkEta N * (Real.sin u) ^ (N - 1) < (Real.cos u) ^ (N - 1) := by
    have hle := le_abs_self (mabkEta N * (Real.sin u) ^ (N - 1))
    linarith
  have hprod_neg : Real.sin u * Real.cos u < 0 := mul_neg_of_neg_of_pos hsin_neg hcos
  nlinarith

/-- Explicit formula for `q(ψ)` when `N = 2` (`K = 3, η = 1`). -/
lemma mabkQ_N2_formula {ψ : ℝ} (h0 : 0 < ψ) (hpi : ψ < Real.pi) :
    mabkQ 2 ψ =
      (1 / Real.sqrt 2) * (Real.cos (2 * ((Real.pi - ψ) / 3)) /
        (1 + 2 * Real.cos (2 * ((Real.pi - ψ) / 3)))) := by
  set T := (Real.pi - ψ) / 3
  have hT0 : 0 < T := by dsimp only [T]; linarith
  have hTpi3 : T < Real.pi / 3 := by dsimp only [T]; linarith
  have hu_eq : mabkU 2 ψ = Real.pi / 4 - T := by unfold mabkU; dsimp only [T]; push_cast; ring
  have hψ_eq : ψ = Real.pi - 3 * T := by dsimp only [T]; ring
  have hsinT_pos : 0 < Real.sin T := Real.sin_pos_of_pos_of_lt_pi hT0 (by linarith [Real.pi_pos])
  have hsinψ : Real.sin ψ = Real.sin T * (1 + 2 * Real.cos (2 * T)) := by
    rw [hψ_eq, Real.sin_pi_sub, Real.sin_three_mul, Real.cos_two_mul]
    have hsc := Real.sin_sq_add_cos_sq T
    nlinarith
  have hD_eq : mabkD 2 (mabkU 2 ψ) = (1 / Real.sqrt 2) * Real.cos (2 * T) * Real.sin T := by
    rw [hu_eq]
    unfold mabkD mabkEta
    have hη : (-1 : ℝ) ^ (2 / 2 + 1) = 1 := by norm_num
    rw [hη, one_mul]
    have hfac : Real.sin (Real.pi / 4 - T) * Real.cos (Real.pi / 4 - T) ^ 2 -
        Real.cos (Real.pi / 4 - T) * Real.sin (Real.pi / 4 - T) ^ 2 =
        (Real.sin (2 * (Real.pi / 4 - T)) / 2) *
          (Real.cos (Real.pi / 4 - T) - Real.sin (Real.pi / 4 - T)) := by
      rw [Real.sin_two_mul]; ring
    rw [hfac]
    have hsin2 : Real.sin (2 * (Real.pi / 4 - T)) = Real.cos (2 * T) := by
      have : 2 * (Real.pi / 4 - T) = Real.pi / 2 - 2 * T := by ring
      rw [this, Real.sin_pi_div_two_sub]
    have hdiff : Real.cos (Real.pi / 4 - T) - Real.sin (Real.pi / 4 - T) = Real.sqrt 2 * Real.sin T := by
      rw [Real.cos_sub, Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
    rw [hsin2, hdiff]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]; rw [hsq]; ring
  have hdenom_pos : 0 < 1 + 2 * Real.cos (2 * T) := by
    have hlt : -(1 / 2 : ℝ) < Real.cos (2 * T) := by
      have hcos23 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
        have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
        rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
      rw [← hcos23]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith)
    linarith
  unfold mabkQ
  rw [hD_eq, hsinψ]
  field_simp [hsinT_pos.ne', hdenom_pos.ne']

lemma hasDerivAt_mabkQ_pos_N2 {ψ : ℝ} (h0 : 0 < ψ) (hpi : ψ < Real.pi) :
    ∃ d > 0, HasDerivAt (mabkQ 2) d ψ := by
  let g : ℝ → ℝ := fun x =>
    (1 / Real.sqrt 2) * (Real.cos (2 * ((Real.pi - x) / 3)) /
      (1 + 2 * Real.cos (2 * ((Real.pi - x) / 3))))
  have heq : mabkQ 2 =ᶠ[nhds ψ] g := by
    filter_upwards [Ioo_mem_nhds h0 hpi] with x hx
    exact mabkQ_N2_formula hx.1 hx.2
  set T := (Real.pi - ψ) / 3
  have hT0 : 0 < T := by dsimp only [T]; linarith
  have hTpi3 : T < Real.pi / 3 := by dsimp only [T]; linarith
  have hdenom_pos : 0 < 1 + 2 * Real.cos (2 * T) := by
    have hlt : -(1 / 2 : ℝ) < Real.cos (2 * T) := by
      have hcos23 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
        have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
        rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
      rw [← hcos23]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith)
    linarith
  have hlin : HasDerivAt (fun x => 2 * ((Real.pi - x) / 3)) (-(2 / 3)) ψ := by
    have h1 := ((hasDerivAt_const ψ Real.pi).sub (hasDerivAt_id ψ)).div_const 3
    exact (h1.const_mul 2).congr_deriv (by ring)
  have hcos : HasDerivAt (fun x => Real.cos (2 * ((Real.pi - x) / 3)))
      (-Real.sin (2 * T) * -(2 / 3)) ψ := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (2 * T)).comp ψ hlin
  have hden : HasDerivAt (fun x => 1 + 2 * Real.cos (2 * ((Real.pi - x) / 3)))
      (2 * (-Real.sin (2 * T) * -(2 / 3))) ψ :=
    (hcos.const_mul 2).const_add 1 |>.congr_deriv (by ring)
  have hdiv : HasDerivAt (fun x => Real.cos (2 * ((Real.pi - x) / 3)) /
      (1 + 2 * Real.cos (2 * ((Real.pi - x) / 3))))
      ((2 / 3) * Real.sin (2 * T) / (1 + 2 * Real.cos (2 * T)) ^ 2) ψ :=
    (hcos.div hden hdenom_pos.ne').congr_deriv (by ring)
  have hg : HasDerivAt g
      ((1 / Real.sqrt 2) * ((2 / 3) * Real.sin (2 * T) / (1 + 2 * Real.cos (2 * T)) ^ 2)) ψ :=
    hdiv.const_mul (1 / Real.sqrt 2)
  have hsin2T : 0 < Real.sin (2 * T) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  refine ⟨(1 / Real.sqrt 2) * ((2 / 3) * Real.sin (2 * T) / (1 + 2 * Real.cos (2 * T)) ^ 2),
    by positivity, hg.congr_of_eventuallyEq heq⟩

lemma mabkD_deriv_gt_three_fourths (N : ℕ) (hN : 4 ≤ N) {u : ℝ}
    (hu : |u| ≤ Real.pi / (4 * ((N + 1 : ℕ) : ℝ))) :
    3 / 4 < mabkD_deriv N u := by
  unfold mabkD_deriv
  have hK_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hK5 : (5 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 5 ≤ N + 1 by omega)
  have hu_lt_invK : |u| < 1 / ((N + 1 : ℕ) : ℝ) := by
    have h1 : Real.pi / (4 * ((N + 1 : ℕ) : ℝ)) < 1 / ((N + 1 : ℕ) : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hK_pos]
      nlinarith [Real.pi_lt_four]
    linarith
  have hu_sq : u ^ 2 ≤ Real.pi ^ 2 / (16 * ((N + 1 : ℕ) : ℝ) ^ 2) := by
    have h := (sq_le_sq₀ (abs_nonneg u) (by positivity)).mpr hu
    rw [sq_abs] at h
    have hrhs : (Real.pi / (4 * ((N + 1 : ℕ) : ℝ))) ^ 2 =
        Real.pi ^ 2 / (16 * ((N + 1 : ℕ) : ℝ) ^ 2) := by ring
    linarith
  have hKu_sq : ((N + 1 : ℕ) : ℝ) * u ^ 2 < 1 / 8 := by
    have h1 : ((N + 1 : ℕ) : ℝ) * u ^ 2 ≤ Real.pi ^ 2 / (16 * ((N + 1 : ℕ) : ℝ)) := by
      calc
        ((N + 1 : ℕ) : ℝ) * u ^ 2
          ≤ ((N + 1 : ℕ) : ℝ) * (Real.pi ^ 2 / (16 * ((N + 1 : ℕ) : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hu_sq hK_pos.le
        _ = Real.pi ^ 2 / (16 * ((N + 1 : ℕ) : ℝ)) := by field_simp [hK_pos.ne']
    have h2 : Real.pi ^ 2 / (16 * ((N + 1 : ℕ) : ℝ)) < 1 / 8 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [pi_sq_lt_ten]
    linarith
  have hcos_ge : (15 : ℝ) / 16 < (Real.cos u) ^ (N - 1) := by
    have hu_sq_le1 : u ^ 2 / 2 ≤ 1 := by nlinarith
    have h1 : 1 - ((N - 1 : ℕ) : ℝ) * (u ^ 2 / 2) ≤ (Real.cos u) ^ (N - 1) := by
      calc
        1 - ((N - 1 : ℕ) : ℝ) * (u ^ 2 / 2)
          ≤ (1 - u ^ 2 / 2) ^ (N - 1) := bernoulli_sub (N - 1) hu_sq_le1
        _ ≤ (Real.cos u) ^ (N - 1) :=
          pow_le_pow_left₀ (by linarith) Real.one_sub_sq_div_two_le_cos (N - 1)
    have hNm1_le : ((N - 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show N - 1 ≤ N + 1 by omega)
    have h2 : ((N - 1 : ℕ) : ℝ) * (u ^ 2 / 2) ≤ ((N + 1 : ℕ) : ℝ) * (u ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right hNm1_le (by positivity)
    linarith
  have hfac_ge : (7 : ℝ) / 8 < 1 - ((N + 1 : ℕ) : ℝ) * (Real.sin u) ^ 2 := by
    have hsin_sq : (Real.sin u) ^ 2 ≤ u ^ 2 := by
      have h := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (Real.abs_sin_le_abs (x := u))
      rwa [sq_abs, sq_abs] at h
    nlinarith
  have hterm1 : (15 / 16 : ℝ) * (7 / 8) <
      (Real.cos u) ^ (N - 1) * (1 - ((N + 1 : ℕ) : ℝ) * (Real.sin u) ^ 2) :=
    mul_lt_mul'' hcos_ge hfac_ge (by norm_num) (by norm_num)
  have hterm2 : |mabkEta N * (Real.sin u) ^ (N - 1) * (((N + 1 : ℕ) : ℝ) * (Real.cos u) ^ 2 - 1)| < 1 / 25 := by
    rw [abs_mul, abs_mul, abs_mabkEta, one_mul, abs_pow]
    have hcos2_le : |((N + 1 : ℕ) : ℝ) * (Real.cos u) ^ 2 - 1| ≤ ((N + 1 : ℕ) : ℝ) := by
      have hc0 : 0 ≤ (Real.cos u) ^ 2 := sq_nonneg _
      have hc1 : (Real.cos u) ^ 2 ≤ 1 := by
        have := Real.sin_sq_add_cos_sq u; nlinarith [sq_nonneg (Real.sin u)]
      rw [abs_le]; constructor <;> nlinarith
    have hsin_pow : |Real.sin u| ^ (N - 1) < (1 / ((N + 1 : ℕ) : ℝ)) ^ 3 := by
      calc
        |Real.sin u| ^ (N - 1) ≤ |u| ^ (N - 1) :=
          pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs (N - 1)
        _ < (1 / ((N + 1 : ℕ) : ℝ)) ^ (N - 1) :=
          pow_lt_pow_left₀ hu_lt_invK (abs_nonneg _) (by omega)
        _ ≤ (1 / ((N + 1 : ℕ) : ℝ)) ^ 3 :=
          pow_le_pow_of_le_one (by positivity) (by rw [div_le_one hK_pos]; linarith) (by omega)
    have hmul : |Real.sin u| ^ (N - 1) * |((N + 1 : ℕ) : ℝ) * (Real.cos u) ^ 2 - 1| <
        (1 / ((N + 1 : ℕ) : ℝ)) ^ 3 * ((N + 1 : ℕ) : ℝ) := by
      calc
        |Real.sin u| ^ (N - 1) * |((N + 1 : ℕ) : ℝ) * (Real.cos u) ^ 2 - 1|
          ≤ |Real.sin u| ^ (N - 1) * ((N + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hcos2_le (by positivity)
        _ < (1 / ((N + 1 : ℕ) : ℝ)) ^ 3 * ((N + 1 : ℕ) : ℝ) :=
            mul_lt_mul_of_pos_right hsin_pow hK_pos
    have hle25 : (1 / ((N + 1 : ℕ) : ℝ)) ^ 3 * ((N + 1 : ℕ) : ℝ) ≤ 1 / 25 := by
      have hEq : (1 / ((N + 1 : ℕ) : ℝ)) ^ 3 * ((N + 1 : ℕ) : ℝ) =
          1 / ((N + 1 : ℕ) : ℝ) ^ 2 := by field_simp [hK_pos.ne']
      rw [hEq]
      exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    linarith
  have hle_abs := le_abs_self (mabkEta N * (Real.sin u) ^ (N - 1) * (((N + 1 : ℕ) : ℝ) * (Real.cos u) ^ 2 - 1))
  linarith

lemma mabkD_deriv_pos_high (N : ℕ) (hNeven : Even N) (hN : 4 ≤ N) {u : ℝ}
    (hlo : 0 < u) (hhi : u < 3 * Real.pi / (4 * ((N + 1 : ℕ) : ℝ))) :
    0 < mabkD_deriv N u := by
  unfold mabkD_deriv
  have hK_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hK5 : (5 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 5 ≤ N + 1 by omega)
  have hu_lt_pi4 : u < Real.pi / 4 := by
    have h1 : 3 * Real.pi / (4 * ((N + 1 : ℕ) : ℝ)) < Real.pi / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]
    linarith
  have hcos_pos : 0 < Real.cos u :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin_pos : 0 < Real.sin u :=
    Real.sin_pos_of_pos_of_lt_pi hlo (by linarith [Real.pi_pos])
  by_cases hN6 : 6 ≤ N
  · -- K ≥ 7
    have hK7 : (7 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 7 ≤ N + 1 by omega)
    have hcos_pow_pos : 0 < (Real.cos u) ^ (N - 1) := pow_pos hcos_pos _
    have hfac1 : (11 : ℝ) / 56 < 1 - ((N + 1 : ℕ) : ℝ) * (Real.sin u) ^ 2 := by
      have hsin_le : Real.sin u ≤ u := Real.sin_le hlo.le
      have hsin_sq : (Real.sin u) ^ 2 < 9 * Real.pi ^ 2 / (16 * ((N + 1 : ℕ) : ℝ) ^ 2) := by
        have h1 : (Real.sin u) ^ 2 ≤ u ^ 2 := by nlinarith
        have h2 : u ^ 2 < (3 * Real.pi / (4 * ((N + 1 : ℕ) : ℝ))) ^ 2 := by nlinarith
        have h3 : (3 * Real.pi / (4 * ((N + 1 : ℕ) : ℝ))) ^ 2 =
            9 * Real.pi ^ 2 / (16 * ((N + 1 : ℕ) : ℝ) ^ 2) := by ring
        linarith
      have hK_sin : ((N + 1 : ℕ) : ℝ) * (Real.sin u) ^ 2 < 90 / 112 := by
        have h1 : ((N + 1 : ℕ) : ℝ) * (Real.sin u) ^ 2 < 9 * Real.pi ^ 2 / (16 * ((N + 1 : ℕ) : ℝ)) := by
          have h := mul_lt_mul_of_pos_left hsin_sq hK_pos
          have hEq : ((N + 1 : ℕ) : ℝ) * (9 * Real.pi ^ 2 / (16 * ((N + 1 : ℕ) : ℝ) ^ 2)) =
              9 * Real.pi ^ 2 / (16 * ((N + 1 : ℕ) : ℝ)) := by field_simp [hK_pos.ne']
          linarith
        have h2 : 9 * Real.pi ^ 2 / (16 * ((N + 1 : ℕ) : ℝ)) < 90 / 112 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [pi_sq_lt_ten]
        linarith
      linarith
    have htan_lt : Real.tan u < 3 / ((N + 1 : ℕ) : ℝ) := by
      calc
        Real.tan u ≤ 4 / Real.pi * u := tan_le_four_div_pi_mul hlo.le hu_lt_pi4.le
        _ < 4 / Real.pi * (3 * Real.pi / (4 * ((N + 1 : ℕ) : ℝ))) :=
          mul_lt_mul_of_pos_left hhi (by positivity)
        _ = 3 / ((N + 1 : ℕ) : ℝ) := by field_simp [Real.pi_pos.ne', hK_pos.ne']
    have htan_pos : 0 < Real.tan u := by
      rw [Real.tan_eq_sin_div_cos]; exact div_pos hsin_pos hcos_pos
    have hfac2 : |mabkEta N * (Real.tan u) ^ (N - 1) * (((N + 1 : ℕ) : ℝ) * (Real.cos u) ^ 2 - 1)| < 11 / 56 := by
      rw [abs_mul, abs_mul, abs_mabkEta, one_mul, abs_pow, abs_of_pos htan_pos]
      have hcos2_le : |((N + 1 : ℕ) : ℝ) * (Real.cos u) ^ 2 - 1| ≤ ((N + 1 : ℕ) : ℝ) := by
        have hc0 : 0 ≤ (Real.cos u) ^ 2 := sq_nonneg _
        have hc1 : (Real.cos u) ^ 2 ≤ 1 := by
          have := Real.sin_sq_add_cos_sq u; nlinarith [sq_nonneg (Real.sin u)]
        rw [abs_le]; constructor <;> nlinarith
      have htan_pow : (Real.tan u) ^ (N - 1) < (3 / ((N + 1 : ℕ) : ℝ)) ^ 5 := by
        calc
          (Real.tan u) ^ (N - 1) < (3 / ((N + 1 : ℕ) : ℝ)) ^ (N - 1) :=
            pow_lt_pow_left₀ htan_lt htan_pos.le (by omega)
          _ ≤ (3 / ((N + 1 : ℕ) : ℝ)) ^ 5 :=
            pow_le_pow_of_le_one (by positivity) (by rw [div_le_one hK_pos]; linarith) (by omega)
      have hmul : (Real.tan u) ^ (N - 1) * |((N + 1 : ℕ) : ℝ) * (Real.cos u) ^ 2 - 1| <
          (3 / ((N + 1 : ℕ) : ℝ)) ^ 5 * ((N + 1 : ℕ) : ℝ) := by
        calc
          (Real.tan u) ^ (N - 1) * |((N + 1 : ℕ) : ℝ) * (Real.cos u) ^ 2 - 1|
            ≤ (Real.tan u) ^ (N - 1) * ((N + 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left hcos2_le (by positivity)
          _ < (3 / ((N + 1 : ℕ) : ℝ)) ^ 5 * ((N + 1 : ℕ) : ℝ) :=
              mul_lt_mul_of_pos_right htan_pow hK_pos
      have hle_num : (3 / ((N + 1 : ℕ) : ℝ)) ^ 5 * ((N + 1 : ℕ) : ℝ) ≤ 243 / 2401 := by
        have hEq : (3 / ((N + 1 : ℕ) : ℝ)) ^ 5 * ((N + 1 : ℕ) : ℝ) =
            243 / ((N + 1 : ℕ) : ℝ) ^ 4 := by field_simp [hK_pos.ne']; ring
        rw [hEq]
        have h7pow : (2401 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 4 := by
          have : (7 : ℝ) ^ 4 ≤ ((N + 1 : ℕ) : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hK7 4
          linarith [show (7 : ℝ) ^ 4 = 2401 by norm_num]
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h7pow
      linarith
    have hsplit : (Real.cos u) ^ (N - 1) * (1 - ((N + 1 : ℕ) : ℝ) * (Real.sin u) ^ 2) -
        mabkEta N * (Real.sin u) ^ (N - 1) * (((N + 1 : ℕ) : ℝ) * (Real.cos u) ^ 2 - 1) =
        (Real.cos u) ^ (N - 1) *
          ((1 - ((N + 1 : ℕ) : ℝ) * (Real.sin u) ^ 2) -
            mabkEta N * (Real.tan u) ^ (N - 1) * (((N + 1 : ℕ) : ℝ) * (Real.cos u) ^ 2 - 1)) := by
      rw [Real.tan_eq_sin_div_cos, div_pow]
      field_simp [hcos_pow_pos.ne']
    rw [hsplit]
    have hle_abs := le_abs_self (mabkEta N * (Real.tan u) ^ (N - 1) * (((N + 1 : ℕ) : ℝ) * (Real.cos u) ^ 2 - 1))
    exact mul_pos hcos_pow_pos (by linarith)
  · -- N = 4 (K = 5, η = -1)
    have hN4 : N = 4 := by rcases hNeven with ⟨m, rfl⟩; omega
    subst hN4
    have hη4 : mabkEta 4 = -1 := by unfold mabkEta; norm_num
    rw [hη4]
    have hu_lt : u < 3 * Real.pi / 20 := by push_cast at hhi; linarith
    have hsin_sq_lt : (Real.sin u) ^ 2 < 9 / 40 := by
      have h1 : Real.sin u ≤ u := Real.sin_le hlo.le
      have h2 : (Real.sin u) ^ 2 ≤ u ^ 2 := by nlinarith
      have h3 : u ^ 2 < (3 * Real.pi / 20) ^ 2 := by nlinarith
      have h4 : (3 * Real.pi / 20) ^ 2 = 9 * Real.pi ^ 2 / 400 := by ring
      linarith [pi_sq_lt_ten]
    have hcos_sq_gt : 31 / 40 < (Real.cos u) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq u]
    have h5c_gt : 23 / 8 < 5 * (Real.cos u) ^ 2 - 1 := by linarith
    have h41 : (4 - 1 : ℕ) = 3 := rfl
    have h45 : ((4 + 1 : ℕ) : ℝ) = 5 := by norm_num
    rw [h41, h45]
    by_cases hsin_le : (Real.sin u) ^ 2 ≤ 1 / 5
    · have ht1 : 0 ≤ (Real.cos u) ^ 3 * (1 - 5 * (Real.sin u) ^ 2) :=
        mul_nonneg (pow_pos hcos_pos 3).le (by linarith)
      have ht2 : 0 < (Real.sin u) ^ 3 * (5 * (Real.cos u) ^ 2 - 1) :=
        mul_pos (pow_pos hsin_pos 3) (by linarith)
      linarith
    · push Not at hsin_le
      have hcos_le1 : (Real.cos u) ^ 3 ≤ 1 := by
        have := Real.cos_le_one u
        calc (Real.cos u) ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ hcos_pos.le this 3
          _ = 1 := one_pow 3
      have ht1 : -(1 / 8 : ℝ) < (Real.cos u) ^ 3 * (1 - 5 * (Real.sin u) ^ 2) := by
        have hneg : 1 - 5 * (Real.sin u) ^ 2 < 0 := by linarith
        nlinarith
      have hsin_gt : 1 / Real.sqrt 5 < Real.sin u := by
        have hsqrt5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
        have hsq : (1 / Real.sqrt 5) ^ 2 < (Real.sin u) ^ 2 := by
          rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; exact hsin_le
        nlinarith
      have hsin3_gt : 1 / (5 * Real.sqrt 5) < (Real.sin u) ^ 3 := by
        have h1 : (Real.sin u) ^ 3 = (Real.sin u) ^ 2 * Real.sin u := by ring
        have h2 : (1 / 5 : ℝ) * (1 / Real.sqrt 5) = 1 / (5 * Real.sqrt 5) := by ring
        rw [h1, ← h2]
        exact mul_lt_mul'' hsin_le hsin_gt (by norm_num) (by positivity)
      have ht2 : 1 / 8 < (Real.sin u) ^ 3 * (5 * (Real.cos u) ^ 2 - 1) := by
        have h1 : (1 / (5 * Real.sqrt 5)) * (23 / 8) < (Real.sin u) ^ 3 * (5 * (Real.cos u) ^ 2 - 1) :=
          mul_lt_mul'' hsin3_gt h5c_gt (by positivity) (by norm_num)
        have h2 : 1 / 8 < (1 / (5 * Real.sqrt 5)) * (23 / 8) := by
          have hsqrt5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
          have hlt23 : 5 * Real.sqrt 5 < 23 := by
            have hsq : (5 * Real.sqrt 5) ^ 2 < (23 : ℝ) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
            nlinarith
          have hEq : (1 / (5 * Real.sqrt 5)) * (23 / 8) = 23 / (8 * (5 * Real.sqrt 5)) := by ring
          rw [hEq, div_lt_div_iff₀ (by norm_num) (by positivity)]
          linarith
        linarith
      linarith

/-- Strict positivity of `q'(ψ)` on `(0, π)` for ALL even `N ≥ 2` (Lemma 4.1 / Lemma 5). -/
theorem hasDerivAt_mabkQ_pos (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N)
    {ψ : ℝ} (h0 : 0 < ψ) (hpi : ψ < Real.pi) :
    ∃ d > 0, HasDerivAt (mabkQ N) d ψ := by
  by_cases hN2 : N = 2
  · subst hN2; exact hasDerivAt_mabkQ_pos_N2 h0 hpi
  have hN4 : 4 ≤ N := by rcases hNeven with ⟨m, rfl⟩; omega
  have hK_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hsin_pos : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi h0 hpi
  set u := mabkU N ψ
  have hu_deriv : HasDerivAt (mabkU N) (1 / ((N + 1 : ℕ) : ℝ)) ψ := by
    unfold mabkU
    exact (((hasDerivAt_id ψ).sub_const (Real.pi / 4)).div_const ((N + 1 : ℕ) : ℝ)).congr_deriv (by ring)
  have hDu_deriv : HasDerivAt (fun x => mabkD N (mabkU N x))
      (mabkD_deriv N u * (1 / ((N + 1 : ℕ) : ℝ))) ψ := by
    simpa [Function.comp_def] using (hasDerivAt_mabkD_eq N (by omega) u).comp ψ hu_deriv
  have hq_deriv : HasDerivAt (mabkQ N)
      ((mabkD_deriv N u * Real.sin ψ - ((N + 1 : ℕ) : ℝ) * mabkD N u * Real.cos ψ) /
        (((N + 1 : ℕ) : ℝ) * (Real.sin ψ) ^ 2)) ψ := by
    unfold mabkQ
    refine (hDu_deriv.div (Real.hasDerivAt_sin ψ) hsin_pos.ne').congr_deriv ?_
    field_simp [hK_pos.ne', hsin_pos.ne']; ring
  refine ⟨(mabkD_deriv N u * Real.sin ψ - ((N + 1 : ℕ) : ℝ) * mabkD N u * Real.cos ψ) /
    (((N + 1 : ℕ) : ℝ) * (Real.sin ψ) ^ 2), ?_, hq_deriv⟩
  apply div_pos _ (mul_pos hK_pos (sq_pos_of_pos hsin_pos))
  by_cases hψ_half : ψ ≤ Real.pi / 2
  · -- Subinterval 0 < ψ ≤ π / 2
    have hu_abs : |u| ≤ Real.pi / (4 * ((N + 1 : ℕ) : ℝ)) := by
      dsimp only [u, mabkU]
      rw [abs_div, abs_of_pos hK_pos, div_le_div_iff₀ hK_pos (by positivity)]
      have h1 : |ψ - Real.pi / 4| ≤ Real.pi / 4 := by rw [abs_le]; constructor <;> linarith
      nlinarith
    have hD'_gt : 3 / 4 < mabkD_deriv N u := mabkD_deriv_gt_three_fourths N hN4 hu_abs
    by_cases hψ_pi4 : ψ ≤ Real.pi / 4
    · have hcos_pos : 0 < Real.cos ψ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hDu_le0 : mabkD N u ≤ 0 := by
        by_cases heq : ψ = Real.pi / 4
        · have hu0 : u = 0 := by dsimp only [u, mabkU]; rw [heq]; simp
          rw [hu0, mabkD_zero N (by omega)]
        · have hlt : ψ < Real.pi / 4 := lt_of_le_of_ne hψ_pi4 heq
          have hu_neg : u < 0 := by
            dsimp only [u, mabkU]; exact div_neg_of_neg_of_pos (by linarith) hK_pos
          have hu_lo : -(Real.pi / 4) < u := by
            have h1 : -(Real.pi / (4 * ((N + 1 : ℕ) : ℝ))) ≤ u := (abs_le.mp hu_abs).1
            have h2 : Real.pi / (4 * ((N + 1 : ℕ) : ℝ)) < Real.pi / 4 := by
              rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
              have : (5 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 5 ≤ N + 1 by omega)
              nlinarith [Real.pi_pos]
            linarith
          exact (mabkD_neg_of_Ioo N (by omega) hu_lo hu_neg).le
      have h1 : 0 < mabkD_deriv N u * Real.sin ψ := mul_pos (by linarith) hsin_pos
      have h2 : ((N + 1 : ℕ) : ℝ) * mabkD N u * Real.cos ψ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hK_pos.le hDu_le0) hcos_pos.le
      linarith
    · push Not at hψ_pi4
      have hu_pos : 0 < u := by dsimp only [u, mabkU]; exact div_pos (by linarith) hK_pos
      have hu_lt_15 : u < 1 / 5 := by
        have hK5 : (5 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 5 ≤ N + 1 by omega)
        have h1 : u ≤ Real.pi / (4 * ((N + 1 : ℕ) : ℝ)) := (abs_le.mp hu_abs).2
        have h2 : Real.pi / (4 * ((N + 1 : ℕ) : ℝ)) ≤ Real.pi / 20 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]
        linarith [Real.pi_lt_four]
      have hD_le : mabkD N u ≤ (126 / 125 : ℝ) * u := by
        unfold mabkD
        have hsin_le : Real.sin u ≤ u := Real.sin_le hu_pos.le
        have hsin_nonneg : 0 ≤ Real.sin u :=
          Real.sin_nonneg_of_nonneg_of_le_pi hu_pos.le (by linarith [Real.pi_gt_three])
        have hcos_nonneg : 0 ≤ Real.cos u :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
        have hcos_le1 : Real.cos u ≤ 1 := Real.cos_le_one u
        have h1 : Real.sin u * (Real.cos u) ^ N ≤ u := by
          have hcN : (Real.cos u) ^ N ≤ 1 := by
            calc (Real.cos u) ^ N ≤ 1 ^ N := pow_le_pow_left₀ hcos_nonneg hcos_le1 N
              _ = 1 := one_pow N
          nlinarith
        have h2 : -(mabkEta N * Real.cos u * (Real.sin u) ^ N) ≤ u ^ N := by
          have habs : |mabkEta N * Real.cos u * (Real.sin u) ^ N| ≤ u ^ N := by
            rw [abs_mul, abs_mul, abs_mabkEta, one_mul, abs_of_nonneg hcos_nonneg, abs_pow,
              abs_of_nonneg hsin_nonneg]
            have hpow : (Real.sin u) ^ N ≤ u ^ N := pow_le_pow_left₀ hsin_nonneg hsin_le N
            calc
              Real.cos u * (Real.sin u) ^ N ≤ 1 * u ^ N :=
                mul_le_mul hcos_le1 hpow (pow_nonneg hsin_nonneg N) zero_le_one
              _ = u ^ N := one_mul _
          linarith [neg_le_abs (mabkEta N * Real.cos u * (Real.sin u) ^ N)]
        have huN : u ^ N ≤ (1 / 125 : ℝ) * u := by
          have hsplit : u ^ N = u * u ^ (N - 1) := by
            cases N with
            | zero => omega
            | succ m => simp [pow_succ']
          rw [hsplit]
          have hpow : u ^ (N - 1) ≤ (1 / 5 : ℝ) ^ 3 := by
            calc
              u ^ (N - 1) ≤ (1 / 5 : ℝ) ^ (N - 1) := pow_le_pow_left₀ hu_pos.le hu_lt_15.le _
              _ ≤ (1 / 5 : ℝ) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          have h125 : (1 / 5 : ℝ) ^ 3 = 1 / 125 := by norm_num
          nlinarith
        linarith
      have hK_u : ((N + 1 : ℕ) : ℝ) * u = ψ - Real.pi / 4 := by
        dsimp only [u, mabkU]; field_simp [hK_pos.ne']
      have hcos_nonneg : 0 ≤ Real.cos ψ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hψ_half⟩
      -- Show (ψ - π/4) * cos ψ ≤ (π / 8) * sin ψ on [π/4, π/2]
      have hcot_bound : (ψ - Real.pi / 4) * Real.cos ψ ≤ (Real.pi / 8) * Real.sin ψ := by
        by_cases hψ38 : ψ ≤ 3 * Real.pi / 8
        · have hcs : Real.cos ψ ≤ Real.sin ψ := by
            have hdiff : Real.sin ψ - Real.cos ψ = Real.sqrt 2 * Real.sin (ψ - Real.pi / 4) := by
              rw [Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
              have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
              linear_combination (Real.cos ψ - Real.sin ψ) / 2 * hsq
            have hs : 0 ≤ Real.sin (ψ - Real.pi / 4) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
            nlinarith [Real.sqrt_nonneg 2]
          nlinarith
        · push Not at hψ38
          have hcos_le_half_sin : 2 * Real.cos ψ ≤ Real.sin ψ := by
            have h38 : 2 * Real.cos (3 * Real.pi / 8) ≤ Real.sin (3 * Real.pi / 8) := by
              have hc38_pos : 0 ≤ Real.cos (3 * Real.pi / 8) :=
                Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              have hs38_pos : 0 ≤ Real.sin (3 * Real.pi / 8) :=
                Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
              have hcos2 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
                have : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
                rw [this, Real.cos_pi_sub, Real.cos_pi_div_four]
              have hdbl : Real.cos (3 * Real.pi / 4) = 2 * (Real.cos (3 * Real.pi / 8)) ^ 2 - 1 := by
                have : 3 * Real.pi / 4 = 2 * (3 * Real.pi / 8) := by ring
                rw [this, Real.cos_two_mul]
              have hsc := Real.sin_sq_add_cos_sq (3 * Real.pi / 8)
              have hsqrt2 : (6 : ℝ) / 5 < Real.sqrt 2 := by
                have h1 : ((6 : ℝ) / 5) ^ 2 < 2 := by norm_num
                have h2 := Real.sqrt_lt_sqrt (by positivity) h1
                rwa [Real.sqrt_sq (by positivity)] at h2
              have h1 : (Real.cos (3 * Real.pi / 8)) ^ 2 = (2 - Real.sqrt 2) / 4 := by linarith
              have h2 : (Real.sin (3 * Real.pi / 8)) ^ 2 = (2 + Real.sqrt 2) / 4 := by linarith
              have hsq_le : (2 * Real.cos (3 * Real.pi / 8)) ^ 2 ≤ (Real.sin (3 * Real.pi / 8)) ^ 2 := by
                rw [mul_pow, h1, h2]; linarith
              nlinarith
            have hcos_le : Real.cos ψ ≤ Real.cos (3 * Real.pi / 8) :=
              Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) hψ38.le
            have hsin_ge : Real.sin (3 * Real.pi / 8) ≤ Real.sin ψ :=
              Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hψ_half hψ38.le
            linarith
          nlinarith
      have hnum : (126 / 125 : ℝ) * (Real.pi / 8) < 3 / 4 := by linarith [Real.pi_lt_d2]
      have hstep : ((N + 1 : ℕ) : ℝ) * mabkD N u * Real.cos ψ ≤
          (126 / 125 : ℝ) * ((ψ - Real.pi / 4) * Real.cos ψ) := by
        have h1 : ((N + 1 : ℕ) : ℝ) * mabkD N u ≤ (126 / 125 : ℝ) * (ψ - Real.pi / 4) := by
          rw [← hK_u]; nlinarith
        nlinarith
      nlinarith
  · -- Subinterval π / 2 < ψ < π
    push Not at hψ_half
    have hu_pos : 0 < u := by dsimp only [u, mabkU]; exact div_pos (by linarith [Real.pi_pos]) hK_pos
    have hu_hi : u < 3 * Real.pi / (4 * ((N + 1 : ℕ) : ℝ)) := by
      dsimp only [u, mabkU]
      rw [div_lt_div_iff₀ hK_pos (by positivity)]
      nlinarith
    have hu_lt_pi4 : u < Real.pi / 4 := by
      have hK5 : (5 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 5 ≤ N + 1 by omega)
      have h1 : 3 * Real.pi / (4 * ((N + 1 : ℕ) : ℝ)) < Real.pi / 4 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]
      linarith
    have hD'_pos : 0 < mabkD_deriv N u := mabkD_deriv_pos_high N hNeven hN4 hu_pos hu_hi
    have hD_pos : 0 < mabkD N u := mabkD_pos_of_Ioo N (by omega) hu_pos hu_lt_pi4
    have hcos_neg : Real.cos ψ < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt hψ_half (by linarith)
    have hneg : ((N + 1 : ℕ) : ℝ) * mabkD N u * Real.cos ψ < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hK_pos hD_pos) hcos_neg
    linarith [mul_pos hD'_pos hsin_pos]

lemma mabkQ_strictMonoOn (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N) :
    StrictMonoOn (mabkQ N) (Set.Ioo 0 Real.pi) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 Real.pi)
  · intro ψ hψ
    obtain ⟨_, _, hd⟩ := hasDerivAt_mabkQ_pos N hNeven hN hψ.1 hψ.2
    exact hd.continuousAt.continuousWithinAt
  · intro ψ hψ
    rw [interior_Ioo] at hψ
    obtain ⟨d, hdpos, hd⟩ := hasDerivAt_mabkQ_pos N hNeven hN hψ.1 hψ.2
    rwa [hd.deriv]

lemma mabkQ_neg_of_lt_pi_div_four (N : ℕ) (hN : 2 ≤ N) {ψ : ℝ}
    (h0 : 0 < ψ) (hhi : ψ < Real.pi / 4) : mabkQ N ψ < 0 := by
  unfold mabkQ
  have hK_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hK3 : (3 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ N + 1 by omega)
  have hu_neg : mabkU N ψ < 0 := by unfold mabkU; exact div_neg_of_neg_of_pos (by linarith) hK_pos
  have hu_lo : -(Real.pi / 4) < mabkU N ψ := by
    unfold mabkU; rw [lt_div_iff₀ hK_pos]; nlinarith [Real.pi_pos]
  exact div_neg_of_neg_of_pos (mabkD_neg_of_Ioo N hN hu_lo hu_neg)
    (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos]))

lemma mabkQ_pos_of_gt_pi_div_four (N : ℕ) (hN : 2 ≤ N) {ψ : ℝ}
    (hlo : Real.pi / 4 < ψ) (hpi : ψ < Real.pi) : 0 < mabkQ N ψ := by
  unfold mabkQ
  have hK_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hK3 : (3 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ N + 1 by omega)
  have hu_pos : 0 < mabkU N ψ := by unfold mabkU; exact div_pos (by linarith) hK_pos
  have hu_hi : mabkU N ψ < Real.pi / 4 := by
    unfold mabkU; rw [div_lt_iff₀ hK_pos]; nlinarith [Real.pi_pos]
  exact div_pos (mabkD_pos_of_Ioo N hN hu_pos hu_hi)
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hpi)

-- ============================================================================
-- Section 7: Shifted Torus Norm, Boundary Function F, and Strict Concavity
-- ============================================================================

lemma hasDerivAt_shifted_support (N : ℕ) (a ψ : ℝ) :
    HasDerivAt (fun t => mabkH N (mabkU N t) - a * Real.cos t)
      (a * Real.sin ψ - mabkD N (mabkU N ψ)) ψ := by
  have hK_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hu_deriv : HasDerivAt (mabkU N) (1 / ((N + 1 : ℕ) : ℝ)) ψ := by
    unfold mabkU
    exact (((hasDerivAt_id ψ).sub_const (Real.pi / 4)).div_const ((N + 1 : ℕ) : ℝ)).congr_deriv (by ring)
  have hHu : HasDerivAt (fun t => mabkH N (mabkU N t))
      (-((N + 1 : ℕ) : ℝ) * mabkD N (mabkU N ψ) * (1 / ((N + 1 : ℕ) : ℝ))) ψ := by
    simpa [Function.comp_def] using (hasDerivAt_mabkH N (mabkU N ψ)).comp ψ hu_deriv
  have hcos : HasDerivAt (fun t => a * Real.cos t) (a * (-Real.sin ψ)) ψ :=
    (Real.hasDerivAt_cos ψ).const_mul a
  refine (hHu.sub hcos).congr_deriv ?_
  field_simp [hK_pos.ne']; ring

/-- Unimodality of `ψ ↦ h(ψ) - a cos ψ` on `[0, π]` at `a = q(ψ*)`. -/
theorem shifted_support_le (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N)
    {ψstar : ℝ} (h0 : 0 < ψstar) (hpi : ψstar < Real.pi)
    {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψpi : ψ ≤ Real.pi) :
    mabkH N (mabkU N ψ) - mabkQ N ψstar * Real.cos ψ ≤
      mabkH N (mabkU N ψstar) - mabkQ N ψstar * Real.cos ψstar ∧
    (ψ ≠ ψstar →
      mabkH N (mabkU N ψ) - mabkQ N ψstar * Real.cos ψ <
        mabkH N (mabkU N ψstar) - mabkQ N ψstar * Real.cos ψstar) := by
  set a := mabkQ N ψstar
  let g : ℝ → ℝ := fun t => mabkH N (mabkU N t) - a * Real.cos t
  have hcont : Continuous g := by dsimp only [g]; unfold mabkH mabkU; fun_prop
  have hq_mono := mabkQ_strictMonoOn N hNeven hN
  have hinc : StrictMonoOn g (Set.Icc 0 ψstar) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 ψstar) hcont.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_shifted_support N a t).deriv]
    have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2])
    have hq_lt : mabkQ N t < a := hq_mono ⟨ht.1, by linarith [ht.2]⟩ ⟨h0, hpi⟩ ht.2
    have hD_eq : mabkD N (mabkU N t) = mabkQ N t * Real.sin t := by
      unfold mabkQ; field_simp [hsin.ne']
    rw [hD_eq]; nlinarith
  have hdec : StrictAntiOn g (Set.Icc ψstar Real.pi) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ψstar Real.pi) hcont.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_shifted_support N a t).deriv]
    have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) ht.2
    have hq_gt : a < mabkQ N t := hq_mono ⟨h0, hpi⟩ ⟨by linarith [ht.1], ht.2⟩ ht.1
    have hD_eq : mabkD N (mabkU N t) = mabkQ N t * Real.sin t := by
      unfold mabkQ; field_simp [hsin.ne']
    rw [hD_eq]; nlinarith
  rcases lt_trichotomy ψ ψstar with hlt | rfl | hgt
  · have hstrict := hinc ⟨hψ0, hlt.le⟩ ⟨h0.le, le_rfl⟩ hlt
    exact ⟨hstrict.le, fun _ => hstrict⟩
  · exact ⟨le_rfl, fun h => absurd rfl h⟩
  · have hstrict := hdec ⟨le_rfl, hpi.le⟩ ⟨hgt.le, hψpi⟩ hgt
    exact ⟨hstrict.le, fun _ => hstrict⟩

lemma mabkFcurve_sub_a_eq (N : ℕ) {ψstar : ℝ} (h0 : 0 < ψstar) (hpi : ψstar < Real.pi) :
    mabkFcurve N (mabkU N ψstar) - (mabkQ N ψstar : ℂ) =
      Complex.exp (Complex.I * (ψstar : ℂ)) *
        ((mabkH N (mabkU N ψstar) - mabkQ N ψstar * Real.cos ψstar : ℝ) : ℂ) := by
  have hsin_ne : Real.sin ψstar ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi h0 hpi).ne'
  have hv : mabkV N (mabkU N ψstar) = ψstar := by
    unfold mabkV mabkU
    have hK : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hK]; ring
  have hrot := cexp_neg_I_v_mul_mabkFcurve N (mabkU N ψstar)
  rw [hv] at hrot
  have hmul : Complex.exp (-(Complex.I * (ψstar : ℂ))) *
      (mabkFcurve N (mabkU N ψstar) - (mabkQ N ψstar : ℂ)) =
      ((mabkH N (mabkU N ψstar) - mabkQ N ψstar * Real.cos ψstar : ℝ) : ℂ) := by
    rw [mul_sub, hrot]
    have hexp : Complex.exp (-(Complex.I * (ψstar : ℂ))) =
        (Real.cos ψstar : ℂ) - Complex.I * (Real.sin ψstar : ℂ) := by
      rw [show -(Complex.I * (ψstar : ℂ)) = ((-ψstar : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hexp]
    have hqsin : mabkQ N ψstar * Real.sin ψstar = mabkD N (mabkU N ψstar) := by
      unfold mabkQ; field_simp [hsin_ne]
    have hqsinC : (mabkQ N ψstar : ℂ) * (Real.sin ψstar : ℂ) = (mabkD N (mabkU N ψstar) : ℂ) := by
      exact_mod_cast hqsin
    simp only [Complex.ofReal_sub, Complex.ofReal_mul]
    linear_combination Complex.I * hqsinC
  calc
    mabkFcurve N (mabkU N ψstar) - (mabkQ N ψstar : ℂ)
      = Complex.exp (Complex.I * (ψstar : ℂ)) *
          (Complex.exp (-(Complex.I * (ψstar : ℂ))) *
            (mabkFcurve N (mabkU N ψstar) - (mabkQ N ψstar : ℂ))) := by
        rw [← mul_assoc, ← Complex.exp_add]; simp
    _ = Complex.exp (Complex.I * (ψstar : ℂ)) *
          ((mabkH N (mabkU N ψstar) - mabkQ N ψstar * Real.cos ψstar : ℝ) : ℂ) := by
        rw [hmul]

lemma shifted_support_pos (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N)
    {ψstar : ℝ} (h0 : 0 < ψstar) (hpi : ψstar < Real.pi) :
    0 < mabkH N (mabkU N ψstar) - mabkQ N ψstar * Real.cos ψstar := by
  have hle := (shifted_support_le N hNeven hN h0 hpi (show (0 : ℝ) ≤ Real.pi / 2 by positivity)
    (show Real.pi / 2 ≤ Real.pi by linarith [Real.pi_pos])).1
  rw [Real.cos_pi_div_two, mul_zero, sub_zero] at hle
  have hHpos : 0 < mabkH N (mabkU N (Real.pi / 2)) := by
    have hK_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hK3 : (3 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ N + 1 by omega)
    apply mabkH_pos_on_Ioo N
    · unfold mabkU; rw [lt_div_iff₀ hK_pos]; nlinarith [Real.pi_pos]
    · unfold mabkU; rw [div_lt_iff₀ hK_pos]; nlinarith [Real.pi_pos]
  linarith

lemma norm_gamma_sub_a_le (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N)
    {ψstar : ℝ} (h0 : 0 < ψstar) (hpi : ψstar < Real.pi)
    {u : ℝ} (hu : u ∈ Set.Icc (-(Real.pi / 4)) (Real.pi / 4)) :
    ‖mabkFcurve N u - (mabkQ N ψstar : ℂ)‖ ≤
      mabkH N (mabkU N ψstar) - mabkQ N ψstar * Real.cos ψstar ∧
    ‖conj (mabkFcurve N u) - (mabkQ N ψstar : ℂ)‖ ≤
      mabkH N (mabkU N ψstar) - mabkQ N ψstar * Real.cos ψstar := by
  set a := mabkQ N ψstar
  set M := mabkH N (mabkU N ψstar) - a * Real.cos ψstar
  have hM_pos : 0 < M := shifted_support_pos N hNeven hN h0 hpi
  have hbound_any : ∀ g : ℂ,
      (∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
        (Complex.exp (-(Complex.I * (θ : ℂ))) * g).re ≤ mabkH N (mabkU N θ) ∧
        (Complex.exp (-(Complex.I * (θ : ℂ))) * conj g).re ≤ mabkH N (mabkU N θ)) →
      ‖g - (a : ℂ)‖ ≤ M := by
    intro g hg
    set w := g - (a : ℂ)
    by_cases hw0 : w = 0
    · rw [hw0, norm_zero]; exact hM_pos.le
    set θ := Complex.arg w
    have hθ_lo : -Real.pi < θ := Complex.neg_pi_lt_arg w
    have hθ_hi : θ ≤ Real.pi := Complex.arg_le_pi w
    have hw_eq : w = (‖w‖ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
      have h := Complex.norm_mul_exp_arg_mul_I w
      rw [mul_comm (θ : ℂ) Complex.I] at h
      exact h.symm
    have hnorm_re : ‖w‖ = (Complex.exp (-(Complex.I * (θ : ℂ))) * w).re := by
      conv_rhs => rw [hw_eq]
      have h1 : Complex.exp (-(Complex.I * (θ : ℂ))) * ((‖w‖ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
          (‖w‖ : ℂ) := by
        calc
          Complex.exp (-(Complex.I * (θ : ℂ))) * ((‖w‖ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
            = (‖w‖ : ℂ) * (Complex.exp (-(Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * (θ : ℂ))) := by ring
          _ = (‖w‖ : ℂ) := by rw [← Complex.exp_add]; simp
      rw [h1, Complex.ofReal_re]
    have hre_a : ∀ φ : ℝ, (Complex.exp (-(Complex.I * (φ : ℂ))) * (a : ℂ)).re = a * Real.cos φ := by
      intro φ
      rw [show -(Complex.I * (φ : ℂ)) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg]
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero]
      ring
    by_cases hθ0 : 0 ≤ θ
    · rw [hnorm_re]
      dsimp only [w]
      rw [mul_sub, Complex.sub_re, hre_a θ]
      have h1 := (hg θ ⟨hθ0, hθ_hi⟩).1
      have h2 := (shifted_support_le N hNeven hN h0 hpi hθ0 hθ_hi).1
      linarith
    · push Not at hθ0
      have hconj_norm : ‖w‖ = (Complex.exp (-(Complex.I * ((-θ : ℝ) : ℂ))) * (conj g - (a : ℂ))).re := by
        rw [hnorm_re, ← Complex.conj_re]
        dsimp only [w]
        congr 1
        simp only [map_mul, map_sub, Complex.conj_ofReal, ← Complex.exp_conj, map_neg,
          Complex.conj_I]
        congr 2; push_cast; ring
      rw [hconj_norm, mul_sub, Complex.sub_re, hre_a (-θ)]
      have h1 := (hg (-θ) ⟨by linarith, by linarith⟩).2
      have h2 := (shifted_support_le N hNeven hN h0 hpi (ψ := -θ) (by linarith) (by linarith)).1
      linarith
  have hdir : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      (Complex.exp (-(Complex.I * (θ : ℂ))) * mabkFcurve N u).re ≤ mabkH N (mabkU N θ) ∧
      (Complex.exp (-(Complex.I * (θ : ℂ))) * conj (mabkFcurve N u)).re ≤ mabkH N (mabkU N θ) := by
    intro θ hθ
    have h := (directional_support_le N hNeven hN hθ.1 hθ.2).1 u hu
    rw [← projF_conj_eq] at h
    exact h
  refine ⟨hbound_any (mabkFcurve N u) hdir, hbound_any (conj (mabkFcurve N u)) ?_⟩
  intro θ hθ
  have h := hdir θ hθ
  simpa only [Complex.conj_conj] using ⟨h.2, h.1⟩

/-- Exact shifted torus maximum (Proposition 4.2): for every `ψ* ∈ (0, π)`,
`a = q(ψ*)`, and `z = S δ a`, every `w ∈ T^N` satisfies
`‖P(w) - z‖ ≤ S (H(u*) - a cos ψ*)`, with equality at the diagonal angle `α(u*)`. -/
theorem shifted_torus_bound (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N)
    {ψstar : ℝ} (h0 : 0 < ψstar) (hpi : ψstar < Real.pi) :
    (∀ w : Fin N → ℂ, (∀ k, ‖w k‖ = 1) →
      ‖mabkP N w - ((mabkS N * mabkDelta N * mabkQ N ψstar : ℝ) : ℂ)‖ ≤
        mabkS N * (mabkH N (mabkU N ψstar) - mabkQ N ψstar * Real.cos ψstar)) ∧
    ‖mabkP N (fun _ => Complex.exp (Complex.I * (alphaDiag N (mabkU N ψstar) : ℂ))) -
        ((mabkS N * mabkDelta N * mabkQ N ψstar : ℝ) : ℂ)‖ =
      mabkS N * (mabkH N (mabkU N ψstar) - mabkQ N ψstar * Real.cos ψstar) := by
  set a := mabkQ N ψstar
  set z := mabkS N * mabkDelta N * a
  have hSpos : 0 < mabkS N := mabkS_pos N
  have hδ2 : (mabkDelta N) ^ 2 = 1 := mabkDelta_sq N hNeven hN
  have hz_eq : (z : ℂ) = (mabkS N : ℂ) * reflectDelta (mabkDelta N) (a : ℂ) := by
    dsimp only [z]; rw [reflectDelta_ofReal]; push_cast; ring
  constructor
  · intro w hw
    obtain ⟨ζ, hζ_norm, hζ_max⟩ := torus_bound_eq_diag N hNeven hN z
    have h1 : ‖mabkP N w - (z : ℂ)‖ ≤ ‖mabkP N (fun _ => ζ) - (z : ℂ)‖ := hζ_max w hw
    obtain ⟨u, hu, hbranch⟩ := unit_circle_diag_mem_gamma N hNeven hN hζ_norm
    have hdiag_le : ‖mabkP N (fun _ => ζ) - (z : ℂ)‖ ≤
        mabkS N * (mabkH N (mabkU N ψstar) - a * Real.cos ψstar) := by
      have hgam := norm_gamma_sub_a_le N hNeven hN h0 hpi hu
      rcases hbranch with hEq | hEq
      · rw [hEq, hz_eq, ← mul_sub, ← reflectDelta_sub, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hSpos, norm_reflectDelta hδ2]
        exact mul_le_mul_of_nonneg_left hgam.1 hSpos.le
      · rw [hEq, hz_eq, ← mul_sub, ← reflectDelta_sub, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hSpos, norm_reflectDelta hδ2]
        exact mul_le_mul_of_nonneg_left hgam.2 hSpos.le
    exact h1.trans hdiag_le
  · rw [mabkP_alphaDiag N hNeven hN (mabkU N ψstar), hz_eq, ← mul_sub, ← reflectDelta_sub,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hSpos, norm_reflectDelta hδ2,
      mabkFcurve_sub_a_eq N h0 hpi, norm_mul, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (shifted_support_pos N hNeven hN h0 hpi)]

/-- Exact derivative of the boundary function `F` on `(-1, 1)`. -/
theorem hasDerivAt_mabkF (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N)
    {γ : ℝ} (hlo : -1 < γ) (hhi : γ < 1) :
    HasDerivAt (mabkF N) (mabkS N * mabkDelta N * mabkQ N (Real.arccos (mabkDelta N * γ))) γ := by
  have hδ2 : (mabkDelta N) ^ 2 = 1 := mabkDelta_sq N hNeven hN
  have hδγ_lo : -1 < mabkDelta N * γ := by
    rcases mabkDelta_eq_one_or_neg_one N hNeven hN with h | h <;> rw [h] <;> linarith
  have hδγ_hi : mabkDelta N * γ < 1 := by
    rcases mabkDelta_eq_one_or_neg_one N hNeven hN with h | h <;> rw [h] <;> linarith
  have hsq_pos : 0 < 1 - (mabkDelta N * γ) ^ 2 := by nlinarith
  have hsqrt_ne : Real.sqrt (1 - (mabkDelta N * γ) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsq_pos).ne'
  have hK_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hlin : HasDerivAt (fun x => mabkDelta N * x) (mabkDelta N) γ := by
    simpa using (hasDerivAt_id γ).const_mul (mabkDelta N)
  have harccos : HasDerivAt (fun x => Real.arccos (mabkDelta N * x))
      (-(1 / Real.sqrt (1 - (mabkDelta N * γ) ^ 2)) * mabkDelta N) γ := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_arccos (by linarith) (by linarith)).comp γ hlin
  have hu : HasDerivAt (fun x => mabkU N (Real.arccos (mabkDelta N * x)))
      ((-(1 / Real.sqrt (1 - (mabkDelta N * γ) ^ 2)) * mabkDelta N) / ((N + 1 : ℕ) : ℝ)) γ := by
    unfold mabkU
    exact (harccos.sub_const (Real.pi / 4)).div_const ((N + 1 : ℕ) : ℝ)
  have hH : HasDerivAt (fun x => mabkH N (mabkU N (Real.arccos (mabkDelta N * x))))
      (-((N + 1 : ℕ) : ℝ) * mabkD N (mabkU N (Real.arccos (mabkDelta N * γ))) *
        ((-(1 / Real.sqrt (1 - (mabkDelta N * γ) ^ 2)) * mabkDelta N) / ((N + 1 : ℕ) : ℝ))) γ := by
    simpa [Function.comp_def] using
      (hasDerivAt_mabkH N (mabkU N (Real.arccos (mabkDelta N * γ)))).comp γ hu
  unfold mabkF
  refine (hH.const_mul (mabkS N)).congr_deriv ?_
  unfold mabkQ
  rw [Real.sin_arccos]
  field_simp [hK_pos.ne', hsqrt_ne]

lemma mabkF_continuousOn (N : ℕ) : ContinuousOn (mabkF N) (Set.Icc (-1) 1) := by
  unfold mabkF mabkH mabkU
  fun_prop

/-- Strict concavity of `F` on `[-1, 1]` (Theorem 1(c)). -/
theorem mabkF_strictConcaveOn (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N) :
    StrictConcaveOn ℝ (Set.Icc (-1) 1) (mabkF N) := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc (-1) 1) (mabkF_continuousOn N)
  intro x hx y hy hxy
  rw [interior_Icc] at hx hy
  rw [(hasDerivAt_mabkF N hNeven hN hx.1 hx.2).deriv,
    (hasDerivAt_mabkF N hNeven hN hy.1 hy.2).deriv]
  have hSpos : 0 < mabkS N := mabkS_pos N
  have hq_mono := mabkQ_strictMonoOn N hNeven hN
  rcases mabkDelta_eq_one_or_neg_one N hNeven hN with hδ | hδ
  · rw [hδ]; simp only [mul_one, one_mul]
    have hx_mem : Real.arccos x ∈ Set.Ioo 0 Real.pi :=
      ⟨Real.arccos_pos.mpr hx.2, Real.arccos_lt_pi.mpr hx.1⟩
    have hy_mem : Real.arccos y ∈ Set.Ioo 0 Real.pi :=
      ⟨Real.arccos_pos.mpr hy.2, Real.arccos_lt_pi.mpr hy.1⟩
    have harc : Real.arccos y < Real.arccos x :=
      Real.arccos_lt_arccos hx.1.le hxy hy.2.le
    exact mul_lt_mul_of_pos_left (hq_mono hy_mem hx_mem harc) hSpos
  · rw [hδ]; simp only [mul_neg, mul_one, neg_mul, one_mul]
    have hx_mem : Real.arccos (-x) ∈ Set.Ioo 0 Real.pi :=
      ⟨Real.arccos_pos.mpr (by linarith [hx.1]), Real.arccos_lt_pi.mpr (by linarith [hx.2])⟩
    have hy_mem : Real.arccos (-y) ∈ Set.Ioo 0 Real.pi :=
      ⟨Real.arccos_pos.mpr (by linarith [hy.1]), Real.arccos_lt_pi.mpr (by linarith [hy.2])⟩
    have harc : Real.arccos (-x) < Real.arccos (-y) :=
      Real.arccos_lt_arccos (by linarith [hy.2]) (by linarith) (by linarith [hx.1])
    have hq_lt := hq_mono hx_mem hy_mem harc
    nlinarith

lemma mabkF_strictConcaveOn_Ioo (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N) :
    StrictConcaveOn ℝ (Set.Ioo (-1) 1) (mabkF N) :=
  (mabkF_strictConcaveOn N hNeven hN).subset Set.Ioo_subset_Icc_self (convex_Ioo (-1) 1)

lemma mabkF_at_max_parity (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N) :
    mabkF N (mabkDelta N / Real.sqrt 2) = mabkS N := by
  unfold mabkF mabkU mabkH
  have hδ2 : (mabkDelta N) ^ 2 = 1 := mabkDelta_sq N hNeven hN
  have hprod : mabkDelta N * (mabkDelta N / Real.sqrt 2) = Real.sqrt 2 / 2 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h1 : mabkDelta N * (mabkDelta N / Real.sqrt 2) = (mabkDelta N) ^ 2 / Real.sqrt 2 := by ring
    rw [h1, hδ2]
    field_simp [hne]; linarith
  rw [hprod, ← Real.cos_pi_div_four,
    Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  simp [Real.cos_zero, Real.sin_zero, zero_pow (by omega : N + 1 ≠ 0)]

lemma mabkF_le_mabkS (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N) (γ : ℝ) :
    mabkF N γ ≤ mabkS N := by
  unfold mabkF
  have hSpos : 0 < mabkS N := mabkS_pos N
  have hK_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hK3 : (3 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ N + 1 by omega)
  set ψ := Real.arccos (mabkDelta N * γ)
  have hψ0 : 0 ≤ ψ := Real.arccos_nonneg _
  have hψpi : ψ ≤ Real.pi := Real.arccos_le_pi _
  have hu_mem : mabkU N ψ ∈ Set.Icc (-(Real.pi / 4)) (Real.pi / 4) := by
    unfold mabkU; constructor
    · rw [le_div_iff₀ hK_pos]; nlinarith [Real.pi_pos]
    · rw [div_le_iff₀ hK_pos]; nlinarith [Real.pi_pos]
  have hH_le1 : mabkH N (mabkU N ψ) ≤ 1 := by
    have h := (mabkH_same_sign_le N hNeven hN (u₀ := 0) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      hu_mem (by simp) (by simp [abs_nonneg])).1
    have hH0 : mabkH N 0 = 1 := by
      unfold mabkH; rw [Real.cos_zero, Real.sin_zero, one_pow, zero_pow (by omega), mul_zero, add_zero]
    linarith
  nlinarith

/-- Supporting-line duality for the complete parity interval `[-1, 1]` (including
deterministic-parity endpoints `γ = ±1`). -/
theorem parity_boundary_of_supporting_lines (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N)
    {γ s : ℝ} (hlo : -1 ≤ γ) (hhi : γ ≤ 1)
    (hsup : ∀ ψ : ℝ, 0 < ψ → ψ < Real.pi →
      s - (mabkS N * mabkDelta N * mabkQ N ψ) * γ ≤
        mabkS N * (mabkH N (mabkU N ψ) - mabkQ N ψ * Real.cos ψ)) :
    s ≤ mabkF N γ := by
  have hSpos : 0 < mabkS N := mabkS_pos N
  have hδ2 : (mabkDelta N) ^ 2 = 1 := mabkDelta_sq N hNeven hN
  by_cases hint : -1 < γ ∧ γ < 1
  · set ψ := Real.arccos (mabkDelta N * γ)
    have hδγ_lo : -1 < mabkDelta N * γ := by
      rcases mabkDelta_eq_one_or_neg_one N hNeven hN with h | h <;> rw [h] <;> linarith
    have hδγ_hi : mabkDelta N * γ < 1 := by
      rcases mabkDelta_eq_one_or_neg_one N hNeven hN with h | h <;> rw [h] <;> linarith
    have hψ0 : 0 < ψ := Real.arccos_pos.mpr hδγ_hi
    have hψpi : ψ < Real.pi := Real.arccos_lt_pi.mpr hδγ_lo
    have hcos : Real.cos ψ = mabkDelta N * γ := Real.cos_arccos hδγ_lo.le hδγ_hi.le
    have hbound := hsup ψ hψ0 hψpi
    rw [hcos] at hbound
    unfold mabkF
    linarith
  · -- Endpoint γ = ±1, so δ * γ = 1 or δ * γ = -1
    have hδγ_eq : mabkDelta N * γ = 1 ∨ mabkDelta N * γ = -1 := by
      have hγ_end : γ = -1 ∨ γ = 1 := by
        rcases eq_or_lt_of_le hlo with h1 | h1
        · exact Or.inl h1.symm
        · rcases eq_or_lt_of_le hhi with h2 | h2
          · exact Or.inr h2
          · exact absurd ⟨h1, h2⟩ hint
      rcases hγ_end with rfl | rfl <;>
        rcases mabkDelta_eq_one_or_neg_one N hNeven hN with hδ | hδ <;>
        simp [hδ]
    rcases hδγ_eq with h1 | hm1
    · -- δ * γ = 1: let ψ ↓ 0 where q(ψ) < 0 and 1 - cos ψ > 0
      unfold mabkF; rw [h1, Real.arccos_one]
      by_contra hgt; push Not at hgt
      have hcont : ContinuousAt (fun t => mabkS N * mabkH N (mabkU N t)) 0 := by
        unfold mabkH mabkU; fun_prop
      obtain ⟨ε, hεpos, hε⟩ := Metric.continuousAt_iff.mp hcont
        ((s - mabkS N * mabkH N (mabkU N 0)) / 2) (by linarith)
      set ψ := min (ε / 2) (Real.pi / 8)
      have hψ0 : 0 < ψ := lt_min (by positivity) (by positivity)
      have hψ4 : ψ < Real.pi / 4 := by linarith [min_le_right (ε / 2) (Real.pi / 8), Real.pi_pos]
      have hψpi : ψ < Real.pi := by linarith [Real.pi_pos]
      have hq_neg : mabkQ N ψ < 0 := mabkQ_neg_of_lt_pi_div_four N hN hψ0 hψ4
      have hcos_le1 : Real.cos ψ ≤ 1 := Real.cos_le_one ψ
      have hbound := hsup ψ hψ0 hψpi
      have hmul : (mabkS N * mabkDelta N * mabkQ N ψ) * γ = mabkS N * mabkQ N ψ := by
        calc
          (mabkS N * mabkDelta N * mabkQ N ψ) * γ
            = mabkS N * mabkQ N ψ * (mabkDelta N * γ) := by ring
          _ = mabkS N * mabkQ N ψ := by rw [h1, mul_one]
      rw [hmul] at hbound
      have hprod : mabkS N * mabkQ N ψ * (1 - Real.cos ψ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_neg_of_pos_of_neg hSpos hq_neg).le (by linarith)
      have hs_le : s ≤ mabkS N * mabkH N (mabkU N ψ) := by linarith
      have hdist : dist ψ 0 < ε := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hψ0]; linarith [min_le_left (ε / 2) (Real.pi / 8)]
      have hclose := hε hdist
      rw [Real.dist_eq] at hclose
      linarith [(abs_lt.mp hclose).2]
    · -- δ * γ = -1: let ψ ↑ π where q(ψ) > 0 and -1 - cos ψ < 0
      unfold mabkF; rw [hm1, Real.arccos_neg_one]
      by_contra hgt; push Not at hgt
      have hcont : ContinuousAt (fun t => mabkS N * mabkH N (mabkU N t)) Real.pi := by
        unfold mabkH mabkU; fun_prop
      obtain ⟨ε, hεpos, hε⟩ := Metric.continuousAt_iff.mp hcont
        ((s - mabkS N * mabkH N (mabkU N Real.pi)) / 2) (by linarith)
      set ψ := Real.pi - min (ε / 2) (Real.pi / 4)
      have hmin_pos : 0 < min (ε / 2) (Real.pi / 4) := lt_min (by positivity) (by positivity)
      have hψ4 : Real.pi / 4 < ψ := by
        dsimp only [ψ]; linarith [min_le_right (ε / 2) (Real.pi / 4), Real.pi_pos]
      have hψ0 : 0 < ψ := by linarith [Real.pi_pos]
      have hψpi : ψ < Real.pi := by dsimp only [ψ]; linarith
      have hq_pos : 0 < mabkQ N ψ := mabkQ_pos_of_gt_pi_div_four N hN hψ4 hψpi
      have hcos_ge : -1 ≤ Real.cos ψ := Real.neg_one_le_cos ψ
      have hbound := hsup ψ hψ0 hψpi
      have hmul : (mabkS N * mabkDelta N * mabkQ N ψ) * γ = -(mabkS N * mabkQ N ψ) := by
        calc
          (mabkS N * mabkDelta N * mabkQ N ψ) * γ
            = mabkS N * mabkQ N ψ * (mabkDelta N * γ) := by ring
          _ = -(mabkS N * mabkQ N ψ) := by rw [hm1]; ring
      rw [hmul] at hbound
      have hprod : 0 ≤ mabkS N * mabkQ N ψ * (1 + Real.cos ψ) :=
        mul_nonneg (mul_pos hSpos hq_pos).le (by linarith)
      have hs_le : s ≤ mabkS N * mabkH N (mabkU N ψ) := by linarith
      have hdist : dist ψ Real.pi < ε := by
        rw [Real.dist_eq, show ψ - Real.pi = -min (ε / 2) (Real.pi / 4) by dsimp only [ψ]; ring,
          abs_neg, abs_of_pos hmin_pos]
        linarith [min_le_left (ε / 2) (Real.pi / 4)]
      have hclose := hε hdist
      rw [Real.dist_eq] at hclose
      linarith [(abs_lt.mp hclose).2]

-- ============================================================================
-- Section 8: Wooltorton-Brown-Colbeck Parametrization & Entropy Chain Rule
-- ============================================================================

/-- Numerator `t_N` in Wooltorton-Brown-Colbeck Eq. (25)-(26). -/
noncomputable def wbcT (N : ℕ) : ℝ :=
  if N % 8 = 2 then (N : ℝ) / 4 + 1 / 2
  else if N % 8 = 4 then (N : ℝ) / 4
  else if N % 8 = 6 then 3 * (N : ℝ) / 4 + 1 / 2
  else 3 * (N : ℝ) / 4 + 1

/-- Threshold angle `θ_N^* = 2 π t_N / (N + 1)` of Wooltorton-Brown-Colbeck. -/
noncomputable def wbcThetaStar (N : ℕ) : ℝ :=
  2 * Real.pi * wbcT N / ((N + 1 : ℕ) : ℝ)

/-- Endpoint parameter `φ_N^* = -δ π / (4 N)` of Wooltorton-Brown-Colbeck. -/
noncomputable def wbcPhiStar (N : ℕ) : ℝ :=
  -mabkDelta N * Real.pi / (4 * (N : ℝ))

/-- Closed parameter segment `I_N` connecting `0` to `φ_N^*`. -/
def wbcSegment (N : ℕ) : Set ℝ := Set.uIcc 0 (wbcPhiStar N)

/-- Second-setting angle `θ(φ) = θ_N^* + ((N - 1)/(N + 1)) φ` of WBC25 Eq. (31). -/
noncomputable def wbcTheta (N : ℕ) (φ : ℝ) : ℝ :=
  wbcThetaStar N + ((N : ℝ) - 1) / ((N : ℝ) + 1) * φ

/-- MABK score `s_N(φ)` of the Wooltorton-Brown-Colbeck Eq. (31) GHZ strategy. -/
noncomputable def wbcScore (N : ℕ) (φ : ℝ) : ℝ :=
  (Complex.exp (-(Complex.I * ((Real.pi / 2 + (N : ℝ) * φ : ℝ) : ℂ))) *
    mabkP N (fun _ => Complex.exp (Complex.I * ((wbcTheta N φ + φ : ℝ) : ℂ)))).re

/-- Uniform-output threshold `m_N^* = s_N(0)` of Conjecture 1. -/
noncomputable def mStar (N : ℕ) : ℝ := wbcScore N 0

lemma wbcThetaStar_eq_alphaDiag (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N) :
    wbcThetaStar N = alphaDiag N (Real.pi / (4 * ((N + 1 : ℕ) : ℝ))) := by
  have hK : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rcases mabkBeta_mod8_cases N hNeven hN with
    ⟨hmod, _, _, _, _⟩ | ⟨hmod, _, _, _, _⟩ | ⟨hmod, _, _, _, _⟩ | ⟨hmod, _, _, _, _⟩ <;>
  · unfold wbcThetaStar wbcT alphaDiag
    simp only [hmod]
    norm_num
    field_simp [hK]
    ring

lemma sin_two_wbcThetaStar_sign (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N) :
    (-mabkDelta N) * Real.sin (2 * wbcThetaStar N) > 0 := by
  rw [wbcThetaStar_eq_alphaDiag N hNeven hN]
  have hK_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hK3 : (3 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ N + 1 by omega)
  set a := Real.pi / ((N + 1 : ℕ) : ℝ)
  have ha0 : 0 < a := by dsimp only [a]; positivity
  have hapi : a < Real.pi := by dsimp only [a]; rw [div_lt_iff₀ hK_pos]; nlinarith [Real.pi_pos]
  have hsin_a : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 hapi
  rcases mabkBeta_mod8_cases N hNeven hN with
    ⟨hmod, _, _, _, hδ⟩ | ⟨hmod, _, _, _, hδ⟩ | ⟨hmod, _, _, _, hδ⟩ | ⟨hmod, _, _, _, hδ⟩
  · have hα : 2 * alphaDiag N (Real.pi / (4 * ((N + 1 : ℕ) : ℝ))) = Real.pi + a := by
      unfold alphaDiag; simp only [hmod, ↓reduceIte]; dsimp only [a]; field_simp [hK_pos.ne']; push_cast; ring
    rw [hα, hδ, add_comm Real.pi a, Real.sin_add_pi]; linarith
  · have hα : 2 * alphaDiag N (Real.pi / (4 * ((N + 1 : ℕ) : ℝ))) = Real.pi - a := by
      unfold alphaDiag; simp only [hmod]; norm_num; dsimp only [a]; field_simp [hK_pos.ne']; push_cast; ring
    rw [hα, hδ, Real.sin_pi_sub]; linarith
  · have hα : 2 * alphaDiag N (Real.pi / (4 * ((N + 1 : ℕ) : ℝ))) = 2 * Real.pi + (Real.pi - a) := by
      unfold alphaDiag; simp only [hmod]; norm_num; dsimp only [a]; field_simp [hK_pos.ne']; push_cast; ring
    rw [hα, hδ, add_comm (2 * Real.pi), Real.sin_add_two_pi, Real.sin_pi_sub]; linarith
  · have hα : 2 * alphaDiag N (Real.pi / (4 * ((N + 1 : ℕ) : ℝ))) = 2 * Real.pi + (Real.pi + a) := by
      unfold alphaDiag; simp only [hmod]; norm_num; dsimp only [a]; field_simp [hK_pos.ne']; push_cast; ring
    rw [hα, hδ, add_comm (2 * Real.pi), Real.sin_add_two_pi, add_comm Real.pi a, Real.sin_add_pi]; linarith

lemma wbcSegment_iff (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N) (φ : ℝ) :
    φ ∈ wbcSegment N ↔
      (-mabkDelta N) * φ = |φ| ∧ |φ| ≤ Real.pi / (4 * (N : ℝ)) := by
  unfold wbcSegment wbcPhiStar
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rcases mabkDelta_eq_one_or_neg_one N hNeven hN with hδ | hδ
  · rw [hδ]
    simp only [neg_mul, one_mul, neg_div]
    have hle : -(Real.pi / (4 * (N : ℝ))) ≤ 0 := by
      have : 0 < Real.pi / (4 * (N : ℝ)) := by positivity
      linarith
    rw [Set.uIcc_of_ge hle, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      rw [abs_of_nonpos h2]
      exact ⟨by ring, by linarith⟩
    · rintro ⟨h1, h2⟩
      have hφ0 : φ ≤ 0 := by linarith [abs_nonneg φ]
      rw [abs_of_nonpos hφ0] at h2
      exact ⟨by linarith, hφ0⟩
  · rw [hδ]
    simp only [neg_neg, one_mul]
    have hge : 0 ≤ Real.pi / (4 * (N : ℝ)) := by positivity
    rw [Set.uIcc_of_le hge, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      rw [abs_of_nonneg h1]
      exact ⟨by ring, by linarith⟩
    · rintro ⟨h1, h2⟩
      have hφ0 : 0 ≤ φ := by linarith [abs_nonneg φ]
      rw [abs_of_nonneg hφ0] at h2
      exact ⟨hφ0, by linarith⟩

/-- Exact closed form of the Wooltorton-Brown-Colbeck score `s_N(φ)` on `I_N`. -/
theorem wbcScore_eq_mabkH (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N)
    {φ : ℝ} (hφ : φ ∈ wbcSegment N) :
    wbcScore N φ =
      mabkS N * mabkH N (Real.pi / (4 * ((N + 1 : ℕ) : ℝ)) - (N : ℝ) * |φ| / ((N + 1 : ℕ) : ℝ)) ∧
    wbcScore N φ = mabkF N (-Real.sin ((N : ℝ) * φ)) := by
  obtain ⟨hsign, habs⟩ := (wbcSegment_iff N hNeven hN φ).mp hφ
  have hK_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hδ2 : (mabkDelta N) ^ 2 = 1 := mabkDelta_sq N hNeven hN
  set ω := (N : ℝ) * |φ|
  set t := Real.pi / (4 * ((N + 1 : ℕ) : ℝ)) - ω / ((N + 1 : ℕ) : ℝ)
  set ψ := Real.pi / 2 - ω
  have hω0 : 0 ≤ ω := by dsimp only [ω]; positivity
  have hω_le : ω ≤ Real.pi / 4 := by
    dsimp only [ω]
    have h1 := mul_le_mul_of_nonneg_left habs hN_pos.le
    have hEq : (N : ℝ) * (Real.pi / (4 * (N : ℝ))) = Real.pi / 4 := by field_simp [hN_pos.ne']
    linarith
  have hφ_eq : φ = -mabkDelta N * |φ| := by
    have h1 := congrArg (mabkDelta N * ·) hsign
    have h2 : mabkDelta N * (-mabkDelta N * φ) = -(mabkDelta N) ^ 2 * φ := by ring
    rw [h2, hδ2] at h1; linarith
  have hα_eq : wbcTheta N φ + φ = alphaDiag N t := by
    unfold wbcTheta
    rw [wbcThetaStar_eq_alphaDiag N hNeven hN]
    have hadd : ((N : ℝ) - 1) / ((N : ℝ) + 1) * φ + φ = 2 * (N : ℝ) / ((N + 1 : ℕ) : ℝ) * φ := by
      have hK : ((N : ℝ) + 1) ≠ 0 := by positivity
      push_cast; field_simp [hK]; ring
    rw [add_assoc, hadd, hφ_eq]
    rcases mabkBeta_mod8_cases N hNeven hN with
      ⟨hmod, _, _, _, hδ⟩ | ⟨hmod, _, _, _, hδ⟩ | ⟨hmod, _, _, _, hδ⟩ | ⟨hmod, _, _, _, hδ⟩ <;>
    · unfold alphaDiag
      simp only [hmod, hδ]
      norm_num
      dsimp only [t, ω]
      field_simp [hK_pos.ne']
      push_cast; ring
  have hψ_u : mabkU N ψ = t := by
    unfold mabkU; dsimp only [ψ, t]; field_simp [hK_pos.ne']; ring
  have hsin_eq : -Real.sin ((N : ℝ) * φ) = mabkDelta N * Real.cos ψ := by
    have harg : (N : ℝ) * φ = -mabkDelta N * ω := by rw [hφ_eq]; dsimp only [ω]; ring
    rw [harg, show Real.cos ψ = Real.sin ω from by dsimp only [ψ]; exact Real.cos_pi_div_two_sub ω]
    rcases mabkDelta_eq_one_or_neg_one N hNeven hN with hδ | hδ
    · rw [hδ]; simp [Real.sin_neg]
    · rw [hδ]; simp
  have hexp_chi : Complex.exp (Complex.I * ((Real.pi / 2 + (N : ℝ) * φ : ℝ) : ℂ)) =
      reflectDelta (mabkDelta N) (Complex.exp (Complex.I * (ψ : ℂ))) := by
    apply Complex.ext
    · simp only [reflectDelta, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
      rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp only [zero_mul, one_mul, zero_sub]; exact hsin_eq
    · simp only [reflectDelta, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, mul_zero, mul_one, add_zero, zero_add]
      rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two, show Real.sin ψ = Real.cos ω from by
        dsimp only [ψ]; exact Real.sin_pi_div_two_sub ω]
      simp only [one_mul, zero_mul, add_zero]
      have harg : (N : ℝ) * φ = -mabkDelta N * ω := by rw [hφ_eq]; dsimp only [ω]; ring
      rw [harg]
      rcases mabkDelta_eq_one_or_neg_one N hNeven hN with hδ | hδ
      · rw [hδ]; simp [Real.cos_neg]
      · rw [hδ]; simp
  have hscore_eq : wbcScore N φ = mabkS N * mabkH N t := by
    unfold wbcScore
    rw [hα_eq, mabkP_alphaDiag N hNeven hN t, ← conj_cexp_I_mul_ofReal, hexp_chi]
    have hmul_S : conj (reflectDelta (mabkDelta N) (Complex.exp (Complex.I * (ψ : ℂ)))) *
        ((mabkS N : ℂ) * reflectDelta (mabkDelta N) (mabkFcurve N t)) =
        (mabkS N : ℂ) * (conj (reflectDelta (mabkDelta N) (Complex.exp (Complex.I * (ψ : ℂ)))) *
          reflectDelta (mabkDelta N) (mabkFcurve N t)) := by ring
    rw [hmul_S, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      re_conj_mul_reflectDelta hδ2, conj_cexp_I_mul_ofReal]
    have hproj : (Complex.exp (-(Complex.I * (ψ : ℂ))) * mabkFcurve N t).re = mabkH N t := by
      rw [← hψ_u]; exact projF_at_u0 N ψ
    rw [hproj]
  refine ⟨hscore_eq, ?_⟩
  rw [hscore_eq]
  unfold mabkF
  rw [hsin_eq]
  have hδprod : mabkDelta N * (mabkDelta N * Real.cos ψ) = Real.cos ψ := by
    have : mabkDelta N * (mabkDelta N * Real.cos ψ) = (mabkDelta N) ^ 2 * Real.cos ψ := by ring
    rw [this, hδ2, one_mul]
  rw [hδprod, Real.arccos_cos (by dsimp only [ψ]; linarith) (by dsimp only [ψ]; linarith [Real.pi_pos]),
    hψ_u]

theorem mStar_eq_F_zero (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N) :
    mStar N = mabkF N 0 ∧
    mStar N = mabkS N * mabkH N (Real.pi / (4 * ((N + 1 : ℕ) : ℝ))) := by
  have h0mem : (0 : ℝ) ∈ wbcSegment N := Set.left_mem_uIcc
  have h := wbcScore_eq_mabkH N hNeven hN h0mem
  unfold mStar
  simp only [abs_zero, mul_zero, zero_div, sub_zero, Real.sin_zero, neg_zero] at h
  exact ⟨h.2, h.1⟩

lemma one_lt_mStar (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N) : 1 < mStar N := by
  rw [(mStar_eq_F_zero N hNeven hN).2]
  have hSpos : 0 < mabkS N := mabkS_pos N
  by_cases hN2 : N = 2
  · subst hN2
    have hS2 : mabkS 2 = Real.sqrt 2 := by
      rw [mabkS_eq_pow_mul_sqrt_two 2 ⟨1, rfl⟩ le_rfl]; norm_num
    have hη2 : mabkEta 2 = 1 := by unfold mabkEta; norm_num
    have harg : Real.pi / (4 * ((2 + 1 : ℕ) : ℝ)) = Real.pi / 12 := by push_cast; ring
    rw [hS2, harg]
    unfold mabkH; rw [hη2, one_mul]
    have hcpos : 0 < Real.cos (Real.pi / 12) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hspos : 0 < Real.sin (Real.pi / 12) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hsin2 : Real.sin (Real.pi / 6) = 2 * Real.sin (Real.pi / 12) * Real.cos (Real.pi / 12) := by
      have : Real.pi / 6 = 2 * (Real.pi / 12) := by ring
      rw [this, Real.sin_two_mul]
    have hsc_prod : Real.sin (Real.pi / 12) * Real.cos (Real.pi / 12) = 1 / 4 := by
      rw [Real.sin_pi_div_six] at hsin2; linarith
    have hsum_sq : (Real.cos (Real.pi / 12) + Real.sin (Real.pi / 12)) ^ 2 = 3 / 2 := by
      have hsc := Real.sin_sq_add_cos_sq (Real.pi / 12)
      nlinarith
    have hsum : Real.cos (Real.pi / 12) + Real.sin (Real.pi / 12) = Real.sqrt (3 / 2) := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ Real.cos (Real.pi / 12) + Real.sin (Real.pi / 12)),
        hsum_sq]
    have hcube : (Real.cos (Real.pi / 12)) ^ 3 + (Real.sin (Real.pi / 12)) ^ 3 =
        (Real.cos (Real.pi / 12) + Real.sin (Real.pi / 12)) *
          (1 - Real.sin (Real.pi / 12) * Real.cos (Real.pi / 12)) := by
      have hsc := Real.sin_sq_add_cos_sq (Real.pi / 12)
      nlinarith
    have h21 : (2 + 1 : ℕ) = 3 := rfl
    rw [h21, hcube, hsum, hsc_prod]
    have hmul_sqrt : Real.sqrt 2 * Real.sqrt (3 / 2) = Real.sqrt 3 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have hval : Real.sqrt 2 * (Real.sqrt (3 / 2) * (1 - 1 / 4)) = 3 * Real.sqrt 3 / 4 := by
      calc
        Real.sqrt 2 * (Real.sqrt (3 / 2) * (1 - 1 / 4))
          = (Real.sqrt 2 * Real.sqrt (3 / 2)) * (3 / 4) := by ring
        _ = Real.sqrt 3 * (3 / 4) := by rw [hmul_sqrt]
        _ = 3 * Real.sqrt 3 / 4 := by ring
    rw [hval]
    have hsq : (4 : ℝ) ^ 2 < (3 * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  · have hN4 : 4 ≤ N := by rcases hNeven with ⟨m, rfl⟩; omega
    have hS_ge : 2 * Real.sqrt 2 ≤ mabkS N := by
      rw [mabkS_eq_pow_mul_sqrt_two N hNeven hN]
      have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (N / 2 - 1) := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ (N / 2 - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith [Real.sqrt_nonneg 2]
    have hH_gt : (13 : ℝ) / 32 < mabkH N (Real.pi / (4 * ((N + 1 : ℕ) : ℝ))) := by
      have hK_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have hK5 : (5 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 5 ≤ N + 1 by omega)
      set b := Real.pi / (4 * ((N + 1 : ℕ) : ℝ))
      have hb0 : 0 < b := by dsimp only [b]; positivity
      have hb_half : b < 1 / 2 := by
        have h1 : b ≤ Real.pi / 20 := by
          dsimp only [b]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]
        linarith [Real.pi_lt_four]
      have hcos : 1 - ((N + 1 : ℕ) : ℝ) * (b ^ 2 / 2) ≤ (Real.cos b) ^ (N + 1) := by
        have hb2 : b ^ 2 < 1 / 4 := by nlinarith
        calc
          1 - ((N + 1 : ℕ) : ℝ) * (b ^ 2 / 2) ≤ (1 - b ^ 2 / 2) ^ (N + 1) :=
            bernoulli_sub (N + 1) (by linarith)
          _ ≤ (Real.cos b) ^ (N + 1) :=
            pow_le_pow_left₀ (by linarith) Real.one_sub_sq_div_two_le_cos (N + 1)
      have hKb : ((N + 1 : ℕ) : ℝ) * (b ^ 2 / 2) < 1 / 16 := by
        have hEq : ((N + 1 : ℕ) : ℝ) * (b ^ 2 / 2) = Real.pi ^ 2 / (32 * ((N + 1 : ℕ) : ℝ)) := by
          dsimp only [b]; field_simp [hK_pos.ne']; ring
        rw [hEq, div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [pi_sq_lt_ten]
      have hsin : |mabkEta N * (Real.sin b) ^ (N + 1)| < 1 / 32 := by
        rw [abs_mul, abs_mabkEta, one_mul, abs_pow]
        calc
          |Real.sin b| ^ (N + 1) ≤ |b| ^ (N + 1) :=
            pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs (N + 1)
          _ = b ^ (N + 1) := by rw [abs_of_pos hb0]
          _ < (1 / 2 : ℝ) ^ (N + 1) := pow_lt_pow_left₀ hb_half hb0.le (by omega)
          _ ≤ (1 / 2 : ℝ) ^ 5 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = 1 / 32 := by norm_num
      unfold mabkH
      linarith [neg_le_abs (mabkEta N * (Real.sin b) ^ (N + 1))]
    have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
      have := Real.sqrt_lt_sqrt (by norm_num) (show (1 : ℝ) ^ 2 < 2 by norm_num)
      rwa [Real.sqrt_sq (by norm_num)] at this
    have hprod : 1 < (2 * Real.sqrt 2) * (13 / 32) := by
      have hsq : (1 : ℝ) ^ 2 < ((2 * Real.sqrt 2) * (13 / 32)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    nlinarith

lemma mStar_lt_mabkS (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N) : mStar N < mabkS N := by
  rw [(mStar_eq_F_zero N hNeven hN).2]
  have hSpos : 0 < mabkS N := mabkS_pos N
  have hK_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  set b := Real.pi / (4 * ((N + 1 : ℕ) : ℝ))
  have hb0 : 0 < b := by dsimp only [b]; positivity
  have hb_le : b ≤ Real.pi / 4 := by
    dsimp only [b]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (3 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ N + 1 by omega)
    nlinarith [Real.pi_pos]
  have hlt := (mabkH_same_sign_le N hNeven hN (u₀ := 0) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], hb_le⟩ (by simp) (by simp [abs_nonneg])).2 (by simp [abs_of_pos hb0, hb0])
  have hH0 : mabkH N 0 = 1 := by
    unfold mabkH; rw [Real.cos_zero, Real.sin_zero, one_pow, zero_pow (by omega), mul_zero, add_zero]
  rw [hH0] at hlt
  nlinarith

lemma mabkH_strictAnti_on_Icc (N : ℕ) (hN : 2 ≤ N) :
    StrictAntiOn (mabkH N) (Set.Icc 0 (Real.pi / 4)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 (Real.pi / 4))
  · unfold mabkH; fun_prop
  · intro u hu
    rw [interior_Icc] at hu
    rw [(hasDerivAt_mabkH N u).deriv]
    have hK_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hD_pos : 0 < mabkD N u := mabkD_pos_of_Ioo N hN hu.1 hu.2
    nlinarith

/-- Existence and uniqueness of `φ_s ∈ I_N` with `s_N(φ_s) = s` for every `s ∈ [m_N^*, S]`. -/
theorem existsUnique_wbcPhi (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N)
    {s : ℝ} (hlo : mStar N ≤ s) (hhi : s ≤ mabkS N) :
    ∃! φ, φ ∈ wbcSegment N ∧ wbcScore N φ = s := by
  have hSpos : 0 < mabkS N := mabkS_pos N
  have hK_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hK3 : (3 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ N + 1 by omega)
  have hH_anti := mabkH_strictAnti_on_Icc N hN
  set b := Real.pi / (4 * ((N + 1 : ℕ) : ℝ))
  have hb0 : 0 < b := by dsimp only [b]; positivity
  have hb_le : b ≤ Real.pi / 4 := by
    dsimp only [b]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]
  -- Existence by IVT on t ↦ S * H(t) over [0, b]
  have hcont : ContinuousOn (fun t => mabkS N * mabkH N t) (Set.Icc 0 b) := by
    unfold mabkH; fun_prop
  have hH0 : mabkS N * mabkH N 0 = mabkS N := by
    unfold mabkH; rw [Real.cos_zero, Real.sin_zero, one_pow, zero_pow (by omega), mul_zero, add_zero, mul_one]
  have hHb : mabkS N * mabkH N b = mStar N := (mStar_eq_F_zero N hNeven hN).2.symm
  have hs_mem : s ∈ Set.Icc (mabkS N * mabkH N b) (mabkS N * mabkH N 0) := by
    rw [hHb, hH0]; exact ⟨hlo, hhi⟩
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc' hb0.le hcont hs_mem
  set ω := ((N + 1 : ℕ) : ℝ) * (b - t)
  set φ := -mabkDelta N * (ω / (N : ℝ))
  have hω0 : 0 ≤ ω := mul_nonneg hK_pos.le (by linarith [ht_mem.2])
  have hω_le : ω ≤ Real.pi / 4 := by
    dsimp only [ω, b]
    have h1 : ((N + 1 : ℕ) : ℝ) * (Real.pi / (4 * ((N + 1 : ℕ) : ℝ)) - t) ≤
        ((N + 1 : ℕ) : ℝ) * (Real.pi / (4 * ((N + 1 : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith [ht_mem.1]) hK_pos.le
    have h2 : ((N + 1 : ℕ) : ℝ) * (Real.pi / (4 * ((N + 1 : ℕ) : ℝ))) = Real.pi / 4 := by
      field_simp [hK_pos.ne']
    linarith
  have habs_φ : |φ| = ω / (N : ℝ) := by
    dsimp only [φ]
    rw [abs_mul, abs_neg, abs_mabkDelta N hNeven hN, one_mul, abs_of_nonneg (div_nonneg hω0 hN_pos.le)]
  have hφ_mem : φ ∈ wbcSegment N := by
    rw [wbcSegment_iff N hNeven hN]
    refine ⟨?_, ?_⟩
    · rw [habs_φ]; dsimp only [φ]
      have hδ2 := mabkDelta_sq N hNeven hN
      have : -mabkDelta N * (-mabkDelta N * (ω / (N : ℝ))) = (mabkDelta N) ^ 2 * (ω / (N : ℝ)) := by ring
      rw [this, hδ2, one_mul]
    · rw [habs_φ]
      have hdiv : ω / (N : ℝ) ≤ (Real.pi / 4) / (N : ℝ) := div_le_div_of_nonneg_right hω_le hN_pos.le
      have hEq : (Real.pi / 4) / (N : ℝ) = Real.pi / (4 * (N : ℝ)) := by ring
      linarith
  have hφ_score : wbcScore N φ = s := by
    rw [(wbcScore_eq_mabkH N hNeven hN hφ_mem).1, habs_φ]
    have ht' : Real.pi / (4 * ((N + 1 : ℕ) : ℝ)) - (N : ℝ) * (ω / (N : ℝ)) / ((N + 1 : ℕ) : ℝ) = t := by
      dsimp only [ω, b]; field_simp [hN_pos.ne', hK_pos.ne']; ring
    dsimp only at ht_eq
    rw [ht', ht_eq]
  refine ⟨φ, ⟨hφ_mem, hφ_score⟩, ?_⟩
  -- Uniqueness via strict monotonicity of |φ'| ↦ wbcScore N φ'
  rintro φ' ⟨hφ'_mem, hφ'_score⟩
  obtain ⟨hs1, ha1⟩ := (wbcSegment_iff N hNeven hN φ).mp hφ_mem
  obtain ⟨hs2, ha2⟩ := (wbcSegment_iff N hNeven hN φ').mp hφ'_mem
  have hsc1 := (wbcScore_eq_mabkH N hNeven hN hφ_mem).1
  have hsc2 := (wbcScore_eq_mabkH N hNeven hN hφ'_mem).1
  set t1 := Real.pi / (4 * ((N + 1 : ℕ) : ℝ)) - (N : ℝ) * |φ| / ((N + 1 : ℕ) : ℝ)
  set t2 := Real.pi / (4 * ((N + 1 : ℕ) : ℝ)) - (N : ℝ) * |φ'| / ((N + 1 : ℕ) : ℝ)
  have ht1_mem : t1 ∈ Set.Icc 0 (Real.pi / 4) := by
    dsimp only [t1]; constructor
    · have h1 : (N : ℝ) * |φ| ≤ Real.pi / 4 := by
        have := mul_le_mul_of_nonneg_left ha1 hN_pos.le
        have hEq : (N : ℝ) * (Real.pi / (4 * (N : ℝ))) = Real.pi / 4 := by field_simp [hN_pos.ne']
        linarith
      have h2 : (N : ℝ) * |φ| / ((N + 1 : ℕ) : ℝ) ≤ Real.pi / (4 * ((N + 1 : ℕ) : ℝ)) := by
        rw [div_le_div_iff₀ hK_pos (by positivity)]; nlinarith
      linarith
    · have : 0 ≤ (N : ℝ) * |φ| / ((N + 1 : ℕ) : ℝ) := by positivity
      linarith
  have ht2_mem : t2 ∈ Set.Icc 0 (Real.pi / 4) := by
    dsimp only [t2]; constructor
    · have h1 : (N : ℝ) * |φ'| ≤ Real.pi / 4 := by
        have := mul_le_mul_of_nonneg_left ha2 hN_pos.le
        have hEq : (N : ℝ) * (Real.pi / (4 * (N : ℝ))) = Real.pi / 4 := by field_simp [hN_pos.ne']
        linarith
      have h2 : (N : ℝ) * |φ'| / ((N + 1 : ℕ) : ℝ) ≤ Real.pi / (4 * ((N + 1 : ℕ) : ℝ)) := by
        rw [div_le_div_iff₀ hK_pos (by positivity)]; nlinarith
      linarith
    · have : 0 ≤ (N : ℝ) * |φ'| / ((N + 1 : ℕ) : ℝ) := by positivity
      linarith
  have hH_eq : mabkH N t1 = mabkH N t2 :=
    mul_left_cancel₀ hSpos.ne' (by linarith)
  have ht_eq' : t1 = t2 := hH_anti.injOn ht1_mem ht2_mem hH_eq
  have habs_eq : |φ'| = |φ| := by
    dsimp only [t1, t2] at ht_eq'
    have h1 : (N : ℝ) * |φ| / ((N + 1 : ℕ) : ℝ) = (N : ℝ) * |φ'| / ((N + 1 : ℕ) : ℝ) := by linarith
    have h2 : |φ| = |φ'| := by
      field_simp [hK_pos.ne', hN_pos.ne'] at h1; exact h1
    exact h2.symm
  have hmul_eq : (-mabkDelta N) * φ' = (-mabkDelta N) * φ := by rw [hs2, hs1, habs_eq]
  have hne_d : -mabkDelta N ≠ 0 := by
    rcases mabkDelta_eq_one_or_neg_one N hNeven hN with h | h <;> rw [h] <;> norm_num
  exact mul_left_cancel₀ hne_d hmul_eq

/-- For any score `s ∈ (m_N^*, S]`, any point `(γ, s)` on or below `F` must have
signed parity `δ γ ≥ |sin(N φ_s)|`. -/
theorem parity_lb_of_score_gt_mStar (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N)
    {γ s φ_s : ℝ} (hlo : -1 ≤ γ) (hhi : γ ≤ 1) (hF : s ≤ mabkF N γ)
    (_hs_gt : mStar N < s) (hφ_mem : φ_s ∈ wbcSegment N) (hφ_score : wbcScore N φ_s = s) :
    |Real.sin ((N : ℝ) * φ_s)| ≤ mabkDelta N * γ := by
  have hSpos : 0 < mabkS N := mabkS_pos N
  have hK_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨hsign, habs⟩ := (wbcSegment_iff N hNeven hN φ_s).mp hφ_mem
  set ω := (N : ℝ) * |φ_s|
  have hω0 : 0 ≤ ω := by dsimp only [ω]; positivity
  have hω_le : ω ≤ Real.pi / 4 := by
    dsimp only [ω]
    have h1 := mul_le_mul_of_nonneg_left habs hN_pos.le
    have hEq : (N : ℝ) * (Real.pi / (4 * (N : ℝ))) = Real.pi / 4 := by field_simp [hN_pos.ne']
    linarith
  have hsin_abs : |Real.sin ((N : ℝ) * φ_s)| = Real.sin ω := by
    have harg : |(N : ℝ) * φ_s| = ω := by
      rw [abs_mul, abs_of_pos hN_pos]
    rcases le_total 0 ((N : ℝ) * φ_s) with h | h
    · rw [← harg, abs_of_nonneg h, abs_of_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi h (by rw [← abs_of_nonneg h, harg]; linarith [Real.pi_pos]))]
    · rw [← harg, abs_of_nonpos h, Real.sin_neg, abs_of_nonpos
        (Real.sin_nonpos_of_nonpos_of_neg_pi_le h (by
          have : -((N : ℝ) * φ_s) = ω := by rw [← harg, abs_of_nonpos h]
          linarith [Real.pi_pos]))]
  rw [hsin_abs]
  set ψ := Real.arccos (mabkDelta N * γ)
  have hψ0 : 0 ≤ ψ := Real.arccos_nonneg _
  have hψpi : ψ ≤ Real.pi := Real.arccos_le_pi _
  set ψs := Real.pi / 2 - ω
  have hψs_lo : Real.pi / 4 ≤ ψs := by dsimp only [ψs]; linarith
  have hψs_hi : ψs ≤ Real.pi / 2 := by dsimp only [ψs]; linarith
  have hcos_ψs : Real.cos ψs = Real.sin ω := Real.cos_pi_div_two_sub ω
  have hcos_ψ : Real.cos ψ = mabkDelta N * γ := by
    apply Real.cos_arccos
    · rcases mabkDelta_eq_one_or_neg_one N hNeven hN with h | h <;> rw [h] <;> linarith
    · rcases mabkDelta_eq_one_or_neg_one N hNeven hN with h | h <;> rw [h] <;> linarith
  rw [← hcos_ψs, ← hcos_ψ]
  -- If ψ ≤ ψs then cos ψ ≥ cos ψs immediately!
  by_cases hψ_le : ψ ≤ ψs
  · exact Real.cos_le_cos_of_nonneg_of_le_pi hψ0 (by linarith [Real.pi_pos]) hψ_le
  -- Otherwise ψs < ψ ≤ π: show mabkF N γ < s, contradicting hF!
  push Not at hψ_le
  have hK3 : (3 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ N + 1 by omega)
  have hu_lt : mabkU N ψs < mabkU N ψ := by
    unfold mabkU; exact div_lt_div_of_pos_right (by linarith) hK_pos
  have hu_s_nonneg : 0 ≤ mabkU N ψs := by
    unfold mabkU; exact div_nonneg (by linarith) hK_pos.le
  have hu_le_pi4 : mabkU N ψ ≤ Real.pi / 4 := by
    unfold mabkU; rw [div_le_iff₀ hK_pos]; nlinarith [Real.pi_pos]
  have hH_lt : mabkH N (mabkU N ψ) < mabkH N (mabkU N ψs) :=
    mabkH_strictAnti_on_Icc N hN ⟨hu_s_nonneg, by linarith⟩ ⟨by linarith, hu_le_pi4⟩ hu_lt
  have hF_lt : mabkF N γ < mabkS N * mabkH N (mabkU N ψs) := by
    unfold mabkF; exact mul_lt_mul_of_pos_left hH_lt hSpos
  have hsc := (wbcScore_eq_mabkH N hNeven hN hφ_mem).1
  have hu_s_eq : mabkU N ψs = Real.pi / (4 * ((N + 1 : ℕ) : ℝ)) - (N : ℝ) * |φ_s| / ((N + 1 : ℕ) : ℝ) := by
    unfold mabkU; dsimp only [ψs, ω]; field_simp [hK_pos.ne']; ring
  rw [hu_s_eq, ← hsc, hφ_score] at hF_lt
  linarith

-- ============================================================================
-- Section 9: Binary and Joint Shannon Entropy and the Parity Chain Rule
-- ============================================================================

/-- Binary Shannon entropy `H_bin(p)` in bits (continuously extended by `0` at `0, 1`). -/
noncomputable def binEntropy (p : ℝ) : ℝ :=
  (Real.negMulLog p + Real.negMulLog (1 - p)) / Real.log 2

/-- Joint Shannon entropy `H(A)` in bits of a probability distribution on `{0, 1}^N`. -/
noncomputable def jointEntropy (N : ℕ) (p : (Fin N → Bool) → ℝ) : ℝ :=
  (∑ a : Fin N → Bool, Real.negMulLog (p a)) / Real.log 2

lemma binEntropy_symm (p : ℝ) : binEntropy (1 - p) = binEntropy p := by
  unfold binEntropy
  rw [sub_sub_cancel, add_comm]

lemma binEntropy_zero : binEntropy 0 = 0 := by
  unfold binEntropy; simp

lemma binEntropy_one : binEntropy 1 = 0 := by
  unfold binEntropy; simp

lemma binEntropy_half : binEntropy (1 / 2) = 1 := by
  unfold binEntropy Real.negMulLog
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1, one_div, Real.log_inv]
  field_simp [hlog2]; ring

lemma binEntropy_anti_on_abs {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    binEntropy ((1 - y) / 2) ≤ binEntropy ((1 - x) / 2) := by
  let g : ℝ → ℝ := fun t => binEntropy ((1 - t) / 2)
  have hcont : ContinuousOn g (Set.Icc 0 1) := by
    dsimp only [g]; unfold binEntropy; fun_prop
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g (-(Real.log ((1 + t) / (1 - t))) / (2 * Real.log 2)) t := by
    intro t ht
    have h1 : (1 - t) / 2 ≠ 0 := by linarith [ht.2]
    have h2 : (1 + t) / 2 ≠ 0 := by linarith [ht.1]
    have hd1 : HasDerivAt (fun s => (1 - s) / 2) (-(1 / 2)) t := by
      exact (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).div_const 2).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s => 1 - (1 - s) / 2) (1 / 2) t := by
      exact ((hasDerivAt_const t (1 : ℝ)).sub hd1).congr_deriv (by ring)
    have hf1 : HasDerivAt (fun s => Real.negMulLog ((1 - s) / 2))
        ((-Real.log ((1 - t) / 2) - 1) * -(1 / 2)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_negMulLog h1).comp t hd1
    have hf2 : HasDerivAt (fun s => Real.negMulLog (1 - (1 - s) / 2))
        ((-Real.log (1 - (1 - t) / 2) - 1) * (1 / 2)) t := by
      have hne : 1 - (1 - t) / 2 ≠ 0 := by linarith [ht.1]
      simpa [Function.comp_def] using (Real.hasDerivAt_negMulLog hne).comp t hd2
    dsimp only [g]; unfold binEntropy
    refine ((hf1.add hf2).div_const (Real.log 2)).congr_deriv ?_
    have hlog_div : Real.log ((1 + t) / (1 - t)) =
        Real.log (1 - (1 - t) / 2) - Real.log ((1 - t) / 2) := by
      have hpos1 : (1 + t) / 2 ≠ 0 := by linarith [ht.1]
      have hpos2 : (1 - t) / 2 ≠ 0 := by linarith [ht.2]
      have hEq1 : 1 - (1 - t) / 2 = (1 + t) / 2 := by ring
      have hEq2 : (1 + t) / (1 - t) = ((1 + t) / 2) / ((1 - t) / 2) := by
        have h1mt : 1 - t ≠ 0 := by linarith [ht.2]
        field_simp [h1mt]
      rw [hEq1, hEq2, Real.log_div hpos1 hpos2]
    rw [hlog_div]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hlog2]; ring
  have hanti : AntitoneOn g (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont
    · intro t ht; rw [interior_Icc] at ht
      exact (hderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht
      rw [(hderiv t ht).deriv]
      have hgt1 : 1 < (1 + t) / (1 - t) := by
        rw [one_lt_div (by linarith [ht.2])]; linarith [ht.1]
      have hlog_pos : 0 < Real.log ((1 + t) / (1 - t)) := Real.log_pos hgt1
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  exact hanti ⟨hx0, by linarith⟩ ⟨by linarith, hy1⟩ hxy

lemma card_parity_class (N : ℕ) (hN : 1 ≤ N) (b : Bool) :
    (Finset.univ.filter fun a : Fin N → Bool => decide (Even (hammingWeight a)) = b).card =
      2 ^ (N - 1) := by
  let i0 : Fin N := ⟨0, by omega⟩
  let flip0 : (Fin N → Bool) → (Fin N → Bool) := fun a k => if k = i0 then !(a k) else a k
  have hflip_inv : ∀ a, flip0 (flip0 a) = a := by
    intro a; ext k; dsimp only [flip0]; split_ifs <;> simp
  have hflip_parity : ∀ a, decide (Even (hammingWeight (flip0 a))) = !decide (Even (hammingWeight a)) := by
    intro a
    have hfilt : (Finset.univ.filter fun k => flip0 a k = true) =
        if a i0 = true then (Finset.univ.filter fun k => a k = true).erase i0
        else insert i0 (Finset.univ.filter fun k => a k = true) := by
      ext k
      simp only [flip0, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hki : k = i0
      · subst hki; cases ha : a i0 <;> simp [ha]
      · split_ifs with ha <;> simp [hki]
    have hcard : hammingWeight (flip0 a) =
        if a i0 = true then hammingWeight a - 1 else hammingWeight a + 1 := by
      unfold hammingWeight; rw [hfilt]
      split_ifs with ha
      · exact Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i0, ha⟩)
      · exact Finset.card_insert_of_notMem (by simp [ha])
    have hpos : a i0 = true → 1 ≤ hammingWeight a := by
      intro ha
      exact Finset.card_pos.mpr ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0, ha⟩⟩
    rw [hcard]
    split_ifs with ha
    · have hp := hpos ha
      cases h : decide (Even (hammingWeight a))
      · simp only [Bool.not_false, decide_eq_true_eq]
        have hodd : ¬Even (hammingWeight a) := by simpa using h
        rw [Nat.not_even_iff_odd] at hodd
        rcases hodd with ⟨m, hm⟩
        exact ⟨m, by omega⟩
      · simp only [Bool.not_true, decide_eq_false_iff_not]
        have hev : Even (hammingWeight a) := by simpa using h
        rcases hev with ⟨m, hm⟩
        intro ⟨r, hr⟩; omega
    · cases h : decide (Even (hammingWeight a))
      · simp only [Bool.not_false, decide_eq_true_eq]
        have hodd : ¬Even (hammingWeight a) := by simpa using h
        rw [Nat.not_even_iff_odd] at hodd
        rcases hodd with ⟨m, hm⟩
        exact ⟨m + 1, by omega⟩
      · simp only [Bool.not_true, decide_eq_false_iff_not]
        have hev : Even (hammingWeight a) := by simpa using h
        rcases hev with ⟨m, hm⟩
        intro ⟨r, hr⟩; omega
  set E := Finset.univ.filter fun a : Fin N → Bool => decide (Even (hammingWeight a)) = true
  set O := Finset.univ.filter fun a : Fin N → Bool => decide (Even (hammingWeight a)) = false
  have hEO_card : E.card = O.card := by
    refine Finset.card_bij (fun a _ => flip0 a) ?_ ?_ ?_
    · intro a ha
      simp only [E, O, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [hflip_parity, ha]; rfl
    · intro a₁ _ a₂ _ h
      have := congrArg flip0 h
      rwa [hflip_inv, hflip_inv] at this
    · intro a ha
      refine ⟨flip0 a, ?_, hflip_inv a⟩
      simp only [E, O, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [hflip_parity, ha]; rfl
  have hsum_card : E.card + O.card = 2 ^ N := by
    have hdisj : Disjoint E O := by
      rw [Finset.disjoint_left]
      intro a h1 h2
      simp only [E, O, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1] at h2; cases h2
    have hunion : E ∪ O = Finset.univ := by
      ext a; simp only [E, O, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases decide (Even (hammingWeight a)) <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have h2pow : 2 ^ N = 2 * 2 ^ (N - 1) := by
    cases N with
    | zero => omega
    | succ m => simp [pow_succ']
  cases b
  · change O.card = 2 ^ (N - 1); omega
  · change E.card = 2 ^ (N - 1); omega

lemma sum_negMulLog_le_of_nonneg {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) :
    ∑ i ∈ s, Real.negMulLog (p i) ≤
      Real.negMulLog (∑ i ∈ s, p i) + (∑ i ∈ s, p i) * Real.log (s.card : ℝ) := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hcard_ne : (s.card : ℝ) ≠ 0 := hcard_pos.ne'
  have hjensen := Real.concaveOn_negMulLog.le_map_sum
    (t := s) (w := fun _ => (s.card : ℝ)⁻¹) (p := p)
    (fun _ _ => inv_nonneg.mpr hcard_pos.le)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_ne])
    (fun i hi => hp i hi)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  have hmul : Real.negMulLog ((s.card : ℝ)⁻¹ * ∑ i ∈ s, p i) =
      (s.card : ℝ)⁻¹ * Real.negMulLog (∑ i ∈ s, p i) +
      (∑ i ∈ s, p i) * Real.negMulLog ((s.card : ℝ)⁻¹) := by
    rw [Real.negMulLog_mul, mul_comm (∑ i ∈ s, p i)]
    ring
  rw [hmul] at hjensen
  have hinv_nml : Real.negMulLog ((s.card : ℝ)⁻¹) = (s.card : ℝ)⁻¹ * Real.log (s.card : ℝ) := by
    unfold Real.negMulLog; rw [Real.log_inv]; ring
  rw [hinv_nml] at hjensen
  have hscaled := mul_le_mul_of_nonneg_left hjensen hcard_pos.le
  have hL : (s.card : ℝ) * ((s.card : ℝ)⁻¹ * ∑ i ∈ s, Real.negMulLog (p i)) =
      ∑ i ∈ s, Real.negMulLog (p i) := by field_simp [hcard_ne]
  have hR : (s.card : ℝ) * ((s.card : ℝ)⁻¹ * Real.negMulLog (∑ i ∈ s, p i) +
      (∑ i ∈ s, p i) * ((s.card : ℝ)⁻¹ * Real.log (s.card : ℝ))) =
      Real.negMulLog (∑ i ∈ s, p i) + (∑ i ∈ s, p i) * Real.log (s.card : ℝ) := by
    field_simp [hcard_ne]
  linarith

/-- General upper bound `H(A) ≤ N` in bits, with equality on the uniform distribution. -/
theorem jointEntropy_le_N (N : ℕ) {p : (Fin N → Bool) → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hsum : ∑ a : Fin N → Bool, p a = 1) :
    jointEntropy N p ≤ (N : ℝ) := by
  unfold jointEntropy
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hne : (Finset.univ : Finset (Fin N → Bool)).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
  have h := sum_negMulLog_le_of_nonneg Finset.univ hne (fun a _ => hp0 a)
  rw [hsum, Real.negMulLog_one, zero_add, one_mul, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
  rw [div_le_iff₀ hlog2_pos]
  linarith

theorem jointEntropy_uniform (N : ℕ) :
    jointEntropy N (fun _ => (1 : ℝ) / (2 : ℝ) ^ N) = (N : ℝ) := by
  unfold jointEntropy Real.negMulLog
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, one_div, Real.log_inv, Real.log_pow]
  have h2N : (2 : ℝ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
  push_cast
  field_simp [hlog2, h2N]

/-- Parity chain-rule upper bound (Section 6 of manuscript): for any probability
distribution `p` on `{0, 1}^N` with parity expectation `γ = ∑_a (-1)^{|a|} p(a)`,
`H(A) ≤ (N - 1) + H_bin((1 + γ) / 2)`. -/
theorem jointEntropy_le_parity_bound (N : ℕ) (hN : 1 ≤ N)
    {p : (Fin N → Bool) → ℝ} (hp0 : ∀ a, 0 ≤ p a) (hsum : ∑ a : Fin N → Bool, p a = 1) :
    jointEntropy N p ≤
      ((N : ℝ) - 1) + binEntropy ((1 + ∑ a : Fin N → Bool, paritySign a * p a) / 2) := by
  set E := Finset.univ.filter fun a : Fin N → Bool => decide (Even (hammingWeight a)) = true
  set O := Finset.univ.filter fun a : Fin N → Bool => decide (Even (hammingWeight a)) = false
  have hE_card : E.card = 2 ^ (N - 1) := card_parity_class N hN true
  have hO_card : O.card = 2 ^ (N - 1) := card_parity_class N hN false
  have hE_ne : E.Nonempty := Finset.card_pos.mp (by rw [hE_card]; positivity)
  have hO_ne : O.Nonempty := Finset.card_pos.mp (by rw [hO_card]; positivity)
  have hdisj : Disjoint E O := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    simp only [E, O, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1] at h2; cases h2
  have hunion : E ∪ O = Finset.univ := by
    ext a; simp only [E, O, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases decide (Even (hammingWeight a)) <;> simp
  set pE := ∑ a ∈ E, p a
  set pO := ∑ a ∈ O, p a
  have hp_sum : pE + pO = 1 := by
    dsimp only [pE, pO]
    rw [← Finset.sum_union hdisj, hunion, hsum]
  have hp_diff : pE - pO = ∑ a : Fin N → Bool, paritySign a * p a := by
    rw [← hunion, Finset.sum_union hdisj]
    have h1 : ∑ a ∈ E, paritySign a * p a = pE := by
      refine Finset.sum_congr rfl fun a ha => ?_
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at ha
      unfold paritySign; rw [ha.neg_one_pow, one_mul]
    have h2 : ∑ a ∈ O, paritySign a * p a = -pO := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      simp only [O, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not,
        Nat.not_even_iff_odd] at ha
      unfold paritySign; rw [ha.neg_one_pow, neg_one_mul]
    rw [h1, h2]; ring
  have hpE_eq : pE = (1 + ∑ a : Fin N → Bool, paritySign a * p a) / 2 := by linarith
  have hpO_eq : pO = 1 - (1 + ∑ a : Fin N → Bool, paritySign a * p a) / 2 := by linarith
  have hE_le := sum_negMulLog_le_of_nonneg E hE_ne (fun a _ => hp0 a)
  have hO_le := sum_negMulLog_le_of_nonneg O hO_ne (fun a _ => hp0 a)
  rw [hE_card, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hE_le
  rw [hO_card, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hO_le
  have htot : ∑ a : Fin N → Bool, Real.negMulLog (p a) ≤
      Real.negMulLog pE + Real.negMulLog pO + ((N - 1 : ℕ) : ℝ) * Real.log 2 := by
    rw [← hunion, Finset.sum_union hdisj]
    have : pE * (((N - 1 : ℕ) : ℝ) * Real.log 2) + pO * (((N - 1 : ℕ) : ℝ) * Real.log 2) =
        ((N - 1 : ℕ) : ℝ) * Real.log 2 := by
      calc
        pE * (((N - 1 : ℕ) : ℝ) * Real.log 2) + pO * (((N - 1 : ℕ) : ℝ) * Real.log 2)
          = (pE + pO) * (((N - 1 : ℕ) : ℝ) * Real.log 2) := by ring
        _ = ((N - 1 : ℕ) : ℝ) * Real.log 2 := by rw [hp_sum, one_mul]
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNm1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN, Nat.cast_one]
  unfold jointEntropy binEntropy
  have hpO_eq' : 1 - pE = pO := by linarith
  rw [← hpE_eq, hpO_eq']
  rw [div_le_iff₀ hlog2_pos]
  have hR : (((N : ℝ) - 1) + (Real.negMulLog pE + Real.negMulLog pO) / Real.log 2) * Real.log 2 =
      Real.negMulLog pE + Real.negMulLog pO + ((N - 1 : ℕ) : ℝ) * Real.log 2 := by
    rw [hNm1]; field_simp [hlog2_pos.ne']; ring
  linarith

/-- Exact joint Shannon entropy of a parity-uniform distribution
`p(a) = (1 + (-1)^{|a|} γ) / 2^N`. -/
theorem jointEntropy_parity_uniform (N : ℕ) (hN : 1 ≤ N) {γ : ℝ} :
    jointEntropy N (fun a => (1 + paritySign a * γ) / (2 : ℝ) ^ N) =
      ((N : ℝ) - 1) + binEntropy ((1 + γ) / 2) := by
  set E := Finset.univ.filter fun a : Fin N → Bool => decide (Even (hammingWeight a)) = true
  set O := Finset.univ.filter fun a : Fin N → Bool => decide (Even (hammingWeight a)) = false
  have hE_card : E.card = 2 ^ (N - 1) := card_parity_class N hN true
  have hO_card : O.card = 2 ^ (N - 1) := card_parity_class N hN false
  have hdisj : Disjoint E O := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    simp only [E, O, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1] at h2; cases h2
  have hunion : E ∪ O = Finset.univ := by
    ext a; simp only [E, O, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases decide (Even (hammingWeight a)) <;> simp
  have h2pow : (2 : ℝ) ^ N = (2 : ℝ) ^ (N - 1) * 2 := by
    cases N with
    | zero => omega
    | succ m => simp [pow_succ]
  have hE_sum : ∑ a ∈ E, Real.negMulLog ((1 + paritySign a * γ) / (2 : ℝ) ^ N) =
      (2 : ℝ) ^ (N - 1) * Real.negMulLog (((1 + γ) / 2) * ((2 : ℝ) ^ (N - 1))⁻¹) := by
    have hcongr : ∑ a ∈ E, Real.negMulLog ((1 + paritySign a * γ) / (2 : ℝ) ^ N) =
        ∑ _a ∈ E, Real.negMulLog (((1 + γ) / 2) * ((2 : ℝ) ^ (N - 1))⁻¹) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at ha
      unfold paritySign; rw [ha.neg_one_pow, one_mul, h2pow]; congr 1; ring
    rw [hcongr, Finset.sum_const, hE_card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hO_sum : ∑ a ∈ O, Real.negMulLog ((1 + paritySign a * γ) / (2 : ℝ) ^ N) =
      (2 : ℝ) ^ (N - 1) * Real.negMulLog ((1 - (1 + γ) / 2) * ((2 : ℝ) ^ (N - 1))⁻¹) := by
    have hcongr : ∑ a ∈ O, Real.negMulLog ((1 + paritySign a * γ) / (2 : ℝ) ^ N) =
        ∑ _a ∈ O, Real.negMulLog ((1 - (1 + γ) / 2) * ((2 : ℝ) ^ (N - 1))⁻¹) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      simp only [O, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not,
        Nat.not_even_iff_odd] at ha
      unfold paritySign; rw [ha.neg_one_pow, neg_one_mul, h2pow]; congr 1; ring
    rw [hcongr, Finset.sum_const, hO_card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hscale : ∀ q : ℝ,
      (2 : ℝ) ^ (N - 1) * Real.negMulLog (q * ((2 : ℝ) ^ (N - 1))⁻¹) =
        Real.negMulLog q + q * (((N - 1 : ℕ) : ℝ) * Real.log 2) := by
    intro q
    rw [Real.negMulLog_mul]
    have hinv : Real.negMulLog (((2 : ℝ) ^ (N - 1))⁻¹) =
        ((2 : ℝ) ^ (N - 1))⁻¹ * (((N - 1 : ℕ) : ℝ) * Real.log 2) := by
      unfold Real.negMulLog; rw [Real.log_inv, Real.log_pow]; ring
    rw [hinv]
    have hne : (2 : ℝ) ^ (N - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [hne]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hNm1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN, Nat.cast_one]
  unfold jointEntropy binEntropy
  rw [← hunion, Finset.sum_union hdisj, hE_sum, hO_sum, hscale, hscale, hNm1]
  field_simp [hlog2]; ring

end WooltortonMabk
