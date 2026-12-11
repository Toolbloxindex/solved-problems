import SendovGap.RoucheBalayage
import Mathlib.MeasureTheory.Measure.Dirac

/-!
# Exact Rational Dual Barrier on the Single-Arc Class: Part (4) of Theorem 1

This module formalizes Section 4 of the manuscript:
- The boundary-arc squared unit-circle kernel `gDual x u = 8(1 - x)u^2 - 4(1 - x)(1 + 2x)u + 1`
  and its exact unit-circle identity `|e^{2iθ} - 2u e^{iθ} + 2u|^2 = gDual (cos θ) u`.
- The scale-normalized Rouche potential functional `Phi_mu`, `t_mu`, `c_mu`, and class infimum
  `c_bal` over all finite nonnegative Borel measures `μ` on `(0, 1/2]` (matching eq. (1.6) verbatim).
- **Lemma 4.1 (`lemma_4_1_weak_duality`)**: weak logarithmic-potential duality.
- **Lemma 4.2 (`lemma_4_2_two_region_dual`)**: two-region exact certification on `[0, u_0]` and
  `[u_0, 1/2]`.
- Pure-kernel verification of the 18-point rational dual measure (`D = 100000`) across all
  118 dyadic subintervals of `[u_0, 1/2]`, proving **`theorem_1_part4_dual_barrier`**:
  `c_bal ≥ 5977559/25977559 > 23/100`, together with the matching 5-atom primal-dual upper bound
  `c_bal ≤ 29545/127912` (pinning the single-arc optimum inside an interval of width `< 0.000875`).
-/

open scoped BigOperators ENNReal
open MeasureTheory Set

namespace SendovGap

private theorem list_map_sum_nonneg {α : Type*} (l : List α) (f : α → ℝ)
    (hf : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (hf a (by simp)) (ih (fun b hb => hf b (by simp [hb])))

private theorem list_map_prod_nonneg {α : Type*} (l : List α) (f : α → ℝ)
    (hf : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_nonneg (hf a (by simp)) (ih (fun b hb => hf b (by simp [hb])))

private theorem list_map_sum_le {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

private theorem list_map_sum_add {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map (fun a => f a + g a)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem list_map_sum_sub {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map (fun a => f a - g a)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem list_map_sum_mul_left {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map (fun a => c * f a)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem list_map_sum_mul_right {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map (fun a => f a * c)).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-! ## Section 1: Boundary-Arc Kernel `gDual` and Potential Functional `Phi_mu` -/

/-- Squared unit-circle modulus `|e^{2iθ} - 2u e^{iθ} + 2u|^2` at `x = cos θ` along the Sendov
boundary arc `Γ = {w ∈ D̄ : |1 - w| = 1, Im w ≥ 0}` (`r = 2u`). -/
def gDual (x u : ℝ) : ℝ :=
  8 * (1 - x) * u ^ 2 - 4 * (1 - x) * (1 + 2 * x) * u + 1

theorem gDual_eq_fPrimal (u x : ℝ) : gDual x u = fPrimal u (2 * u) x := by
  unfold gDual fPrimal
  ring

theorem gDual_eq_unitCircle_norm_sq (θ u : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) ^ 2 -
      ((2 * u : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) + ((2 * u : ℝ) : ℂ)‖ ^ 2 =
      gDual (Real.cos θ) u := by
  set z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hz_re : z.re = Real.cos θ := by
    rw [show z = Complex.exp ((θ : ℂ) * Complex.I) by simp only [z, mul_comm]]
    exact Complex.exp_ofReal_mul_I_re θ
  have hz_im : z.im = Real.sin θ := by
    rw [show z = Complex.exp ((θ : ℂ) * Complex.I) by simp only [z, mul_comm]]
    exact Complex.exp_ofReal_mul_I_im θ
  have hs2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.sub_im, Complex.mul_im,
    add_zero, hz_re, hz_im, gDual]
  set c := Real.cos θ
  set s := Real.sin θ
  have hs2' : s * s = 1 - c * c := by simpa [sq] using hs2
  have hsimp : (c * c - s * s - 2 * u * c + 2 * u) * (c * c - s * s - 2 * u * c + 2 * u) +
      (c * s + s * c - 2 * u * s) * (c * s + s * c - 2 * u * s) =
      (s * s) ^ 2 + (s * s) * (2 * c * c - 4 * u * c - 4 * u + 4 * u * u) +
      (c * c - 2 * u * c + 2 * u) ^ 2 := by ring
  rw [hsimp, hs2']
  ring

theorem gDual_complete_sq (x u : ℝ) :
    gDual x u = 8 * u * (x - (1 + 2 * u) / 4) ^ 2 + (1 - 2 * u) ^ 2 * (2 - u) / 2 := by
  unfold gDual
  ring

theorem gDual_nonneg {x u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) : 0 ≤ gDual x u := by
  rw [gDual_complete_sq]
  have h1 : 0 ≤ 8 * u * (x - (1 + 2 * u) / 4) ^ 2 := by nlinarith [sq_nonneg (x - (1 + 2 * u) / 4)]
  have h2 : 0 ≤ (1 - 2 * u) ^ 2 * (2 - u) / 2 := by nlinarith [sq_nonneg (1 - 2 * u)]
  linarith

theorem gDual_pos_of_u_lt_half {x u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1 / 2) : 0 < gDual x u := by
  rw [gDual_complete_sq]
  have h1 : 0 ≤ 8 * u * (x - (1 + 2 * u) / 4) ^ 2 := by nlinarith [sq_nonneg (x - (1 + 2 * u) / 4)]
  have h2 : 0 < (1 - 2 * u) ^ 2 * (2 - u) / 2 := by
    have hsq : 0 < (1 - 2 * u) ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith
  linarith

theorem gDual_pos_of_lt_half {x u : ℝ} (hx : x < 1 / 2) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    0 < gDual x u := by
  rcases lt_or_eq_of_le hu1 with hlt | rfl
  · exact gDual_pos_of_u_lt_half hu0 hlt
  · have hEq : gDual x (1 / 2) = (1 - 2 * x) ^ 2 := by unfold gDual; ring
    rw [hEq]
    exact sq_pos_of_pos (by linarith)

theorem gDual_le_nine {x u : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    gDual x u ≤ 9 := by
  unfold gDual
  have h1 : 8 * (1 - x) * u ^ 2 ≤ 4 := by
    have h1mx : 0 ≤ 1 - x := by linarith
    have h1mx2 : 1 - x ≤ 2 := by linarith
    have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith
  have h2 : -(4 * (1 - x) * (1 + 2 * x) * u) ≤ 4 := by
    by_cases hpos : 0 ≤ 1 + 2 * x
    · have : 0 ≤ 4 * (1 - x) * (1 + 2 * x) * u :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hpos) hu0
      linarith
    · have hneg : 0 ≤ -(1 + 2 * x) := by linarith
      have hbd : -(1 + 2 * x) ≤ 1 := by linarith
      have h1mx2 : 1 - x ≤ 2 := by linarith
      have hprod : (1 - x) * (-(1 + 2 * x)) ≤ 2 := by nlinarith
      nlinarith
  linarith

/-- Nonnegative shifted logarithmic kernel `max(0, (log 9 - log g_{cos θ}(u)) / 2)` in `ℝ≥0∞`,
taking value `⊤` whenever `g_{cos θ}(u) ≤ 0`. -/
noncomputable def dualKernelPos (θ u : ℝ) : ℝ≥0∞ :=
  if gDual (Real.cos θ) u ≤ 0 then ⊤
  else ENNReal.ofReal ((Real.log 9 - Real.log (gDual (Real.cos θ) u)) / 2)

theorem measurable_dualKernelPos (θ : ℝ) : Measurable (dualKernelPos θ) := by
  unfold dualKernelPos
  have hcont : Continuous (fun u : ℝ => gDual (Real.cos θ) u) := by
    unfold gDual; fun_prop
  have hmeas_g : Measurable (fun u : ℝ => gDual (Real.cos θ) u) := hcont.measurable
  have hset : MeasurableSet {u : ℝ | gDual (Real.cos θ) u ≤ 0} :=
    measurableSet_le hmeas_g measurable_const
  refine Measurable.ite hset measurable_const ?_
  exact ENNReal.measurable_ofReal.comp
    ((measurable_const.sub (Real.measurable_log.comp hmeas_g)).div_const 2)

/-- Scale-normalized Rouche potential functional `Φ_μ(θ) ∈ (-∞, +∞]` for any finite nonnegative
Borel measure `μ` on `(0, 1/2]`, matching eq. (1.6) of the manuscript verbatim. -/
noncomputable def Phi_mu (μ : Measure ℝ) (θ : ℝ) : EReal :=
  ((-Real.cos θ - (Real.log 9 / 2) * (μ (Ioc (0 : ℝ) (1 / 2))).toReal : ℝ) : EReal) +
    ((∫⁻ u in Ioc (0 : ℝ) (1 / 2), dualKernelPos θ u ∂μ : ℝ≥0∞) : EReal)

/-- Extremal potential `t(μ) := sup_{θ ∈ [0, π]} Φ_μ(θ) ∈ (-∞, +∞]`. -/
noncomputable def t_mu (μ : Measure ℝ) : EReal :=
  ⨆ θ ∈ Icc (0 : ℝ) Real.pi, Phi_mu μ θ

/-- Extended map `t ↦ t / (t + 1)` with `⊤ ↦ 1`. -/
noncomputable def cOfT (t : EReal) : ℝ :=
  if t = ⊤ then 1
  else if t = ⊥ then 0
  else t.toReal / (t.toReal + 1)

/-- Single-arc Rouche-balayage constant `c(μ) := t(μ) / (t(μ) + 1)` for a finite Borel measure `μ`. -/
noncomputable def c_mu (μ : Measure ℝ) : ℝ :=
  cOfT (t_mu μ)

/-- Class infimum `c_bal := inf_{μ ≥ 0} c(μ)` over all finite nonnegative Borel measures `μ`. -/
noncomputable def c_bal : ℝ :=
  sInf {c : ℝ | ∃ (μ : Measure ℝ), IsFiniteMeasure μ ∧ c = c_mu μ}

theorem cOfT_mono_of_pos {t₀ : ℝ} {t : EReal} (ht₀ : 0 < t₀) (hle : (t₀ : EReal) ≤ t) :
    t₀ / (t₀ + 1) ≤ cOfT t := by
  induction t with
  | bot => exact absurd hle (not_le.mpr (EReal.bot_lt_coe t₀))
  | top =>
    simp only [cOfT, ↓reduceIte]
    rw [div_le_one (by linarith)]
    linarith
  | coe r =>
    simp only [cOfT, EReal.coe_ne_top, EReal.coe_ne_bot, EReal.toReal_coe, ↓reduceIte]
    have hleR : t₀ ≤ r := EReal.coe_le_coe_iff.mp hle
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

theorem cOfT_le_of_le {t₁ : ℝ} {t : EReal} (ht₁ : 0 ≤ t₁)
    (hnonneg : (0 : EReal) ≤ t) (hle : t ≤ (t₁ : EReal)) :
    cOfT t ≤ t₁ / (t₁ + 1) := by
  induction t with
  | bot => exact absurd hnonneg (not_le.mpr (EReal.bot_lt_coe 0))
  | top => exact absurd hle (not_le.mpr (EReal.coe_lt_top t₁))
  | coe r =>
    simp only [cOfT, EReal.coe_ne_top, EReal.coe_ne_bot, EReal.toReal_coe, ↓reduceIte]
    have hnnR : 0 ≤ r := EReal.coe_le_coe_iff.mp hnonneg
    have hleR : r ≤ t₁ := EReal.coe_le_coe_iff.mp hle
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

/-- Whenever `cos θ < 1/2`, `∫⁻ u in Ioc 0 (1/2), dualKernelPos θ u ∂μ` is finite and `Phi_mu`
agrees verbatim with the Bochner integral `-cos θ - (1/2) ∫_{(0, 1/2]} log g_{cos θ}(u) dμ(u)`. -/
theorem lintegral_dualKernelPos_lt_top (μ : Measure ℝ) [IsFiniteMeasure μ]
    {θ : ℝ} (hcos : Real.cos θ < 1 / 2) :
    (∫⁻ u in Ioc (0 : ℝ) (1 / 2), dualKernelPos θ u ∂μ) < ⊤ := by
  have hcont : Continuous (fun u : ℝ => gDual (Real.cos θ) u) := by unfold gDual; fun_prop
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2)) hcont.continuousOn
  have hm_pos : 0 < gDual (Real.cos θ) u₀ := gDual_pos_of_lt_half hcos hu₀_mem.1 hu₀_mem.2
  set C : ℝ≥0∞ := ENNReal.ofReal ((Real.log 9 - Real.log (gDual (Real.cos θ) u₀)) / 2)
  have hle_const : ∀ u ∈ Ioc (0 : ℝ) (1 / 2), dualKernelPos θ u ≤ C := by
    intro u hu
    have hpos : 0 < gDual (Real.cos θ) u := gDual_pos_of_lt_half hcos hu.1.le hu.2
    have hmin : gDual (Real.cos θ) u₀ ≤ gDual (Real.cos θ) u := hu₀_min ⟨hu.1.le, hu.2⟩
    unfold dualKernelPos
    rw [if_neg (not_le.mpr hpos)]
    apply ENNReal.ofReal_le_ofReal
    have hlog : Real.log (gDual (Real.cos θ) u₀) ≤ Real.log (gDual (Real.cos θ) u) :=
      Real.log_le_log hm_pos hmin
    linarith
  have hstep : (∫⁻ u in Ioc (0 : ℝ) (1 / 2), dualKernelPos θ u ∂μ) ≤ C * μ (Ioc (0 : ℝ) (1 / 2)) := by
    calc ∫⁻ u in Ioc (0 : ℝ) (1 / 2), dualKernelPos θ u ∂μ
        ≤ ∫⁻ _ in Ioc (0 : ℝ) (1 / 2), C ∂μ := setLIntegral_mono' measurableSet_Ioc hle_const
      _ = C * μ (Ioc (0 : ℝ) (1 / 2)) := by
          rw [setLIntegral_const]
  exact lt_of_le_of_lt hstep (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _))

/-- Verbatim bridge showing `Phi_mu μ θ = -cos θ - (1/2) ∫_{(0, 1/2]} log g_{cos θ}(u) dμ(u)`
whenever `cos θ < 1/2`. -/
theorem Phi_mu_eq_bochner_of_cos_lt_half (μ : Measure ℝ) [IsFiniteMeasure μ]
    {θ : ℝ} (hcos : Real.cos θ < 1 / 2) :
    Phi_mu μ θ =
      ((-Real.cos θ - (1 / 2) * ∫ u in Ioc (0 : ℝ) (1 / 2), Real.log (gDual (Real.cos θ) u) ∂μ : ℝ) : EReal) := by
  have hfin := lintegral_dualKernelPos_lt_top μ hcos
  have hcont : Continuous (fun u : ℝ => gDual (Real.cos θ) u) := by unfold gDual; fun_prop
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2)) hcont.continuousOn
  have hm_pos : 0 < gDual (Real.cos θ) u₀ := gDual_pos_of_lt_half hcos hu₀_mem.1 hu₀_mem.2
  have hmeas_log : AEStronglyMeasurable (fun u : ℝ => Real.log (gDual (Real.cos θ) u))
      (μ.restrict (Ioc (0 : ℝ) (1 / 2))) :=
    (Real.measurable_log.comp hcont.measurable).aestronglyMeasurable
  have hint_log : IntegrableOn (fun u : ℝ => Real.log (gDual (Real.cos θ) u)) (Ioc (0 : ℝ) (1 / 2)) μ := by
    refine Integrable.of_bound hmeas_log (max |Real.log 9| |Real.log (gDual (Real.cos θ) u₀)|) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hpos : 0 < gDual (Real.cos θ) u := gDual_pos_of_lt_half hcos hu.1.le hu.2
    have hlo : Real.log (gDual (Real.cos θ) u₀) ≤ Real.log (gDual (Real.cos θ) u) :=
      Real.log_le_log hm_pos (hu₀_min ⟨hu.1.le, hu.2⟩)
    have hhi : Real.log (gDual (Real.cos θ) u) ≤ Real.log 9 :=
      Real.log_le_log hpos (gDual_le_nine (Real.neg_one_le_cos θ) (Real.cos_le_one θ) hu.1.le hu.2)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have : -max |Real.log 9| |Real.log (gDual (Real.cos θ) u₀)| ≤ -|Real.log (gDual (Real.cos θ) u₀)| :=
        neg_le_neg (le_max_right _ _)
      linarith [neg_abs_le (Real.log (gDual (Real.cos θ) u₀))]
    · exact hhi.trans ((le_abs_self _).trans (le_max_left _ _))
  set f : ℝ → ℝ := fun u => (Real.log 9 - Real.log (gDual (Real.cos θ) u)) / 2
  have hint_f : IntegrableOn f (Ioc (0 : ℝ) (1 / 2)) μ :=
    ((integrableOn_const (hs := (measure_lt_top μ _).ne)).sub hint_log).div_const 2
  have hf_nn : ∀ᵐ u ∂(μ.restrict (Ioc (0 : ℝ) (1 / 2))), 0 ≤ f u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hpos : 0 < gDual (Real.cos θ) u := gDual_pos_of_lt_half hcos hu.1.le hu.2
    have hhi : Real.log (gDual (Real.cos θ) u) ≤ Real.log 9 :=
      Real.log_le_log hpos (gDual_le_nine (Real.neg_one_le_cos θ) (Real.cos_le_one θ) hu.1.le hu.2)
    simp only [f]; linarith
  have hae_eq : dualKernelPos θ =ᵐ[μ.restrict (Ioc (0 : ℝ) (1 / 2))] fun u => ENNReal.ofReal (f u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hpos : 0 < gDual (Real.cos θ) u := gDual_pos_of_lt_half hcos hu.1.le hu.2
    simp only [dualKernelPos, if_neg (not_le.mpr hpos), f]
  have hlint_eq : (∫⁻ u in Ioc (0 : ℝ) (1 / 2), dualKernelPos θ u ∂μ) =
      ENNReal.ofReal (∫ u in Ioc (0 : ℝ) (1 / 2), f u ∂μ) := by
    rw [lintegral_congr_ae hae_eq, ← ofReal_integral_eq_lintegral_ofReal hint_f hf_nn]
  have hf_int_nn : 0 ≤ ∫ u in Ioc (0 : ℝ) (1 / 2), f u ∂μ := integral_nonneg_of_ae hf_nn
  have hboch : ∫ u in Ioc (0 : ℝ) (1 / 2), f u ∂μ =
      (Real.log 9 / 2) * (μ (Ioc (0 : ℝ) (1 / 2))).toReal -
        (1 / 2) * ∫ u in Ioc (0 : ℝ) (1 / 2), Real.log (gDual (Real.cos θ) u) ∂μ := by
    have hsub : (fun u => (Real.log 9 - Real.log (gDual (Real.cos θ) u)) / 2) =
        fun u => (Real.log 9 / 2) - (1 / 2) * Real.log (gDual (Real.cos θ) u) := by
      ext u; ring
    have hint_c : IntegrableOn (fun _ : ℝ => Real.log 9 / 2) (Ioc (0 : ℝ) (1 / 2)) μ :=
      integrableOn_const (hs := (measure_lt_top μ _).ne)
    change ∫ u in Ioc (0 : ℝ) (1 / 2), (Real.log 9 - Real.log (gDual (Real.cos θ) u)) / 2 ∂μ = _
    rw [hsub, integral_sub hint_c (hint_log.const_mul _),
      setIntegral_const, smul_eq_mul, integral_const_mul, mul_comm (μ.real _)]
    simp [Measure.real]
  unfold Phi_mu
  rw [hlint_eq, EReal.coe_ennreal_ofReal, max_eq_left hf_int_nn, ← EReal.coe_add, hboch]
  congr 1
  ring

/-- Boundary mass at `u = 1/2` forces `Phi_mu μ (π/3) = ⊤`, `t_mu μ = ⊤`, and `c_mu μ = 1`. -/
theorem Phi_mu_pi_div_three_eq_top_of_mass_half (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hmass : 0 < μ {(1 / 2 : ℝ)}) :
    Phi_mu μ (Real.pi / 3) = ⊤ ∧ t_mu μ = ⊤ ∧ c_mu μ = 1 := by
  have hcos : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have hg0 : gDual (Real.cos (Real.pi / 3)) (1 / 2) = 0 := by rw [hcos]; unfold gDual; norm_num
  have hker_top : dualKernelPos (Real.pi / 3) (1 / 2) = ⊤ := by
    unfold dualKernelPos; rw [hg0, if_pos le_rfl]
  have hmem : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have hlint_top : (∫⁻ u in Ioc (0 : ℝ) (1 / 2), dualKernelPos (Real.pi / 3) u ∂μ) = ⊤ := by
    rw [eq_top_iff]
    calc (⊤ : ℝ≥0∞) = ⊤ * μ {(1 / 2 : ℝ)} := (ENNReal.top_mul hmass.ne').symm
      _ = ∫⁻ _ in {(1 / 2 : ℝ)}, (⊤ : ℝ≥0∞) ∂μ := by
          rw [setLIntegral_const]
      _ = ∫⁻ u in {(1 / 2 : ℝ)}, dualKernelPos (Real.pi / 3) u ∂μ := by
          refine setLIntegral_congr_fun (measurableSet_singleton _) (fun u hu => ?_)
          rw [Set.mem_singleton_iff.mp hu, hker_top]
      _ ≤ ∫⁻ u in Ioc (0 : ℝ) (1 / 2), dualKernelPos (Real.pi / 3) u ∂μ :=
          lintegral_mono_set (Set.singleton_subset_iff.mpr hmem)
  have hPhi : Phi_mu μ (Real.pi / 3) = ⊤ := by
    unfold Phi_mu
    rw [hlint_top, EReal.coe_ennreal_top, EReal.coe_add_top]
  have ht : t_mu μ = ⊤ := by
    rw [eq_top_iff, ← hPhi]
    have hmem_pi : Real.pi / 3 ∈ Icc (0 : ℝ) Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
    exact le_iSup₂ (f := fun θ _ => Phi_mu μ θ) (Real.pi / 3) hmem_pi
  exact ⟨hPhi, ht, by simp [c_mu, ht, cOfT]⟩

/-! ## Section 2: Lemma 4.1 (Weak Logarithmic-Potential Duality) -/

private theorem list_lintegral_weighted_sum (ν : Measure ℝ) (atoms : List (ℝ × ℝ))
    (hatoms : ∀ a ∈ atoms, -1 ≤ a.1 ∧ a.1 < 1 / 2 ∧ 0 < a.2) :
    (∫⁻ u, (atoms.map (fun a => ENNReal.ofReal a.2 * dualKernelPos (Real.arccos a.1) u)).sum ∂ν) =
      (atoms.map (fun a => ENNReal.ofReal a.2 * ∫⁻ u, dualKernelPos (Real.arccos a.1) u ∂ν)).sum := by
  induction atoms with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hmeas1 : Measurable (fun u => ENNReal.ofReal a.2 * dualKernelPos (Real.arccos a.1) u) :=
      measurable_const.mul (measurable_dualKernelPos _)
    rw [lintegral_add_left hmeas1, lintegral_const_mul _ (measurable_dualKernelPos _),
      ih (fun b hb => hatoms b (by simp [hb]))]

/-- **Lemma 4.1 (Weak logarithmic-potential duality)**. -/
theorem lemma_4_1_weak_duality (atoms : List (ℝ × ℝ))
    (hne : atoms ≠ [])
    (hatoms : ∀ a ∈ atoms, -1 ≤ a.1 ∧ a.1 < 1 / 2 ∧ 0 < a.2)
    (hsum1 : (atoms.map Prod.snd).sum = 1)
    (hdual : ∀ u ∈ Icc (0 : ℝ) (1 / 2),
      (atoms.map (fun a => a.2 * Real.log (gDual a.1 u))).sum ≤ 0) :
    let t_dual : ℝ := (atoms.map (fun a => a.2 * (-a.1))).sum
    (∀ (μ : Measure ℝ), IsFiniteMeasure μ → (t_dual : EReal) ≤ t_mu μ) ∧
    (0 < t_dual →
      (∀ (μ : Measure ℝ), IsFiniteMeasure μ → t_dual / (t_dual + 1) ≤ c_mu μ) ∧
      t_dual / (t_dual + 1) ≤ c_bal) := by
  intro t_dual
  have hmain : ∀ (μ : Measure ℝ), IsFiniteMeasure μ → (t_dual : EReal) ≤ t_mu μ := by
    intro μ hfin_μ
    by_cases htop : t_mu μ = ⊤
    · rw [htop]; exact le_top
    · -- Every atom has `x_j < 1/2`, hence finite `Phi_mu μ (arccos x_j)`
      have hatom_fin : ∀ a ∈ atoms,
          (∫⁻ u in Ioc (0 : ℝ) (1 / 2), dualKernelPos (Real.arccos a.1) u ∂μ) < ⊤ := by
        intro a ha
        have ⟨hx1, hx2, _⟩ := hatoms a ha
        have hcos : Real.cos (Real.arccos a.1) = a.1 := Real.cos_arccos hx1 (by linarith)
        exact lintegral_dualKernelPos_lt_top μ (hcos.symm ▸ hx2)
      -- Pointwise ENNReal inequality on `Ioc 0 (1/2)`
      have hpt : ∀ u ∈ Ioc (0 : ℝ) (1 / 2),
          ENNReal.ofReal (Real.log 9 / 2) ≤
            (atoms.map (fun a => ENNReal.ofReal a.2 * dualKernelPos (Real.arccos a.1) u)).sum := by
        intro u hu
        have hsum_ofReal : ∀ (l : List (ℝ × ℝ)),
            (∀ a ∈ l, -1 ≤ a.1 ∧ a.1 < 1 / 2 ∧ 0 < a.2) →
            ENNReal.ofReal ((l.map (fun a => a.2 * ((Real.log 9 - Real.log (gDual a.1 u)) / 2))).sum) =
              (l.map (fun a => ENNReal.ofReal a.2 * dualKernelPos (Real.arccos a.1) u)).sum := by
          intro l hl
          induction l with
          | nil => simp
          | cons a rest ih =>
            have ⟨hx1, hx2, hp⟩ := hl a (by simp)
            have hcos : Real.cos (Real.arccos a.1) = a.1 := Real.cos_arccos hx1 (by linarith)
            have hgpos : 0 < gDual a.1 u := gDual_pos_of_lt_half hx2 hu.1.le hu.2
            have hgle9 : gDual a.1 u ≤ 9 := gDual_le_nine hx1 (by linarith) hu.1.le hu.2
            have hlog_nn : 0 ≤ (Real.log 9 - Real.log (gDual a.1 u)) / 2 := by
              have := Real.log_le_log hgpos hgle9; linarith
            have hterm_nn : 0 ≤ a.2 * ((Real.log 9 - Real.log (gDual a.1 u)) / 2) :=
              mul_nonneg hp.le hlog_nn
            have hrest_nn : 0 ≤ (rest.map (fun b => b.2 * ((Real.log 9 - Real.log (gDual b.1 u)) / 2))).sum := by
              refine list_map_sum_nonneg rest _ fun b hb => ?_
              have ⟨bx1, bx2, bp⟩ := hl b (by simp [hb])
              have bgpos := gDual_pos_of_lt_half bx2 hu.1.le hu.2
              have bg9 := gDual_le_nine bx1 (by linarith) hu.1.le hu.2
              have := Real.log_le_log bgpos bg9
              exact mul_nonneg bp.le (by linarith)
            simp only [List.map_cons, List.sum_cons, ENNReal.ofReal_add hterm_nn hrest_nn,
              ENNReal.ofReal_mul hp.le, ih (fun b hb => hl b (by simp [hb]))]
            congr 2
            simp only [dualKernelPos, hcos, if_neg (not_le.mpr hgpos)]
        rw [← hsum_ofReal atoms hatoms]
        apply ENNReal.ofReal_le_ofReal
        have hsplit : (atoms.map (fun a => a.2 * ((Real.log 9 - Real.log (gDual a.1 u)) / 2))).sum =
            (Real.log 9 / 2) * (atoms.map Prod.snd).sum -
              (1 / 2) * (atoms.map (fun a => a.2 * Real.log (gDual a.1 u))).sum := by
          have hpt_eq : ∀ a ∈ atoms,
              a.2 * ((Real.log 9 - Real.log (gDual a.1 u)) / 2) =
                (Real.log 9 / 2) * a.2 - (1 / 2) * (a.2 * Real.log (gDual a.1 u)) := fun a _ => by ring
          rw [List.map_congr_left hpt_eq, list_map_sum_sub, list_map_sum_mul_left, list_map_sum_mul_left]
        rw [hsplit, hsum1, mul_one]
        have hd := hdual u ⟨hu.1.le, hu.2⟩
        linarith
      -- Integrate pointwise inequality over `Ioc 0 (1/2)`
      have hlint : ENNReal.ofReal (Real.log 9 / 2) * μ (Ioc (0 : ℝ) (1 / 2)) ≤
          (atoms.map (fun a =>
            ENNReal.ofReal a.2 * ∫⁻ u in Ioc (0 : ℝ) (1 / 2), dualKernelPos (Real.arccos a.1) u ∂μ)).sum := by
        calc ENNReal.ofReal (Real.log 9 / 2) * μ (Ioc (0 : ℝ) (1 / 2))
            = ∫⁻ _ in Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (Real.log 9 / 2) ∂μ := by
                rw [setLIntegral_const]
          _ ≤ ∫⁻ u in Ioc (0 : ℝ) (1 / 2),
                (atoms.map (fun a => ENNReal.ofReal a.2 * dualKernelPos (Real.arccos a.1) u)).sum ∂μ :=
                setLIntegral_mono' measurableSet_Ioc hpt
          _ = (atoms.map (fun a =>
                ENNReal.ofReal a.2 * ∫⁻ u in Ioc (0 : ℝ) (1 / 2), dualKernelPos (Real.arccos a.1) u ∂μ)).sum :=
                list_lintegral_weighted_sum (μ.restrict (Ioc (0 : ℝ) (1 / 2))) atoms hatoms
      -- Convert the finite ENNReal inequality to ℝ
      have hlog9_nn : 0 ≤ Real.log 9 / 2 := by
        have : (1 : ℝ) ≤ 9 := by norm_num
        linarith [Real.log_nonneg this]
      have hmu_ne : μ (Ioc (0 : ℝ) (1 / 2)) ≠ ⊤ := (measure_lt_top μ _).ne
      have hsum_ne_top : ∀ (l : List (ℝ × ℝ)),
          (∀ a ∈ l, (∫⁻ u in Ioc (0 : ℝ) (1 / 2), dualKernelPos (Real.arccos a.1) u ∂μ) < ⊤) →
          (l.map (fun a => ENNReal.ofReal a.2 *
              ∫⁻ u in Ioc (0 : ℝ) (1 / 2), dualKernelPos (Real.arccos a.1) u ∂μ)).sum ≠ ⊤ ∧
          ((l.map (fun a => ENNReal.ofReal a.2 *
              ∫⁻ u in Ioc (0 : ℝ) (1 / 2), dualKernelPos (Real.arccos a.1) u ∂μ)).sum).toReal =
            (l.map (fun a => (ENNReal.ofReal a.2).toReal *
              (∫⁻ u in Ioc (0 : ℝ) (1 / 2), dualKernelPos (Real.arccos a.1) u ∂μ).toReal)).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons a rest ih =>
          have ha_lt := hl a (by simp)
          have h1_ne : ENNReal.ofReal a.2 *
              ∫⁻ u in Ioc (0 : ℝ) (1 / 2), dualKernelPos (Real.arccos a.1) u ∂μ ≠ ⊤ :=
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha_lt).ne
          obtain ⟨hrest_ne, hrest_eq⟩ := ih (fun b hb => hl b (by simp [hb]))
          simp only [List.map_cons, List.sum_cons]
          refine ⟨ENNReal.add_ne_top.mpr ⟨h1_ne, hrest_ne⟩, ?_⟩
          rw [ENNReal.toReal_add h1_ne hrest_ne, ENNReal.toReal_mul, hrest_eq]
      obtain ⟨hR_ne, hR_toReal⟩ := hsum_ne_top atoms hatom_fin
      have hreal_ineq : (Real.log 9 / 2) * (μ (Ioc (0 : ℝ) (1 / 2))).toReal ≤
          (atoms.map (fun a => a.2 *
            (∫⁻ u in Ioc (0 : ℝ) (1 / 2), dualKernelPos (Real.arccos a.1) u ∂μ).toReal)).sum := by
        have h1 := ENNReal.toReal_mono hR_ne hlint
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hlog9_nn, hR_toReal] at h1
        refine h1.trans_eq ?_
        congr 1
        refine List.map_congr_left fun a ha => ?_
        rw [ENNReal.toReal_ofReal (hatoms a ha).2.2.le]
      -- Extract finite real value `T` of `t_mu μ`
      cases hne_list : atoms with
      | nil => exact absurd hne_list hne
      | cons a₀ rest₀ =>
        have ha₀_mem : a₀ ∈ atoms := by simp [hne_list]
        have ha₀_prop := hatoms a₀ ha₀_mem
        have hθ₀_mem : Real.arccos a₀.1 ∈ Icc (0 : ℝ) Real.pi :=
          ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
        have hPhi₀_le : Phi_mu μ (Real.arccos a₀.1) ≤ t_mu μ :=
          le_iSup₂ (f := fun θ _ => Phi_mu μ θ) (Real.arccos a₀.1) hθ₀_mem
        have hPhi₀_eq : Phi_mu μ (Real.arccos a₀.1) =
            ((-a₀.1 - (Real.log 9 / 2) * (μ (Ioc (0 : ℝ) (1 / 2))).toReal +
              (∫⁻ u in Ioc (0 : ℝ) (1 / 2), dualKernelPos (Real.arccos a₀.1) u ∂μ).toReal : ℝ) : EReal) := by
          unfold Phi_mu
          rw [Real.cos_arccos ha₀_prop.1 (by linarith)]
          conv_lhs => rw [← ENNReal.ofReal_toReal (hatom_fin a₀ ha₀_mem).ne]
          rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_add]
        have hbot : t_mu μ ≠ ⊥ := by
          intro hb
          rw [hb, hPhi₀_eq] at hPhi₀_le
          exact absurd hPhi₀_le (not_le.mpr (EReal.bot_lt_coe _))
        cases ht_eq : t_mu μ with
        | bot => exact absurd ht_eq hbot
        | top => exact absurd ht_eq htop
        | coe T =>
          rw [EReal.coe_le_coe_iff]
          have hper_atom : ∀ a ∈ atoms,
              a.2 * (-a.1 - (Real.log 9 / 2) * (μ (Ioc (0 : ℝ) (1 / 2))).toReal +
                (∫⁻ u in Ioc (0 : ℝ) (1 / 2), dualKernelPos (Real.arccos a.1) u ∂μ).toReal) ≤
              a.2 * T := by
            intro a ha
            have ⟨hx1, hx2, hp⟩ := hatoms a ha
            have hθ_mem : Real.arccos a.1 ∈ Icc (0 : ℝ) Real.pi :=
              ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
            have hle_T : Phi_mu μ (Real.arccos a.1) ≤ (T : EReal) := by
              rw [← ht_eq]
              exact le_iSup₂ (f := fun θ _ => Phi_mu μ θ) (Real.arccos a.1) hθ_mem
            have hPhi_eq : Phi_mu μ (Real.arccos a.1) =
                ((-a.1 - (Real.log 9 / 2) * (μ (Ioc (0 : ℝ) (1 / 2))).toReal +
                  (∫⁻ u in Ioc (0 : ℝ) (1 / 2), dualKernelPos (Real.arccos a.1) u ∂μ).toReal : ℝ) : EReal) := by
              unfold Phi_mu
              rw [Real.cos_arccos hx1 (by linarith)]
              conv_lhs => rw [← ENNReal.ofReal_toReal (hatom_fin a ha).ne]
              rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_add]
            rw [hPhi_eq, EReal.coe_le_coe_iff] at hle_T
            exact mul_le_mul_of_nonneg_left hle_T hp.le
          have htot := list_map_sum_le atoms _ _ hper_atom
          have hlhs_split : (atoms.map (fun a =>
              a.2 * (-a.1 - (Real.log 9 / 2) * (μ (Ioc (0 : ℝ) (1 / 2))).toReal +
                (∫⁻ u in Ioc (0 : ℝ) (1 / 2), dualKernelPos (Real.arccos a.1) u ∂μ).toReal))).sum =
              t_dual - (Real.log 9 / 2) * (μ (Ioc (0 : ℝ) (1 / 2))).toReal * (atoms.map Prod.snd).sum +
                (atoms.map (fun a => a.2 *
                  (∫⁻ u in Ioc (0 : ℝ) (1 / 2), dualKernelPos (Real.arccos a.1) u ∂μ).toReal)).sum := by
            simp only [t_dual]
            have hpt_eq : ∀ a ∈ atoms,
                a.2 * (-a.1 - (Real.log 9 / 2) * (μ (Ioc (0 : ℝ) (1 / 2))).toReal +
                  (∫⁻ u in Ioc (0 : ℝ) (1 / 2), dualKernelPos (Real.arccos a.1) u ∂μ).toReal) =
                (a.2 * (-a.1) - (Real.log 9 / 2) * (μ (Ioc (0 : ℝ) (1 / 2))).toReal * a.2) +
                  a.2 * (∫⁻ u in Ioc (0 : ℝ) (1 / 2), dualKernelPos (Real.arccos a.1) u ∂μ).toReal :=
              fun a _ => by ring
            rw [List.map_congr_left hpt_eq, list_map_sum_add, list_map_sum_sub, list_map_sum_mul_left]
          have hrhs_split : (atoms.map (fun a => a.2 * T)).sum = (atoms.map Prod.snd).sum * T :=
            list_map_sum_mul_right atoms Prod.snd T
          rw [hlhs_split, hrhs_split, hsum1, mul_one, one_mul] at htot
          linarith
  refine ⟨hmain, fun ht_pos => ?_⟩
  have hcmu : ∀ (μ : Measure ℝ), IsFiniteMeasure μ → t_dual / (t_dual + 1) ≤ c_mu μ :=
    fun μ hfin => cOfT_mono_of_pos ht_pos (hmain μ hfin)
  refine ⟨hcmu, ?_⟩
  unfold c_bal
  apply le_csInf
  · exact ⟨c_mu 0, 0, inferInstance, rfl⟩
  · rintro c ⟨μ, hfin, rfl⟩
    exact hcmu μ hfin

/-! ## Section 3: Lemma 4.2 (Two-Region Exact Certification) -/

/-- **Lemma 4.2 (Two-region exact certification of the dual potential inequality)**:
Part (1) certifies `[0, u_0]` analytically via `log(1 + w) ≤ w`; Part (2) provides the
first-order exponential upper bound on `[u_L, u_R] ⊆ [0, 1/2]`. -/
theorem lemma_4_2_two_region_dual (atoms : List (ℝ × ℕ)) {D : ℕ} (hD : 0 < D)
    (hatoms : ∀ a ∈ atoms, -1 ≤ a.1 ∧ a.1 < 1 / 2)
    (_hsumD : (atoms.map Prod.snd).sum = D) :
    let B_sum := (atoms.map (fun a => ((a.2 : ℝ) / (D : ℝ)) * (-4 * (1 - a.1) * (1 + 2 * a.1)))).sum
    let C_sum := (atoms.map (fun a => ((a.2 : ℝ) / (D : ℝ)) * (8 * (1 - a.1)))).sum
    (B_sum < 0 → 0 < C_sum →
      ∀ u ∈ Icc (0 : ℝ) (-B_sum / C_sum), u ≤ 1 / 2 →
        (atoms.map (fun a => ((a.2 : ℝ) / (D : ℝ)) * Real.log (gDual a.1 u))).sum ≤ 0) ∧
    (∀ uL uR : ℝ, 0 ≤ uL → uL < uR → uR ≤ 1 / 2 →
      let m := (uL + uR) / 2
      let h := (uR - uL) / 2
      let E_dual :=
        |(atoms.map (fun a => (a.2 : ℝ) *
            ((16 * (1 - a.1) * m - 4 * (1 - a.1) * (1 + 2 * a.1)) / gDual a.1 m))).sum| * h +
        (atoms.map (fun a => (a.2 : ℝ) * (8 * (1 - a.1) / gDual a.1 m))).sum * h ^ 2
      ∀ u ∈ Icc uL uR,
        (atoms.map (fun a => gDual a.1 u ^ a.2)).prod ≤
          (atoms.map (fun a => gDual a.1 m ^ a.2)).prod * Real.exp E_dual) := by
  intro B_sum C_sum
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  constructor
  · intro hB hC u hu hu_half
    have hterm : ∀ a ∈ atoms,
        ((a.2 : ℝ) / (D : ℝ)) * Real.log (gDual a.1 u) ≤
          ((a.2 : ℝ) / (D : ℝ)) * ((-4 * (1 - a.1) * (1 + 2 * a.1)) * u + (8 * (1 - a.1)) * u ^ 2) := by
      intro a ha
      have hgpos : 0 < gDual a.1 u := gDual_pos_of_lt_half (hatoms a ha).2 hu.1 hu_half
      have hlog : Real.log (gDual a.1 u) ≤ gDual a.1 u - 1 := Real.log_le_sub_one_of_pos hgpos
      have hsub : gDual a.1 u - 1 = (-4 * (1 - a.1) * (1 + 2 * a.1)) * u + (8 * (1 - a.1)) * u ^ 2 := by
        unfold gDual; ring
      rw [hsub] at hlog
      exact mul_le_mul_of_nonneg_left hlog (div_nonneg (Nat.cast_nonneg _) hDR.le)
    have h1 := list_map_sum_le atoms _ _ hterm
    have hquad : (atoms.map (fun a =>
        ((a.2 : ℝ) / (D : ℝ)) * ((-4 * (1 - a.1) * (1 + 2 * a.1)) * u + (8 * (1 - a.1)) * u ^ 2))).sum =
        u * (B_sum + C_sum * u) := by
      simp only [B_sum, C_sum]
      have hpt_eq : ∀ a ∈ atoms,
          ((a.2 : ℝ) / (D : ℝ)) * ((-4 * (1 - a.1) * (1 + 2 * a.1)) * u + (8 * (1 - a.1)) * u ^ 2) =
          (((a.2 : ℝ) / (D : ℝ)) * (-4 * (1 - a.1) * (1 + 2 * a.1))) * u +
            (((a.2 : ℝ) / (D : ℝ)) * (8 * (1 - a.1))) * u ^ 2 := fun a _ => by ring
      rw [List.map_congr_left hpt_eq, list_map_sum_add, list_map_sum_mul_right, list_map_sum_mul_right]
      ring
    rw [hquad] at h1
    have hBCu : B_sum + C_sum * u ≤ 0 := by
      have : u * C_sum ≤ -B_sum := (le_div_iff₀ hC).mp hu.2
      linarith
    exact h1.trans (mul_nonpos_of_nonneg_of_nonpos hu.1 hBCu)
  · intro uL uR huL hLR huR m h E_dual u hu
    set δ := u - m
    have hh_pos : 0 < h := by simp only [h]; linarith
    have hm_mem : m ∈ Icc (0 : ℝ) (1 / 2) := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
    have hu_mem : u ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hδ_abs : |δ| ≤ h := by
      rw [abs_le]; simp only [δ, m, h]; constructor <;> linarith [hu.1, hu.2]
    have hδ_sq : δ ^ 2 ≤ h ^ 2 := by
      rw [← sq_abs δ]; exact pow_le_pow_left₀ (abs_nonneg δ) hδ_abs 2
    have hterm : ∀ a ∈ atoms,
        (a.2 : ℝ) * Real.log (gDual a.1 u) ≤
          (a.2 : ℝ) * Real.log (gDual a.1 m) +
          (a.2 : ℝ) * ((16 * (1 - a.1) * m - 4 * (1 - a.1) * (1 + 2 * a.1)) / gDual a.1 m) * δ +
          (a.2 : ℝ) * (8 * (1 - a.1) / gDual a.1 m) * h ^ 2 := by
      intro a ha
      have hgm_pos : 0 < gDual a.1 m := gDual_pos_of_lt_half (hatoms a ha).2 hm_mem.1 hm_mem.2
      have hgu_pos : 0 < gDual a.1 u := gDual_pos_of_lt_half (hatoms a ha).2 hu_mem.1 hu_mem.2
      have hexp : gDual a.1 u =
          gDual a.1 m + (16 * (1 - a.1) * m - 4 * (1 - a.1) * (1 + 2 * a.1)) * δ +
            8 * (1 - a.1) * δ ^ 2 := by
        unfold gDual; simp only [δ]; ring
      have hdiv : gDual a.1 u / gDual a.1 m - 1 =
          ((16 * (1 - a.1) * m - 4 * (1 - a.1) * (1 + 2 * a.1)) / gDual a.1 m) * δ +
            (8 * (1 - a.1) / gDual a.1 m) * δ ^ 2 := by
        rw [hexp]; field_simp [hgm_pos.ne']; ring
      have hlog : Real.log (gDual a.1 u) - Real.log (gDual a.1 m) ≤
          gDual a.1 u / gDual a.1 m - 1 := by
        rw [← Real.log_div hgu_pos.ne' hgm_pos.ne']
        exact Real.log_le_sub_one_of_pos (div_pos hgu_pos hgm_pos)
      have hc_nn : 0 ≤ 8 * (1 - a.1) / gDual a.1 m := by
        have : 0 < 1 - a.1 := by linarith [(hatoms a ha).2]
        exact div_nonneg (by linarith) hgm_pos.le
      have hquad_le : (8 * (1 - a.1) / gDual a.1 m) * δ ^ 2 ≤ (8 * (1 - a.1) / gDual a.1 m) * h ^ 2 :=
        mul_le_mul_of_nonneg_left hδ_sq hc_nn
      have hlog1 : Real.log (gDual a.1 u) ≤ Real.log (gDual a.1 m) +
          ((16 * (1 - a.1) * m - 4 * (1 - a.1) * (1 + 2 * a.1)) / gDual a.1 m) * δ +
          (8 * (1 - a.1) / gDual a.1 m) * h ^ 2 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hlog1 (Nat.cast_nonneg a.2)
      linarith
    have hlog_prod : ∀ (l : List (ℝ × ℕ)) (s : ℝ), (∀ a ∈ l, 0 < gDual a.1 s) →
        0 < (l.map (fun a => gDual a.1 s ^ a.2)).prod ∧
        Real.log (l.map (fun a => gDual a.1 s ^ a.2)).prod =
          (l.map (fun a => (a.2 : ℝ) * Real.log (gDual a.1 s))).sum := by
      intro l s hl
      induction l with
      | nil => simp
      | cons a rest ih =>
        have ha_pos : 0 < gDual a.1 s ^ a.2 := pow_pos (hl a (by simp)) a.2
        obtain ⟨hr_pos, hr_log⟩ := ih (fun b hb => hl b (by simp [hb]))
        simp only [List.map_cons, List.prod_cons, List.sum_cons]
        exact ⟨mul_pos ha_pos hr_pos, by rw [Real.log_mul ha_pos.ne' hr_pos.ne', Real.log_pow, hr_log]⟩
    obtain ⟨hpm_pos, hpm_log⟩ := hlog_prod atoms m (fun a ha => gDual_pos_of_lt_half (hatoms a ha).2 hm_mem.1 hm_mem.2)
    obtain ⟨hpu_pos, hpu_log⟩ := hlog_prod atoms u (fun a ha => gDual_pos_of_lt_half (hatoms a ha).2 hu_mem.1 hu_mem.2)
    have htot := list_map_sum_le atoms _ _ hterm
    have hrhs_split : (atoms.map (fun a =>
        (a.2 : ℝ) * Real.log (gDual a.1 m) +
        (a.2 : ℝ) * ((16 * (1 - a.1) * m - 4 * (1 - a.1) * (1 + 2 * a.1)) / gDual a.1 m) * δ +
        (a.2 : ℝ) * (8 * (1 - a.1) / gDual a.1 m) * h ^ 2)).sum =
        (atoms.map (fun a => (a.2 : ℝ) * Real.log (gDual a.1 m))).sum +
        (atoms.map (fun a => (a.2 : ℝ) *
            ((16 * (1 - a.1) * m - 4 * (1 - a.1) * (1 + 2 * a.1)) / gDual a.1 m))).sum * δ +
        (atoms.map (fun a => (a.2 : ℝ) * (8 * (1 - a.1) / gDual a.1 m))).sum * h ^ 2 := by
      rw [list_map_sum_add, list_map_sum_add, list_map_sum_mul_right, list_map_sum_mul_right]
    rw [hrhs_split] at htot
    set S_lin := (atoms.map (fun a => (a.2 : ℝ) *
        ((16 * (1 - a.1) * m - 4 * (1 - a.1) * (1 + 2 * a.1)) / gDual a.1 m))).sum
    have hlin_bd : S_lin * δ ≤ |S_lin| * h := by
      have h1 : |S_lin * δ| ≤ |S_lin| * h := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hδ_abs (abs_nonneg S_lin)
      exact (abs_le.mp h1).2
    have hlog_final : Real.log (atoms.map (fun a => gDual a.1 u ^ a.2)).prod ≤
        Real.log ((atoms.map (fun a => gDual a.1 m ^ a.2)).prod * Real.exp E_dual) := by
      rw [Real.log_mul hpm_pos.ne' (Real.exp_pos _).ne', Real.log_exp, hpu_log, hpm_log]
      simp only [E_dual]
      linarith
    exact (Real.log_le_log_iff hpu_pos (mul_pos hpm_pos (Real.exp_pos _))).mp hlog_final

/-! ## Section 4: Pure-Kernel 18-Atom / 118-Interval Dual Certificate -/

/-- Scale denominator `2000` for dual atom locations `x_j = xN / 2000`. -/
def DUAL_XD : ℕ := 2000

/-- Exact 18 dual atoms `(xN, a_j)` with `x_j = xN / 2000` and `∑ a_j = 100000`. -/
def dualAtomsInt : List (ℤ × ℕ) :=
  [(-1900, 1584), (-1800, 32077), (-1000, 108), (-800, 23604), (0, 13872),
   (200, 298), (400, 7081), (600, 5528), (720, 2547), (800, 3947),
   (880, 2655), (920, 1769), (950, 1478), (970, 1228), (984, 806),
   (992, 708), (996, 100), (999, 610)]

/-- Three 6-atom chunks partitioning `dualAtomsInt` for shallow kernel `PosDyadic` multiplication. -/
def dualAtoms1 : List (ℤ × ℕ) :=
  [(-1900, 1584), (-1800, 32077), (-1000, 108), (-800, 23604), (0, 13872), (200, 298)]

def dualAtoms2 : List (ℤ × ℕ) :=
  [(400, 7081), (600, 5528), (720, 2547), (800, 3947), (880, 2655), (920, 1769)]

def dualAtoms3 : List (ℤ × ℕ) :=
  [(950, 1478), (970, 1228), (984, 806), (992, 708), (996, 100), (999, 610)]

private theorem dualAtomsInt_eq_append :
    dualAtomsInt = dualAtoms1 ++ dualAtoms2 ++ dualAtoms3 := rfl

/-- Exact 119 grid indices `0..1024` partitioning `[u_0, 1/2]` into 118 subintervals,
split into 4 overlapping chunks of at most 30 intervals each for shallow pure-kernel reduction. -/
def dualPts1 : List ℕ :=
  [0, 1, 2, 4, 6, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60, 64, 72, 80,
   88, 96, 104, 112, 120, 128, 136, 144, 152]

def dualPts2 : List ℕ :=
  [152, 160, 168, 176, 184, 192, 200, 208, 216, 224, 232, 240, 248, 256, 264, 272, 280,
   288, 304, 320, 336, 352, 368, 384, 400, 416, 432, 448, 464, 480, 496]

def dualPts3 : List ℕ :=
  [496, 512, 528, 544, 560, 576, 592, 608, 624, 640, 656, 672, 688, 704, 720, 736, 752,
   768, 784, 800, 816, 832, 840, 848, 856, 864, 872, 880, 888, 896]

def dualPts4 : List ℕ :=
  [896, 904, 912, 920, 928, 936, 944, 952, 960, 968, 976, 980, 984, 988, 992, 996, 1000,
   1004, 1008, 1010, 1012, 1014, 1016, 1018, 1019, 1020, 1021, 1022, 1023, 1024]

def DUAL_A0 : ℕ := 76488771
def DUAL_A1 : ℕ := 129887795000
def DUAL_UDEN : ℕ := 1024 * 259775590000

/-- Grid point `u(k) = (A0 * (1024 - k) + A1 * k) / U_DEN` mapping `0 ↦ u_0` and `1024 ↦ 1/2`. -/
def dualGridNum (k : ℕ) : ℕ := DUAL_A0 * (1024 - k) + DUAL_A1 * k

/-- Recursive pure-kernel accumulator across the dual atoms on one interval `[uL, uR]`.
Returns `(ok, linLo, linHi, quadHi, prodHi)`. -/
def dualAtomLoop (mN mD hN : ℕ) : List (ℤ × ℕ) → Bool × ℤ × ℤ × ℕ × PosDyadic
  | [] => (true, 0, 0, 0, PosDyadic.one)
  | (xN, aj) :: rest =>
    let xD : ℤ := (DUAL_XD : ℤ)
    let cN : ℤ := 8 * xD * (xD - xN)
    let bN : ℤ := -4 * (xD - xN) * (xD + 2 * xN)
    let fmN : ℤ := cN * (mN : ℤ) ^ 2 + bN * (mN : ℤ) * (mD : ℤ) + (xD * (mD : ℤ)) ^ 2
    let fpmN : ℤ := 2 * cN * (mN : ℤ) + bN * (mD : ℤ)
    let ok1 := decide (0 < fmN ∧ 0 < cN)
    let fmNat := fmN.toNat
    let linLo1 := intDivFloor ((aj : ℤ) * fpmN * (hN : ℤ) * (E_SCALE : ℤ)) fmNat
    let linHi1 := intDivCeil ((aj : ℤ) * fpmN * (hN : ℤ) * (E_SCALE : ℤ)) fmNat
    let quadHi1 := natDivCeil (aj * cN.toNat * hN ^ 2 * E_SCALE) fmNat
    let gHi1 := PosDyadic.divNatHi B_BITS fmNat ((DUAL_XD * mD) ^ 2)
    let prodHi1 := PosDyadic.powHi B_BITS gHi1 aj
    match dualAtomLoop mN mD hN rest with
    | (okT, loT, hiT, qT, pT) =>
      (ok1 && okT,
       linLo1 + loT,
       linHi1 + hiT,
       quadHi1 + qT,
       PosDyadic.mulHi B_BITS prodHi1 pT)

/-- Pure-kernel checker for a single grid subinterval `[u(kL), u(kR)]`. -/
def dualCheckInterval (kL kR : ℕ) : Bool :=
  if decide (kL < kR ∧ kR ≤ 1024) then
    let uLN := dualGridNum kL
    let uRN := dualGridNum kR
    let mN := uLN + uRN
    let mD := 2 * DUAL_UDEN
    let hN := uRN - uLN
    match dualAtomLoop mN mD hN dualAtoms1,
          dualAtomLoop mN mD hN dualAtoms2,
          dualAtomLoop mN mD hN dualAtoms3 with
    | (ok1, lo1, hi1, q1, p1), (ok2, lo2, hi2, q2, p2), (ok3, lo3, hi3, q3, p3) =>
      if ok1 && ok2 && ok3 then
        let lo := lo1 + lo2 + lo3
        let hi := hi1 + hi2 + hi3
        let q := q1 + q2 + q3
        let p := PosDyadic.mulHi B_BITS (PosDyadic.mulHi B_BITS p1 p2) p3
        let E_hi : ℕ := max lo.natAbs hi.natAbs + q
        let expHi := expNatHi B_BITS K_EXP E_hi E_SCALE
        let totHi := PosDyadic.mulHi B_BITS p expHi
        PosDyadic.leCheck totHi PosDyadic.one
      else false
  else false

/-- Pure-kernel certification of all 118 dyadic subintervals of `[u_0, 1/2]` in 4 chunks. -/
theorem dual_intervals_ok_1 : checkIntervalList dualCheckInterval dualPts1 = true := by decide
theorem dual_intervals_ok_2 : checkIntervalList dualCheckInterval dualPts2 = true := by decide
theorem dual_intervals_ok_3 : checkIntervalList dualCheckInterval dualPts3 = true := by decide
theorem dual_intervals_ok_4 : checkIntervalList dualCheckInterval dualPts4 = true := by decide

theorem dual_intervals_ok :
    checkIntervalList dualCheckInterval dualPts1 = true ∧
    checkIntervalList dualCheckInterval dualPts2 = true ∧
    checkIntervalList dualCheckInterval dualPts3 = true ∧
    checkIntervalList dualCheckInterval dualPts4 = true :=
  ⟨dual_intervals_ok_1, dual_intervals_ok_2, dual_intervals_ok_3, dual_intervals_ok_4⟩

private theorem dualAtomLoop_prod_nonneg {mN mD hN : ℕ} (hmD : 0 < mD)
    (atoms : List (ℤ × ℕ)) (hok : (dualAtomLoop mN mD hN atoms).1 = true) :
    0 ≤ ((atoms.map (fun b => ((b.1 : ℝ) / (DUAL_XD : ℝ), b.2))).map
        (fun b => gDual b.1 ((mN : ℝ) / (mD : ℝ)) ^ b.2)).prod := by
  have hmDR : (0 : ℝ) < (mD : ℝ) := Nat.cast_pos.mpr hmD
  have hXDR : (0 : ℝ) < (DUAL_XD : ℝ) := by unfold DUAL_XD; norm_num
  induction atoms with
  | nil => simp
  | cons b bs ih =>
    simp only [dualAtomLoop, Bool.and_eq_true] at hok
    have hbpos : 0 < (8 * (DUAL_XD : ℤ) * ((DUAL_XD : ℤ) - b.1) * (mN : ℤ) ^ 2 +
        -4 * ((DUAL_XD : ℤ) - b.1) * ((DUAL_XD : ℤ) + 2 * b.1) * (mN : ℤ) * (mD : ℤ) +
        ((DUAL_XD : ℤ) * (mD : ℤ)) ^ 2) := (of_decide_eq_true hok.1).1
    have hbg_eq : gDual ((b.1 : ℝ) / (DUAL_XD : ℝ)) ((mN : ℝ) / (mD : ℝ)) =
        ((8 * (DUAL_XD : ℤ) * ((DUAL_XD : ℤ) - b.1) * (mN : ℤ) ^ 2 +
          -4 * ((DUAL_XD : ℤ) - b.1) * ((DUAL_XD : ℤ) + 2 * b.1) * (mN : ℤ) * (mD : ℤ) +
          ((DUAL_XD : ℤ) * (mD : ℤ)) ^ 2 : ℤ) : ℝ) / (((DUAL_XD * mD : ℕ) : ℝ) ^ 2) := by
      unfold gDual; push_cast; field_simp [hXDR.ne', hmDR.ne']; ring
    have hbg_nn : 0 ≤ gDual ((b.1 : ℝ) / (DUAL_XD : ℝ)) ((mN : ℝ) / (mD : ℝ)) := by
      rw [hbg_eq]
      exact div_nonneg (by exact_mod_cast hbpos.le) (by positivity)
    simp only [List.map_cons, List.prod_cons]
    exact mul_nonneg (pow_nonneg hbg_nn b.2) (ih hok.2)

private theorem dualAtomLoop_sound {mN mD hN : ℕ} (hmD : 0 < mD)
    (atoms : List (ℤ × ℕ))
    (hok : (dualAtomLoop mN mD hN atoms).1 = true) :
    let res := dualAtomLoop mN mD hN atoms
    let m : ℝ := (mN : ℝ) / (mD : ℝ)
    let h : ℝ := (hN : ℝ) / (mD : ℝ)
    let aR : List (ℝ × ℕ) := atoms.map (fun a => ((a.1 : ℝ) / (DUAL_XD : ℝ), a.2))
    ((res.2.1 : ℝ) / (E_SCALE : ℝ) ≤
      (aR.map (fun a => (a.2 : ℝ) *
        ((16 * (1 - a.1) * m - 4 * (1 - a.1) * (1 + 2 * a.1)) / gDual a.1 m))).sum * h ∧
     (aR.map (fun a => (a.2 : ℝ) *
        ((16 * (1 - a.1) * m - 4 * (1 - a.1) * (1 + 2 * a.1)) / gDual a.1 m))).sum * h ≤
      (res.2.2.1 : ℝ) / (E_SCALE : ℝ)) ∧
    ((aR.map (fun a => (a.2 : ℝ) * (8 * (1 - a.1) / gDual a.1 m))).sum * h ^ 2 ≤
      (res.2.2.2.1 : ℝ) / (E_SCALE : ℝ)) ∧
    ((aR.map (fun a => gDual a.1 m ^ a.2)).prod ≤ res.2.2.2.2.val) := by
  have hmDR : (0 : ℝ) < (mD : ℝ) := Nat.cast_pos.mpr hmD
  have hXDR : (0 : ℝ) < (DUAL_XD : ℝ) := by unfold DUAL_XD; norm_num
  have hES_pos : (0 : ℝ) < (E_SCALE : ℝ) := Nat.cast_pos.mpr E_SCALE_pos
  induction atoms with
  | nil => simp [dualAtomLoop]
  | cons a rest ih =>
    rcases a with ⟨xN, aj⟩
    simp only [dualAtomLoop, Bool.and_eq_true] at hok
    rcases hok with ⟨hok1, hokTail⟩
    have hrest := ih hokTail
    rcases hrest with ⟨⟨hlinLo_r, hlinHi_r⟩, hquad_r, hprod_r⟩
    set xD : ℤ := (DUAL_XD : ℤ)
    set cN : ℤ := 8 * xD * (xD - xN)
    set bN : ℤ := -4 * (xD - xN) * (xD + 2 * xN)
    set fmN : ℤ := cN * (mN : ℤ) ^ 2 + bN * (mN : ℤ) * (mD : ℤ) + (xD * (mD : ℤ)) ^ 2
    set fpmN : ℤ := 2 * cN * (mN : ℤ) + bN * (mD : ℤ)
    have hpos_int : 0 < fmN ∧ 0 < cN := of_decide_eq_true hok1
    have hfmNat_pos : 0 < fmN.toNat := by omega
    have hfm_cast : (fmN.toNat : ℝ) = (fmN : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hpos_int.1.le
    have hcN_cast : (cN.toNat : ℝ) = (cN : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hpos_int.2.le
    have hfmR_pos : (0 : ℝ) < (fmN : ℝ) := by exact_mod_cast hpos_int.1
    set x : ℝ := (xN : ℝ) / (DUAL_XD : ℝ)
    set m : ℝ := (mN : ℝ) / (mD : ℝ)
    set h : ℝ := (hN : ℝ) / (mD : ℝ)
    have hg_eq : gDual x m = (fmN : ℝ) / (((DUAL_XD * mD : ℕ) : ℝ) ^ 2) := by
      unfold gDual
      simp only [x, m, fmN, cN, bN, xD]
      push_cast
      field_simp [hXDR.ne', hmDR.ne']
      ring
    have hlin_eq : ((16 * (1 - x) * m - 4 * (1 - x) * (1 + 2 * x)) / gDual x m) * h =
        (fpmN : ℝ) * (hN : ℝ) / (fmN : ℝ) := by
      rw [hg_eq]
      simp only [x, m, h, fpmN, cN, bN, xD]
      push_cast
      field_simp [hXDR.ne', hmDR.ne', hfmR_pos.ne']
      ring
    have hquad_eq : (8 * (1 - x) / gDual x m) * h ^ 2 =
        (cN : ℝ) * (hN : ℝ) ^ 2 / (fmN : ℝ) := by
      rw [hg_eq]
      simp only [x, h, cN, xD]
      push_cast
      field_simp [hXDR.ne', hmDR.ne', hfmR_pos.ne']
    have hlinLo1 : (intDivFloor ((aj : ℤ) * fpmN * (hN : ℤ) * (E_SCALE : ℤ)) fmN.toNat : ℝ) /
        (E_SCALE : ℝ) ≤ (aj : ℝ) * ((fpmN : ℝ) * (hN : ℝ) / (fmN : ℝ)) := by
      have h1 := intDivFloor_le ((aj : ℤ) * fpmN * (hN : ℤ) * (E_SCALE : ℤ)) hfmNat_pos
      have hdiv := div_le_div_of_nonneg_right h1 hES_pos.le
      refine hdiv.trans_eq ?_
      rw [hfm_cast]; push_cast
      field_simp [hES_pos.ne', hfmR_pos.ne']
    have hlinHi1 : (aj : ℝ) * ((fpmN : ℝ) * (hN : ℝ) / (fmN : ℝ)) ≤
        (intDivCeil ((aj : ℤ) * fpmN * (hN : ℤ) * (E_SCALE : ℤ)) fmN.toNat : ℝ) / (E_SCALE : ℝ) := by
      have h1 := le_intDivCeil ((aj : ℤ) * fpmN * (hN : ℤ) * (E_SCALE : ℤ)) hfmNat_pos
      have hdiv := div_le_div_of_nonneg_right h1 hES_pos.le
      refine Eq.trans_le ?_ hdiv
      rw [hfm_cast]; push_cast
      field_simp [hES_pos.ne', hfmR_pos.ne']
    have hquad1 : (aj : ℝ) * ((cN : ℝ) * (hN : ℝ) ^ 2 / (fmN : ℝ)) ≤
        (natDivCeil (aj * cN.toNat * hN ^ 2 * E_SCALE) fmN.toNat : ℝ) / (E_SCALE : ℝ) := by
      have h1 := le_natDivCeil (aj * cN.toNat * hN ^ 2 * E_SCALE) hfmNat_pos
      have hdiv := div_le_div_of_nonneg_right h1 hES_pos.le
      refine Eq.trans_le ?_ hdiv
      rw [hfm_cast, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, hcN_cast]
      field_simp [hES_pos.ne', hfmR_pos.ne']
    have hprod1 : gDual x m ^ aj ≤
        (PosDyadic.powHi B_BITS (PosDyadic.divNatHi B_BITS fmN.toNat ((DUAL_XD * mD) ^ 2)) aj).val := by
      have hden_pos : 0 < (DUAL_XD * mD) ^ 2 := pow_pos (mul_pos (by unfold DUAL_XD; decide) hmD) 2
      have hbase : gDual x m ≤ (PosDyadic.divNatHi B_BITS fmN.toNat ((DUAL_XD * mD) ^ 2)).val := by
        rw [hg_eq, ← hfm_cast]
        simpa [Nat.cast_pow] using PosDyadic.le_divNatHi B_BITS fmN.toNat ((DUAL_XD * mD) ^ 2) hden_pos
      have hg_nn : 0 ≤ gDual x m := by rw [hg_eq]; positivity
      exact (pow_le_pow_left₀ hg_nn hbase aj).trans (PosDyadic.le_powHi B_BITS _ aj)
    have hprod_rest_nn : 0 ≤ ((rest.map (fun b => ((b.1 : ℝ) / (DUAL_XD : ℝ), b.2))).map
        (fun b => gDual b.1 m ^ b.2)).prod :=
      dualAtomLoop_prod_nonneg hmD rest hokTail
    have hlin_head :
        (aj : ℝ) * ((16 * (1 - x) * m - 4 * (1 - x) * (1 + 2 * x)) / gDual x m) * h =
          (aj : ℝ) * ((fpmN : ℝ) * (hN : ℝ) / (fmN : ℝ)) := by
      rw [mul_assoc, hlin_eq]
    have hquad_head :
        (aj : ℝ) * (8 * (1 - x) / gDual x m) * h ^ 2 =
          (aj : ℝ) * ((cN : ℝ) * (hN : ℝ) ^ 2 / (fmN : ℝ)) := by
      rw [mul_assoc, hquad_eq]
    dsimp only
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [dualAtomLoop, List.map_cons, List.sum_cons, Int.cast_add, add_mul, add_div]
      change _ ≤ (aj : ℝ) * ((16 * (1 - x) * m - 4 * (1 - x) * (1 + 2 * x)) / gDual x m) * h + _
      rw [hlin_head]
      exact add_le_add hlinLo1 hlinLo_r
    · simp only [dualAtomLoop, List.map_cons, List.sum_cons, Int.cast_add, add_mul, add_div]
      change (aj : ℝ) * ((16 * (1 - x) * m - 4 * (1 - x) * (1 + 2 * x)) / gDual x m) * h + _ ≤ _
      rw [hlin_head]
      exact add_le_add hlinHi1 hlinHi_r
    · simp only [dualAtomLoop, List.map_cons, List.sum_cons, Nat.cast_add, add_mul, add_div]
      change (aj : ℝ) * (8 * (1 - x) / gDual x m) * h ^ 2 + _ ≤ _
      rw [hquad_head]
      exact add_le_add hquad1 hquad_r
    · simp only [dualAtomLoop, List.map_cons, List.prod_cons]
      have hpm : gDual x m ^ aj * ((rest.map (fun b => ((b.1 : ℝ) / (DUAL_XD : ℝ), b.2))).map
            (fun b => gDual b.1 m ^ b.2)).prod ≤
          (PosDyadic.powHi B_BITS (PosDyadic.divNatHi B_BITS fmN.toNat ((DUAL_XD * mD) ^ 2)) aj).val *
            (dualAtomLoop mN mD hN rest).2.2.2.2.val :=
        mul_le_mul hprod1 hprod_r hprod_rest_nn (PosDyadic.val_nonneg _)
      exact hpm.trans (PosDyadic.le_mulHi B_BITS _ _)

/-- The 18 dual atoms as `(x_j, a_j) : ℝ × ℕ`. -/
noncomputable def dualAtomsRealNat : List (ℝ × ℕ) :=
  dualAtomsInt.map (fun a => ((a.1 : ℝ) / (DUAL_XD : ℝ), a.2))

/-- The 18 dual atoms as probability weights `(x_j, a_j / 100000) : ℝ × ℝ`. -/
noncomputable def dualAtomsProb : List (ℝ × ℝ) :=
  dualAtomsInt.map (fun a => ((a.1 : ℝ) / (DUAL_XD : ℝ), (a.2 : ℝ) / 100000))

private theorem dualAtomsRealNat_bounds :
    ∀ a ∈ dualAtomsRealNat, -1 ≤ a.1 ∧ a.1 < 1 / 2 := by
  intro a ha
  unfold dualAtomsRealNat dualAtomsInt DUAL_XD at ha
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem dualAtomsInt_sum_eq : (dualAtomsInt.map Prod.snd).sum = 100000 := by decide

private theorem dualAtomsRealNat_sum_eq : (dualAtomsRealNat.map Prod.snd).sum = 100000 := by
  unfold dualAtomsRealNat; rw [List.map_map]; exact dualAtomsInt_sum_eq

private theorem dual_B_sum_eq :
    (dualAtomsRealNat.map (fun a => ((a.2 : ℝ) / 100000) * (-4 * (1 - a.1) * (1 + 2 * a.1)))).sum =
      -(76488771 : ℝ) / 25000000000 := by
  unfold dualAtomsRealNat dualAtomsInt DUAL_XD
  norm_num

private theorem dual_C_sum_eq :
    (dualAtomsRealNat.map (fun a => ((a.2 : ℝ) / 100000) * (8 * (1 - a.1)))).sum =
      (25977559 : ℝ) / 2500000 := by
  unfold dualAtomsRealNat dualAtomsInt DUAL_XD
  norm_num

private theorem dual_t_eq :
    (dualAtomsProb.map (fun a => a.2 * (-a.1))).sum = 5977559 / 20000000 := by
  unfold dualAtomsProb dualAtomsInt DUAL_XD
  norm_num

private theorem dual_prob_sum_eq : (dualAtomsProb.map Prod.snd).sum = 1 := by
  unfold dualAtomsProb dualAtomsInt
  norm_num

private theorem dualCheckInterval_sound {kL kR : ℕ}
    (hchk : dualCheckInterval kL kR = true) :
    ∀ u ∈ Icc ((dualGridNum kL : ℝ) / (DUAL_UDEN : ℝ)) ((dualGridNum kR : ℝ) / (DUAL_UDEN : ℝ)),
      (dualAtomsProb.map (fun a => a.2 * Real.log (gDual a.1 u))).sum ≤ 0 := by
  unfold dualCheckInterval at hchk
  by_cases hkr : kL < kR ∧ kR ≤ 1024
  · have hdec : decide (kL < kR ∧ kR ≤ 1024) = true := decide_eq_true hkr
    simp only [hdec, ↓reduceIte] at hchk
    set uLN := dualGridNum kL
    set uRN := dualGridNum kR
    set mN := uLN + uRN
    set mD := 2 * DUAL_UDEN
    set hN := uRN - uLN
    have hUD_pos : (0 : ℝ) < (DUAL_UDEN : ℝ) := by unfold DUAL_UDEN; norm_num
    have hmD_pos : 0 < mD := by unfold mD DUAL_UDEN; decide
    have huL_lt_uR_nat : uLN < uRN := by
      simp only [uLN, uRN, dualGridNum, DUAL_A0, DUAL_A1]; omega
    have huL_lt_uR : (uLN : ℝ) / (DUAL_UDEN : ℝ) < (uRN : ℝ) / (DUAL_UDEN : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast huL_lt_uR_nat) hUD_pos
    have huR_le_half : (uRN : ℝ) / (DUAL_UDEN : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hUD_pos (by norm_num)]
      have hnat : uRN * 2 ≤ 1 * DUAL_UDEN := by
        simp only [uRN, dualGridNum, DUAL_A0, DUAL_A1, DUAL_UDEN]; omega
      exact_mod_cast hnat
    rcases hr1 : dualAtomLoop mN mD hN dualAtoms1 with ⟨ok1, lo1, hi1, q1, p1⟩
    rcases hr2 : dualAtomLoop mN mD hN dualAtoms2 with ⟨ok2, lo2, hi2, q2, p2⟩
    rcases hr3 : dualAtomLoop mN mD hN dualAtoms3 with ⟨ok3, lo3, hi3, q3, p3⟩
    rw [hr1, hr2, hr3] at hchk
    by_cases hok : (ok1 && ok2 && ok3) = true
    · simp only [hok, ↓reduceIte] at hchk
      have hok' : ok1 = true ∧ ok2 = true ∧ ok3 = true := by
        simpa [Bool.and_eq_true, and_assoc] using hok
      have hloop1 := dualAtomLoop_sound hmD_pos dualAtoms1 (by rw [hr1]; exact hok'.1)
      have hloop2 := dualAtomLoop_sound hmD_pos dualAtoms2 (by rw [hr2]; exact hok'.2.1)
      have hloop3 := dualAtomLoop_sound hmD_pos dualAtoms3 (by rw [hr3]; exact hok'.2.2)
      rw [hr1] at hloop1
      rw [hr2] at hloop2
      rw [hr3] at hloop3
      rcases hloop1 with ⟨⟨hlinLo1, hlinHi1⟩, hquad1, hprod1⟩
      rcases hloop2 with ⟨⟨hlinLo2, hlinHi2⟩, hquad2, hprod2⟩
      rcases hloop3 with ⟨⟨hlinLo3, hlinHi3⟩, hquad3, hprod3⟩
      have hnn2 := dualAtomLoop_prod_nonneg hmD_pos dualAtoms2 (by rw [hr2]; exact hok'.2.1)
      have hnn3 := dualAtomLoop_prod_nonneg hmD_pos dualAtoms3 (by rw [hr3]; exact hok'.2.2)
      have hR_split : dualAtomsRealNat =
          (dualAtoms1.map (fun a => ((a.1 : ℝ) / (DUAL_XD : ℝ), a.2))) ++
          (dualAtoms2.map (fun a => ((a.1 : ℝ) / (DUAL_XD : ℝ), a.2))) ++
          (dualAtoms3.map (fun a => ((a.1 : ℝ) / (DUAL_XD : ℝ), a.2))) := by
        unfold dualAtomsRealNat
        rw [dualAtomsInt_eq_append, List.map_append, List.map_append]
      have hES_pos : (0 : ℝ) < (E_SCALE : ℝ) := Nat.cast_pos.mpr E_SCALE_pos
      have hm_eq : ((uLN : ℝ) / (DUAL_UDEN : ℝ) + (uRN : ℝ) / (DUAL_UDEN : ℝ)) / 2 =
          (mN : ℝ) / (mD : ℝ) := by
        simp only [mN, mD]; push_cast; field_simp [hUD_pos.ne']
      have hhN_cast : (hN : ℝ) = (uRN : ℝ) - (uLN : ℝ) := by
        simp only [hN]; exact_mod_cast Nat.cast_sub huL_lt_uR_nat.le
      have hh_eq : ((uRN : ℝ) / (DUAL_UDEN : ℝ) - (uLN : ℝ) / (DUAL_UDEN : ℝ)) / 2 =
          (hN : ℝ) / (mD : ℝ) := by
        rw [hhN_cast]; simp only [mD]; push_cast; field_simp [hUD_pos.ne']
      have hh_pos : 0 < (hN : ℝ) / (mD : ℝ) :=
        div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hmD_pos)
      set S_lin := (dualAtomsRealNat.map (fun a => (a.2 : ℝ) *
          ((16 * (1 - a.1) * ((mN : ℝ) / (mD : ℝ)) - 4 * (1 - a.1) * (1 + 2 * a.1)) /
            gDual a.1 ((mN : ℝ) / (mD : ℝ))))).sum
      set lo : ℤ := lo1 + lo2 + lo3
      set hi : ℤ := hi1 + hi2 + hi3
      set q : ℕ := q1 + q2 + q3
      set p : PosDyadic := PosDyadic.mulHi B_BITS (PosDyadic.mulHi B_BITS p1 p2) p3
      have hlinLo : (lo : ℝ) / (E_SCALE : ℝ) ≤ S_lin * ((hN : ℝ) / (mD : ℝ)) := by
        simp only [lo, S_lin, hR_split, List.map_append, List.sum_append, Int.cast_add, add_div, add_mul]
        exact add_le_add (add_le_add hlinLo1 hlinLo2) hlinLo3
      have hlinHi : S_lin * ((hN : ℝ) / (mD : ℝ)) ≤ (hi : ℝ) / (E_SCALE : ℝ) := by
        simp only [hi, S_lin, hR_split, List.map_append, List.sum_append, Int.cast_add, add_div, add_mul]
        exact add_le_add (add_le_add hlinHi1 hlinHi2) hlinHi3
      have hquad : (dualAtomsRealNat.map (fun a => (a.2 : ℝ) *
          (8 * (1 - a.1) / gDual a.1 ((mN : ℝ) / (mD : ℝ))))).sum * ((hN : ℝ) / (mD : ℝ)) ^ 2 ≤
          (q : ℝ) / (E_SCALE : ℝ) := by
        simp only [q, hR_split, List.map_append, List.sum_append, Nat.cast_add, add_div, add_mul]
        exact add_le_add (add_le_add hquad1 hquad2) hquad3
      have hprod : (dualAtomsRealNat.map (fun a => gDual a.1 ((mN : ℝ) / (mD : ℝ)) ^ a.2)).prod ≤ p.val := by
        simp only [p, hR_split, List.map_append, List.prod_append]
        have h12 := (mul_le_mul hprod1 hprod2 hnn2 (PosDyadic.val_nonneg p1)).trans
          (PosDyadic.le_mulHi B_BITS p1 p2)
        exact (mul_le_mul h12 hprod3 hnn3 (PosDyadic.val_nonneg _)).trans
          (PosDyadic.le_mulHi B_BITS _ p3)
      have hS_abs : |S_lin| * ((hN : ℝ) / (mD : ℝ)) ≤
          ((max lo.natAbs hi.natAbs : ℕ) : ℝ) / (E_SCALE : ℝ) := by
        have habs : |S_lin * ((hN : ℝ) / (mD : ℝ))| = |S_lin| * ((hN : ℝ) / (mD : ℝ)) := by
          rw [abs_mul, abs_of_pos hh_pos]
        rw [← habs]
        exact abs_le_max_natAbs_div hES_pos hlinLo hlinHi
      set E_hi : ℕ := max lo.natAbs hi.natAbs + q
      set E_exact := |S_lin| * ((hN : ℝ) / (mD : ℝ)) +
        (dualAtomsRealNat.map (fun a => (a.2 : ℝ) *
          (8 * (1 - a.1) / gDual a.1 ((mN : ℝ) / (mD : ℝ))))).sum * ((hN : ℝ) / (mD : ℝ)) ^ 2
      have hE_le : E_exact ≤ (E_hi : ℝ) / (E_SCALE : ℝ) := by
        simp only [E_exact, E_hi, Nat.cast_add, add_div]
        exact add_le_add hS_abs hquad
      have hexp_le : Real.exp E_exact ≤ (expNatHi B_BITS K_EXP E_hi E_SCALE).val :=
        (Real.exp_le_exp.mpr hE_le).trans (le_expNatHi B_BITS K_EXP_pos E_hi E_SCALE_pos)
      have htot_le : (dualAtomsRealNat.map (fun a => gDual a.1 ((mN : ℝ) / (mD : ℝ)) ^ a.2)).prod *
          Real.exp E_exact ≤ 1 := by
        have h1 : (dualAtomsRealNat.map (fun a => gDual a.1 ((mN : ℝ) / (mD : ℝ)) ^ a.2)).prod *
            Real.exp E_exact ≤
            p.val * (expNatHi B_BITS K_EXP E_hi E_SCALE).val :=
          mul_le_mul hprod hexp_le (Real.exp_pos _).le (PosDyadic.val_nonneg _)
        have h2 := h1.trans (PosDyadic.le_mulHi B_BITS _ _)
        exact h2.trans ((PosDyadic.val_le_of_leCheck hchk).trans (by simp))
      have hlem42 := (lemma_4_2_two_region_dual dualAtomsRealNat (D := 100000) (by decide)
        dualAtomsRealNat_bounds dualAtomsRealNat_sum_eq).2
        ((uLN : ℝ) / (DUAL_UDEN : ℝ)) ((uRN : ℝ) / (DUAL_UDEN : ℝ))
        (by positivity) huL_lt_uR huR_le_half
      intro u hu
      have hprod_u_le1 : (dualAtomsRealNat.map (fun a => gDual a.1 u ^ a.2)).prod ≤ 1 := by
        have hstep := hlem42 u hu
        rw [hm_eq, hh_eq] at hstep
        exact hstep.trans htot_le
      have hlog_prod : ∀ (l : List (ℤ × ℕ)),
          (∀ a ∈ l, -1 ≤ (a.1 : ℝ) / (DUAL_XD : ℝ) ∧ (a.1 : ℝ) / (DUAL_XD : ℝ) < 1 / 2) →
          0 < (l.map (fun a => gDual ((a.1 : ℝ) / (DUAL_XD : ℝ)) u ^ a.2)).prod ∧
          Real.log (l.map (fun a => gDual ((a.1 : ℝ) / (DUAL_XD : ℝ)) u ^ a.2)).prod =
            100000 * (l.map (fun a => ((a.2 : ℝ) / 100000) *
              Real.log (gDual ((a.1 : ℝ) / (DUAL_XD : ℝ)) u))).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons a rest ih =>
          have ha_pos : 0 < gDual ((a.1 : ℝ) / (DUAL_XD : ℝ)) u ^ a.2 :=
            pow_pos (gDual_pos_of_lt_half (hl a (by simp)).2 (by linarith [hu.1, show (0 : ℝ) ≤ (uLN : ℝ) / (DUAL_UDEN : ℝ) by positivity])
              (by linarith [hu.2])) a.2
          obtain ⟨hr_pos, hr_log⟩ := ih (fun b hb => hl b (by simp [hb]))
          simp only [List.map_cons, List.prod_cons, List.sum_cons]
          refine ⟨mul_pos ha_pos hr_pos, ?_⟩
          rw [Real.log_mul ha_pos.ne' hr_pos.ne', Real.log_pow, hr_log]
          ring
      have hbounds_int : ∀ a ∈ dualAtomsInt, -1 ≤ (a.1 : ℝ) / (DUAL_XD : ℝ) ∧ (a.1 : ℝ) / (DUAL_XD : ℝ) < 1 / 2 :=
        fun a ha => dualAtomsRealNat_bounds _ (List.mem_map_of_mem ha)
      obtain ⟨hpu_pos, hpu_log⟩ := hlog_prod dualAtomsInt hbounds_int
      have hprod_eq : (dualAtomsRealNat.map (fun a => gDual a.1 u ^ a.2)).prod =
          (dualAtomsInt.map (fun a => gDual ((a.1 : ℝ) / (DUAL_XD : ℝ)) u ^ a.2)).prod := by
        unfold dualAtomsRealNat; rw [List.map_map]; rfl
      rw [hprod_eq] at hprod_u_le1
      have hlog_le0 : Real.log (dualAtomsInt.map (fun a => gDual ((a.1 : ℝ) / (DUAL_XD : ℝ)) u ^ a.2)).prod ≤ 0 := by
        have := Real.log_le_log hpu_pos hprod_u_le1; simpa using this
      rw [hpu_log] at hlog_le0
      have hsum_eq : (dualAtomsProb.map (fun a => a.2 * Real.log (gDual a.1 u))).sum =
          (dualAtomsInt.map (fun a => ((a.2 : ℝ) / 100000) * Real.log (gDual ((a.1 : ℝ) / (DUAL_XD : ℝ)) u))).sum := by
        unfold dualAtomsProb; rw [List.map_map]; rfl
      rw [hsum_eq]
      linarith
    · simp [hok] at hchk
  · have hdec : decide (kL < kR ∧ kR ≤ 1024) = false := decide_eq_false hkr
    simp [hdec] at hchk

/-- Complete certification of the dual potential inequality on the entire interval `[0, 1/2]`. -/
theorem dual_potential_le_zero :
    ∀ u ∈ Icc (0 : ℝ) (1 / 2),
      (dualAtomsProb.map (fun a => a.2 * Real.log (gDual a.1 u))).sum ≤ 0 := by
  have hreg1 := (lemma_4_2_two_region_dual dualAtomsRealNat (D := 100000) (by decide)
    dualAtomsRealNat_bounds dualAtomsRealNat_sum_eq).1
    (by simp only [Nat.cast_ofNat]; rw [dual_B_sum_eq]; norm_num)
    (by simp only [Nat.cast_ofNat]; rw [dual_C_sum_eq]; norm_num)
  simp only [Nat.cast_ofNat] at hreg1
  rw [dual_B_sum_eq, dual_C_sum_eq] at hreg1
  have hu0_eq : -(-(76488771 : ℝ) / 25000000000) / ((25977559 : ℝ) / 2500000) =
      (dualGridNum 0 : ℝ) / (DUAL_UDEN : ℝ) := by
    unfold dualGridNum DUAL_A0 DUAL_A1 DUAL_UDEN
    norm_num
  have h1024_eq : (dualGridNum 1024 : ℝ) / (DUAL_UDEN : ℝ) = 1 / 2 := by
    unfold dualGridNum DUAL_A0 DUAL_A1 DUAL_UDEN
    norm_num
  have hreg2_1 := forall_Icc_of_endpoint_list (f := fun k : ℕ => (dualGridNum k : ℝ) / (DUAL_UDEN : ℝ))
    dualCheckInterval (fun p q hpq => dualCheckInterval_sound hpq)
    0 1 (dualPts1.drop 2) dual_intervals_ok_1
  have hreg2_2 := forall_Icc_of_endpoint_list (f := fun k : ℕ => (dualGridNum k : ℝ) / (DUAL_UDEN : ℝ))
    dualCheckInterval (fun p q hpq => dualCheckInterval_sound hpq)
    152 160 (dualPts2.drop 2) dual_intervals_ok_2
  have hreg2_3 := forall_Icc_of_endpoint_list (f := fun k : ℕ => (dualGridNum k : ℝ) / (DUAL_UDEN : ℝ))
    dualCheckInterval (fun p q hpq => dualCheckInterval_sound hpq)
    496 512 (dualPts3.drop 2) dual_intervals_ok_3
  have hreg2_4 := forall_Icc_of_endpoint_list (f := fun k : ℕ => (dualGridNum k : ℝ) / (DUAL_UDEN : ℝ))
    dualCheckInterval (fun p q hpq => dualCheckInterval_sound hpq)
    896 904 (dualPts4.drop 2) dual_intervals_ok_4
  have hl1 : (dualPts1.drop 2).getLastD 1 = 152 := by decide
  have hl2 : (dualPts2.drop 2).getLastD 160 = 496 := by decide
  have hl3 : (dualPts3.drop 2).getLastD 512 = 896 := by decide
  have hl4 : (dualPts4.drop 2).getLastD 904 = 1024 := by decide
  rw [hl1] at hreg2_1; rw [hl2] at hreg2_2; rw [hl3] at hreg2_3; rw [hl4, h1024_eq] at hreg2_4
  have hreg2 := forall_Icc_trans (forall_Icc_trans (forall_Icc_trans hreg2_1 hreg2_2) hreg2_3) hreg2_4
  intro u hu
  rcases le_total u ((dualGridNum 0 : ℝ) / (DUAL_UDEN : ℝ)) with hle | hge
  · have h1 := hreg1 u ⟨hu.1, hu0_eq.symm ▸ hle⟩ hu.2
    have hsum_eq : (dualAtomsProb.map (fun a => a.2 * Real.log (gDual a.1 u))).sum =
        (dualAtomsRealNat.map (fun a => ((a.2 : ℝ) / 100000) * Real.log (gDual a.1 u))).sum := by
      unfold dualAtomsProb dualAtomsRealNat; rw [List.map_map, List.map_map]; rfl
    rw [hsum_eq]
    exact h1
  · exact hreg2 u ⟨hge, hu.2⟩

/-! ## Section 5: Matching 5-Atom Primal-Dual Upper Bound `c_bal ≤ 29545 / 127912` -/

/-- The 5 boundary-arc atoms `(uN, rN = 2 uN, m)` of Part (1) over denominator `D = 100000`. -/
def part1BdyFactors : List IntPrimalFactor :=
  [⟨3905, 7810, 45⟩, ⟨23677, 47354, 5⟩, ⟨36972, 73944, 2⟩,
   ⟨43584, 87168, 1⟩, ⟨48639, 97278, 1⟩]

/-- Pure-kernel certification of the boundary-arc condition
`∏ gDual(x, u_k)^{m_k} * exp(2(t + γ x)) ≥ 1` on `[-1, 1]` across all 87 intervals in 3 chunks. -/
theorem part1_bdy_intervals_ok_1 :
    checkIntervalList
      (primalCheckInterval 100000 196734 10000 5909 1000 1024 part1BdyFactors PosDyadic.one ⟨0, 0⟩)
      part1Pts1 = true := by
  decide

theorem part1_bdy_intervals_ok_2 :
    checkIntervalList
      (primalCheckInterval 100000 196734 10000 5909 1000 1024 part1BdyFactors PosDyadic.one ⟨0, 0⟩)
      part1Pts2 = true := by
  decide

theorem part1_bdy_intervals_ok_3 :
    checkIntervalList
      (primalCheckInterval 100000 196734 10000 5909 1000 1024 part1BdyFactors PosDyadic.one ⟨0, 0⟩)
      part1Pts3 = true := by
  decide

theorem part1_bdy_intervals_ok :
    checkIntervalList
      (primalCheckInterval 100000 196734 10000 5909 1000 1024 part1BdyFactors PosDyadic.one ⟨0, 0⟩)
      part1Pts1 = true ∧
    checkIntervalList
      (primalCheckInterval 100000 196734 10000 5909 1000 1024 part1BdyFactors PosDyadic.one ⟨0, 0⟩)
      part1Pts2 = true ∧
    checkIntervalList
      (primalCheckInterval 100000 196734 10000 5909 1000 1024 part1BdyFactors PosDyadic.one ⟨0, 0⟩)
      part1Pts3 = true :=
  ⟨part1_bdy_intervals_ok_1, part1_bdy_intervals_ok_2, part1_bdy_intervals_ok_3⟩

/-- The explicit 5-atom discrete measure `μ_1 = γ^{-1} ∑_{k=1}^5 m_k δ_{u_k}` on `(0, 1/2)`. -/
noncomputable def part1BdyMeasure : Measure ℝ :=
  (part1BdyFactors.map (fun f =>
    ENNReal.ofReal ((f.m : ℝ) / (196734 / 10000 : ℝ)) • Measure.dirac ((f.uN : ℝ) / 100000))).sum

private theorem list_sum_isFiniteMeasure (l : List (Measure ℝ))
    (hl : ∀ m ∈ l, IsFiniteMeasure m) : IsFiniteMeasure l.sum := by
  induction l with
  | nil =>
    simp only [List.sum_nil]
    infer_instance
  | cons a t ih =>
    simp only [List.sum_cons]
    have : IsFiniteMeasure a := hl a (by simp)
    have : IsFiniteMeasure t.sum := ih (fun m hm => hl m (by simp [hm]))
    infer_instance

theorem part1BdyMeasure_isFinite : IsFiniteMeasure part1BdyMeasure := by
  apply list_sum_isFiniteMeasure
  intro m hm
  rw [List.mem_map] at hm
  obtain ⟨f, _, rfl⟩ := hm
  exact ⟨by
    rw [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ]
    simp [ENNReal.ofReal_lt_top]⟩

private theorem bdyCheckInterval_ge_one {aN bN : ℤ}
    (hchk : primalCheckInterval 100000 196734 10000 5909 1000 1024 part1BdyFactors PosDyadic.one ⟨0, 0⟩ aN bN = true) :
    ∀ x ∈ Icc ((aN : ℝ) / 1024) ((bN : ℝ) / 1024),
      1 ≤ (part1BdyFactors.map (fun f => gDual x ((f.uN : ℝ) / 100000) ^ f.m)).prod *
        Real.exp (2 * ((5909 / 1000 : ℝ) + (196734 / 10000 : ℝ) * x)) := by
  unfold primalCheckInterval at hchk
  by_cases hab : aN < bN
  · have hdec : decide (aN < bN) = true := decide_eq_true hab
    simp only [hdec, ↓reduceIte] at hchk
    set mN := aN + bN
    set mD := 2 * 1024
    set hN := (bN - aN).toNat
    set res := primalFactorLoop 100000 1024 hN aN bN mN part1BdyFactors
    by_cases hres1 : res.1 = true
    · simp only [hres1, ↓reduceIte, Bool.and_eq_true] at hchk
      have hfacs_ok : ∀ f ∈ part1BdyFactors, 0 < f.rN ∧ f.rN ≤ 100000 ∧ f.uN ^ 2 ≤ f.rN * 100000 := by
        intro f hf
        simp only [part1BdyFactors, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl <;> decide
      have hloop := primalFactorLoop_sound (D := 100000) (S := 1024) (by decide) (by decide) hab
        part1BdyFactors hfacs_ok hres1
      rcases hloop with ⟨hW, ⟨hlinLo, hlinHi⟩, hrem, hprod, _⟩
      set rf := part1BdyFactors.map (IntPrimalFactor.toRoucheFactor 100000)
      set x₀ : ℝ := ((aN : ℝ) / 1024 + (bN : ℝ) / 1024) / 2
      set h : ℝ := ((bN : ℝ) / 1024 - (aN : ℝ) / 1024) / 2
      have hh_pos : 0 < h := by
        have : (aN : ℝ) < (bN : ℝ) := by exact_mod_cast hab
        simp only [h]; linarith
      have hES_pos : (0 : ℝ) < (E_SCALE : ℝ) := Nat.cast_pos.mpr E_SCALE_pos
      have hhN_cast : (hN : ℝ) = (bN : ℝ) - (aN : ℝ) := by
        have : (hN : ℤ) = bN - aN := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      have hx₀_eq : x₀ = (mN : ℝ) / (mD : ℝ) := by simp only [x₀, mN, mD]; push_cast; ring
      have hh_eq : h = (hN : ℝ) / (mD : ℝ) := by simp only [h, mD]; rw [hhN_cast]; push_cast; ring
      set gLo0 := intDivFloor (2 * (196734 : ℤ) * (hN : ℤ) * (E_SCALE : ℤ)) (10000 * mD)
      set gHi0 := intDivCeil (2 * (196734 : ℤ) * (hN : ℤ) * (E_SCALE : ℤ)) (10000 * mD)
      have hgLo0 : (gLo0 : ℝ) / (E_SCALE : ℝ) ≤ 2 * (196734 / 10000 : ℝ) * h := by
        have h1 := intDivFloor_le (2 * (196734 : ℤ) * (hN : ℤ) * (E_SCALE : ℤ))
          (show 0 < 10000 * mD by unfold mD; decide)
        have hdiv := div_le_div_of_nonneg_right h1 hES_pos.le
        refine hdiv.trans_eq ?_; rw [hh_eq]; simp only [mD]; push_cast; field_simp [hES_pos.ne']; ring
      have hgHi0 : 2 * (196734 / 10000 : ℝ) * h ≤ (gHi0 : ℝ) / (E_SCALE : ℝ) := by
        have h1 := le_intDivCeil (2 * (196734 : ℤ) * (hN : ℤ) * (E_SCALE : ℤ))
          (show 0 < 10000 * mD by unfold mD; decide)
        have hdiv := div_le_div_of_nonneg_right h1 hES_pos.le
        refine Eq.trans_le ?_ hdiv; rw [hh_eq]; simp only [mD]; push_cast; field_simp [hES_pos.ne']; ring
      set S_lin := 2 * (196734 / 10000 : ℝ) +
        (rf.map (fun f => (f.m : ℝ) * (fPrimalDeriv f.u f.r x₀ / fPrimal f.u f.r x₀))).sum
      have hS_lo : ((gLo0 + res.2.1 : ℤ) : ℝ) / (E_SCALE : ℝ) ≤ S_lin * h := by
        simp only [S_lin, add_mul, Int.cast_add, add_div]; exact add_le_add hgLo0 hlinLo
      have hS_hi : S_lin * h ≤ ((gHi0 + res.2.2.1 : ℤ) : ℝ) / (E_SCALE : ℝ) := by
        simp only [S_lin, add_mul, Int.cast_add, add_div]; exact add_le_add hgHi0 hlinHi
      have hS_abs : |S_lin| * h ≤
          ((max (gLo0 + res.2.1).natAbs (gHi0 + res.2.2.1).natAbs : ℕ) : ℝ) / (E_SCALE : ℝ) := by
        have habs : |S_lin * h| = |S_lin| * h := by rw [abs_mul, abs_of_pos hh_pos]
        rw [← habs]; exact abs_le_max_natAbs_div hES_pos hS_lo hS_hi
      set E_hi : ℕ := max (gLo0 + res.2.1).natAbs (gHi0 + res.2.2.1).natAbs + res.2.2.2.1
      set E_exact := |S_lin| * h + (rf.map (fun f =>
          let W := |fPrimalDeriv f.u f.r x₀ / fPrimal f.u f.r x₀| * h
          (f.m : ℝ) * (W ^ 2 / (2 * (1 - W))))).sum
      have hE_le : E_exact ≤ (E_hi : ℝ) / (E_SCALE : ℝ) := by
        simp only [E_exact, E_hi, Nat.cast_add, add_div]; exact add_le_add hS_abs hrem
      set t2Lo := intDivFloor (2 * (5909 : ℤ) * (E_SCALE : ℤ)) 1000
      set g2Lo := intDivFloor (2 * (196734 : ℤ) * mN * (E_SCALE : ℤ)) (10000 * mD)
      have ht2Lo : (t2Lo : ℝ) / (E_SCALE : ℝ) ≤ 2 * (5909 / 1000 : ℝ) := by
        have h1 := intDivFloor_le (2 * (5909 : ℤ) * (E_SCALE : ℤ)) (show 0 < (1000 : ℕ) by decide)
        have hdiv := div_le_div_of_nonneg_right h1 hES_pos.le
        refine hdiv.trans_eq ?_; push_cast; field_simp [hES_pos.ne']; ring
      have hg2Lo : (g2Lo : ℝ) / (E_SCALE : ℝ) ≤ 2 * (196734 / 10000 : ℝ) * x₀ := by
        have h1 := intDivFloor_le (2 * (196734 : ℤ) * mN * (E_SCALE : ℤ))
          (show 0 < 10000 * mD by unfold mD; decide)
        have hdiv := div_le_div_of_nonneg_right h1 hES_pos.le
        refine hdiv.trans_eq ?_; rw [hx₀_eq]; simp only [mD]; push_cast; field_simp [hES_pos.ne']; ring
      set Z_lo : ℤ := t2Lo + g2Lo - (E_hi : ℤ)
      have hZ_le : (Z_lo : ℝ) / (E_SCALE : ℝ) ≤ 2 * ((5909 / 1000 : ℝ) + (196734 / 10000 : ℝ) * x₀) - E_exact := by
        have hEq : (Z_lo : ℝ) / (E_SCALE : ℝ) =
            (t2Lo : ℝ) / (E_SCALE : ℝ) + (g2Lo : ℝ) / (E_SCALE : ℝ) - (E_hi : ℝ) / (E_SCALE : ℝ) := by
          simp only [Z_lo, Int.cast_sub, Int.cast_add, Int.cast_natCast]; ring
        rw [hEq]; linarith
      have hexp_le : (expRatLo B_BITS K_EXP Z_lo E_SCALE).val ≤
          Real.exp (2 * ((5909 / 1000 : ℝ) + (196734 / 10000 : ℝ) * x₀) - E_exact) :=
        (expRatLo_le B_BITS K_EXP_pos Z_lo E_SCALE_pos).trans (Real.exp_le_exp.mpr hZ_le)
      have hbase_ge1 : 1 ≤ (rf.map (fun f => fPrimal f.u f.r x₀ ^ f.m)).prod *
          Real.exp (2 * ((5909 / 1000 : ℝ) + (196734 / 10000 : ℝ) * x₀) - E_exact) := by
        have h1 := PosDyadic.val_le_of_leCheck hchk.1
        rw [PosDyadic.val_one] at h1
        exact h1.trans ((PosDyadic.mulLo_le B_BITS _ _).trans
          (mul_le_mul hprod hexp_le (PosDyadic.val_nonneg _) (by
            have := PosDyadic.val_nonneg res.2.2.2.2.1; linarith)))
      -- First-order interval bound on `[aN/1024, bN/1024]` directly using `gDual = fPrimal u (2u)`
      have hf_eq : ∀ f ∈ part1BdyFactors, ∀ s : ℝ,
          fPrimal ((f.uN : ℝ) / 100000) ((f.rN : ℝ) / 100000) s = gDual s ((f.uN : ℝ) / 100000) ∧
          0 < gDual s ((f.uN : ℝ) / 100000) := by
        intro f hf s
        have hspec : f.rN = 2 * f.uN ∧ 0 < f.uN ∧ 2 * f.uN < 100000 := by
          simp only [part1BdyFactors, List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl | rfl | rfl <;> decide
        have hr_eq : (f.rN : ℝ) / 100000 = 2 * ((f.uN : ℝ) / 100000) := by
          rw [hspec.1]; push_cast; ring
        rw [hr_eq, ← gDual_eq_fPrimal]
        refine ⟨rfl, gDual_pos_of_u_lt_half (by positivity) ?_⟩
        have : (2 * f.uN : ℝ) < 100000 := by exact_mod_cast hspec.2.2
        linarith
      intro x hx
      have hrf_pos : ∀ f ∈ rf, ∀ s : ℝ, 0 < fPrimal f.u f.r s ∧ 0 < f.r := by
        intro f hf s
        simp only [rf, List.mem_map] at hf
        obtain ⟨g, hg, rfl⟩ := hf
        have hspec : g.rN = 2 * g.uN ∧ 0 < g.uN ∧ 2 * g.uN < 100000 := by
          simp only [part1BdyFactors, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl <;> decide
        exact ⟨(hf_eq g hg s).1.symm ▸ (hf_eq g hg s).2, by
          simp only [IntPrimalFactor.toRoucheFactor]
          exact div_pos (by exact_mod_cast (show 0 < g.rN by omega)) (by norm_num)⟩
      set δ := x - x₀
      have hδ_abs : |δ| ≤ h := by
        rw [abs_le]; simp only [δ, x₀, h]; constructor <;> linarith [hx.1, hx.2]
      have hlog_fac : ∀ f ∈ rf,
          (f.m : ℝ) * Real.log (fPrimal f.u f.r x₀) +
            (f.m : ℝ) * (fPrimalDeriv f.u f.r x₀ / fPrimal f.u f.r x₀) * δ -
            (f.m : ℝ) * ((|fPrimalDeriv f.u f.r x₀ / fPrimal f.u f.r x₀| * h) ^ 2 /
              (2 * (1 - |fPrimalDeriv f.u f.r x₀ / fPrimal f.u f.r x₀| * h))) ≤
          (f.m : ℝ) * Real.log (fPrimal f.u f.r x) := by
        intro f hf
        obtain ⟨hfx₀_pos, hr_pos⟩ := hrf_pos f hf x₀
        set w := (fPrimalDeriv f.u f.r x₀ / fPrimal f.u f.r x₀) * δ
        set W := |fPrimalDeriv f.u f.r x₀ / fPrimal f.u f.r x₀| * h
        have hW_lt : W < 1 / 2 := hW f hf
        have hw_le_W : |w| ≤ W := by
          simp only [w, W, abs_mul]; exact mul_le_mul_of_nonneg_left hδ_abs (abs_nonneg _)
        have hw_lt : |w| < 1 / 2 := lt_of_le_of_lt hw_le_W hW_lt
        have hge_lin : fPrimal f.u f.r x₀ * (1 + w) ≤ fPrimal f.u f.r x := by
          have hq : fPrimal f.u f.r x = fPrimal f.u f.r x₀ + fPrimalDeriv f.u f.r x₀ * δ + 4 * f.r * δ ^ 2 := by
            unfold fPrimal fPrimalDeriv; simp only [δ]; ring
          have h1 : fPrimal f.u f.r x₀ * (1 + w) = fPrimal f.u f.r x₀ + fPrimalDeriv f.u f.r x₀ * δ := by
            simp only [w]; field_simp [hfx₀_pos.ne']
          rw [hq, h1]; nlinarith [sq_nonneg δ]
        have h1pw_pos : 0 < 1 + w := by linarith [(abs_lt.mp hw_lt).1]
        have hlog1 : Real.log (fPrimal f.u f.r x₀) + Real.log (1 + w) ≤ Real.log (fPrimal f.u f.r x) := by
          rw [← Real.log_mul hfx₀_pos.ne' h1pw_pos.ne']
          exact Real.log_le_log (mul_pos hfx₀_pos h1pw_pos) hge_lin
        have hlog2 := log_one_add_ge_sub_quad_rem hw_lt
        have hrem_le : w ^ 2 / (2 * (1 - |w|)) ≤ W ^ 2 / (2 * (1 - W)) :=
          div_le_div₀ (sq_nonneg W) (by rw [← sq_abs w]; exact pow_le_pow_left₀ (abs_nonneg w) hw_le_W 2)
            (by linarith) (by linarith)
        have hmul := mul_le_mul_of_nonneg_left (by linarith : Real.log (fPrimal f.u f.r x₀) + w - W ^ 2 / (2 * (1 - W)) ≤ Real.log (fPrimal f.u f.r x)) (Nat.cast_nonneg f.m)
        linarith
      have hlog_prod : ∀ (l : List RoucheFactor) (s : ℝ), (∀ f ∈ l, 0 < fPrimal f.u f.r s) →
          0 < (l.map (fun f => fPrimal f.u f.r s ^ f.m)).prod ∧
          Real.log (l.map (fun f => fPrimal f.u f.r s ^ f.m)).prod =
            (l.map (fun f => (f.m : ℝ) * Real.log (fPrimal f.u f.r s))).sum := by
        intro l s hl
        induction l with
        | nil => simp
        | cons a t ih =>
          have ha_pos := pow_pos (hl a (by simp)) a.m
          obtain ⟨ht_pos, ht_log⟩ := ih (fun f hf => hl f (by simp [hf]))
          simp only [List.map_cons, List.prod_cons, List.sum_cons]
          exact ⟨mul_pos ha_pos ht_pos, by rw [Real.log_mul ha_pos.ne' ht_pos.ne', Real.log_pow, ht_log]⟩
      obtain ⟨hpx₀_pos, hpx₀_log⟩ := hlog_prod rf x₀ (fun f hf => (hrf_pos f hf x₀).1)
      obtain ⟨hpx_pos, hpx_log⟩ := hlog_prod rf x (fun f hf => (hrf_pos f hf x).1)
      have hsum_ineq := list_map_sum_le rf _ _ hlog_fac
      have hsplit : (rf.map (fun f =>
          (f.m : ℝ) * Real.log (fPrimal f.u f.r x₀) +
          (f.m : ℝ) * (fPrimalDeriv f.u f.r x₀ / fPrimal f.u f.r x₀) * δ -
          (f.m : ℝ) * ((|fPrimalDeriv f.u f.r x₀ / fPrimal f.u f.r x₀| * h) ^ 2 /
            (2 * (1 - |fPrimalDeriv f.u f.r x₀ / fPrimal f.u f.r x₀| * h))))).sum =
          (rf.map (fun f => (f.m : ℝ) * Real.log (fPrimal f.u f.r x₀))).sum +
          (rf.map (fun f => (f.m : ℝ) * (fPrimalDeriv f.u f.r x₀ / fPrimal f.u f.r x₀))).sum * δ -
          (rf.map (fun f => (f.m : ℝ) * ((|fPrimalDeriv f.u f.r x₀ / fPrimal f.u f.r x₀| * h) ^ 2 /
            (2 * (1 - |fPrimalDeriv f.u f.r x₀ / fPrimal f.u f.r x₀| * h))))).sum := by
        rw [list_map_sum_sub, list_map_sum_add, list_map_sum_mul_right]
      rw [hsplit] at hsum_ineq
      have hlin_bd : -(|S_lin| * h) ≤ S_lin * δ :=
        (abs_le.mp (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hδ_abs (abs_nonneg S_lin))).1
      have hlog_step : Real.log ((rf.map (fun f => fPrimal f.u f.r x₀ ^ f.m)).prod *
            Real.exp (2 * ((5909 / 1000 : ℝ) + (196734 / 10000 : ℝ) * x₀) - E_exact)) ≤
          Real.log ((rf.map (fun f => fPrimal f.u f.r x ^ f.m)).prod *
            Real.exp (2 * ((5909 / 1000 : ℝ) + (196734 / 10000 : ℝ) * x))) := by
        rw [Real.log_mul hpx₀_pos.ne' (Real.exp_pos _).ne', Real.log_mul hpx_pos.ne' (Real.exp_pos _).ne',
          Real.log_exp, Real.log_exp, hpx₀_log, hpx_log]
        have hx_eq : 2 * ((5909 / 1000 : ℝ) + (196734 / 10000 : ℝ) * x) =
            2 * ((5909 / 1000 : ℝ) + (196734 / 10000 : ℝ) * x₀) + 2 * (196734 / 10000 : ℝ) * δ := by
          simp only [δ]; ring
        rw [hx_eq]
        simp only [E_exact, S_lin] at hlin_bd ⊢
        linarith
      have hstep := (Real.log_le_log_iff (mul_pos hpx₀_pos (Real.exp_pos _))
        (mul_pos hpx_pos (Real.exp_pos _))).mp hlog_step
      have hprod_eq : (rf.map (fun f => fPrimal f.u f.r x ^ f.m)).prod =
          (part1BdyFactors.map (fun f => gDual x ((f.uN : ℝ) / 100000) ^ f.m)).prod := by
        simp only [rf, List.map_map]
        congr 1
        refine List.map_congr_left fun f hf => ?_
        simp only [Function.comp_apply, IntPrimalFactor.toRoucheFactor, Nat.cast_ofNat, (hf_eq f hf x).1]
      rw [← hprod_eq]
      exact hbase_ge1.trans hstep
    · simp [hres1] at hchk
  · have hdec : decide (aN < bN) = false := decide_eq_false hab
    simp [hdec] at hchk

/-- The 5-atom Part (1) boundary measure certifies the upper bound `c_bal ≤ 29545 / 127912`. -/
theorem c_bal_le_part1_limit : c_bal ≤ 29545 / 127912 := by
  have : IsFiniteMeasure part1BdyMeasure := part1BdyMeasure_isFinite
  have hcov1 := forall_Icc_of_endpoint_list (f := fun p : ℤ => (p : ℝ) / 1024)
    (primalCheckInterval 100000 196734 10000 5909 1000 1024 part1BdyFactors PosDyadic.one ⟨0, 0⟩)
    (fun p q hpq => bdyCheckInterval_ge_one hpq)
    (-1024) (-1008) (part1Pts1.drop 2) part1_bdy_intervals_ok_1
  have hcov2 := forall_Icc_of_endpoint_list (f := fun p : ℤ => (p : ℝ) / 1024)
    (primalCheckInterval 100000 196734 10000 5909 1000 1024 part1BdyFactors PosDyadic.one ⟨0, 0⟩)
    (fun p q hpq => bdyCheckInterval_ge_one hpq)
    (-192) (-128) (part1Pts2.drop 2) part1_bdy_intervals_ok_2
  have hcov3 := forall_Icc_of_endpoint_list (f := fun p : ℤ => (p : ℝ) / 1024)
    (primalCheckInterval 100000 196734 10000 5909 1000 1024 part1BdyFactors PosDyadic.one ⟨0, 0⟩)
    (fun p q hpq => bdyCheckInterval_ge_one hpq)
    384 392 (part1Pts3.drop 2) part1_bdy_intervals_ok_3
  have hl1 : (part1Pts1.drop 2).getLastD (-1008) = -192 := by decide
  have hl2 : (part1Pts2.drop 2).getLastD (-128) = 384 := by decide
  have hl3 : (part1Pts3.drop 2).getLastD 392 = 1024 := by decide
  rw [hl1] at hcov1; rw [hl2] at hcov2; rw [hl3] at hcov3
  have hcov := forall_Icc_trans (forall_Icc_trans hcov1 hcov2) hcov3
  have hcov' : ∀ x ∈ Icc (-1 : ℝ) 1,
      1 ≤ (part1BdyFactors.map (fun f => gDual x ((f.uN : ℝ) / 100000) ^ f.m)).prod *
        Real.exp (2 * ((5909 / 1000 : ℝ) + (196734 / 10000 : ℝ) * x)) := by
    simpa [show ((-1024 : ℤ) : ℝ) / 1024 = -1 by norm_num,
           show ((1024 : ℤ) : ℝ) / 1024 = 1 by norm_num] using hcov
  -- Evaluate `Phi_mu part1BdyMeasure θ` explicitly as a finite sum over the 5 Dirac atoms
  have hPhi_le : ∀ θ ∈ Icc (0 : ℝ) Real.pi,
      Phi_mu part1BdyMeasure θ ≤ (((5909 / 1000 : ℝ) / (196734 / 10000 : ℝ) : ℝ) : EReal) := by
    intro θ _
    set γ : ℝ := 196734 / 10000
    have hγ_pos : 0 < γ := by unfold γ; norm_num
    have hlog9_nn : 0 ≤ Real.log 9 / 2 := by
      have : (1 : ℝ) ≤ 9 := by norm_num
      linarith [Real.log_nonneg this]
    -- Compute `part1BdyMeasure (Ioc 0 (1/2))` and `∫⁻ dualKernelPos θ ∂part1BdyMeasure`
    have hdirac_sum : ∀ (l : List IntPrimalFactor),
        (∀ f ∈ l, 0 < f.uN ∧ 2 * f.uN < 100000) →
        let μl : Measure ℝ := (l.map (fun f =>
          ENNReal.ofReal ((f.m : ℝ) / γ) • Measure.dirac ((f.uN : ℝ) / 100000))).sum
        μl (Ioc (0 : ℝ) (1 / 2)) =
          ENNReal.ofReal ((l.map (fun f => (f.m : ℝ) / γ)).sum) ∧
        (∫⁻ u in Ioc (0 : ℝ) (1 / 2), dualKernelPos θ u ∂μl) =
          ENNReal.ofReal ((l.map (fun f => ((f.m : ℝ) / γ) *
            ((Real.log 9 - Real.log (gDual (Real.cos θ) ((f.uN : ℝ) / 100000))) / 2))).sum) := by
      intro l hl
      induction l with
      | nil => simp
      | cons f rest ih =>
        have hf_u := hl f (by simp)
        have hu_lt : (f.uN : ℝ) / 100000 < 1 / 2 := by
          have : (2 * f.uN : ℝ) < 100000 := by exact_mod_cast hf_u.2
          linarith
        have hu_mem : ((f.uN : ℝ) / 100000) ∈ Ioc (0 : ℝ) (1 / 2) :=
          ⟨div_pos (Nat.cast_pos.mpr hf_u.1) (by norm_num), hu_lt.le⟩
        have hg_pos : 0 < gDual (Real.cos θ) ((f.uN : ℝ) / 100000) :=
          gDual_pos_of_u_lt_half hu_mem.1.le hu_lt
        have hg_le9 : gDual (Real.cos θ) ((f.uN : ℝ) / 100000) ≤ 9 :=
          gDual_le_nine (Real.neg_one_le_cos θ) (Real.cos_le_one θ) hu_mem.1.le hu_mem.2
        have hker_nn : 0 ≤ (Real.log 9 - Real.log (gDual (Real.cos θ) ((f.uN : ℝ) / 100000))) / 2 := by
          have := Real.log_le_log hg_pos hg_le9; linarith
        have hw_nn : 0 ≤ (f.m : ℝ) / γ := div_nonneg (Nat.cast_nonneg _) hγ_pos.le
        obtain ⟨ih_m, ih_int⟩ := ih (fun g hg => hl g (by simp [hg]))
        have hrest_w_nn : 0 ≤ (rest.map (fun g => (g.m : ℝ) / γ)).sum :=
          list_map_sum_nonneg rest _ fun g _ => div_nonneg (Nat.cast_nonneg _) hγ_pos.le
        have hrest_k_nn : 0 ≤ (rest.map (fun g => ((g.m : ℝ) / γ) *
            ((Real.log 9 - Real.log (gDual (Real.cos θ) ((g.uN : ℝ) / 100000))) / 2))).sum := by
          refine list_map_sum_nonneg rest _ fun g hg => ?_
          have hg_u := hl g (by simp [hg])
          have hgu_lt : (g.uN : ℝ) / 100000 < 1 / 2 := by
            have : (2 * g.uN : ℝ) < 100000 := by exact_mod_cast hg_u.2
            linarith
          have hgu_pos : 0 < gDual (Real.cos θ) ((g.uN : ℝ) / 100000) :=
            gDual_pos_of_u_lt_half (by positivity) hgu_lt
          have hgu_le9 : gDual (Real.cos θ) ((g.uN : ℝ) / 100000) ≤ 9 :=
            gDual_le_nine (Real.neg_one_le_cos θ) (Real.cos_le_one θ) (by positivity) hgu_lt.le
          have := Real.log_le_log hgu_pos hgu_le9
          exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) hγ_pos.le) (by linarith)
        simp only [List.map_cons, List.sum_cons]
        constructor
        · rw [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Ioc,
            Set.indicator_of_mem hu_mem, Pi.one_apply, smul_eq_mul, mul_one, ih_m,
            ENNReal.ofReal_add hw_nn hrest_w_nn]
        · rw [Measure.restrict_add, lintegral_add_measure, Measure.restrict_smul, lintegral_smul_measure,
            setLIntegral_dirac' (measurable_dualKernelPos θ) measurableSet_Ioc,
            if_pos hu_mem, smul_eq_mul, ih_int]
          simp only [dualKernelPos, if_neg (not_le.mpr hg_pos)]
          rw [← ENNReal.ofReal_mul hw_nn, ← ENNReal.ofReal_add (mul_nonneg hw_nn hker_nn) hrest_k_nn]
    have hfacs_u : ∀ f ∈ part1BdyFactors, 0 < f.uN ∧ 2 * f.uN < 100000 := by
      intro f hf
      simp only [part1BdyFactors, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl <;> decide
    obtain ⟨hm_eq, hint_eq⟩ := hdirac_sum part1BdyFactors hfacs_u
    have hw_nn : 0 ≤ (part1BdyFactors.map (fun f => (f.m : ℝ) / γ)).sum := by
      unfold part1BdyFactors γ; norm_num
    have hk_nn : 0 ≤ (part1BdyFactors.map (fun f => ((f.m : ℝ) / γ) *
        ((Real.log 9 - Real.log (gDual (Real.cos θ) ((f.uN : ℝ) / 100000))) / 2))).sum := by
      refine list_map_sum_nonneg part1BdyFactors _ fun f hf => ?_
      have hfu := hfacs_u f hf
      have hu_lt : (f.uN : ℝ) / 100000 < 1 / 2 := by
        have : (2 * f.uN : ℝ) < 100000 := by exact_mod_cast hfu.2
        linarith
      have hgp := gDual_pos_of_u_lt_half (x := Real.cos θ) (by positivity) hu_lt
      have hg9 := gDual_le_nine (Real.neg_one_le_cos θ) (Real.cos_le_one θ) (by positivity) hu_lt.le
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) hγ_pos.le) (by linarith [Real.log_le_log hgp hg9])
    have hPhi_eq : Phi_mu part1BdyMeasure θ =
        ((-Real.cos θ - (1 / (2 * γ)) * (part1BdyFactors.map (fun f =>
          (f.m : ℝ) * Real.log (gDual (Real.cos θ) ((f.uN : ℝ) / 100000)))).sum : ℝ) : EReal) := by
      unfold Phi_mu part1BdyMeasure
      rw [hm_eq, hint_eq, ENNReal.toReal_ofReal hw_nn, EReal.coe_ennreal_ofReal, max_eq_left hk_nn,
        ← EReal.coe_add]
      congr 1
      have hsplit : (part1BdyFactors.map (fun f => ((f.m : ℝ) / γ) *
          ((Real.log 9 - Real.log (gDual (Real.cos θ) ((f.uN : ℝ) / 100000))) / 2))).sum =
          (Real.log 9 / 2) * (part1BdyFactors.map (fun f => (f.m : ℝ) / γ)).sum -
            (1 / (2 * γ)) * (part1BdyFactors.map (fun f =>
              (f.m : ℝ) * Real.log (gDual (Real.cos θ) ((f.uN : ℝ) / 100000)))).sum := by
        have hpt_eq : ∀ f ∈ part1BdyFactors, ((f.m : ℝ) / γ) *
            ((Real.log 9 - Real.log (gDual (Real.cos θ) ((f.uN : ℝ) / 100000))) / 2) =
            (Real.log 9 / 2) * ((f.m : ℝ) / γ) -
              (1 / (2 * γ)) * ((f.m : ℝ) * Real.log (gDual (Real.cos θ) ((f.uN : ℝ) / 100000))) := by
          intro f _; field_simp [hγ_pos.ne']
        rw [List.map_congr_left hpt_eq, list_map_sum_sub, list_map_sum_mul_left, list_map_sum_mul_left]
      rw [hsplit]; ring
    rw [hPhi_eq, EReal.coe_le_coe_iff]
    have hge1 := hcov' (Real.cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
    have hlog_prod : ∀ (l : List IntPrimalFactor),
        (∀ f ∈ l, 0 < f.uN ∧ 2 * f.uN < 100000) →
        0 < (l.map (fun f => gDual (Real.cos θ) ((f.uN : ℝ) / 100000) ^ f.m)).prod ∧
        Real.log (l.map (fun f => gDual (Real.cos θ) ((f.uN : ℝ) / 100000) ^ f.m)).prod =
          (l.map (fun f => (f.m : ℝ) * Real.log (gDual (Real.cos θ) ((f.uN : ℝ) / 100000)))).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons f rest ih =>
        have hfu := hl f (by simp)
        have hu_lt : (f.uN : ℝ) / 100000 < 1 / 2 := by
          have : (2 * f.uN : ℝ) < 100000 := by exact_mod_cast hfu.2
          linarith
        have hgp := gDual_pos_of_u_lt_half (x := Real.cos θ) (by positivity) hu_lt
        obtain ⟨hr_pos, hr_log⟩ := ih (fun g hg => hl g (by simp [hg]))
        simp only [List.map_cons, List.prod_cons, List.sum_cons]
        exact ⟨mul_pos (pow_pos hgp f.m) hr_pos,
          by rw [Real.log_mul (pow_pos hgp f.m).ne' hr_pos.ne', Real.log_pow, hr_log]⟩
    obtain ⟨hp_pos, hp_log⟩ := hlog_prod part1BdyFactors hfacs_u
    have hlog_ge0 : 0 ≤ Real.log ((part1BdyFactors.map (fun f =>
        gDual (Real.cos θ) ((f.uN : ℝ) / 100000) ^ f.m)).prod *
        Real.exp (2 * ((5909 / 1000 : ℝ) + γ * Real.cos θ))) := by
      have := Real.log_le_log one_pos hge1; simpa using this
    rw [Real.log_mul hp_pos.ne' (Real.exp_pos _).ne', Real.log_exp, hp_log] at hlog_ge0
    have hmul := div_le_div_of_nonneg_right (show -(part1BdyFactors.map (fun f =>
        (f.m : ℝ) * Real.log (gDual (Real.cos θ) ((f.uN : ℝ) / 100000)))).sum ≤
        2 * ((5909 / 1000 : ℝ) + γ * Real.cos θ) by linarith) (show (0 : ℝ) ≤ 2 * γ by linarith)
    have hrhs_eq : 2 * ((5909 / 1000 : ℝ) + γ * Real.cos θ) / (2 * γ) =
        (5909 / 1000 : ℝ) / γ + Real.cos θ := by field_simp [hγ_pos.ne']
    have hlhs_eq : -(part1BdyFactors.map (fun f =>
        (f.m : ℝ) * Real.log (gDual (Real.cos θ) ((f.uN : ℝ) / 100000)))).sum / (2 * γ) =
        -(1 / (2 * γ)) * (part1BdyFactors.map (fun f =>
          (f.m : ℝ) * Real.log (gDual (Real.cos θ) ((f.uN : ℝ) / 100000)))).sum := by ring
    rw [hrhs_eq, hlhs_eq] at hmul
    linarith
  have ht_le : t_mu part1BdyMeasure ≤ (((5909 / 1000 : ℝ) / (196734 / 10000 : ℝ) : ℝ) : EReal) :=
    iSup₂_le hPhi_le
  -- Lower bound `0 ≤ t_mu part1BdyMeasure` directly from Lemma 4.1
  have hdual_atoms_ok : ∀ a ∈ dualAtomsProb, -1 ≤ a.1 ∧ a.1 < 1 / 2 ∧ 0 < a.2 := by
    intro a ha
    unfold dualAtomsProb dualAtomsInt DUAL_XD at ha
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hlem41 := lemma_4_1_weak_duality dualAtomsProb (by simp [dualAtomsProb, dualAtomsInt])
    hdual_atoms_ok dual_prob_sum_eq dual_potential_le_zero
  have ht_nn : (0 : EReal) ≤ t_mu part1BdyMeasure := by
    have h1 := hlem41.1 part1BdyMeasure part1BdyMeasure_isFinite
    rw [dual_t_eq] at h1
    exact (EReal.coe_le_coe_iff.mpr (by norm_num)).trans h1
  have hc_le : c_mu part1BdyMeasure ≤ 29545 / 127912 := by
    have h1 := cOfT_le_of_le (by norm_num) ht_nn ht_le
    have hval : ((5909 / 1000 : ℝ) / (196734 / 10000 : ℝ)) /
        (((5909 / 1000 : ℝ) / (196734 / 10000 : ℝ)) + 1) = 29545 / 127912 := by norm_num
    rw [hval] at h1
    exact h1
  have hbdd : BddBelow {c : ℝ | ∃ (μ : Measure ℝ), IsFiniteMeasure μ ∧ c = c_mu μ} := by
    refine ⟨5977559 / 25977559, ?_⟩
    rintro c ⟨μ, hfin, rfl⟩
    have h2 := (hlem41.2 (by rw [dual_t_eq]; norm_num)).1 μ hfin
    rw [dual_t_eq] at h2
    have hval : (5977559 / 20000000 : ℝ) / ((5977559 / 20000000 : ℝ) + 1) = 5977559 / 25977559 := by
      norm_num
    rw [hval] at h2
    exact h2
  exact (csInf_le hbdd ⟨part1BdyMeasure, part1BdyMeasure_isFinite, rfl⟩).trans hc_le

/-! ## Section 6: Theorem 1, Part (4) (Matching Dual Lower Barrier) -/

/-- **Theorem 1, Part (4)**: Every finite nonnegative Borel measure `μ` on `(0, 1/2]` satisfies
`c(μ) ≥ 5977559/25977559 > 23/100`, whence `5977559/25977559 ≤ c_bal ≤ 29545/127912`, pinning
the single-arc Rouche-balayage optimum inside an interval of width `< 0.000875`. -/
theorem theorem_1_part4_dual_barrier :
    (∀ (μ : Measure ℝ), IsFiniteMeasure μ → (5977559 / 25977559 : ℝ) ≤ c_mu μ) ∧
    (5977559 / 25977559 : ℝ) ≤ c_bal ∧
    (23 / 100 : ℝ) < 5977559 / 25977559 ∧
    c_bal ≤ 29545 / 127912 ∧
    (29545 / 127912 : ℝ) - 5977559 / 25977559 < 875 / 1000000 := by
  have hdual_atoms_ok : ∀ a ∈ dualAtomsProb, -1 ≤ a.1 ∧ a.1 < 1 / 2 ∧ 0 < a.2 := by
    intro a ha
    unfold dualAtomsProb dualAtomsInt DUAL_XD at ha
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hlem41 := (lemma_4_1_weak_duality dualAtomsProb (by simp [dualAtomsProb, dualAtomsInt])
    hdual_atoms_ok dual_prob_sum_eq dual_potential_le_zero).2 (by rw [dual_t_eq]; norm_num)
  rw [dual_t_eq] at hlem41
  have hval : (5977559 / 20000000 : ℝ) / ((5977559 / 20000000 : ℝ) + 1) = 5977559 / 25977559 := by
    norm_num
  rw [hval] at hlem41
  exact ⟨hlem41.1, hlem41.2, by norm_num, c_bal_le_part1_limit, by norm_num⟩

end SendovGap
