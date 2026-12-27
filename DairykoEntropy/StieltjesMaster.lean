module

public import DairykoEntropy.Basic

@[expose] public section

/-!
# Theorem 1: Master Laplacian-Coefficient Stieltjes Theorem

Proves the exact Stieltjes integral identities and strict spectral monotonicity on `alpha in (0, 2]`
from equal-sum positive spectra `a, b : Fin N -> R` whose shifted characteristic polynomials
`Q(x, t) = prod_i (t + x_i)` satisfy `Q(a, t) <= Q(b, t)` on `(0, inf)` with strict inequality
somewhere (in particular, whenever the unsigned Laplacian coefficients satisfy `c_k(G_1) <= c_k(G_2)`
for all `k` with strict inequality for some `k >= 2` and equal edge count `m`).

Main results:
- `euler_beta_Ioi`: `int_{Ioi 0} t^(beta - 1) / (t + x) = (pi / sin (pi * beta)) * x^(beta - 1)`
- `stieltjes_identity_one`: exact von Neumann integral identity (`alpha = 1`)
- `stieltjes_identity_lt_one`: exact Renyi integral identity (`0 < alpha < 1`)
- `stieltjes_identity_gt_one`: exact Renyi integral identity (`1 < alpha < 2`)
- `stieltjes_master_entropy`: strict entropy dominance `renyiEntropy alpha (a / S) < renyiEntropy alpha (b / S)`
  on `alpha in (0, 2)`, and `<=` at `alpha = 2` (strict iff `c_2(a) < c_2(b)`)
- `theorem1_laplacian_coeff_stieltjes`: graph-level Theorem 1 for connected graphs `G_1, G_2`
  with equal edge counts and dominated unsigned Laplacian coefficients `c_k(G_1) <= c_k(G_2)`.
-/

namespace DairykoEntropy

open scoped BigOperators Topology
open MeasureTheory Set Filter Real Finset

/-! ## Section 1: Exact Euler Beta Integral on `(0, inf)` -/

/-- Real Beta integral on `(0, 1)` via Mathlib's `Complex.Gamma_mul_Gamma_eq_betaIntegral`
and Euler's reflection formula `Complex.Gamma_mul_Gamma_one_sub`. -/
lemma real_beta_reflection {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (β - 1) * (1 - u) ^ (-β) = Real.pi / Real.sin (Real.pi * β) := by
  have h1β : 0 < 1 - β := by linarith
  have hcomplex := Complex.betaIntegral_eq_Gamma_mul_div (β : ℂ) ((1 - β : ℝ) : ℂ)
    (by simp [hβ0]) (by simp [h1β])
  have hsum : (β : ℂ) + ((1 - β : ℝ) : ℂ) = 1 := by push_cast; ring
  have hrefl : Complex.Gamma (β : ℂ) * Complex.Gamma ((1 - β : ℝ) : ℂ) =
      (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * (β : ℂ)) := by
    have h := Complex.Gamma_mul_Gamma_one_sub (β : ℂ)
    simpa [Complex.ofReal_sub, Complex.ofReal_one] using h
  rw [hsum, Complex.Gamma_one, div_one, hrefl] at hcomplex
  have hre : (Complex.betaIntegral (β : ℂ) ((1 - β : ℝ) : ℂ)).re =
      Real.pi / Real.sin (Real.pi * β) := by
    rw [hcomplex]
    have hsin : Complex.sin ((Real.pi : ℂ) * (β : ℂ)) = ((Real.sin (Real.pi * β) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Complex.ofReal_sin]
    rw [hsin, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [← hre]
  unfold Complex.betaIntegral
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hcongr : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      ((u : ℂ) ^ ((β : ℂ) - 1) * ((1 - u : ℝ) : ℂ) ^ (((1 - β : ℝ) : ℂ) - 1)) =
        (((u ^ (β - 1) * (1 - u) ^ (-β) : ℝ) : ℂ)) := by
    intro u ⟨hu0, hu1⟩
    have h1u : 0 < 1 - u := by linarith
    have he1 : (u : ℂ) ^ ((β : ℂ) - 1) = ((u ^ (β - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow (le_of_lt hu0)]
    have he2 : ((1 - u : ℝ) : ℂ) ^ (((1 - β : ℝ) : ℂ) - 1) = (((1 - u) ^ (-β) : ℝ) : ℂ) := by
      have hexp : ((1 - β : ℝ) : ℂ) - 1 = ((-β : ℝ) : ℂ) := by push_cast; ring
      rw [hexp, Complex.ofReal_cpow (le_of_lt h1u)]
    rw [he1, he2, ← Complex.ofReal_mul]
  have hae : ∀ᵐ (u : ℝ) ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      ((u : ℂ) ^ ((β : ℂ) - 1) * ((1 - u : ℝ) : ℂ) ^ (((1 - β : ℝ) : ℂ) - 1)) =
        Complex.ofReal (u ^ (β - 1) * (1 - u) ^ (-β)) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_iff.mpr (by rw [show {u : ℝ | ¬u ≠ 1} = {1} by ext; simp]; exact measure_singleton 1)] with u hu
    intro hmem
    exact hcongr u ⟨hmem.1, lt_of_le_of_ne hmem.2 hu⟩
  have hcast : ∫ (u : ℝ) in Set.Ioc (0 : ℝ) 1,
      ((u : ℂ) ^ ((β : ℂ) - 1) * (1 - (u : ℂ)) ^ (((1 - β : ℝ) : ℂ) - 1)) =
      Complex.ofReal (∫ (u : ℝ) in Set.Ioc (0 : ℝ) 1, u ^ (β - 1) * (1 - u) ^ (-β)) := by
    have h := MeasureTheory.integral_congr_ae hae
    have hof : ∫ (a : ℝ) in Set.Ioc (0 : ℝ) 1, Complex.ofReal (a ^ (β - 1) * (1 - a) ^ (-β)) =
        Complex.ofReal (∫ (a : ℝ) in Set.Ioc (0 : ℝ) 1, a ^ (β - 1) * (1 - a) ^ (-β)) :=
      integral_ofReal
    rw [hof] at h
    have heq : (fun u : ℝ => (u : ℂ) ^ ((β : ℂ) - 1) * (1 - (u : ℂ)) ^ (((1 - β : ℝ) : ℂ) - 1)) =
        (fun u : ℝ => (u : ℂ) ^ ((β : ℂ) - 1) * ((1 - u : ℝ) : ℂ) ^ (((1 - β : ℝ) : ℂ) - 1)) := by
      ext u; simp [Complex.ofReal_sub, Complex.ofReal_one]
    rw [heq]; exact h
  rw [hcast, Complex.ofReal_re, MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- Exact Euler Beta integral on `(0, inf)`:
`int_{Ioi 0} t^(beta - 1) / (t + x) = (pi / sin (pi * beta)) * x^(beta - 1)`
for `0 < beta < 1` and `x > 0`. -/
theorem euler_beta_Ioi {β x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hx : 0 < x) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ (β - 1) / (t + x) =
      (Real.pi / Real.sin (Real.pi * β)) * x ^ (β - 1) := by
  let g : ℝ → ℝ := fun u => x * u / (1 - u)
  let g' : ℝ → ℝ := fun u => x / (1 - u) ^ 2
  have hg_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt g (g' u) (Set.Ioo 0 1) u := by
    intro u ⟨_, hu1⟩
    have h1u : 1 - u ≠ 0 := by linarith
    have hnum : HasDerivAt (fun v : ℝ => x * v) x u := by
      simpa using (hasDerivAt_id u).const_mul x
    have hden : HasDerivAt (fun v : ℝ => 1 - v) (-1) u :=
      ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)).congr_deriv (by ring)
    have hq := hnum.div hden h1u
    have heq : (x * (1 - u) - x * u * -1) / (1 - u) ^ 2 = g' u := by
      dsimp [g']; ring
    rw [heq] at hq
    exact hq.hasDerivWithinAt
  have hg_inj : Set.InjOn g (Set.Ioo (0 : ℝ) 1) := by
    intro u₁ ⟨_, hu1⟩ u₂ ⟨_, hu2⟩ heq
    dsimp [g] at heq
    have h1 : 1 - u₁ ≠ 0 := by linarith
    have h2 : 1 - u₂ ≠ 0 := by linarith
    have hx0 : x ≠ 0 := ne_of_gt hx
    field_simp [h1, h2] at heq
    nlinarith
  have hg_img : g '' Set.Ioo (0 : ℝ) 1 = Set.Ioi (0 : ℝ) := by
    ext t
    simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      dsimp [g]
      exact div_pos (mul_pos hx hu0) (by linarith)
    · intro ht
      refine ⟨t / (t + x), ⟨div_pos ht (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      dsimp [g]
      have htx : t + x ≠ 0 := by linarith
      have hx0 : x ≠ 0 := ne_of_gt hx
      field_simp [htx, hx0]
      ring
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    hg_deriv hg_inj (fun t => t ^ (β - 1) / (t + x))
  rw [hg_img] at hcov
  rw [hcov]
  have hsimpl : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      |g' u| • ((g u) ^ (β - 1) / (g u + x)) = x ^ (β - 1) * (u ^ (β - 1) * (1 - u) ^ (-β)) := by
    intro u ⟨hu0, hu1⟩
    have h1u : 0 < 1 - u := by linarith
    have hg'_pos : 0 < g' u := div_pos hx (sq_pos_of_pos h1u)
    rw [smul_eq_mul, abs_of_pos hg'_pos]
    have hgx : g u + x = x / (1 - u) := by
      dsimp [g]; field_simp [ne_of_gt h1u]; ring
    rw [hgx]
    have hpow : (g u) ^ (β - 1) = x ^ (β - 1) * u ^ (β - 1) / (1 - u) ^ (β - 1) := by
      dsimp [g]
      rw [Real.div_rpow (mul_nonneg (le_of_lt hx) (le_of_lt hu0)) (le_of_lt h1u),
        Real.mul_rpow (le_of_lt hx) (le_of_lt hu0)]
    rw [hpow]
    have hpow_neg : (1 - u) ^ (-β) = 1 / ((1 - u) ^ (β - 1) * (1 - u)) := by
      have hadd : (1 - u) ^ (β - 1) * (1 - u) = (1 - u) ^ β := by
        conv_rhs => rw [show β = (β - 1) + 1 by ring]
        rw [Real.rpow_add h1u, Real.rpow_one]
      rw [hadd, Real.rpow_neg (le_of_lt h1u), one_div]
    rw [hpow_neg]
    dsimp [g']
    have hx0 : x ≠ 0 := ne_of_gt hx
    have h1u0 : 1 - u ≠ 0 := ne_of_gt h1u
    have h1up : (1 - u) ^ (β - 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos h1u _)
    field_simp [hx0, h1u0, h1up]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hsimpl,
    MeasureTheory.integral_const_mul, real_beta_reflection hβ0 hβ1, mul_comm]

/-- Integrability of `t^(beta - 1) / (t + x)` on `Ioi 0` for `0 < beta < 1`, `x > 0`. -/
lemma integrableOn_rpow_div_add {β x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => t ^ (β - 1) / (t + x)) (Set.Ioi 0) volume := by
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
  rw [hsplit, MeasureTheory.integrableOn_union]
  constructor
  · -- On (0, 1], bounded by x⁻¹ * t^(beta - 1)
    have hdom : IntegrableOn (fun t : ℝ => x⁻¹ * t ^ (β - 1)) (Set.Ioc 0 1) volume := by
      have hi : IntervalIntegrable (fun t : ℝ => t ^ (β - 1)) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hi |>.const_mul x⁻¹
    refine hdom.mono' ?_ ?_
    · refine ((measurable_id.pow_const (β - 1)).div (measurable_id.add_const x)).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with t ⟨ht0, _⟩
      rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (le_of_lt ht0) _) (by linarith))]
      rw [inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg (le_of_lt ht0) _) hx (by linarith)
  · -- On (1, inf), bounded by t^(beta - 2) with beta - 2 < -1
    have hdom : IntegrableOn (fun t : ℝ => t ^ (β - 2)) (Set.Ioi 1) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)
    refine hdom.mono' ?_ ?_
    · refine ((measurable_id.pow_const (β - 1)).div (measurable_id.add_const x)).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with t ht1
      have ht1' : 1 < t := ht1
      have ht0 : 0 < t := by linarith
      rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (le_of_lt ht0) _) (by linarith))]
      have hpow : t ^ (β - 2) = t ^ (β - 1) / t := by
        rw [show β - 2 = (β - 1) - 1 by ring, Real.rpow_sub ht0, Real.rpow_one]
      rw [hpow]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg (le_of_lt ht0) _) ht0 (by linarith)

/-! ## Section 2: Shifted Polynomial `Q(x, t)` and Asymptotic Decay of `F(t)` -/

/-- Shifted characteristic polynomial `Q(x, t) = prod_i (t + x_i)`. -/
def shiftedPoly {N : ℕ} (x : Fin N → ℝ) (t : ℝ) : ℝ :=
  ∏ i : Fin N, (t + x i)

lemma shiftedPoly_pos {N : ℕ} {x : Fin N → ℝ} (hx : ∀ i, 0 < x i) {t : ℝ} (ht : 0 ≤ t) :
    0 < shiftedPoly x t :=
  Finset.prod_pos fun i _ => by linarith [hx i]

lemma log_shiftedPoly_div_eq_sum {N : ℕ} {a b : Fin N → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {t : ℝ} (ht : 0 ≤ t) :
    Real.log (shiftedPoly b t / shiftedPoly a t) =
      ∑ i : Fin N, (Real.log (t + b i) - Real.log (t + a i)) := by
  have hQa : 0 < shiftedPoly a t := shiftedPoly_pos ha ht
  have hQb : 0 < shiftedPoly b t := shiftedPoly_pos hb ht
  rw [Real.log_div (ne_of_gt hQb) (ne_of_gt hQa)]
  unfold shiftedPoly
  rw [Real.log_prod (fun i _ => ne_of_gt (by linarith [hb i])),
    Real.log_prod (fun i _ => ne_of_gt (by linarith [ha i])),
    ← Finset.sum_sub_distrib]

/-- Elementary `O(1/t^2)` bound for `log(1 + u) - u` for `u >= 0`: `|log(1 + u) - u| <= u^2 / 2`. -/
lemma abs_log_one_add_sub_le {u : ℝ} (hu : 0 ≤ u) :
    |Real.log (1 + u) - u| ≤ u ^ 2 / 2 := by
  have hupper : Real.log (1 + u) ≤ u := by
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)
    linarith
  have hlower : u - u ^ 2 / 2 ≤ Real.log (1 + u) := by
    -- f(s) = log(1 + s) - s + s^2 / 2 has f(0) = 0 and f'(s) = s^2 / (1 + s) >= 0 on [0, u]
    let f : ℝ → ℝ := fun s => Real.log (1 + s) - s + s ^ 2 / 2
    have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) u,
        HasDerivAt f (1 / (1 + s) - 1 + s) s := by
      intro s hs
      have h1 : HasDerivAt (fun v : ℝ => Real.log (1 + v)) (1 / (1 + s)) s := by
        have h1s : 1 + s ≠ 0 := by linarith [hs.1]
        simpa [one_div] using ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).log h1s
      have h2 : HasDerivAt (fun v : ℝ => v ^ 2 / 2) s s := by
        have := ((hasDerivAt_pow 2 s).div_const 2)
        simpa [mul_div_cancel_left₀] using this
      exact (h1.sub (hasDerivAt_id s)).add h2
    have hmono : MonotoneOn f (Set.Icc 0 u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      · exact fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
      · exact fun s hs => (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hmem := interior_subset hs
        rw [(hderiv s hmem).deriv]
        have h1s : 0 < 1 + s := by linarith [hmem.1]
        have : 1 / (1 + s) - 1 + s = s ^ 2 / (1 + s) := by field_simp [ne_of_gt h1s]; ring
        rw [this]
        exact div_nonneg (sq_nonneg s) (le_of_lt h1s)
    have h0 := hmono (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu
    dsimp [f] at h0
    simp only [add_zero, Real.log_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div] at h0
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- Key `O(t^{-2})` uniform bound on `|F(t)|` when `sum a = sum b`. -/
lemma abs_log_shiftedPoly_div_le {N : ℕ} {a b : Fin N → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hsum : ∑ i : Fin N, a i = ∑ i : Fin N, b i) {t : ℝ} (ht : 0 < t) :
    |Real.log (shiftedPoly b t / shiftedPoly a t)| ≤
      ((∑ i : Fin N, (b i ^ 2 + a i ^ 2)) / 2) / t ^ 2 := by
  rw [log_shiftedPoly_div_eq_sum ha hb (le_of_lt ht)]
  have hrew : ∑ i : Fin N, (Real.log (t + b i) - Real.log (t + a i)) =
      ∑ i : Fin N, ((Real.log (1 + b i / t) - b i / t) - (Real.log (1 + a i / t) - a i / t)) := by
    have h0 : ∑ i : Fin N, (b i / t - a i / t) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, hsum, sub_self]
    have hterm : ∀ i : Fin N,
        Real.log (t + b i) - Real.log (t + a i) =
          Real.log (1 + b i / t) - Real.log (1 + a i / t) := by
      intro i
      have ht0 : t ≠ 0 := ne_of_gt ht
      have hbi : 0 < b i := hb i
      have hai : 0 < a i := ha i
      have htb : t + b i = t * (1 + b i / t) := by field_simp [ht0]
      have hta : t + a i = t * (1 + a i / t) := by field_simp [ht0]
      rw [htb, hta, Real.log_mul ht0 (ne_of_gt (by positivity)),
        Real.log_mul ht0 (ne_of_gt (by positivity))]
      ring
    simp_rw [hterm]
    calc ∑ i : Fin N, (Real.log (1 + b i / t) - Real.log (1 + a i / t))
        = ∑ i : Fin N, (Real.log (1 + b i / t) - Real.log (1 + a i / t)) -
            ∑ i : Fin N, (b i / t - a i / t) := by rw [h0, sub_zero]
      _ = ∑ i : Fin N, ((Real.log (1 + b i / t) - b i / t) - (Real.log (1 + a i / t) - a i / t)) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
  rw [hrew]
  calc |∑ i : Fin N, ((Real.log (1 + b i / t) - b i / t) - (Real.log (1 + a i / t) - a i / t))|
      ≤ ∑ i : Fin N, |(Real.log (1 + b i / t) - b i / t) - (Real.log (1 + a i / t) - a i / t)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin N, ((b i / t) ^ 2 / 2 + (a i / t) ^ 2 / 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc |(Real.log (1 + b i / t) - b i / t) - (Real.log (1 + a i / t) - a i / t)|
            ≤ |Real.log (1 + b i / t) - b i / t| + |Real.log (1 + a i / t) - a i / t| :=
              abs_sub _ _
          _ ≤ (b i / t) ^ 2 / 2 + (a i / t) ^ 2 / 2 :=
              add_le_add (abs_log_one_add_sub_le (div_nonneg (le_of_lt (hb i)) (le_of_lt ht)))
                (abs_log_one_add_sub_le (div_nonneg (le_of_lt (ha i)) (le_of_lt ht)))
    _ = ((∑ i : Fin N, (b i ^ 2 + a i ^ 2)) / 2) / t ^ 2 := by
        have h1 : ∀ i : Fin N, (b i / t) ^ 2 / 2 + (a i / t) ^ 2 / 2 =
            ((b i ^ 2 + a i ^ 2) / 2) / t ^ 2 := by
          intro i; field_simp [ne_of_gt ht]
        simp_rw [h1, ← Finset.sum_div]

/-- Integrability of `t^(alpha - 1) * log(Q_b(t) / Q_a(t))` on `Ioi 0` for every `0 < alpha < 2`. -/
lemma integrableOn_rpow_mul_log_shiftedPoly {N : ℕ} {a b : Fin N → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hsum : ∑ i : Fin N, a i = ∑ i : Fin N, b i)
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    IntegrableOn (fun t : ℝ => t ^ (α - 1) * Real.log (shiftedPoly b t / shiftedPoly a t))
      (Set.Ioi 0) volume := by
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
  rw [hsplit, MeasureTheory.integrableOn_union]
  have hF_cont : ContinuousOn (fun t : ℝ => Real.log (shiftedPoly b t / shiftedPoly a t)) (Set.Ici 0) := by
    intro t ht
    refine ContinuousAt.continuousWithinAt ?_
    have hQa : shiftedPoly a t ≠ 0 := ne_of_gt (shiftedPoly_pos ha ht)
    have hQb : shiftedPoly b t ≠ 0 := ne_of_gt (shiftedPoly_pos hb ht)
    have hcQ : ∀ x : Fin N → ℝ, Continuous (shiftedPoly x) := fun x =>
      continuous_finsetProd _ fun i _ => continuous_id.add continuous_const
    exact ((hcQ b).continuousAt.div (hcQ a).continuousAt hQa).log (div_ne_zero hQb hQa)
  constructor
  · -- On (0, 1], F(t) is bounded by M (continuous on compact [0, 1]), and t^(alpha - 1) is integrable
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hF_cont.mono (fun t ht => ht.1 : Set.Icc (0 : ℝ) 1 ⊆ Set.Ici 0))
    have hdom : IntegrableOn (fun t : ℝ => |M| * t ^ (α - 1)) (Set.Ioc 0 1) volume := by
      have hi : IntervalIntegrable (fun t : ℝ => t ^ (α - 1)) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hi).const_mul |M|
    refine hdom.mono' ?_ ?_
    · refine ((measurable_id.pow_const (α - 1)).aestronglyMeasurable).mul ?_
      exact (hF_cont.mono (fun t (ht : t ∈ Set.Ioc (0 : ℝ) 1) => le_of_lt ht.1)).aestronglyMeasurable measurableSet_Ioc
    · rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with t ⟨ht0, ht1⟩
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt ht0) _), mul_comm]
      exact mul_le_mul_of_nonneg_right ((hM t ⟨le_of_lt ht0, ht1⟩).trans (le_abs_self M))
        (Real.rpow_nonneg (le_of_lt ht0) _)
  · -- On (1, inf), |t^(alpha - 1) * F(t)| <= C * t^(alpha - 3) with alpha - 3 < -1
    set C := (∑ i : Fin N, (b i ^ 2 + a i ^ 2)) / 2
    have hdom : IntegrableOn (fun t : ℝ => C * t ^ (α - 3)) (Set.Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)).const_mul C
    refine hdom.mono' ?_ ?_
    · refine ((measurable_id.pow_const (α - 1)).aestronglyMeasurable).mul ?_
      exact (hF_cont.mono (fun t ht => by
        have ht1 : 1 < t := ht; exact Set.mem_Ici.mpr (by linarith))).aestronglyMeasurable measurableSet_Ioi
    · rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with t ht1
      have ht1' : 1 < t := ht1
      have ht0 : 0 < t := by linarith
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt ht0) _)]
      have hpow : C * t ^ (α - 3) = t ^ (α - 1) * (C / t ^ 2) := by
        have h1 : t ^ (α - 3) = t ^ (α - 1) / t ^ 2 := by
          rw [show α - 3 = (α - 1) - 2 by ring, Real.rpow_sub ht0, Real.rpow_two]
        rw [h1]; ring
      rw [hpow]
      exact mul_le_mul_of_nonneg_left (abs_log_shiftedPoly_div_le ha hb hsum ht0)
        (Real.rpow_nonneg (le_of_lt ht0) _)

/-! ## Section 3: Exact Stieltjes Integral Identities (`alpha = 1`, `(0, 1)`, `(1, 2)`) -/

/-- Exact Stieltjes identity at `alpha = 1` (von Neumann entropy):
`sum a_i log a_i - sum b_i log b_i = int_{Ioi 0} log(Q_b(t) / Q_a(t)) dt`. -/
theorem stieltjes_identity_one {N : ℕ} {a b : Fin N → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hsum : ∑ i : Fin N, a i = ∑ i : Fin N, b i) :
    ∑ i : Fin N, a i * Real.log (a i) - ∑ i : Fin N, b i * Real.log (b i) =
      ∫ t in Set.Ioi (0 : ℝ), Real.log (shiftedPoly b t / shiftedPoly a t) := by
  let G₁ : ℝ → ℝ := fun t => ∑ i : Fin N, ((t + b i) * Real.log (t + b i) - (t + a i) * Real.log (t + a i))
  have hG₁_cont : ContinuousWithinAt G₁ (Set.Ici 0) 0 := by
    refine ContinuousAt.continuousWithinAt ?_
    change Tendsto G₁ (𝓝 0) (𝓝 (G₁ 0))
    refine tendsto_finsetSum _ fun i _ => ?_
    have hc1 : ContinuousAt (fun s : ℝ => (s + b i) * Real.log (s + b i)) 0 :=
      (continuousAt_id.add continuousAt_const).mul
        ((continuousAt_id.add continuousAt_const).log (by change (0 : ℝ) + b i ≠ 0; linarith [hb i]))
    have hc2 : ContinuousAt (fun s : ℝ => (s + a i) * Real.log (s + a i)) 0 :=
      (continuousAt_id.add continuousAt_const).mul
        ((continuousAt_id.add continuousAt_const).log (by change (0 : ℝ) + a i ≠ 0; linarith [ha i]))
    exact (hc1.sub hc2).tendsto
  have hG₁_deriv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt G₁ (Real.log (shiftedPoly b t / shiftedPoly a t)) t := by
    intro t ht
    rw [log_shiftedPoly_div_eq_sum ha hb (le_of_lt ht)]
    have hterm : ∀ i : Fin N,
        HasDerivAt (fun s : ℝ => (s + b i) * Real.log (s + b i) - (s + a i) * Real.log (s + a i))
          (Real.log (t + b i) - Real.log (t + a i)) t := by
      intro i
      have h1 : HasDerivAt (fun s : ℝ => (s + b i) * Real.log (s + b i))
          (Real.log (t + b i) + 1) t := by
        have hpos : t + b i ≠ 0 := ne_of_gt (by linarith [hb i, Set.mem_Ioi.mp ht])
        have hd := ((hasDerivAt_id t).add_const (b i)).mul (((hasDerivAt_id t).add_const (b i)).log hpos)
        exact hd.congr_deriv (by dsimp; field_simp [hpos])
      have h2 : HasDerivAt (fun s : ℝ => (s + a i) * Real.log (s + a i))
          (Real.log (t + a i) + 1) t := by
        have hpos : t + a i ≠ 0 := ne_of_gt (by linarith [ha i, Set.mem_Ioi.mp ht])
        have hd := ((hasDerivAt_id t).add_const (a i)).mul (((hasDerivAt_id t).add_const (a i)).log hpos)
        exact hd.congr_deriv (by dsimp; field_simp [hpos])
      exact (h1.fun_sub h2).congr_deriv (by ring)
    exact HasDerivAt.fun_sum fun i _ => hterm i
  have hG₁_tendsto : Tendsto G₁ atTop (𝓝 0) := by
    have hlim_term : ∀ x : ℝ, 0 < x → Tendsto (fun t : ℝ => (t + x) * Real.log (1 + x / t)) atTop (𝓝 x) := by
      intro x hx
      have hratio : Tendsto (fun h : ℝ => Real.log (1 + h) / h) (𝓝[≠] 0) (𝓝 1) := by
        have hd : HasDerivAt (fun h : ℝ => Real.log (1 + h)) 1 0 := by
          simpa using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id 0)).log (by norm_num)
        have hsl := hasDerivAt_iff_tendsto_slope.mp hd
        refine hsl.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with h _
        simp [slope_def_field]
      have hxt : Tendsto (fun t : ℝ => x / t) atTop (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        exact div_ne_zero (ne_of_gt hx) (ne_of_gt ht)
      have h1 : Tendsto (fun t : ℝ => Real.log (1 + x / t) / (x / t)) atTop (𝓝 1) :=
        hratio.comp hxt
      have h2 : Tendsto (fun t : ℝ => (1 + x / t) * (x * (Real.log (1 + x / t) / (x / t)))) atTop (𝓝 ((1 + 0) * (x * 1))) :=
        ((tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).mul (h1.const_mul x))
      rw [add_zero, one_mul, mul_one] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have ht0 : t ≠ 0 := ne_of_gt ht
      have hx0 : x ≠ 0 := ne_of_gt hx
      field_simp [ht0, hx0]
    have hsum_lim : Tendsto (fun t : ℝ =>
        ∑ i : Fin N, ((t + b i) * Real.log (1 + b i / t) - (t + a i) * Real.log (1 + a i / t)))
        atTop (𝓝 (∑ i : Fin N, (b i - a i))) :=
      tendsto_finsetSum _ fun i _ => (hlim_term (b i) (hb i)).sub (hlim_term (a i) (ha i))
    have h0 : ∑ i : Fin N, (b i - a i) = 0 := by
      rw [Finset.sum_sub_distrib, hsum, sub_self]
    rw [h0] at hsum_lim
    refine hsum_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hterm_eq : ∀ i : Fin N,
        (t + b i) * Real.log (t + b i) - (t + a i) * Real.log (t + a i) =
          (b i - a i) * Real.log t + ((t + b i) * Real.log (1 + b i / t) - (t + a i) * Real.log (1 + a i / t)) := by
      intro i
      have htb : t + b i = t * (1 + b i / t) := by field_simp [ht0]
      have hta : t + a i = t * (1 + a i / t) := by field_simp [ht0]
      have hb1 : 0 < 1 + b i / t := by have := hb i; positivity
      have ha1 : 0 < 1 + a i / t := by have := ha i; positivity
      conv_lhs => rw [htb, hta]
      rw [Real.log_mul ht0 (ne_of_gt hb1), Real.log_mul ht0 (ne_of_gt ha1)]
      have h1 : t * (1 + b i / t) = t + b i := htb.symm
      have h2 : t * (1 + a i / t) = t + a i := hta.symm
      rw [h1, h2]; ring
    dsimp [G₁]
    simp_rw [hterm_eq, Finset.sum_add_distrib, ← Finset.sum_mul, h0, zero_mul, zero_add]
  have hint : IntegrableOn (fun t : ℝ => Real.log (shiftedPoly b t / shiftedPoly a t)) (Set.Ioi 0) volume := by
    have h := integrableOn_rpow_mul_log_shiftedPoly ha hb hsum (α := 1) (by norm_num) (by norm_num)
    refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hG₁_cont hG₁_deriv hint hG₁_tendsto
  rw [hftc, zero_sub]
  dsimp [G₁]
  simp only [zero_add, Finset.sum_sub_distrib]
  ring

/-- Helper: boundary function `H(t) = (t^alpha / alpha) * log(Q_b(t) / Q_a(t))` vanishes at `0+`
and `+inf` for `0 < alpha < 2`. -/
lemma stieltjes_boundary_limits {N : ℕ} {a b : Fin N → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hsum : ∑ i : Fin N, a i = ∑ i : Fin N, b i)
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    ContinuousWithinAt (fun t : ℝ => (t ^ α / α) * Real.log (shiftedPoly b t / shiftedPoly a t)) (Set.Ici 0) 0 ∧
    Tendsto (fun t : ℝ => (t ^ α / α) * Real.log (shiftedPoly b t / shiftedPoly a t)) atTop (𝓝 0) := by
  constructor
  · refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (fun t : ℝ => t ^ α / α) 0 :=
      (Real.continuous_rpow_const (le_of_lt hα0)).continuousAt.div_const α
    have hcQ : ∀ x : Fin N → ℝ, Continuous (shiftedPoly x) := fun x =>
      continuous_finsetProd _ fun i _ => continuous_id.add continuous_const
    have hQa : shiftedPoly a 0 ≠ 0 := ne_of_gt (shiftedPoly_pos ha (le_refl 0))
    have hQb : shiftedPoly b 0 ≠ 0 := ne_of_gt (shiftedPoly_pos hb (le_refl 0))
    have h2 : ContinuousAt (fun t : ℝ => Real.log (shiftedPoly b t / shiftedPoly a t)) 0 :=
      ((hcQ b).continuousAt.div (hcQ a).continuousAt hQa).log (div_ne_zero hQb hQa)
    exact h1.mul h2
  · set C := (∑ i : Fin N, (b i ^ 2 + a i ^ 2)) / 2
    have hzero : Tendsto (fun t : ℝ => (C / α) * t ^ (α - 2)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < -(α - 2))).const_mul (C / α)
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [norm_mul, Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (le_of_lt hα0))]
    have hbd := abs_log_shiftedPoly_div_le ha hb hsum ht
    have hpow : (C / α) * t ^ (α - 2) = (t ^ α / α) * (C / t ^ 2) := by
      have : t ^ (α - 2) = t ^ α / t ^ 2 := by rw [Real.rpow_sub ht, Real.rpow_two]
      rw [this]; ring
    rw [hpow]
    exact mul_le_mul_of_nonneg_left hbd (div_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (le_of_lt hα0))

/-- Exact Stieltjes identity for `0 < alpha < 1`:
`sum b_i^alpha - sum a_i^alpha = (alpha * sin(pi * alpha) / pi) * int_{Ioi 0} t^(alpha - 1) log(Q_b(t)/Q_a(t))`. -/
theorem stieltjes_identity_lt_one {N : ℕ} {a b : Fin N → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hsum : ∑ i : Fin N, a i = ∑ i : Fin N, b i)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∑ i : Fin N, (b i) ^ α - ∑ i : Fin N, (a i) ^ α =
      (α * Real.sin (Real.pi * α) / Real.pi) *
        ∫ t in Set.Ioi (0 : ℝ), t ^ (α - 1) * Real.log (shiftedPoly b t / shiftedPoly a t) := by
  let H : ℝ → ℝ := fun t => (t ^ α / α) * Real.log (shiftedPoly b t / shiftedPoly a t)
  let f₁ : ℝ → ℝ := fun t => t ^ (α - 1) * Real.log (shiftedPoly b t / shiftedPoly a t)
  let f₂ : ℝ → ℝ := fun t => (1 / α) * ∑ i : Fin N,
    (a i * (t ^ (α - 1) / (t + a i)) - b i * (t ^ (α - 1) / (t + b i)))
  have hH_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt H (f₁ t + f₂ t) t := by
    intro t ht
    have ht0 : 0 < t := ht
    have hαne : α ≠ 0 := ne_of_gt hα0
    have hd1 : HasDerivAt (fun s : ℝ => s ^ α / α) (t ^ (α - 1)) t :=
      ((Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht0)) (p := α)).div_const α).congr_deriv
        (by rw [mul_div_cancel_left₀ _ hαne])
    have hd2 : HasDerivAt (fun s : ℝ => Real.log (shiftedPoly b s / shiftedPoly a s))
        (∑ i : Fin N, (1 / (t + b i) - 1 / (t + a i))) t := by
      have hterm : ∀ i : Fin N,
          HasDerivAt (fun s : ℝ => Real.log (s + b i) - Real.log (s + a i))
            (1 / (t + b i) - 1 / (t + a i)) t := by
        intro i
        have hb0 : t + b i ≠ 0 := ne_of_gt (by linarith [hb i])
        have ha0 : t + a i ≠ 0 := ne_of_gt (by linarith [ha i])
        have hdb : HasDerivAt (fun s : ℝ => Real.log (s + b i)) (1 / (t + b i)) t := by
          simpa [one_div] using ((hasDerivAt_id t).add_const (b i)).log hb0
        have hda : HasDerivAt (fun s : ℝ => Real.log (s + a i)) (1 / (t + a i)) t := by
          simpa [one_div] using ((hasDerivAt_id t).add_const (a i)).log ha0
        exact hdb.fun_sub hda
      have hsum_d := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hterm i
      refine hsum_d.congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds ht0] with s hs
      exact log_shiftedPoly_div_eq_sum ha hb (le_of_lt hs)
    refine (hd1.mul hd2).congr_deriv ?_
    dsimp [f₁, f₂]
    congr 1
    have hpow : t ^ α = t * t ^ (α - 1) := by
      conv_lhs => rw [show α = 1 + (α - 1) by ring]
      rw [Real.rpow_add ht0, Real.rpow_one]
    rw [hpow, one_div]
    calc t * t ^ (α - 1) / α * ∑ i : Fin N, (1 / (t + b i) - 1 / (t + a i))
        = α⁻¹ * ∑ i : Fin N, (t * t ^ (α - 1)) * (1 / (t + b i) - 1 / (t + a i)) := by
            rw [← Finset.mul_sum]; ring
      _ = α⁻¹ * ∑ i : Fin N, (a i * (t ^ (α - 1) / (t + a i)) - b i * (t ^ (α - 1) / (t + b i))) := by
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            have hb0 : t + b i ≠ 0 := ne_of_gt (by linarith [hb i])
            have ha0 : t + a i ≠ 0 := ne_of_gt (by linarith [ha i])
            field_simp [hb0, ha0]; ring
  have hint1 : IntegrableOn f₁ (Set.Ioi 0) volume :=
    integrableOn_rpow_mul_log_shiftedPoly ha hb hsum hα0 (by linarith)
  have hint2 : IntegrableOn f₂ (Set.Ioi 0) volume := by
    refine (MeasureTheory.integrable_finsetSum Finset.univ fun i _ => ?_).const_mul (1 / α)
    exact ((integrableOn_rpow_div_add hα0 hα1 (ha i)).const_mul (a i)).sub
      ((integrableOn_rpow_div_add hα0 hα1 (hb i)).const_mul (b i))
  obtain ⟨hH_cont, hH_top⟩ := stieltjes_boundary_limits ha hb hsum hα0 (by linarith)
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hH_cont hH_deriv (hint1.add hint2) hH_top
  rw [Real.zero_rpow (ne_of_gt hα0), zero_div, zero_mul, sub_zero] at hftc
  have hsplit_int : ∫ t in Set.Ioi (0 : ℝ), (f₁ t + f₂ t) =
      (∫ t in Set.Ioi (0 : ℝ), f₁ t) + (∫ t in Set.Ioi (0 : ℝ), f₂ t) :=
    MeasureTheory.integral_add hint1 hint2
  rw [hsplit_int] at hftc
  -- Evaluate int f₂ via Euler Beta
  have hf₂_eval : ∫ t in Set.Ioi (0 : ℝ), f₂ t =
      (1 / α) * (Real.pi / Real.sin (Real.pi * α)) *
        (∑ i : Fin N, (a i) ^ α - ∑ i : Fin N, (b i) ^ α) := by
    dsimp [f₂]
    rw [MeasureTheory.integral_const_mul]
    have hsum_int : ∫ t in Set.Ioi (0 : ℝ),
        ∑ i : Fin N, (a i * (t ^ (α - 1) / (t + a i)) - b i * (t ^ (α - 1) / (t + b i))) =
        ∑ i : Fin N, ∫ t in Set.Ioi (0 : ℝ),
          (a i * (t ^ (α - 1) / (t + a i)) - b i * (t ^ (α - 1) / (t + b i))) :=
      MeasureTheory.integral_finsetSum Finset.univ fun i _ =>
        ((integrableOn_rpow_div_add hα0 hα1 (ha i)).const_mul (a i)).sub
          ((integrableOn_rpow_div_add hα0 hα1 (hb i)).const_mul (b i))
    rw [hsum_int]
    have hterm_int : ∀ i : Fin N,
        ∫ t in Set.Ioi (0 : ℝ), (a i * (t ^ (α - 1) / (t + a i)) - b i * (t ^ (α - 1) / (t + b i))) =
          (Real.pi / Real.sin (Real.pi * α)) * ((a i) ^ α - (b i) ^ α) := by
      intro i
      rw [MeasureTheory.integral_sub
        ((integrableOn_rpow_div_add hα0 hα1 (ha i)).const_mul (a i))
        ((integrableOn_rpow_div_add hα0 hα1 (hb i)).const_mul (b i)),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        euler_beta_Ioi hα0 hα1 (ha i), euler_beta_Ioi hα0 hα1 (hb i)]
      have hpa : a i * (a i) ^ (α - 1) = (a i) ^ α := by
        conv_rhs => rw [show α = 1 + (α - 1) by ring]
        rw [Real.rpow_add (ha i), Real.rpow_one]
      have hpb : b i * (b i) ^ (α - 1) = (b i) ^ α := by
        conv_rhs => rw [show α = 1 + (α - 1) by ring]
        rw [Real.rpow_add (hb i), Real.rpow_one]
      calc a i * (Real.pi / Real.sin (Real.pi * α) * a i ^ (α - 1)) -
            b i * (Real.pi / Real.sin (Real.pi * α) * b i ^ (α - 1))
          = (Real.pi / Real.sin (Real.pi * α)) * (a i * a i ^ (α - 1) - b i * b i ^ (α - 1)) := by ring
        _ = (Real.pi / Real.sin (Real.pi * α)) * (a i ^ α - b i ^ α) := by rw [hpa, hpb]
    simp_rw [hterm_int, ← Finset.mul_sum, Finset.sum_sub_distrib, mul_assoc]
  rw [hf₂_eval] at hftc
  have hsin_pos : 0 < Real.sin (Real.pi * α) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hα0) (by nlinarith [Real.pi_pos])
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hsin_ne : Real.sin (Real.pi * α) ≠ 0 := ne_of_gt hsin_pos
  have hα_ne : α ≠ 0 := ne_of_gt hα0
  have hkey : ∫ t in Set.Ioi (0 : ℝ), f₁ t =
      (1 / α) * (Real.pi / Real.sin (Real.pi * α)) * (∑ i : Fin N, b i ^ α - ∑ i : Fin N, a i ^ α) := by
    linarith
  change ∑ i : Fin N, b i ^ α - ∑ i : Fin N, a i ^ α =
    (α * Real.sin (Real.pi * α) / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), f₁ t
  rw [hkey]
  field_simp [hpi_ne, hsin_ne, hα_ne]
  have hsin_ne' : Real.sin (α * Real.pi) ≠ 0 := by rwa [mul_comm]
  rw [mul_div_cancel_right₀ _ hsin_ne']

/-- Exact Stieltjes identity for `1 < alpha < 2`:
`sum a_i^alpha - sum b_i^alpha = (alpha * sin(pi * (alpha - 1)) / pi) * int_{Ioi 0} t^(alpha - 1) log(Q_b(t)/Q_a(t))`. -/
theorem stieltjes_identity_gt_one {N : ℕ} {a b : Fin N → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hsum : ∑ i : Fin N, a i = ∑ i : Fin N, b i)
    {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    ∑ i : Fin N, (a i) ^ α - ∑ i : Fin N, (b i) ^ α =
      (α * Real.sin (Real.pi * (α - 1)) / Real.pi) *
        ∫ t in Set.Ioi (0 : ℝ), t ^ (α - 1) * Real.log (shiftedPoly b t / shiftedPoly a t) := by
  have hα0 : 0 < α := by linarith
  set β := α - 1
  have hβ0 : 0 < β := by linarith
  have hβ1 : β < 1 := by linarith
  let H : ℝ → ℝ := fun t => (t ^ α / α) * Real.log (shiftedPoly b t / shiftedPoly a t)
  let f₁ : ℝ → ℝ := fun t => t ^ (α - 1) * Real.log (shiftedPoly b t / shiftedPoly a t)
  let f₂ : ℝ → ℝ := fun t => (1 / α) * ∑ i : Fin N,
    (b i ^ 2 * (t ^ (β - 1) / (t + b i)) - a i ^ 2 * (t ^ (β - 1) / (t + a i)))
  have hH_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt H (f₁ t + f₂ t) t := by
    intro t ht
    have ht0 : 0 < t := ht
    have hαne : α ≠ 0 := ne_of_gt hα0
    have hd1 : HasDerivAt (fun s : ℝ => s ^ α / α) (t ^ (α - 1)) t :=
      ((Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht0)) (p := α)).div_const α).congr_deriv
        (by rw [mul_div_cancel_left₀ _ hαne])
    have hd2 : HasDerivAt (fun s : ℝ => Real.log (shiftedPoly b s / shiftedPoly a s))
        (∑ i : Fin N, (1 / (t + b i) - 1 / (t + a i))) t := by
      have hterm : ∀ i : Fin N,
          HasDerivAt (fun s : ℝ => Real.log (s + b i) - Real.log (s + a i))
            (1 / (t + b i) - 1 / (t + a i)) t := by
        intro i
        have hb0 : t + b i ≠ 0 := ne_of_gt (by linarith [hb i])
        have ha0 : t + a i ≠ 0 := ne_of_gt (by linarith [ha i])
        have hdb : HasDerivAt (fun s : ℝ => Real.log (s + b i)) (1 / (t + b i)) t := by
          simpa [one_div] using ((hasDerivAt_id t).add_const (b i)).log hb0
        have hda : HasDerivAt (fun s : ℝ => Real.log (s + a i)) (1 / (t + a i)) t := by
          simpa [one_div] using ((hasDerivAt_id t).add_const (a i)).log ha0
        exact hdb.fun_sub hda
      have hsum_d := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hterm i
      refine hsum_d.congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds ht0] with s hs
      exact log_shiftedPoly_div_eq_sum ha hb (le_of_lt hs)
    refine (hd1.mul hd2).congr_deriv ?_
    dsimp [f₁, f₂]
    congr 1
    have hpow : t ^ α = t ^ 2 * t ^ (β - 1) := by
      have : α = 2 + (β - 1) := by dsimp [β]; ring
      conv_lhs => rw [this]
      rw [Real.rpow_add ht0, Real.rpow_two]
    have hzero_sum : ∑ i : Fin N, (b i - a i) * t ^ (β - 1) = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hsum, sub_self, zero_mul]
    rw [hpow, one_div]
    calc t ^ 2 * t ^ (β - 1) / α * ∑ i : Fin N, (1 / (t + b i) - 1 / (t + a i))
        = α⁻¹ * ∑ i : Fin N, t ^ 2 * t ^ (β - 1) * (1 / (t + b i) - 1 / (t + a i)) := by
            rw [← Finset.mul_sum]; ring
      _ = α⁻¹ * (∑ i : Fin N, (b i ^ 2 * (t ^ (β - 1) / (t + b i)) - a i ^ 2 * (t ^ (β - 1) / (t + a i))) -
            ∑ i : Fin N, (b i - a i) * t ^ (β - 1)) := by
            congr 1
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hb0 : t + b i ≠ 0 := ne_of_gt (by linarith [hb i])
            have ha0 : t + a i ≠ 0 := ne_of_gt (by linarith [ha i])
            field_simp [hb0, ha0]; ring
      _ = α⁻¹ * ∑ i : Fin N, (b i ^ 2 * (t ^ (β - 1) / (t + b i)) - a i ^ 2 * (t ^ (β - 1) / (t + a i))) := by
            rw [hzero_sum, sub_zero]
  have hint1 : IntegrableOn f₁ (Set.Ioi 0) volume :=
    integrableOn_rpow_mul_log_shiftedPoly ha hb hsum hα0 hα2
  have hint2 : IntegrableOn f₂ (Set.Ioi 0) volume := by
    refine (MeasureTheory.integrable_finsetSum Finset.univ fun i _ => ?_).const_mul (1 / α)
    exact ((integrableOn_rpow_div_add hβ0 hβ1 (hb i)).const_mul (b i ^ 2)).sub
      ((integrableOn_rpow_div_add hβ0 hβ1 (ha i)).const_mul (a i ^ 2))
  obtain ⟨hH_cont, hH_top⟩ := stieltjes_boundary_limits ha hb hsum hα0 hα2
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hH_cont hH_deriv (hint1.add hint2) hH_top
  rw [Real.zero_rpow (ne_of_gt hα0), zero_div, zero_mul, sub_zero] at hftc
  rw [MeasureTheory.integral_add hint1 hint2] at hftc
  have hf₂_eval : ∫ t in Set.Ioi (0 : ℝ), f₂ t =
      (1 / α) * (Real.pi / Real.sin (Real.pi * β)) *
        (∑ i : Fin N, (b i) ^ α - ∑ i : Fin N, (a i) ^ α) := by
    dsimp [f₂]
    rw [MeasureTheory.integral_const_mul]
    have hsum_int : ∫ t in Set.Ioi (0 : ℝ),
        ∑ i : Fin N, (b i ^ 2 * (t ^ (β - 1) / (t + b i)) - a i ^ 2 * (t ^ (β - 1) / (t + a i))) =
        ∑ i : Fin N, ∫ t in Set.Ioi (0 : ℝ),
          (b i ^ 2 * (t ^ (β - 1) / (t + b i)) - a i ^ 2 * (t ^ (β - 1) / (t + a i))) :=
      MeasureTheory.integral_finsetSum Finset.univ fun i _ =>
        ((integrableOn_rpow_div_add hβ0 hβ1 (hb i)).const_mul (b i ^ 2)).sub
          ((integrableOn_rpow_div_add hβ0 hβ1 (ha i)).const_mul (a i ^ 2))
    rw [hsum_int]
    have hterm_int : ∀ i : Fin N,
        ∫ t in Set.Ioi (0 : ℝ), (b i ^ 2 * (t ^ (β - 1) / (t + b i)) - a i ^ 2 * (t ^ (β - 1) / (t + a i))) =
          (Real.pi / Real.sin (Real.pi * β)) * ((b i) ^ α - (a i) ^ α) := by
      intro i
      rw [MeasureTheory.integral_sub
        ((integrableOn_rpow_div_add hβ0 hβ1 (hb i)).const_mul (b i ^ 2))
        ((integrableOn_rpow_div_add hβ0 hβ1 (ha i)).const_mul (a i ^ 2)),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        euler_beta_Ioi hβ0 hβ1 (hb i), euler_beta_Ioi hβ0 hβ1 (ha i)]
      have hpb : b i ^ 2 * (b i) ^ (β - 1) = (b i) ^ α := by
        have : α = 2 + (β - 1) := by dsimp [β]; ring
        conv_rhs => rw [this]
        rw [Real.rpow_add (hb i), Real.rpow_two]
      have hpa : a i ^ 2 * (a i) ^ (β - 1) = (a i) ^ α := by
        have : α = 2 + (β - 1) := by dsimp [β]; ring
        conv_rhs => rw [this]
        rw [Real.rpow_add (ha i), Real.rpow_two]
      calc b i ^ 2 * (Real.pi / Real.sin (Real.pi * β) * b i ^ (β - 1)) -
            a i ^ 2 * (Real.pi / Real.sin (Real.pi * β) * a i ^ (β - 1))
          = (Real.pi / Real.sin (Real.pi * β)) * (b i ^ 2 * b i ^ (β - 1) - a i ^ 2 * a i ^ (β - 1)) := by ring
        _ = (Real.pi / Real.sin (Real.pi * β)) * (b i ^ α - a i ^ α) := by rw [hpb, hpa]
    simp_rw [hterm_int, ← Finset.mul_sum, Finset.sum_sub_distrib, mul_assoc]
  rw [hf₂_eval] at hftc
  have hsin_pos : 0 < Real.sin (Real.pi * β) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hβ0) (by nlinarith [Real.pi_pos])
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hsin_ne : Real.sin (Real.pi * β) ≠ 0 := ne_of_gt hsin_pos
  have hα_ne : α ≠ 0 := ne_of_gt hα0
  have hkey : ∫ t in Set.Ioi (0 : ℝ), f₁ t =
      (1 / α) * (Real.pi / Real.sin (Real.pi * β)) * (∑ i : Fin N, a i ^ α - ∑ i : Fin N, b i ^ α) := by
    linarith
  change ∑ i : Fin N, a i ^ α - ∑ i : Fin N, b i ^ α =
    (α * Real.sin (Real.pi * β) / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), f₁ t
  rw [hkey]
  field_simp [hpi_ne, hsin_ne, hα_ne]

/-! ## Section 4: Positivity of the Stieltjes Integral and Master Theorem 1 -/

/-- If `Q_b(t) >= Q_a(t)` for all `t > 0` and strictly at some `t₀ > 0`, then the weighted
Stieltjes integral `int_{Ioi 0} t^(alpha - 1) * log(Q_b(t) / Q_a(t))` is strictly positive. -/
lemma stieltjes_integral_pos {N : ℕ} {a b : Fin N → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hsum : ∑ i : Fin N, a i = ∑ i : Fin N, b i)
    (hle : ∀ t : ℝ, 0 < t → shiftedPoly a t ≤ shiftedPoly b t)
    (hlt : ∃ t₀ : ℝ, 0 < t₀ ∧ shiftedPoly a t₀ < shiftedPoly b t₀)
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    0 < ∫ t in Set.Ioi (0 : ℝ), t ^ (α - 1) * Real.log (shiftedPoly b t / shiftedPoly a t) := by
  let f : ℝ → ℝ := fun t => t ^ (α - 1) * Real.log (shiftedPoly b t / shiftedPoly a t)
  have hf_int : IntegrableOn f (Set.Ioi 0) volume :=
    integrableOn_rpow_mul_log_shiftedPoly ha hb hsum hα0 hα2
  have hf_nonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ f t := by
    intro t ht
    refine mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) ?_
    refine Real.log_nonneg ?_
    exact (one_le_div (shiftedPoly_pos ha (le_of_lt ht))).mpr (hle t ht)
  have hf_cont : ContinuousOn f (Set.Ioi 0) := by
    intro t ht
    refine ContinuousAt.continuousWithinAt ?_
    have hcQ : ∀ x : Fin N → ℝ, Continuous (shiftedPoly x) := fun x =>
      continuous_finsetProd _ fun i _ => continuous_id.add continuous_const
    have hQa : shiftedPoly a t ≠ 0 := ne_of_gt (shiftedPoly_pos ha (le_of_lt ht))
    have hQb : shiftedPoly b t ≠ 0 := ne_of_gt (shiftedPoly_pos hb (le_of_lt ht))
    exact (Real.continuousAt_rpow_const t (α - 1) (Or.inl (ne_of_gt ht))).mul
      (((hcQ b).continuousAt.div (hcQ a).continuousAt hQa).log (div_ne_zero hQb hQa))
  rcases hlt with ⟨t₀, ht₀, hlt₀⟩
  have hf_pos₀ : 0 < f t₀ := by
    refine mul_pos (Real.rpow_pos_of_pos ht₀ _) ?_
    refine Real.log_pos ?_
    exact (one_lt_div (shiftedPoly_pos ha (le_of_lt ht₀))).mpr hlt₀
  -- Continuous positive at t₀ in open Ioi 0 => positive on an open neighborhood => positive integral
  have hmem : ∀ᶠ t in 𝓝 t₀, 0 < f t ∧ t ∈ Set.Ioi (0 : ℝ) := by
    have h1 : ∀ᶠ t in 𝓝 t₀, 0 < f t :=
      (hf_cont.continuousAt (isOpen_Ioi.mem_nhds ht₀)).eventually (lt_mem_nhds hf_pos₀)
    have h2 : ∀ᶠ t in 𝓝 t₀, t ∈ Set.Ioi (0 : ℝ) := isOpen_Ioi.mem_nhds ht₀
    exact h1.and h2
  rcases Metric.eventually_nhds_iff.mp hmem with ⟨ε, hε, hball⟩
  have hsub : Set.Ioo (t₀ - ε / 2) (t₀ + ε / 2) ⊆ Set.Ioi 0 := fun t ht =>
    (hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])).2
  have hpos_on : ∀ t ∈ Set.Ioo (t₀ - ε / 2) (t₀ + ε / 2), 0 < f t := fun t ht =>
    (hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])).1
  have hsupp_pos : 0 < volume (Function.support f ∩ Set.Ioi (0 : ℝ)) := by
    have hinc : Set.Ioo (t₀ - ε / 2) (t₀ + ε / 2) ⊆ Function.support f ∩ Set.Ioi (0 : ℝ) :=
      fun t ht => ⟨ne_of_gt (hpos_on t ht), hsub ht⟩
    calc (0 : ENNReal) < volume (Set.Ioo (t₀ - ε / 2) (t₀ + ε / 2)) := by
            rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
      _ ≤ volume (Function.support f ∩ Set.Ioi (0 : ℝ)) := measure_mono hinc
  have hae_nn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Set.Ioi 0)] f := by
    change ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), (0 : ℝ) ≤ f t
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht
    exact hf_nonneg t ht
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hae_nn hf_int]
  exact hsupp_pos

/-- Spectral Master Theorem 1 (strict monotonicity on `0 < alpha < 2`):
If `a, b : Fin N -> R` are strictly positive with equal sum `S > 0`, `Q_a(t) <= Q_b(t)` for all `t > 0`,
and `Q_a(t₀) < Q_b(t₀)` for some `t₀ > 0`, then `renyiEntropy alpha (a / S) < renyiEntropy alpha (b / S)`
for EVERY `alpha in (0, 2)`. -/
theorem stieltjes_master_entropy_lt_two {N : ℕ} {a b : Fin N → ℝ} {S : ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hS : 0 < S)
    (hsumA : ∑ i : Fin N, a i = S) (hsumB : ∑ i : Fin N, b i = S)
    (hle : ∀ t : ℝ, 0 < t → shiftedPoly a t ≤ shiftedPoly b t)
    (hlt : ∃ t₀ : ℝ, 0 < t₀ ∧ shiftedPoly a t₀ < shiftedPoly b t₀)
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    renyiEntropy α (fun i => a i / S) < renyiEntropy α (fun i => b i / S) := by
  have hsum : ∑ i : Fin N, a i = ∑ i : Fin N, b i := hsumA.trans hsumB.symm
  have hI_pos := stieltjes_integral_pos ha hb hsum hle hlt hα0 hα2
  have hNpos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    rcases hlt with ⟨t₀, _, hlt₀⟩
    simp [shiftedPoly] at hlt₀
  by_cases hα1 : α = 1
  · subst hα1
    rw [renyiEntropy_one, renyiEntropy_one,
      vonNeumannEntropy_eq_scale hS a hsumA, vonNeumannEntropy_eq_scale hS b hsumB]
    have hid := stieltjes_identity_one ha hb hsum
    have hI_pos' : 0 < ∫ t in Set.Ioi (0 : ℝ), Real.log (shiftedPoly b t / shiftedPoly a t) := by
      simpa using hI_pos
    have hdiff : ∑ i : Fin N, b i * Real.log (b i) < ∑ i : Fin N, a i * Real.log (a i) := by
      linarith
    have hden : 0 < S * Real.log 2 := mul_pos hS log2_pos_const
    linarith [div_lt_div_of_pos_right hdiff hden]
  · rw [renyiEntropy_eq_scale hα0 hα1 hS a (fun i => le_of_lt (ha i)),
      renyiEntropy_eq_scale hα0 hα1 hS b (fun i => le_of_lt (hb i))]
    have hSa_pos : 0 < ∑ i : Fin N, (a i) ^ α :=
      Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (ha i) α)
        ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩
    have hSb_pos : 0 < ∑ i : Fin N, (b i) ^ α :=
      Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (hb i) α)
        ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩
    have hSα_pos : 0 < S ^ α := Real.rpow_pos_of_pos hS α
    rcases lt_or_gt_of_ne hα1 with hlt1 | hgt1
    · -- 0 < alpha < 1: sum b^alpha > sum a^alpha and 1 / (1 - alpha) > 0
      have hid := stieltjes_identity_lt_one ha hb hsum hα0 hlt1
      have hsin_pos : 0 < Real.sin (Real.pi * α) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hα0) (by nlinarith [Real.pi_pos])
      have hcoeff : 0 < α * Real.sin (Real.pi * α) / Real.pi :=
        div_pos (mul_pos hα0 hsin_pos) Real.pi_pos
      have hpow_lt : ∑ i : Fin N, (a i) ^ α < ∑ i : Fin N, (b i) ^ α := by
        nlinarith
      have hdiv_lt : (∑ i : Fin N, (a i) ^ α) / S ^ α < (∑ i : Fin N, (b i) ^ α) / S ^ α :=
        div_lt_div_of_pos_right hpow_lt hSα_pos
      exact mul_lt_mul_of_pos_left (log2_lt_log2 (div_pos hSa_pos hSα_pos) hdiv_lt)
        (div_pos one_pos (by linarith))
    · -- 1 < alpha < 2: sum a^alpha > sum b^alpha and 1 / (1 - alpha) < 0
      have hid := stieltjes_identity_gt_one ha hb hsum hgt1 hα2
      have hsin_pos : 0 < Real.sin (Real.pi * (α - 1)) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith)) (by nlinarith [Real.pi_pos])
      have hcoeff : 0 < α * Real.sin (Real.pi * (α - 1)) / Real.pi :=
        div_pos (mul_pos hα0 hsin_pos) Real.pi_pos
      have hpow_lt : ∑ i : Fin N, (b i) ^ α < ∑ i : Fin N, (a i) ^ α := by
        nlinarith
      have hdiv_lt : (∑ i : Fin N, (b i) ^ α) / S ^ α < (∑ i : Fin N, (a i) ^ α) / S ^ α :=
        div_lt_div_of_pos_right hpow_lt hSα_pos
      exact mul_lt_mul_of_neg_left (log2_lt_log2 (div_pos hSb_pos hSα_pos) hdiv_lt)
        (div_neg_of_pos_of_neg one_pos (by linarith))

/-! ## Section 5: Unsigned Laplacian Coefficients `c_k(G)` and Graph-Level Theorem 1 -/

/-- Unsigned `k`-th Laplacian coefficient `c_k(G) = (-1)^k * coeff(charpoly(L(G)), n - k)`.
For `k <= n - 1`, `prod_{i < n-1} (t + mu_i(G)) = sum_{k=0}^{n-1} c_k(G) t^{n - 1 - k}`. -/
noncomputable def lapCoeff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * (G.lapMatrix ℝ).charpoly.coeff (n - k)

/-- Polynomial expansion: `shiftedPoly (lapEigPos G) t = sum_{k=0}^{n-1} lapCoeff G k * t^(n - 1 - k)`. -/
lemma shiftedPoly_lapEigPos_eq_sum_lapCoeff {n : ℕ} (hn : 0 < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : ℝ) :
    shiftedPoly (lapEigPos G) t =
      ∑ k ∈ Finset.range n, lapCoeff G k * t ^ (n - 1 - k) := by
  -- Evaluate charpoly(L(G)) at (-t):
  -- charpoly(L(G)).eval (-t) = prod_i (-t - mu_i) = (-1)^n * t * prod_{i < n-1} (t + mu_i)
  have hchar := charpoly_lapMatrix_eq_prod G
  have hdeg : (G.lapMatrix ℝ).charpoly.natDegree = n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have heval_poly : ∀ s : ℝ, (G.lapMatrix ℝ).charpoly.eval (-s) =
      ∑ j ∈ Finset.range (n + 1), (G.lapMatrix ℝ).charpoly.coeff j * (-s) ^ j := by
    intro s
    rw [Polynomial.eval_eq_sum_range, hdeg]
  have heval_prod : ∀ s : ℝ, (G.lapMatrix ℝ).charpoly.eval (-s) =
      (-1 : ℝ) ^ n * s * shiftedPoly (lapEigPos G) s := by
    intro s
    rw [hchar, Polynomial.eval_prod]
    cases n with
    | zero => omega
    | succ m =>
      rw [Fin.prod_univ_castSucc]
      have hlast : lapEig G (Fin.last m) = 0 := lapEig_last_eq_zero hn G
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hlast, sub_zero]
      have hneg : ∀ i : Fin m, -s - lapEig G i.castSucc = (-1 : ℝ) * (s + lapEigPos G i) := by
        intro i
        have hi : lapEigPos G i = lapEig G i.castSucc := rfl
        rw [hi]; ring
      simp_rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      change ((-1 : ℝ) ^ m * shiftedPoly (lapEigPos G) s) * (-s) =
        (-1 : ℝ) ^ (m + 1) * s * shiftedPoly (lapEigPos G) s
      rw [pow_succ]; ring
  -- Also coeff 0 of charpoly(L(G)) is 0 since det(L(G)) = 0
  have hcoeff0 : (G.lapMatrix ℝ).charpoly.coeff 0 = 0 := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hdet : (G.lapMatrix ℝ).det = 0 := G.det_lapMatrix_eq_zero ℝ
    rw [Matrix.det_eq_sign_charpoly_coeff] at hdet
    exact (mul_eq_zero.mp hdet).resolve_left (by simp)
  -- For t != 0, divide by (-1)^n * t; by continuity/polynomial identity it holds for all t!
  have hfor_ne : ∀ s : ℝ, s ≠ 0 →
      shiftedPoly (lapEigPos G) s = ∑ k ∈ Finset.range n, lapCoeff G k * s ^ (n - 1 - k) := by
    intro s hs
    have h1 := heval_poly s
    have h2 := heval_prod s
    -- Rewrite sum over j in range (n + 1) by dropping j = 0 and substituting k = n - j
    rw [Finset.sum_range_succ', hcoeff0, zero_mul, add_zero] at h1
    have hrev : ∑ j ∈ Finset.range n, (G.lapMatrix ℝ).charpoly.coeff (j + 1) * (-s) ^ (j + 1) =
        ∑ k ∈ Finset.range n, (G.lapMatrix ℝ).charpoly.coeff (n - k) * (-s) ^ (n - k) := by
      rw [← Finset.sum_range_reflect (fun k => (G.lapMatrix ℝ).charpoly.coeff (k + 1) * (-s) ^ (k + 1)) n]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hklt : k < n := Finset.mem_range.mp hk
      have hidx : n - 1 - k + 1 = n - k := by omega
      rw [hidx]
    rw [hrev] at h1
    have hsign : ∀ k ∈ Finset.range n,
        (G.lapMatrix ℝ).charpoly.coeff (n - k) * (-s) ^ (n - k) =
          (-1 : ℝ) ^ n * s * (lapCoeff G k * s ^ (n - 1 - k)) := by
      intro k hk
      have hklt : k < n := Finset.mem_range.mp hk
      unfold lapCoeff
      have hneg_pow : (-s) ^ (n - k) = (-1 : ℝ) ^ (n - k) * s ^ (n - k) := by
        rw [neg_eq_neg_one_mul, mul_pow]
      have hspow : s ^ (n - k) = s * s ^ (n - 1 - k) := by
        rw [← pow_succ', show (n - 1 - k) + 1 = n - k by omega]
      have hsign_eq : (-1 : ℝ) ^ (n - k) = (-1 : ℝ) ^ n * (-1 : ℝ) ^ k := by
        have h1 : (-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ k = (-1 : ℝ) ^ n := by
          rw [← pow_add, Nat.sub_add_cancel (le_of_lt hklt)]
        calc (-1 : ℝ) ^ (n - k)
            = (-1 : ℝ) ^ (n - k) * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) := by
                rw [← pow_add, ← two_mul, pow_mul]; norm_num
          _ = ((-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ k) * (-1 : ℝ) ^ k := by ring
          _ = (-1 : ℝ) ^ n * (-1 : ℝ) ^ k := by rw [h1]
      rw [hneg_pow, hspow, hsign_eq]
      ring
    rw [Finset.sum_congr rfl hsign, ← Finset.mul_sum] at h1
    have hfactor : (-1 : ℝ) ^ n * s ≠ 0 := mul_ne_zero (by simp) hs
    exact mul_left_cancel₀ hfactor (h2.symm.trans h1)
  by_cases ht : t = 0
  · -- By continuity at 0
    subst ht
    have hc1 : Continuous (shiftedPoly (lapEigPos G)) :=
      continuous_finsetProd _ fun i _ => continuous_id.add continuous_const
    have hc2 : Continuous (fun s : ℝ => ∑ k ∈ Finset.range n, lapCoeff G k * s ^ (n - 1 - k)) :=
      continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_pow _)
    have hev : ∀ᶠ s in 𝓝[≠] (0 : ℝ),
        shiftedPoly (lapEigPos G) s = ∑ k ∈ Finset.range n, lapCoeff G k * s ^ (n - 1 - k) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hfor_ne s hs
    exact tendsto_nhds_unique (hc1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hc2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun _ h => h.symm))
  · exact hfor_ne t ht

/-- Exact Newton identity linking `lapCoeff G 2` to `sum mu_i^2`:
`2 * lapCoeff G 2 = (2m)^2 - sum mu_i^2`. -/
lemma two_mul_lapCoeff_two {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    2 * lapCoeff G 2 =
      (2 * (G.edgeFinset.card : ℝ)) ^ 2 - ∑ i : Fin (n - 1), (lapEigPos G i) ^ 2 := by
  -- Express lapCoeff G 2 via 2nd derivative / coefficient comparison of prod (t + mu_i)
  -- Easier: use Polynomial identity directly on P(X) = prod_{i < n-1} (X + C (mu_i))
  -- Coefficient of X^{n-3} in P(X) is lapCoeff G 2, and by algebra equals sum_{i < j} mu_i mu_j!
  have hpoly_eq : (∏ i : Fin (n - 1), (Polynomial.X + Polynomial.C (lapEigPos G i))) =
      ∑ k ∈ Finset.range n, Polynomial.C (lapCoeff G k) * Polynomial.X ^ (n - 1 - k) := by
    apply Polynomial.funext
    intro t
    simp only [Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow]
    exact shiftedPoly_lapEigPos_eq_sum_lapCoeff (by omega) G t
  -- Compare coeff (n - 3) if n >= 3; if n = 2, both sides are 0!
  by_cases hn2 : n = 2
  · subst hn2
    have hl2 : lapCoeff G 2 = 0 := by
      unfold lapCoeff
      simp only [Nat.sub_self]
      have : Nonempty (Fin 2) := ⟨0⟩
      have hdet : (G.lapMatrix ℝ).det = 0 := G.det_lapMatrix_eq_zero ℝ
      rw [Matrix.det_eq_sign_charpoly_coeff] at hdet
      have h0 := (mul_eq_zero.mp hdet).resolve_left (by simp)
      rw [h0, mul_zero]
    rw [hl2, mul_zero]
    have hsum := sum_lapEigPos_eq_two_mul_edges (by omega : 0 < 2) G
    simp only [Nat.reduceSub, Fin.sum_univ_one] at hsum ⊢
    rw [← hsum]
    ring
  · have hn3 : 3 ≤ n := by omega
    -- Compute (sum mu_i)^2 - sum mu_i^2 = 2 * sum_{i < j} mu_i mu_j = 2 * coeff (n - 3) of prod (X + mu_i)
    -- Direct induction on Finset s for prod_{i in s} (X + C (f i))!
    have hprod_coeff : ∀ (s : Finset (Fin (n - 1))) (f : Fin (n - 1) → ℝ),
        2 ≤ s.card →
        2 * (∏ i ∈ s, (Polynomial.X + Polynomial.C (f i))).coeff (s.card - 2) =
          (∑ i ∈ s, f i) ^ 2 - ∑ i ∈ s, (f i) ^ 2 := by
      intro s f
      induction s using Finset.induction_on with
      | empty => intro h; simp at h
      | @insert a s ha ih =>
        intro hcard
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
          Finset.sum_insert ha, Finset.sum_insert ha]
        rw [Finset.card_insert_of_notMem ha] at hcard
        have hs1 : 1 ≤ s.card := by omega
        set Q := ∏ i ∈ s, (Polynomial.X + Polynomial.C (f i))
        have hQ_next : ∀ (t : Finset (Fin (n - 1))), 1 ≤ t.card →
            (∏ i ∈ t, (Polynomial.X + Polynomial.C (f i))).coeff (t.card - 1) = ∑ i ∈ t, f i := by
          intro t ht
          induction t using Finset.induction_on with
          | empty => simp at ht
          | @insert x t hx iht =>
            rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx, Finset.sum_insert hx]
            simp only [Nat.add_sub_cancel]
            rw [add_mul, Polynomial.coeff_add]
            by_cases ht0 : t.card = 0
            · rw [Finset.card_eq_zero.mp ht0]
              simp [Polynomial.coeff_X, Polynomial.coeff_C]
            · have ht1 : 1 ≤ t.card := by omega
              have hQt_monic : (∏ i ∈ t, (Polynomial.X + Polynomial.C (f i))).Monic :=
                Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_add_C (f i)
              have hQt_deg : (∏ i ∈ t, (Polynomial.X + Polynomial.C (f i))).natDegree = t.card := by
                rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_add_C (f i))]
                simp
              have h1 : (Polynomial.X * ∏ i ∈ t, (Polynomial.X + Polynomial.C (f i))).coeff t.card =
                  (∏ i ∈ t, (Polynomial.X + Polynomial.C (f i))).coeff (t.card - 1) := by
                cases hc : t.card with
                | zero => omega
                | succ m => simp [Polynomial.coeff_X_mul]
              have h2 : (Polynomial.C (f x) * ∏ i ∈ t, (Polynomial.X + Polynomial.C (f i))).coeff t.card =
                  f x * (∏ i ∈ t, (Polynomial.X + Polynomial.C (f i))).coeff t.card :=
                Polynomial.coeff_C_mul _
              have htop : (∏ i ∈ t, (Polynomial.X + Polynomial.C (f i))).coeff t.card = 1 := by
                rw [← hQt_deg]; exact hQt_monic.leadingCoeff
              rw [h1, h2, iht ht1, htop, mul_one, add_comm]
        rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
        have hsub : s.card + 1 - 2 = s.card - 1 := by omega
        rw [hsub, mul_add, hQ_next s hs1]
        by_cases hs2 : s.card = 1
        · rw [hs2, Nat.sub_self, Polynomial.coeff_X_mul_zero, mul_zero, zero_add]
          rcases Finset.card_eq_one.mp hs2 with ⟨b, rfl⟩
          simp; ring
        · have hs_ge2 : 2 ≤ s.card := by omega
          have hsc : s.card - 1 = (s.card - 2) + 1 := by omega
          rw [hsc, Polynomial.coeff_X_mul]
          linarith [ih hs_ge2]
    have hcoeff_lhs := hprod_coeff Finset.univ (lapEigPos G) (by rw [Finset.card_fin]; omega)
    rw [Finset.card_fin, sum_lapEigPos_eq_two_mul_edges (by omega)] at hcoeff_lhs
    rw [← hcoeff_lhs]
    congr 1
    rw [hpoly_eq, Polynomial.finsetSum_coeff]
    have hidx_eq : n - 1 - 2 = n - 3 := by omega
    rw [hidx_eq]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 2 < n))]
    have h2 : (Polynomial.C (lapCoeff G 2) * Polynomial.X ^ (n - 1 - 2)).coeff (n - 3) = lapCoeff G 2 := by
      rw [hidx_eq, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
    have hrest : ∑ k ∈ (Finset.range n).erase 2,
        (Polynomial.C (lapCoeff G k) * Polynomial.X ^ (n - 1 - k)).coeff (n - 3) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk_ne : k ≠ 2 := (Finset.mem_erase.mp hk).1
      have hk_lt : k < n := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
    rw [h2, hrest, add_zero]

/-- **Theorem 1 (Master Laplacian-Coefficient Stieltjes Theorem)**:
Let `G_1, G_2` be connected `n`-vertex graphs (`n >= 2`) with the same number of edges `m`.
Suppose `lapCoeff G_1 k <= lapCoeff G_2 k` for all `k < n`, with strict inequality for at least
one `k < n` (necessarily `k >= 2`). Then:
1. For every `alpha in (0, 2)`, `graphRenyiEntropy alpha G_1 < graphRenyiEntropy alpha G_2` strictly;
2. At `alpha = 2`, `graphRenyiEntropy 2 G_1 <= graphRenyiEntropy 2 G_2`, with strict inequality
   iff `lapCoeff G_1 2 < lapCoeff G_2 2`. -/
theorem theorem1_laplacian_coeff_stieltjes {n : ℕ} (hn : 2 ≤ n)
    (G₁ G₂ : SimpleGraph (Fin n)) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hconn₁ : G₁.Connected) (hconn₂ : G₂.Connected)
    (hm_eq : G₁.edgeFinset.card = G₂.edgeFinset.card)
    (hle : ∀ k < n, lapCoeff G₁ k ≤ lapCoeff G₂ k)
    (hlt : ∃ k < n, lapCoeff G₁ k < lapCoeff G₂ k) :
    (∀ α : ℝ, 0 < α → α < 2 → graphRenyiEntropy α G₁ < graphRenyiEntropy α G₂) ∧
    (graphRenyiEntropy 2 G₁ ≤ graphRenyiEntropy 2 G₂ ∧
      (graphRenyiEntropy 2 G₁ < graphRenyiEntropy 2 G₂ ↔ lapCoeff G₁ 2 < lapCoeff G₂ 2)) := by
  have hn0 : 0 < n := by omega
  have hm_pos : (0 : ℝ) < 2 * (G₁.edgeFinset.card : ℝ) := by
    have := card_edgeFinset_pos_of_connected hn G₁ hconn₁
    positivity
  have hQ_le : ∀ t : ℝ, 0 < t → shiftedPoly (lapEigPos G₁) t ≤ shiftedPoly (lapEigPos G₂) t := by
    intro t ht
    rw [shiftedPoly_lapEigPos_eq_sum_lapCoeff hn0 G₁ t, shiftedPoly_lapEigPos_eq_sum_lapCoeff hn0 G₂ t]
    refine Finset.sum_le_sum fun k hk => ?_
    exact mul_le_mul_of_nonneg_right (hle k (Finset.mem_range.mp hk)) (pow_nonneg (le_of_lt ht) _)
  have hQ_lt : ∃ t₀ : ℝ, 0 < t₀ ∧ shiftedPoly (lapEigPos G₁) t₀ < shiftedPoly (lapEigPos G₂) t₀ := by
    refine ⟨1, one_pos, ?_⟩
    rw [shiftedPoly_lapEigPos_eq_sum_lapCoeff hn0 G₁ 1, shiftedPoly_lapEigPos_eq_sum_lapCoeff hn0 G₂ 1]
    rcases hlt with ⟨k₀, hk₀, hlt₀⟩
    refine Finset.sum_lt_sum (fun k hk => ?_) ⟨k₀, Finset.mem_range.mpr hk₀, ?_⟩
    · simpa using hle k (Finset.mem_range.mp hk)
    · simpa using hlt₀
  constructor
  · intro α hα0 hα2
    rw [graphRenyiEntropy_eq_pos hn0 α G₁, graphRenyiEntropy_eq_pos hn0 α G₂]
    have hrho₂ : rhoEigPos G₂ = fun i => lapEigPos G₂ i / (2 * (G₁.edgeFinset.card : ℝ)) := by
      ext i; unfold rhoEigPos; rw [hm_eq]
    rw [hrho₂]
    exact stieltjes_master_entropy_lt_two
      (lapEig_pos_of_connected G₁ hconn₁) (lapEig_pos_of_connected G₂ hconn₂)
      hm_pos (sum_lapEigPos_eq_two_mul_edges hn0 G₁)
      (by rw [sum_lapEigPos_eq_two_mul_edges hn0 G₂, hm_eq])
      hQ_le hQ_lt hα0 hα2
  · -- alpha = 2 via Newton identity
    rw [graphRenyiEntropy_eq_pos hn0 2 G₁, graphRenyiEntropy_eq_pos hn0 2 G₂]
    have hrho₁ : rhoEigPos G₁ = fun i => lapEigPos G₁ i / (2 * (G₁.edgeFinset.card : ℝ)) := rfl
    have hrho₂ : rhoEigPos G₂ = fun i => lapEigPos G₂ i / (2 * (G₁.edgeFinset.card : ℝ)) := by
      ext i; unfold rhoEigPos; rw [hm_eq]
    rw [hrho₁, hrho₂]
    rw [renyiEntropy_eq_scale (α := 2) (by norm_num) (by norm_num) hm_pos _
        (fun i => le_of_lt (lapEig_pos_of_connected G₁ hconn₁ i)),
      renyiEntropy_eq_scale (α := 2) (by norm_num) (by norm_num) hm_pos _
        (fun i => le_of_lt (lapEig_pos_of_connected G₂ hconn₂ i))]
    have hN1 := two_mul_lapCoeff_two hn G₁
    have hN2 := two_mul_lapCoeff_two hn G₂
    rw [← hm_eq] at hN2
    have hpow2 : ∀ (x : Fin (n - 1) → ℝ), ∑ i : Fin (n - 1), (x i) ^ (2 : ℝ) = ∑ i : Fin (n - 1), (x i) ^ 2 := by
      intro x; refine Finset.sum_congr rfl fun i _ => Real.rpow_two (x i)
    rw [hpow2, hpow2, Real.rpow_two]
    have hS1_pos : 0 < ∑ i : Fin (n - 1), (lapEigPos G₁ i) ^ 2 :=
      Finset.sum_pos (fun i _ => sq_pos_of_pos (lapEig_pos_of_connected G₁ hconn₁ i))
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hS2_pos : 0 < ∑ i : Fin (n - 1), (lapEigPos G₂ i) ^ 2 :=
      Finset.sum_pos (fun i _ => sq_pos_of_pos (lapEig_pos_of_connected G₂ hconn₂ i))
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hm2_pos : 0 < (2 * (G₁.edgeFinset.card : ℝ)) ^ 2 := sq_pos_of_pos hm_pos
    have hneg_coeff : (1 : ℝ) / (1 - 2) = -1 := by norm_num
    rw [hneg_coeff]
    have hc2_le : lapCoeff G₁ 2 ≤ lapCoeff G₂ 2 := by
      by_cases h2n : 2 < n
      · exact hle 2 h2n
      · have hn2 : n = 2 := by omega
        subst hn2
        have hsum1 := sum_lapEigPos_eq_two_mul_edges (by omega : 0 < 2) G₁
        have hsum2 := sum_lapEigPos_eq_two_mul_edges (by omega : 0 < 2) G₂
        rw [← hm_eq] at hsum2
        simp only [Nat.reduceSub, Fin.sum_univ_one] at hsum1 hsum2 hN1 hN2
        rw [hsum1] at hN1; rw [hsum2] at hN2
        linarith
    have hsq_le : ∑ i : Fin (n - 1), (lapEigPos G₂ i) ^ 2 ≤ ∑ i : Fin (n - 1), (lapEigPos G₁ i) ^ 2 := by
      linarith
    constructor
    · have hdiv_le : (∑ i : Fin (n - 1), (lapEigPos G₂ i) ^ 2) / (2 * (G₁.edgeFinset.card : ℝ)) ^ 2 ≤
          (∑ i : Fin (n - 1), (lapEigPos G₁ i) ^ 2) / (2 * (G₁.edgeFinset.card : ℝ)) ^ 2 :=
        div_le_div_of_nonneg_right hsq_le (le_of_lt hm2_pos)
      have hlog := log2_le_log2 (div_pos hS2_pos hm2_pos) hdiv_le
      linarith
    · constructor
      · intro hlt_ent
        have hlog_lt : log2 ((∑ i : Fin (n - 1), (lapEigPos G₂ i) ^ 2) / (2 * (G₁.edgeFinset.card : ℝ)) ^ 2) <
            log2 ((∑ i : Fin (n - 1), (lapEigPos G₁ i) ^ 2) / (2 * (G₁.edgeFinset.card : ℝ)) ^ 2) := by
          linarith
        have hdiv_lt : (∑ i : Fin (n - 1), (lapEigPos G₂ i) ^ 2) / (2 * (G₁.edgeFinset.card : ℝ)) ^ 2 <
            (∑ i : Fin (n - 1), (lapEigPos G₁ i) ^ 2) / (2 * (G₁.edgeFinset.card : ℝ)) ^ 2 := by
          by_contra hge
          push Not at hge
          exact absurd (log2_le_log2 (div_pos hS1_pos hm2_pos) hge) (not_le_of_gt hlog_lt)
        have hsq_lt : ∑ i : Fin (n - 1), (lapEigPos G₂ i) ^ 2 < ∑ i : Fin (n - 1), (lapEigPos G₁ i) ^ 2 := by
          exact (div_lt_div_iff_of_pos_right hm2_pos).mp hdiv_lt
        linarith
      · intro hlt_c2
        have hsq_lt : ∑ i : Fin (n - 1), (lapEigPos G₂ i) ^ 2 < ∑ i : Fin (n - 1), (lapEigPos G₁ i) ^ 2 := by
          linarith
        have hdiv_lt : (∑ i : Fin (n - 1), (lapEigPos G₂ i) ^ 2) / (2 * (G₁.edgeFinset.card : ℝ)) ^ 2 <
            (∑ i : Fin (n - 1), (lapEigPos G₁ i) ^ 2) / (2 * (G₁.edgeFinset.card : ℝ)) ^ 2 :=
          div_lt_div_of_pos_right hsq_lt hm2_pos
        have hlog := log2_lt_log2 (div_pos hS2_pos hm2_pos) hdiv_lt
        linarith

end DairykoEntropy
