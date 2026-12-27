module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import RandomizedMakespan1913.LowerBoundPacking

@[expose] public section

namespace RandomizedMakespan1913

/-!
# Section 6 (Part 2): Analytic Finite-Rounding Proof of Theorem 2 (`thm_lower_158337`)

Proves the alternating Taylor bounds for `Real.exp (-t)`, the degree-11 `atanh`
upper bound for `Real.log ((1 + z)/(1 - z))`, the partial-derivative box bounds on
`[1/2 - η/2, 1/2] × [U - η, U] × [V - η, V]`, discretization error bounds for
`Q_m - Q(a, u, v)` and `H_m - H(a, u)`, and Theorem 2:
`∀ m ≥ 10,000, R_m m ≥ 9896104151 / 6250000000 - 1 / m`.
-/

noncomputable section

def B0_val : ℝ := 9896104151 / 6250000000
def U_val : ℝ := 38228 / 1000000
def V_val : ℝ := 60663 / 1000000
def g_val : ℝ := 3 * B0_val - 4

/-- Truncated alternating Taylor sum `∑_{k < n} (-t)^k / k!` for `exp(-t)`. -/
def expNegSum (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-t) ^ k / (k.factorial : ℝ)

private lemma hasDerivAt_expNegSum (n : ℕ) (t : ℝ) :
    HasDerivAt (expNegSum (n + 1)) (-expNegSum n t) t := by
  induction n with
  | zero =>
    unfold expNegSum
    simpa using hasDerivAt_const t (1 : ℝ)
  | succ k ih =>
    have hsplit : expNegSum (k + 2) = fun u => expNegSum (k + 1) u + (-u) ^ (k + 1) / (((k + 1).factorial : ℕ) : ℝ) := by
      ext u; unfold expNegSum; rw [Finset.sum_range_succ]
    rw [hsplit]
    have hterm : HasDerivAt (fun u : ℝ => (-u) ^ (k + 1) / (((k + 1).factorial : ℕ) : ℝ))
        (-((-t) ^ k / (k.factorial : ℝ))) t := by
      have hneg : HasDerivAt (fun u : ℝ => -u) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub (0 : ℝ)
      have hpow : HasDerivAt (fun u : ℝ => (-u) ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * (-t) ^ k * (-1)) t := by
        convert hneg.pow (k + 1) using 1; simp
      have hdiv := hpow.div_const (((k + 1).factorial : ℕ) : ℝ)
      convert hdiv using 1
      rw [Nat.factorial_succ]
      push_cast
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hk1, hfac]
    have hcomb := ih.add hterm
    convert hcomb using 1
    unfold expNegSum
    rw [Finset.sum_range_succ]
    ring

/-- Alternating Taylor bounds for `Real.exp (-t)` on `t ≥ 0`:
even `n` gives lower bound (`expNegSum (2k) t ≤ exp (-t)`),
odd `n` gives upper bound (`exp (-t) ≤ expNegSum (2k+1) t`). -/
lemma expNegSum_bounds (k : ℕ) :
    (∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ expNegSum (2 * k + 1) t) ∧
    (∀ t : ℝ, 0 ≤ t → expNegSum (2 * k + 2) t ≤ Real.exp (-t)) := by
  have step_lo : ∀ (n : ℕ), (∀ u : ℝ, 0 ≤ u → Real.exp (-u) ≤ expNegSum n u) →
      ∀ t : ℝ, 0 ≤ t → expNegSum (n + 1) t ≤ Real.exp (-t) := by
    intro n hprev t ht
    rcases eq_or_lt_of_le ht with rfl | hpos
    · unfold expNegSum
      rw [Finset.sum_range_succ']
      simp
    · let f : ℝ → ℝ := fun u => Real.exp (-u) - expNegSum (n + 1) u
      have hf0 : f 0 = 0 := by
        dsimp only [f]; unfold expNegSum; rw [Finset.sum_range_succ']; simp
      have hderiv : ∀ u : ℝ, HasDerivAt f (-Real.exp (-u) + expNegSum n u) u := by
        intro u
        have hneg : HasDerivAt (fun x : ℝ => -x) (-1) u := by
          simpa using (hasDerivAt_id' u).const_sub (0 : ℝ)
        have he : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) u := by
          simpa using hneg.exp
        have hsub := he.sub (hasDerivAt_expNegSum n u)
        dsimp only [f]
        convert hsub using 1; ring
      have hcont : ContinuousOn f (Set.Icc 0 t) := fun u _ => (hderiv u).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f
        (fun u => -Real.exp (-u) + expNegSum n u) hpos hcont (fun u _ => hderiv u)
      have hnn : 0 ≤ (f t - f 0) / (t - 0) := by
        rw [← hslope]; linarith [hprev c (le_of_lt hc.1)]
      rw [hf0, sub_zero, sub_zero] at hnn
      have := mul_nonneg hnn (le_of_lt hpos)
      rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at this
      dsimp only [f] at this; linarith
  have step_hi : ∀ (n : ℕ), (∀ u : ℝ, 0 ≤ u → expNegSum n u ≤ Real.exp (-u)) →
      ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ expNegSum (n + 1) t := by
    intro n hprev t ht
    rcases eq_or_lt_of_le ht with rfl | hpos
    · unfold expNegSum; rw [Finset.sum_range_succ']; simp
    · let f : ℝ → ℝ := fun u => expNegSum (n + 1) u - Real.exp (-u)
      have hf0 : f 0 = 0 := by
        dsimp only [f]; unfold expNegSum; rw [Finset.sum_range_succ']; simp
      have hderiv : ∀ u : ℝ, HasDerivAt f (-expNegSum n u + Real.exp (-u)) u := by
        intro u
        have hneg : HasDerivAt (fun x : ℝ => -x) (-1) u := by
          simpa using (hasDerivAt_id' u).const_sub (0 : ℝ)
        have he : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) u := by
          simpa using hneg.exp
        have hsub := (hasDerivAt_expNegSum n u).sub he
        dsimp only [f]
        convert hsub using 1; ring
      have hcont : ContinuousOn f (Set.Icc 0 t) := fun u _ => (hderiv u).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f
        (fun u => -expNegSum n u + Real.exp (-u)) hpos hcont (fun u _ => hderiv u)
      have hnn : 0 ≤ (f t - f 0) / (t - 0) := by
        rw [← hslope]; linarith [hprev c (le_of_lt hc.1)]
      rw [hf0, sub_zero, sub_zero] at hnn
      have := mul_nonneg hnn (le_of_lt hpos)
      rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at this
      dsimp only [f] at this; linarith
  induction k with
  | zero =>
    have h1 : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ expNegSum 1 t := by
      intro t ht; unfold expNegSum; simp [Real.exp_le_one_iff, ht]
    exact ⟨h1, step_lo 1 h1⟩
  | succ k ih =>
    have hhi := step_hi (2 * k + 2) ih.2
    have hlo := step_lo (2 * k + 3) hhi
    exact ⟨hhi, hlo⟩

private lemma log_ratio_le_atanh_poly_lb {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.log ((1 + x) / (1 - x)) ≤
      2 * x * (1 + x ^ 2 / 3 + x ^ 4 / 5 + x ^ 6 / 7 + x ^ 8 / 9 + x ^ 10 / (11 * (1 - x ^ 2))) := by
  let f : ℝ → ℝ := fun u =>
    2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9 + u ^ 11 / (11 * (1 - u ^ 2))) -
      (Real.log (1 + u) - Real.log (1 - u))
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt f (4 * u ^ 12 / (11 * (1 - u ^ 2) ^ 2)) u := by
    intro u hu
    have hu0 : 0 ≤ u := hu.1
    have hu1 : u < 1 := lt_of_le_of_lt hu.2 hx1
    have h1pu : 0 < 1 + u := by linarith
    have h1mu : 0 < 1 - u := by linarith
    have h1mu2 : 0 < 1 - u ^ 2 := by nlinarith
    have hp1 : HasDerivAt (fun t : ℝ => t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9)
        (1 + u ^ 2 + u ^ 4 + u ^ 6 + u ^ 8) u := by
      have d1 : HasDerivAt (fun t : ℝ => t) 1 u := hasDerivAt_id u
      have d3 : HasDerivAt (fun t : ℝ => t ^ 3 / 3) (u ^ 2) u := by
        simpa [mul_div_cancel_left₀] using ((hasDerivAt_pow 3 u).div_const (3 : ℝ))
      have d5 : HasDerivAt (fun t : ℝ => t ^ 5 / 5) (u ^ 4) u := by
        simpa [mul_div_cancel_left₀] using ((hasDerivAt_pow 5 u).div_const (5 : ℝ))
      have d7 : HasDerivAt (fun t : ℝ => t ^ 7 / 7) (u ^ 6) u := by
        simpa [mul_div_cancel_left₀] using ((hasDerivAt_pow 7 u).div_const (7 : ℝ))
      have d9 : HasDerivAt (fun t : ℝ => t ^ 9 / 9) (u ^ 8) u := by
        simpa [mul_div_cancel_left₀] using ((hasDerivAt_pow 9 u).div_const (9 : ℝ))
      exact (((d1.add d3).add d5).add d7).add d9
    have hp2 : HasDerivAt (fun t : ℝ => t ^ 11 / (11 * (1 - t ^ 2)))
        ((11 * u ^ 10 * (11 * (1 - u ^ 2)) - u ^ 11 * (-22 * u)) / (11 * (1 - u ^ 2)) ^ 2) u := by
      have hnum : HasDerivAt (fun t : ℝ => t ^ 11) (11 * u ^ 10) u := by simpa using hasDerivAt_pow 11 u
      have hden : HasDerivAt (fun t : ℝ => 11 * (1 - t ^ 2)) (-22 * u) u := by
        have hsq : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * u)) u := by
          simpa using (hasDerivAt_pow 2 u).const_sub (1 : ℝ)
        have := hsq.const_mul (11 : ℝ)
        convert this using 1; ring
      exact hnum.div hden (ne_of_gt (by linarith))
    have hlog1 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + u)) u := by
      have h := (hasDerivAt_id u).const_add (1 : ℝ)
      simpa using h.log (ne_of_gt h1pu)
    have hlog2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - u)) u := by
      have h := (hasDerivAt_id u).const_sub (1 : ℝ)
      simpa using h.log (ne_of_gt h1mu)
    have hcomb := ((hp1.add hp2).const_mul (2 : ℝ)).sub (hlog1.sub hlog2)
    convert hcomb using 1
    field_simp [ne_of_gt h1pu, ne_of_gt h1mu, ne_of_gt h1mu2]
    ring
  have hf_ge : 0 ≤ f x := by
    rcases eq_or_lt_of_le hx0 with rfl | hpos
    · rw [hf0]
    · have hcont : ContinuousOn f (Set.Icc 0 x) := fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
      obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope f
        (fun u => 4 * u ^ 12 / (11 * (1 - u ^ 2) ^ 2)) hpos hcont
        (fun u hu => hderiv u (Set.Ioo_subset_Icc_self hu))
      have hnn : 0 ≤ (f x - f 0) / (x - 0) := by rw [← hslope]; positivity
      rw [hf0, sub_zero, sub_zero] at hnn
      have := mul_nonneg hnn (le_of_lt hpos)
      rwa [div_mul_cancel₀ _ (ne_of_gt hpos)] at this
  have h1px : 0 < 1 + x := by linarith
  have h1mx : 0 < 1 - x := by linarith
  rw [Real.log_div (ne_of_gt h1px) (ne_of_gt h1mx)]
  dsimp only [f] at hf_ge
  have hdist : 2 * x * (1 + x ^ 2 / 3 + x ^ 4 / 5 + x ^ 6 / 7 + x ^ 8 / 9 + x ^ 10 / (11 * (1 - x ^ 2))) =
      2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + x ^ 9 / 9 + x ^ 11 / (11 * (1 - x ^ 2))) := by
    ring
  linarith

/-- Elementary bound `-log(1 - x) - x ≤ x^2 / (2 * (1 - x))` for `0 ≤ x < 1`. -/
lemma neg_log_one_sub_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    -Real.log (1 - x) - x ≤ x ^ 2 / (2 * (1 - x)) := by
  let f : ℝ → ℝ := fun u => u ^ 2 / (2 * (1 - u)) + u + Real.log (1 - u)
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) x, HasDerivAt f (u ^ 2 / (2 * (1 - u) ^ 2)) u := by
    intro u hu
    have hu1 : u < 1 := lt_of_le_of_lt hu.2 hx1
    have h1mu : 0 < 1 - u := by linarith
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / (2 * (1 - t)))
        ((2 * u * (2 * (1 - u)) - u ^ 2 * (-2)) / (2 * (1 - u)) ^ 2) u := by
      have hn : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
      have hd : HasDerivAt (fun t : ℝ => 2 * (1 - t)) (-2) u := by
        have h := ((hasDerivAt_id' u).const_sub (1 : ℝ)).const_mul (2 : ℝ)
        convert h using 1; ring
      exact hn.div hd (ne_of_gt (by linarith))
    have h2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - u)) u := by
      have h := (hasDerivAt_id' u).const_sub (1 : ℝ)
      simpa using h.log (ne_of_gt h1mu)
    have hcomb := (h1.add (hasDerivAt_id' u)).add h2
    dsimp only [f]
    convert hcomb using 1
    field_simp [ne_of_gt h1mu]
    ring
  have hf_ge : 0 ≤ f x := by
    rcases eq_or_lt_of_le hx0 with rfl | hpos
    · rw [hf0]
    · have hcont : ContinuousOn f (Set.Icc 0 x) := fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
      obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope f
        (fun u => u ^ 2 / (2 * (1 - u) ^ 2)) hpos hcont
        (fun u hu => hderiv u (Set.Ioo_subset_Icc_self hu))
      have hnn : 0 ≤ (f x - f 0) / (x - 0) := by rw [← hslope]; positivity
      rw [hf0, sub_zero, sub_zero] at hnn
      have := mul_nonneg hnn (le_of_lt hpos)
      rwa [div_mul_cancel₀ _ (ne_of_gt hpos)] at this
  dsimp only [f] at hf_ge
  linarith

/-- Smooth surrogate objective `f(a, u, v) = 1 - B_0 * Q(a, u, v) - g * H(a, u)`. -/
def lb_Qfn (a u v : ℝ) : ℝ :=
  1 - u * Real.exp (a + v - 1) - (1 - v) * Real.exp (u + v - 1)

def lb_Hfn (a u : ℝ) : ℝ :=
  Real.log (a / (a - u))

def lb_ffn (a u v : ℝ) : ℝ :=
  1 - B0_val * lb_Qfn a u v - g_val * lb_Hfn a u

lemma lb_f_center_pos : 0 < lb_ffn (1 / 2) U_val V_val := by
  have ha0 : (1611158897027 : ℝ) / 2500000000000 ≤ Real.exp (1 / 2 + V_val - 1) := by
    have h1 := (expNegSum_bounds 7).2 (1 / 2 - V_val) (by unfold V_val; norm_num)
    have heq : -(1 / 2 - V_val) = 1 / 2 + V_val - 1 := by ring
    rw [heq] at h1
    refine le_trans ?_ h1
    unfold expNegSum V_val
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hp0 : (1015297559779 : ℝ) / 2500000000000 ≤ Real.exp (U_val + V_val - 1) := by
    have h1 := (expNegSum_bounds 7).2 (1 - U_val - V_val) (by unfold U_val V_val; norm_num)
    have heq : -(1 - U_val - V_val) = U_val + V_val - 1 := by ring
    rw [heq] at h1
    refine le_trans ?_ h1
    unfold expNegSum U_val V_val
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hh1 : lb_Hfn (1 / 2) U_val ≤ (198842089121 : ℝ) / 2500000000000 := by
    unfold lb_Hfn
    let z : ℝ := U_val / (1 - U_val)
    have hratio : (1 / 2 : ℝ) / (1 / 2 - U_val) = (1 + z) / (1 - z) := by
      dsimp only [z]; unfold U_val; norm_num
    rw [hratio]
    have hpoly := log_ratio_le_atanh_poly_lb (x := z)
      (by dsimp only [z]; unfold U_val; norm_num)
      (by dsimp only [z]; unfold U_val; norm_num)
    refine hpoly.trans ?_
    dsimp only [z]; unfold U_val; norm_num
  unfold lb_ffn lb_Qfn
  have hQ_le : lb_Qfn (1 / 2) U_val V_val ≤
      1 - U_val * (1611158897027 / 2500000000000) - (1 - V_val) * (1015297559779 / 2500000000000) := by
    unfold lb_Qfn
    have hU : (0 : ℝ) ≤ U_val := by unfold U_val; norm_num
    have h1V : (0 : ℝ) ≤ 1 - V_val := by unfold V_val; norm_num
    nlinarith
  have hB0 : (0 : ℝ) < B0_val := by unfold B0_val; norm_num
  have hg : (0 : ℝ) < g_val := by unfold g_val B0_val; norm_num
  have hnum : 0 < 1 - B0_val * (1 - U_val * (1611158897027 / 2500000000000) -
      (1 - V_val) * (1015297559779 / 2500000000000)) - g_val * (198842089121 / 2500000000000) := by
    unfold g_val B0_val U_val V_val; norm_num
  unfold lb_Qfn at hQ_le
  nlinarith

/-- Box exponential enclosures on `[a_lo, 1/2] × [u_lo, U] × [v_lo, V]`. -/
lemma lb_box_exp_bounds {a u v : ℝ}
    (ha1 : 9999 / 20000 ≤ a) (ha2 : a ≤ 1 / 2)
    (hu1 : 38128 / 1000000 ≤ u) (hu2 : u ≤ U_val)
    (hv1 : 60563 / 1000000 ≤ v) (hv2 : v ≤ V_val) :
    (322183 : ℝ) / 500000 ≤ Real.exp (a + v - 1) ∧ Real.exp (a + v - 1) ≤ 128893 / 200000 ∧
    (406027 : ℝ) / 1000000 ≤ Real.exp (u + v - 1) ∧ Real.exp (u + v - 1) ≤ 81241 / 200000 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := (expNegSum_bounds 3).2 (439487 / 1000000) (by norm_num)
    have h2 : (322183 : ℝ) / 500000 ≤ expNegSum 8 (439487 / 1000000) := by
      unfold expNegSum; norm_num [Finset.sum_range_succ, Nat.factorial]
    have h3 : Real.exp (-(439487 / 1000000 : ℝ)) ≤ Real.exp (a + v - 1) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  · have h1 := (expNegSum_bounds 3).1 (1 / 2 - V_val) (by unfold V_val; norm_num)
    have h2 : expNegSum 7 (1 / 2 - V_val) ≤ 128893 / 200000 := by
      unfold expNegSum V_val; norm_num [Finset.sum_range_succ, Nat.factorial]
    have h3 : Real.exp (a + v - 1) ≤ Real.exp (-(1 / 2 - V_val)) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  · have h1 := (expNegSum_bounds 3).2 (901309 / 1000000) (by norm_num)
    have h2 : (406027 : ℝ) / 1000000 ≤ expNegSum 8 (901309 / 1000000) := by
      unfold expNegSum; norm_num [Finset.sum_range_succ, Nat.factorial]
    have h3 : Real.exp (-(901309 / 1000000 : ℝ)) ≤ Real.exp (u + v - 1) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  · have h1 := (expNegSum_bounds 3).1 (1 - U_val - V_val) (by unfold U_val V_val; norm_num)
    have h2 : expNegSum 7 (1 - U_val - V_val) ≤ 81241 / 200000 := by
      unfold expNegSum U_val V_val; norm_num [Finset.sum_range_succ, Nat.factorial]
    have h3 : Real.exp (u + v - 1) ≤ Real.exp (-(1 - U_val - V_val)) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith

/-- Box drift bound: `f(1/2, U, V) - f(a, u, v) ≤ 0.12 / m` when `a = h/m, u = K/m, v = D0/m`. -/
lemma lb_box_drift {m : ℕ} (hm : 10000 ≤ m) :
    let a : ℝ := (lb_h m : ℝ) / (m : ℝ)
    let u : ℝ := (lb_K m : ℝ) / (m : ℝ)
    let v : ℝ := (lb_D0 m : ℝ) / (m : ℝ)
    lb_ffn (1 / 2) U_val V_val - lb_ffn a u v ≤ 12 / 100 / (m : ℝ) := by
  intro a u v
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_ge : (10000 : ℝ) ≤ m := by exact_mod_cast hm
  -- Exact rounding bounds on a, u, v
  have ha_bounds : 1 / 2 - 1 / (2 * (m : ℝ)) ≤ a ∧ a ≤ 1 / 2 := by
    have h1 : 2 * lb_h m ≤ m := by unfold lb_h; omega
    have h2 : m ≤ 2 * lb_h m + 1 := by unfold lb_h; omega
    have h1r : 2 * (lb_h m : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
    have h2r : (m : ℝ) ≤ 2 * (lb_h m : ℝ) + 1 := by exact_mod_cast h2
    dsimp only [a]
    constructor
    · rw [le_div_iff₀ hm_pos]; field_simp [ne_of_gt hm_pos]; linarith
    · rw [div_le_iff₀ hm_pos]; linarith
  have hu_bounds : U_val - 1 / (m : ℝ) ≤ u ∧ u ≤ U_val := by
    have h1 : 1000000 * lb_K m ≤ 38228 * m := by unfold lb_K; omega
    have h2 : 38228 * m ≤ 1000000 * lb_K m + 999999 := by unfold lb_K; omega
    have h1r : 1000000 * (lb_K m : ℝ) ≤ 38228 * (m : ℝ) := by exact_mod_cast h1
    have h2r : 38228 * (m : ℝ) ≤ 1000000 * (lb_K m : ℝ) + 999999 := by exact_mod_cast h2
    dsimp only [u]; unfold U_val
    constructor
    · rw [le_div_iff₀ hm_pos]; field_simp [ne_of_gt hm_pos]; linarith
    · rw [div_le_iff₀ hm_pos]; linarith
  have hv_bounds : V_val - 1 / (m : ℝ) ≤ v ∧ v ≤ V_val := by
    have h1 : 1000000 * lb_D0 m ≤ 60663 * m := by unfold lb_D0; omega
    have h2 : 60663 * m ≤ 1000000 * lb_D0 m + 999999 := by unfold lb_D0; omega
    have h1r : 1000000 * (lb_D0 m : ℝ) ≤ 60663 * (m : ℝ) := by exact_mod_cast h1
    have h2r : 60663 * (m : ℝ) ≤ 1000000 * (lb_D0 m : ℝ) + 999999 := by exact_mod_cast h2
    dsimp only [v]; unfold V_val
    constructor
    · rw [le_div_iff₀ hm_pos]; field_simp [ne_of_gt hm_pos]; linarith
    · rw [div_le_iff₀ hm_pos]; linarith
  have h1m_le : 1 / (m : ℝ) ≤ 1 / 10000 := one_div_le_one_div_of_le (by norm_num) hm_ge
  have ha_box : 9999 / 20000 ≤ a := by
    have h2m : 1 / (2 * (m : ℝ)) = (1 / 2) * (1 / (m : ℝ)) := by ring
    linarith [ha_bounds.1]
  have hu_box : 38128 / 1000000 ≤ u := by unfold U_val at hu_bounds; linarith [hu_bounds.1]
  have hv_box : 60563 / 1000000 ≤ v := by unfold V_val at hv_bounds; linarith [hv_bounds.1]
  -- Step 1: f(1/2, U, V) - f(a, U, V) ≤ (1/5) * (1/2 - a) ≤ 0.10 / m
  have hstep1 : lb_ffn (1 / 2) U_val V_val - lb_ffn a U_val V_val ≤ (1 / 5 : ℝ) * (1 / 2 - a) := by
    rcases eq_or_lt_of_le ha_bounds.2 with heq | hlt
    · rw [heq]; simp
    · let fa : ℝ → ℝ := fun x => lb_ffn x U_val V_val
      have hderiv : ∀ x ∈ Set.Icc a (1 / 2 : ℝ),
          HasDerivAt fa (B0_val * U_val * Real.exp (x + V_val - 1) + g_val * U_val / (x * (x - U_val))) x := by
        intro x hx
        have hx_pos : 0 < x := by linarith [hx.1]
        have hxU_pos : 0 < x - U_val := by unfold U_val; linarith [hx.1]
        have hQ : HasDerivAt (fun t : ℝ => lb_Qfn t U_val V_val) (-(U_val * Real.exp (x + V_val - 1))) x := by
          unfold lb_Qfn
          have he : HasDerivAt (fun t : ℝ => Real.exp (t + V_val - 1)) (Real.exp (x + V_val - 1)) x := by
            have h := ((hasDerivAt_id' x).add_const V_val).sub_const 1
            simpa using h.exp
          have h1 := ((he.const_mul U_val).const_sub (1 : ℝ)).sub_const
            ((1 - V_val) * Real.exp (U_val + V_val - 1))
          convert h1 using 1
        have hH : HasDerivAt (fun t : ℝ => lb_Hfn t U_val) (-U_val / (x * (x - U_val))) x := by
          unfold lb_Hfn
          have hq : HasDerivAt (fun t : ℝ => t / (t - U_val)) ((1 * (x - U_val) - x * 1) / (x - U_val) ^ 2) x :=
            (hasDerivAt_id' x).div ((hasDerivAt_id' x).sub_const U_val) (ne_of_gt hxU_pos)
          have hlog := hq.log (ne_of_gt (div_pos hx_pos hxU_pos))
          convert hlog using 1
          field_simp [ne_of_gt hx_pos, ne_of_gt hxU_pos]
          ring
        have hcomb := ((hQ.const_mul B0_val).const_sub (1 : ℝ)).sub (hH.const_mul g_val)
        dsimp only [fa, lb_ffn]
        convert hcomb using 1; ring
      have hcont : ContinuousOn fa (Set.Icc a (1 / 2)) := fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope fa
        (fun x => B0_val * U_val * Real.exp (x + V_val - 1) + g_val * U_val / (x * (x - U_val)))
        hlt hcont (fun x hx => hderiv x (Set.Ioo_subset_Icc_self hx))
      have hexp_c := (lb_box_exp_bounds (ha_box.trans (le_of_lt hc.1)) (le_of_lt hc.2)
        (by unfold U_val; norm_num) le_rfl (by unfold V_val; norm_num) le_rfl).2.1
      have hden_ge : (9999 / 20000 : ℝ) * (9999 / 20000 - U_val) ≤ c * (c - U_val) := by
        have hc1 : 9999 / 20000 ≤ c := ha_box.trans (le_of_lt hc.1)
        have h1 : (0 : ℝ) < 9999 / 20000 - U_val := by unfold U_val; norm_num
        nlinarith
      have hfrac_le : g_val * U_val / (c * (c - U_val)) ≤
          g_val * U_val / ((9999 / 20000 : ℝ) * (9999 / 20000 - U_val)) := by
        have hgU : 0 ≤ g_val * U_val := by unfold g_val B0_val U_val; norm_num
        exact div_le_div_of_nonneg_left hgU (by unfold U_val; norm_num) hden_ge
      have hbound_c : B0_val * U_val * Real.exp (c + V_val - 1) + g_val * U_val / (c * (c - U_val)) ≤ 1 / 5 := by
        have hnum : B0_val * U_val * (128893 / 200000) + g_val * U_val / ((9999 / 20000 : ℝ) * (9999 / 20000 - U_val)) ≤ 1 / 5 := by
          unfold g_val B0_val U_val; norm_num
        have hBU : 0 ≤ B0_val * U_val := by unfold B0_val U_val; norm_num
        have hmul := mul_le_mul_of_nonneg_left hexp_c hBU
        linarith
      rw [hslope] at hbound_c
      have := mul_le_mul_of_nonneg_right hbound_c (le_of_lt (sub_pos.mpr hlt))
      rwa [div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hlt))] at this
  -- Step 2: f(a, U, V) - f(a, u, V) ≤ (1/100) * (U - u) ≤ 0.01 / m
  have hstep2 : lb_ffn a U_val V_val - lb_ffn a u V_val ≤ (1 / 100 : ℝ) * (U_val - u) := by
    rcases eq_or_lt_of_le hu_bounds.2 with heq | hlt
    · rw [heq]; simp
    · let fu : ℝ → ℝ := fun y => lb_ffn a y V_val
      have hderiv : ∀ y ∈ Set.Icc u U_val,
          HasDerivAt fu (B0_val * (Real.exp (a + V_val - 1) + (1 - V_val) * Real.exp (y + V_val - 1)) -
            g_val / (a - y)) y := by
        intro y hy
        have ha_pos : 0 < a := by linarith
        have hay_pos : 0 < a - y := by unfold U_val at hy; linarith [hy.2]
        have hQ : HasDerivAt (fun t : ℝ => lb_Qfn a t V_val)
            (-(Real.exp (a + V_val - 1) + (1 - V_val) * Real.exp (y + V_val - 1))) y := by
          unfold lb_Qfn
          have h1 : HasDerivAt (fun t : ℝ => t * Real.exp (a + V_val - 1)) (Real.exp (a + V_val - 1)) y := by
            simpa using (hasDerivAt_id' y).mul_const (Real.exp (a + V_val - 1))
          have h2 : HasDerivAt (fun t : ℝ => Real.exp (t + V_val - 1)) (Real.exp (y + V_val - 1)) y := by
            have h := ((hasDerivAt_id' y).add_const V_val).sub_const 1
            simpa using h.exp
          have hcomb := (h1.const_sub (1 : ℝ)).sub (h2.const_mul (1 - V_val))
          convert hcomb using 1; ring
        have hH : HasDerivAt (fun t : ℝ => lb_Hfn a t) (1 / (a - y)) y := by
          unfold lb_Hfn
          have hq : HasDerivAt (fun t : ℝ => a / (a - t)) (-(a * (-1)) / (a - y) ^ 2) y := by
            have hd : HasDerivAt (fun t : ℝ => a - t) (-1) y := by simpa using (hasDerivAt_id' y).const_sub a
            convert (hasDerivAt_const y a).div hd (ne_of_gt hay_pos) using 1; ring
          have hlog := hq.log (ne_of_gt (div_pos ha_pos hay_pos))
          convert hlog using 1
          field_simp [ne_of_gt ha_pos, ne_of_gt hay_pos]
        have hcomb := ((hQ.const_mul B0_val).const_sub (1 : ℝ)).sub (hH.const_mul g_val)
        dsimp only [fu, lb_ffn]
        convert hcomb using 1; ring
      have hcont : ContinuousOn fu (Set.Icc u U_val) := fun y hy => (hderiv y hy).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope fu
        (fun y => B0_val * (Real.exp (a + V_val - 1) + (1 - V_val) * Real.exp (y + V_val - 1)) - g_val / (a - y))
        hlt hcont (fun y hy => hderiv y (Set.Ioo_subset_Icc_self hy))
      have hexp := lb_box_exp_bounds ha_box ha_bounds.2 (hu_box.trans (le_of_lt hc.1)) (le_of_lt hc.2)
        (by unfold V_val; norm_num) le_rfl
      have hden_le : a - c ≤ 1 / 2 - 38128 / 1000000 := by linarith [ha_bounds.2, hc.1]
      have hden_pos : 0 < a - c := by unfold U_val at hc; linarith [ha_box, hc.2]
      have hfrac_ge : g_val / (1 / 2 - 38128 / 1000000) ≤ g_val / (a - c) := by
        have hg : 0 ≤ g_val := by unfold g_val B0_val; norm_num
        exact div_le_div_of_nonneg_left hg hden_pos hden_le
      have hbound_c : B0_val * (Real.exp (a + V_val - 1) + (1 - V_val) * Real.exp (c + V_val - 1)) - g_val / (a - c) ≤ 1 / 100 := by
        have hnum : B0_val * (128893 / 200000 + (1 - 60563 / 1000000) * (81241 / 200000)) -
            g_val / (1 / 2 - 38128 / 1000000) ≤ 1 / 100 := by
          unfold g_val B0_val; norm_num
        have hB0 : 0 ≤ B0_val := by unfold B0_val; norm_num
        have h1V : 1 - V_val ≤ 1 - 60563 / 1000000 := by unfold V_val; norm_num
        have h1V_nn : 0 ≤ 1 - V_val := by unfold V_val; norm_num
        have hm1 : (1 - V_val) * Real.exp (c + V_val - 1) ≤ (1 - 60563 / 1000000) * (81241 / 200000) :=
          mul_le_mul h1V hexp.2.2.2 (le_of_lt (Real.exp_pos _)) (by norm_num)
        have hm2 := mul_le_mul_of_nonneg_left (add_le_add hexp.2.1 hm1) hB0
        linarith
      rw [hslope] at hbound_c
      have := mul_le_mul_of_nonneg_right hbound_c (le_of_lt (sub_pos.mpr hlt))
      rwa [div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hlt))] at this
  -- Step 3: f(a, u, V) - f(a, u, v) ≤ (1/100) * (V - v) ≤ 0.01 / m
  have hstep3 : lb_ffn a u V_val - lb_ffn a u v ≤ (1 / 100 : ℝ) * (V_val - v) := by
    rcases eq_or_lt_of_le hv_bounds.2 with heq | hlt
    · rw [heq]; simp
    · let fv : ℝ → ℝ := fun z => lb_ffn a u z
      have hderiv : ∀ z ∈ Set.Icc v V_val,
          HasDerivAt fv (B0_val * (u * Real.exp (a + z - 1) - z * Real.exp (u + z - 1))) z := by
        intro z _
        have hQ : HasDerivAt (fun t : ℝ => lb_Qfn a u t)
            (-(u * Real.exp (a + z - 1) - z * Real.exp (u + z - 1))) z := by
          unfold lb_Qfn
          have he1 : HasDerivAt (fun t : ℝ => Real.exp (a + t - 1)) (Real.exp (a + z - 1)) z := by
            have h := ((hasDerivAt_id' z).const_add a).sub_const 1
            simpa using h.exp
          have he2 : HasDerivAt (fun t : ℝ => Real.exp (u + t - 1)) (Real.exp (u + z - 1)) z := by
            have h := ((hasDerivAt_id' z).const_add u).sub_const 1
            simpa using h.exp
          have h1m : HasDerivAt (fun t : ℝ => 1 - t) (-1) z := by simpa using (hasDerivAt_id' z).const_sub 1
          have hprod := h1m.mul he2
          have hcomb := ((he1.const_mul u).const_sub (1 : ℝ)).sub hprod
          convert hcomb using 1; ring
        have hcomb := ((hQ.const_mul B0_val).const_sub (1 : ℝ)).sub_const (g_val * lb_Hfn a u)
        dsimp only [fv, lb_ffn]
        convert hcomb using 1; ring
      have hcont : ContinuousOn fv (Set.Icc v V_val) := fun z hz => (hderiv z hz).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope fv
        (fun z => B0_val * (u * Real.exp (a + z - 1) - z * Real.exp (u + z - 1)))
        hlt hcont (fun z hz => hderiv z (Set.Ioo_subset_Icc_self hz))
      have hexp := lb_box_exp_bounds ha_box ha_bounds.2 hu_box hu_bounds.2
        (hv_box.trans (le_of_lt hc.1)) (le_of_lt hc.2)
      have hbound_c : B0_val * (u * Real.exp (a + c - 1) - c * Real.exp (u + c - 1)) ≤ 1 / 100 := by
        have hnum : B0_val * (U_val * (128893 / 200000) - (60563 / 1000000) * (406027 / 1000000)) ≤ 1 / 100 := by
          unfold B0_val U_val; norm_num
        have hB0 : 0 ≤ B0_val := by unfold B0_val; norm_num
        have hc1 : 60563 / 1000000 ≤ c := hv_box.trans (le_of_lt hc.1)
        have hu0 : 0 ≤ u := by linarith
        have hm1 : u * Real.exp (a + c - 1) ≤ U_val * (128893 / 200000) :=
          mul_le_mul hu_bounds.2 hexp.2.1 (le_of_lt (Real.exp_pos _)) (by unfold U_val; norm_num)
        have hm2 : (60563 / 1000000 : ℝ) * (406027 / 1000000) ≤ c * Real.exp (u + c - 1) :=
          mul_le_mul hc1 hexp.2.2.1 (by norm_num) (by linarith)
        have hm3 := mul_le_mul_of_nonneg_left (sub_le_sub hm1 hm2) hB0
        linarith
      rw [hslope] at hbound_c
      have := mul_le_mul_of_nonneg_right hbound_c (le_of_lt (sub_pos.mpr hlt))
      rwa [div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hlt))] at this
  have h1 : (1 / 5 : ℝ) * (1 / 2 - a) ≤ (10 / 100 : ℝ) / (m : ℝ) := by
    have := ha_bounds.1; ring_nf at this ⊢; linarith
  have h2 : (1 / 100 : ℝ) * (U_val - u) ≤ (1 / 100 : ℝ) / (m : ℝ) := by
    have := hu_bounds.1; ring_nf at this ⊢; linarith
  have h3 : (1 / 100 : ℝ) * (V_val - v) ≤ (1 / 100 : ℝ) / (m : ℝ) := by
    have := hv_bounds.1; ring_nf at this ⊢; linarith
  have hsum : (10 / 100 : ℝ) / (m : ℝ) + (1 / 100 : ℝ) / (m : ℝ) + (1 / 100 : ℝ) / (m : ℝ) = 12 / 100 / (m : ℝ) := by
    ring
  linarith

/-- Theorem 2 (`thm_lower_158337`): Explicit finite-rounding lower bound for all `m ≥ 10,000`. -/
theorem thm_lower_158337 (m : ℕ) (hm : 10000 ≤ m) :
    (9896104151 : ℝ) / 6250000000 - 1 / (m : ℝ) ≤ R_m m := by
  have hp := lb_param_ineqs hm
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_ge : (10000 : ℝ) ≤ m := by exact_mod_cast hm
  set a : ℝ := (lb_h m : ℝ) / (m : ℝ)
  set u : ℝ := (lb_K m : ℝ) / (m : ℝ)
  set v : ℝ := (lb_D0 m : ℝ) / (m : ℝ)
  have h1m_le : 1 / (m : ℝ) ≤ 1 / 10000 := one_div_le_one_div_of_le (by norm_num) hm_ge
  have ha_bounds : 9999 / 20000 ≤ a ∧ a ≤ 1 / 2 := by
    have h1 : 2 * lb_h m ≤ m := by unfold lb_h; omega
    have h2 : m ≤ 2 * lb_h m + 1 := by unfold lb_h; omega
    have h1r : 2 * (lb_h m : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
    have h2r : (m : ℝ) ≤ 2 * (lb_h m : ℝ) + 1 := by exact_mod_cast h2
    constructor
    · dsimp only [a]; rw [le_div_iff₀ hm_pos]; nlinarith
    · dsimp only [a]; rw [div_le_iff₀ hm_pos]; linarith
  have hu_bounds : 38128 / 1000000 ≤ u ∧ u ≤ U_val := by
    have h1 : 1000000 * lb_K m ≤ 38228 * m := by unfold lb_K; omega
    have h2 : 38228 * m ≤ 1000000 * lb_K m + 999999 := by unfold lb_K; omega
    have h1r : 1000000 * (lb_K m : ℝ) ≤ 38228 * (m : ℝ) := by exact_mod_cast h1
    have h2r : 38228 * (m : ℝ) ≤ 1000000 * (lb_K m : ℝ) + 999999 := by exact_mod_cast h2
    unfold U_val
    constructor
    · dsimp only [u]; rw [le_div_iff₀ hm_pos]; nlinarith
    · dsimp only [u]; rw [div_le_iff₀ hm_pos]; linarith
  have hv_bounds : 60563 / 1000000 ≤ v ∧ v ≤ V_val := by
    have h1 : 1000000 * lb_D0 m ≤ 60663 * m := by unfold lb_D0; omega
    have h2 : 60663 * m ≤ 1000000 * lb_D0 m + 999999 := by unfold lb_D0; omega
    have h1r : 1000000 * (lb_D0 m : ℝ) ≤ 60663 * (m : ℝ) := by exact_mod_cast h1
    have h2r : 60663 * (m : ℝ) ≤ 1000000 * (lb_D0 m : ℝ) + 999999 := by exact_mod_cast h2
    unfold V_val
    constructor
    · dsimp only [v]; rw [le_div_iff₀ hm_pos]; nlinarith
    · dsimp only [v]; rw [div_le_iff₀ hm_pos]; linarith
  have hexp_box := lb_box_exp_bounds ha_bounds.1 ha_bounds.2 hu_bounds.1 hu_bounds.2 hv_bounds.1 hv_bounds.2
  -- 1. Discretization error on q^i vs exp(-i/m) for any i ≤ m
  have hpow_err : ∀ i : ℕ, i ≤ m →
      (lb_q m) ^ i ≤ Real.exp (-((i : ℝ) / (m : ℝ))) ∧
      Real.exp (-((i : ℝ) / (m : ℝ))) - (lb_q m) ^ i ≤ Real.exp (-((i : ℝ) / (m : ℝ))) * (51 / 100 / (m : ℝ)) := by
    intro i him
    have hq_eq : lb_q m = 1 - 1 / (m : ℝ) := by
      unfold lb_q
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      field_simp [ne_of_gt hm_pos]
    have hq_pos : 0 < lb_q m := by rw [hq_eq]; linarith
    have hlog_le : Real.log (lb_q m) ≤ -(1 / (m : ℝ)) := by
      have h := Real.log_le_sub_one_of_pos hq_pos
      rw [hq_eq] at h ⊢; linarith
    have hq_pow_exp : (lb_q m) ^ i = Real.exp ((i : ℝ) * Real.log (lb_q m)) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log hq_pos, Real.rpow_natCast]
    constructor
    · rw [hq_pow_exp]
      apply Real.exp_le_exp.mpr
      have hi_nn : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have : (i : ℝ) * (-(1 / (m : ℝ))) = -((i : ℝ) / (m : ℝ)) := by ring
      rw [← this]
      exact mul_le_mul_of_nonneg_left hlog_le hi_nn
    · have herr_log := neg_log_one_sub_sub_le (x := 1 / (m : ℝ)) (by positivity) (by linarith)
      rw [← hq_eq] at herr_log
      have hδ : (i : ℝ) * (-Real.log (lb_q m) - 1 / (m : ℝ)) ≤ 51 / 100 / (m : ℝ) := by
        have hi_le : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast him
        have h1 : (i : ℝ) * (-Real.log (lb_q m) - 1 / (m : ℝ)) ≤
            (m : ℝ) * ((1 / (m : ℝ)) ^ 2 / (2 * lb_q m)) := by
          have hnn : 0 ≤ -Real.log (lb_q m) - 1 / (m : ℝ) := by linarith
          exact mul_le_mul hi_le herr_log hnn (le_of_lt hm_pos)
        rw [hq_eq] at h1
        have h2 : (m : ℝ) * ((1 / (m : ℝ)) ^ 2 / (2 * (1 - 1 / (m : ℝ)))) =
            1 / (2 * ((m : ℝ) - 1)) := by
          have hne : (m : ℝ) - 1 ≠ 0 := by linarith
          have h1m_ne : 1 - 1 / (m : ℝ) ≠ 0 := by linarith
          field_simp [ne_of_gt hm_pos, hne, h1m_ne]
        have h3 : 1 / (2 * ((m : ℝ) - 1)) ≤ 51 / 100 / (m : ℝ) := by
          rw [div_le_div_iff₀ (by linarith) hm_pos]
          linarith
        rw [hq_eq]
        linarith
      rw [hq_pow_exp]
      set δ := (i : ℝ) * (-Real.log (lb_q m) - 1 / (m : ℝ))
      have hexp_split : Real.exp ((i : ℝ) * Real.log (lb_q m)) =
          Real.exp (-((i : ℝ) / (m : ℝ))) * Real.exp (-δ) := by
        rw [← Real.exp_add]; congr 1; dsimp only [δ]; ring
      rw [hexp_split]
      have h1me : 1 - Real.exp (-δ) ≤ δ := by linarith [Real.add_one_le_exp (-δ)]
      have he_nn : 0 ≤ Real.exp (-((i : ℝ) / (m : ℝ))) := le_of_lt (Real.exp_pos _)
      have : Real.exp (-((i : ℝ) / (m : ℝ))) - Real.exp (-((i : ℝ) / (m : ℝ))) * Real.exp (-δ) =
          Real.exp (-((i : ℝ) / (m : ℝ))) * (1 - Real.exp (-δ)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (h1me.trans hδ) he_nn
  -- Apply hpow_err to Q_m - Q(a, u, v)
  have h1_av : -(((m - lb_h m - lb_D0 m : ℕ) : ℝ) / (m : ℝ)) = a + v - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    dsimp only [a, v]; field_simp [ne_of_gt hm_pos]; ring
  have h1_uv : -(((m - lb_D0 m - lb_K m : ℕ) : ℝ) / (m : ℝ)) = u + v - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    dsimp only [u, v]; field_simp [ne_of_gt hm_pos]; ring
  have hp1 := hpow_err (m - lb_h m - lb_D0 m) (by omega)
  have hp2 := hpow_err (m - lb_D0 m - lb_K m) (by omega)
  rw [h1_av] at hp1
  rw [h1_uv] at hp2
  set mass : ℝ := U_val * (128893 / 200000) + (1 - 60563 / 1000000) * (81241 / 200000)
  have hQm_ge : lb_Qfn a u v ≤ lb_Qm m := by
    unfold lb_Qfn lb_Qm
    have hu_nn : 0 ≤ u := by linarith [hu_bounds.1]
    have h1v_nn : 0 ≤ 1 - v := by unfold V_val at hv_bounds; linarith [hv_bounds.2]
    change 1 - u * Real.exp (a + v - 1) - (1 - v) * Real.exp (u + v - 1) ≤
      1 - u * (lb_q m) ^ (m - lb_h m - lb_D0 m) - (1 - v) * (lb_q m) ^ (m - lb_D0 m - lb_K m)
    nlinarith [hp1.1, hp2.1]
  have hQm_err : lb_Qm m - lb_Qfn a u v ≤ 51 / 100 * mass / (m : ℝ) := by
    unfold lb_Qm lb_Qfn
    change (1 - u * (lb_q m) ^ (m - lb_h m - lb_D0 m) - (1 - v) * (lb_q m) ^ (m - lb_D0 m - lb_K m)) -
      (1 - u * Real.exp (a + v - 1) - (1 - v) * Real.exp (u + v - 1)) ≤ 51 / 100 * mass / (m : ℝ)
    have hdiff : (1 - u * (lb_q m) ^ (m - lb_h m - lb_D0 m) - (1 - v) * (lb_q m) ^ (m - lb_D0 m - lb_K m)) -
        (1 - u * Real.exp (a + v - 1) - (1 - v) * Real.exp (u + v - 1)) =
        u * (Real.exp (a + v - 1) - (lb_q m) ^ (m - lb_h m - lb_D0 m)) +
        (1 - v) * (Real.exp (u + v - 1) - (lb_q m) ^ (m - lb_D0 m - lb_K m)) := by ring
    rw [hdiff]
    have hu_nn : 0 ≤ u := by linarith [hu_bounds.1]
    have h1v_nn : 0 ≤ 1 - v := by unfold V_val at hv_bounds; linarith [hv_bounds.2]
    have hcomb : u * (Real.exp (a + v - 1) - (lb_q m) ^ (m - lb_h m - lb_D0 m)) +
        (1 - v) * (Real.exp (u + v - 1) - (lb_q m) ^ (m - lb_D0 m - lb_K m)) ≤
        (u * Real.exp (a + v - 1) + (1 - v) * Real.exp (u + v - 1)) * (51 / 100 / (m : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hp1.2 hu_nn
      have h2 := mul_le_mul_of_nonneg_left hp2.2 h1v_nn
      linarith
    have hmass_ge : u * Real.exp (a + v - 1) + (1 - v) * Real.exp (u + v - 1) ≤ mass := by
      dsimp only [mass]
      nlinarith [hu_bounds.2, hv_bounds.1, hexp_box.2.1, hexp_box.2.2.2]
    have h51_nn : 0 ≤ 51 / 100 / (m : ℝ) := by positivity
    calc u * (Real.exp (a + v - 1) - (lb_q m) ^ (m - lb_h m - lb_D0 m)) +
          (1 - v) * (Real.exp (u + v - 1) - (lb_q m) ^ (m - lb_D0 m - lb_K m))
        ≤ (u * Real.exp (a + v - 1) + (1 - v) * Real.exp (u + v - 1)) * (51 / 100 / (m : ℝ)) := hcomb
      _ ≤ mass * (51 / 100 / (m : ℝ)) := mul_le_mul_of_nonneg_right hmass_ge h51_nn
      _ = 51 / 100 * mass / (m : ℝ) := by ring
  -- 2. Harmonic sum error: 0 ≤ H_m - H(a, u) ≤ 0.18 / m
  have hH_tele : lb_Hfn a u =
      ∑ r ∈ Finset.range (lb_K m), Real.log (((lb_h m - r : ℕ) : ℝ) / ((lb_h m - (r + 1) : ℕ) : ℝ)) := by
    unfold lb_Hfn
    have hau : a / (a - u) = (lb_h m : ℝ) / ((lb_h m - lb_K m : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      dsimp only [a, u]
      have hne : (lb_h m : ℝ) - (lb_K m : ℝ) ≠ 0 := by
        have : (lb_K m : ℝ) < (lb_h m : ℝ) := by exact_mod_cast (show lb_K m < lb_h m by omega)
        linarith
      field_simp [ne_of_gt hm_pos, hne]
    rw [hau]
    -- Telescoping induction on K ≤ lb_h m - 1
    have hgen : ∀ k : ℕ, k < lb_h m →
        Real.log ((lb_h m : ℝ) / ((lb_h m - k : ℕ) : ℝ)) =
          ∑ r ∈ Finset.range k, Real.log (((lb_h m - r : ℕ) : ℝ) / ((lb_h m - (r + 1) : ℕ) : ℝ)) := by
      intro k
      induction k with
      | zero => intro _; simp [div_self (Nat.cast_ne_zero (R := ℝ).mpr (by omega : lb_h m ≠ 0))]
      | succ k ih =>
        intro hk
        rw [Finset.sum_range_succ, ← ih (by omega)]
        have hp0 : (0 : ℝ) < (lb_h m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hp1 : (0 : ℝ) < ((lb_h m - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hp2 : (0 : ℝ) < ((lb_h m - (k + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [← Real.log_mul (ne_of_gt (div_pos hp0 hp1)) (ne_of_gt (div_pos hp1 hp2))]
        congr 1; field_simp [ne_of_gt hp1]
    exact hgen (lb_K m) (by omega)
  have hHm_ge : lb_Hfn a u ≤ lb_Hm m := by
    rw [hH_tele]; unfold lb_Hm
    refine Finset.sum_le_sum (fun r hr => ?_)
    rw [Finset.mem_range] at hr
    have h1 : (0 : ℝ) < ((lb_h m - (r + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : (0 : ℝ) < ((lb_h m - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep := Real.log_le_sub_one_of_pos (div_pos h2 h1)
    have hsub : ((lb_h m - r : ℕ) : ℝ) = ((lb_h m - (r + 1) : ℕ) : ℝ) + 1 := by
      have : lb_h m - r = (lb_h m - (r + 1)) + 1 := by omega
      rw [this, Nat.cast_add, Nat.cast_one]
    rw [hsub, add_div, div_self (ne_of_gt h1)] at hstep ⊢
    linarith
  have hHm_err : lb_Hm m - lb_Hfn a u ≤ 18 / 100 / (m : ℝ) := by
    rw [hH_tele]; unfold lb_Hm
    rw [← Finset.sum_sub_distrib]
    have hterm_le : ∀ r ∈ Finset.range (lb_K m),
        1 / ((lb_h m - (r + 1) : ℕ) : ℝ) - Real.log (((lb_h m - r : ℕ) : ℝ) / ((lb_h m - (r + 1) : ℕ) : ℝ)) ≤
        1 / ((lb_h m - (r + 1) : ℕ) : ℝ) - 1 / ((lb_h m - r : ℕ) : ℝ) := by
      intro r hr
      rw [Finset.mem_range] at hr
      have h1 : (0 : ℝ) < ((lb_h m - (r + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have h2 : (0 : ℝ) < ((lb_h m - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog := Real.log_le_sub_one_of_pos (div_pos h1 h2)
      rw [Real.log_div (ne_of_gt h1) (ne_of_gt h2)] at hlog
      rw [Real.log_div (ne_of_gt h2) (ne_of_gt h1)]
      have hsub : ((lb_h m - r : ℕ) : ℝ) = ((lb_h m - (r + 1) : ℕ) : ℝ) + 1 := by
        have : lb_h m - r = (lb_h m - (r + 1)) + 1 := by omega
        rw [this, Nat.cast_add, Nat.cast_one]
      have hfrac : 1 - ((lb_h m - (r + 1) : ℕ) : ℝ) / ((lb_h m - r : ℕ) : ℝ) =
          1 / ((lb_h m - r : ℕ) : ℝ) := by
        field_simp [ne_of_gt h2]; linarith
      linarith
    have htele_sum : ∑ r ∈ Finset.range (lb_K m),
        (1 / ((lb_h m - (r + 1) : ℕ) : ℝ) - 1 / ((lb_h m - r : ℕ) : ℝ)) =
        1 / ((lb_h m - lb_K m : ℕ) : ℝ) - 1 / (lb_h m : ℝ) := by
      have hgen : ∀ k : ℕ, k < lb_h m →
          ∑ r ∈ Finset.range k, (1 / ((lb_h m - (r + 1) : ℕ) : ℝ) - 1 / ((lb_h m - r : ℕ) : ℝ)) =
          1 / ((lb_h m - k : ℕ) : ℝ) - 1 / (lb_h m : ℝ) := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih => intro hk; rw [Finset.sum_range_succ, ih (by omega)]; ring
      exact hgen (lb_K m) (by omega)
    have h1 := (Finset.sum_le_sum hterm_le).trans_eq htele_sum
    have hrew : 1 / ((lb_h m - lb_K m : ℕ) : ℝ) - 1 / (lb_h m : ℝ) = u / (a * (a - u)) / (m : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      dsimp only [a, u]
      have hne1 : (lb_h m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hne2 : (lb_h m : ℝ) - (lb_K m : ℝ) ≠ 0 := by
        have : (lb_K m : ℝ) < (lb_h m : ℝ) := by exact_mod_cast (show lb_K m < lb_h m by omega)
        linarith
      field_simp [ne_of_gt hm_pos, hne1, hne2]
      ring
    rw [hrew] at h1
    refine h1.trans (div_le_div_of_nonneg_right ?_ (le_of_lt hm_pos))
    have hden_ge : (9999 / 20000 : ℝ) * (9999 / 20000 - U_val) ≤ a * (a - u) := by
      have h1' : (0 : ℝ) < 9999 / 20000 - U_val := by unfold U_val; norm_num
      nlinarith [ha_bounds.1, hu_bounds.2]
    have hnum_le : u / (a * (a - u)) ≤ U_val / ((9999 / 20000 : ℝ) * (9999 / 20000 - U_val)) := by
      have hden_pos : (0 : ℝ) < (9999 / 20000 : ℝ) * (9999 / 20000 - U_val) := by unfold U_val; norm_num
      calc u / (a * (a - u))
          ≤ U_val / (a * (a - u)) := div_le_div_of_nonneg_right hu_bounds.2 (by linarith)
        _ ≤ U_val / ((9999 / 20000 : ℝ) * (9999 / 20000 - U_val)) :=
            div_le_div_of_nonneg_left (by unfold U_val; norm_num) hden_pos hden_ge
    have h18 : U_val / ((9999 / 20000 : ℝ) * (9999 / 20000 - U_val)) ≤ 18 / 100 := by
      unfold U_val; norm_num
    exact hnum_le.trans h18
  -- 3. Lower bound denominator Qm + 3 * Hm > 4/5
  have hden_gt : (4 / 5 : ℝ) < lb_Qm m + 3 * lb_Hm m := by
    have hQ_lo : 1 - mass ≤ lb_Qfn a u v := by
      unfold lb_Qfn; dsimp only [mass]
      have hm1 : u * Real.exp (a + v - 1) ≤ U_val * (128893 / 200000) :=
        mul_le_mul hu_bounds.2 hexp_box.2.1 (le_of_lt (Real.exp_pos _)) (by unfold U_val; norm_num)
      have hm2 : (1 - v) * Real.exp (u + v - 1) ≤ (1 - 60563 / 1000000) * (81241 / 200000) :=
        mul_le_mul (by linarith [hv_bounds.1]) hexp_box.2.2.2 (le_of_lt (Real.exp_pos _)) (by norm_num)
      linarith
    have hH_lo : 2 * u ≤ lb_Hfn a u := by
      unfold lb_Hfn
      have ha_pos : 0 < a := by linarith [ha_bounds.1]
      have hau_pos : 0 < a - u := by unfold U_val at hu_bounds; linarith [ha_bounds.1, hu_bounds.2]
      have hlog := Real.log_le_sub_one_of_pos (div_pos hau_pos ha_pos)
      rw [Real.log_div (ne_of_gt hau_pos) (ne_of_gt ha_pos)] at hlog
      rw [Real.log_div (ne_of_gt ha_pos) (ne_of_gt hau_pos)]
      have hfrac : 1 - (a - u) / a = u / a := by field_simp [ne_of_gt ha_pos]; ring
      have h2u : 2 * u ≤ u / a := by
        rw [le_div_iff₀ ha_pos]
        have := mul_le_mul_of_nonneg_left ha_bounds.2 (show 0 ≤ 2 * u by linarith [hu_bounds.1])
        linarith
      linarith
    have hnum : (4 / 5 : ℝ) < 1 - mass + 6 * (38128 / 1000000) := by
      dsimp only [mass]; unfold U_val; norm_num
    linarith [hQm_ge, hHm_ge, hQ_lo, hH_lo, hu_bounds.1]
  -- 4. Combine everything with Yao's minimax bound!
  have hyao := lb_yao_ratio_bound hm (lt_trans (by norm_num) hden_gt)
  refine le_trans ?_ hyao
  change B0_val - 1 / (m : ℝ) ≤ (1 + 4 * lb_Hm m) / (lb_Qm m + 3 * lb_Hm m)
  rw [le_div_iff₀ (lt_trans (by norm_num) hden_gt)]
  have hcenter := lb_f_center_pos
  have hdrift := lb_box_drift hm
  have hloss : (12 / 100 : ℝ) + B0_val * (51 / 100) * mass + g_val * (18 / 100) < 4 / 5 := by
    dsimp only [mass]; unfold g_val B0_val U_val; norm_num
  have hB0_pos : 0 < B0_val := by unfold B0_val; norm_num
  have hg_pos : 0 < g_val := by unfold g_val B0_val; norm_num
  have hmain : 1 - B0_val * lb_Qm m - g_val * lb_Hm m >
      -((12 / 100 + B0_val * (51 / 100) * mass + g_val * (18 / 100)) / (m : ℝ)) := by
    have hdecomp : 1 - B0_val * lb_Qm m - g_val * lb_Hm m =
        lb_ffn (1 / 2) U_val V_val - (lb_ffn (1 / 2) U_val V_val - lb_ffn a u v) -
        B0_val * (lb_Qm m - lb_Qfn a u v) - g_val * (lb_Hm m - lb_Hfn a u) := by
      unfold lb_ffn; ring
    have hBerr : B0_val * (lb_Qm m - lb_Qfn a u v) ≤ B0_val * (51 / 100) * mass / (m : ℝ) :=
      (mul_le_mul_of_nonneg_left hQm_err (le_of_lt hB0_pos)).trans_eq (by ring)
    have hHerr : g_val * (lb_Hm m - lb_Hfn a u) ≤ g_val * (18 / 100) / (m : ℝ) :=
      (mul_le_mul_of_nonneg_left hHm_err (le_of_lt hg_pos)).trans_eq (by ring)
    have hsum_div : (12 / 100 + B0_val * (51 / 100) * mass + g_val * (18 / 100)) / (m : ℝ) =
        12 / 100 / (m : ℝ) + B0_val * (51 / 100) * mass / (m : ℝ) + g_val * (18 / 100) / (m : ℝ) := by
      ring
    linarith
  have hden_div : (12 / 100 + B0_val * (51 / 100) * mass + g_val * (18 / 100)) / (m : ℝ) <
      (lb_Qm m + 3 * lb_Hm m) / (m : ℝ) :=
    div_lt_div_of_pos_right (lt_trans hloss hden_gt) hm_pos
  have hexpand : (B0_val - 1 / (m : ℝ)) * (lb_Qm m + 3 * lb_Hm m) =
      (1 + 4 * lb_Hm m) - (1 - B0_val * lb_Qm m - g_val * lb_Hm m) - (lb_Qm m + 3 * lb_Hm m) / (m : ℝ) := by
    unfold g_val; ring
  linarith

end

end RandomizedMakespan1913
