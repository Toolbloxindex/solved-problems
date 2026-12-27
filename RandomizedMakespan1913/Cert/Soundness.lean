module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import RandomizedMakespan1913.Cert.Cover
public import RandomizedMakespan1913.ODEFlow

@[expose] public section

namespace RandomizedMakespan1913.Cert

/-!
# Real-Analytic Soundness of the Pure-Kernel Fixed-Point Certificate Checker

Connects every pure-`Nat` fixed-point check in `Cert/Checker.lean` to exact real-valued
inequalities involving `Real.exp`, `Real.log`, `transitT`, and `coversChain`.
-/

noncomputable section

lemma S_pos : (0 : ℝ) < (S : ℝ) := by unfold S; norm_num
lemma D_OUT_pos : (0 : ℝ) < (D_OUT : ℝ) := by unfold D_OUT; norm_num
lemma D_IN_pos : (0 : ℝ) < (D_IN : ℝ) := by unfold D_IN; norm_num
lemma E_DEN_pos : (0 : ℝ) < (E_DEN : ℝ) := by unfold E_DEN; norm_num
lemma D_NUM_pos : (0 : ℝ) < (D_NUM : ℝ) := by unfold D_NUM; norm_num
lemma D_DEN_pos : (0 : ℝ) < (D_DEN : ℝ) := by unfold D_DEN; norm_num

lemma D_val_eq_ratio : D_val = (D_NUM : ℝ) / (D_DEN : ℝ) := by
  unfold D_val D_NUM D_DEN; norm_num

lemma nat_div_le_real_div (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
    exact_mod_cast Nat.div_mul_le_self a b

lemma real_div_le_divUp (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((divUp a b : ℕ) : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  unfold divUp
  have h1 : a ≤ (a + b - 1) / b * b := by
    have hmod := Nat.div_add_mod (a + b - 1) b
    have hlt : (a + b - 1) % b < b := Nat.mod_lt _ hb
    rw [mul_comm] at hmod
    omega
  exact_mod_cast h1

lemma expLowerLoop_ge (n t v : ℕ) (hv : S ≤ v) : S ≤ expLowerLoop n t v := by
  induction n generalizing v with
  | zero => exact hv
  | succ i ih =>
    unfold expLowerLoop
    exact ih _ (Nat.le_add_right S _)

lemma expLowerFP_ge_S (t : ℕ) : S ≤ expLowerFP t :=
  expLowerLoop_ge 10 t S le_rfl

lemma expLowerLoop_le (n t v : ℕ) (P : ℝ) (hP : (v : ℝ) / (S : ℝ) ≤ P) :
    ((expLowerLoop n t v : ℕ) : ℝ) / (S : ℝ) ≤
      (∑ k ∈ Finset.range n, (((t : ℝ) / (S : ℝ)) ^ k / (k.factorial : ℝ))) +
      (((t : ℝ) / (S : ℝ)) ^ n / (n.factorial : ℝ)) * P := by
  induction n generalizing v P with
  | zero =>
    simpa [expLowerLoop] using hP
  | succ i ih =>
    unfold expLowerLoop
    let x : ℝ := (t : ℝ) / (S : ℝ)
    let P' : ℝ := 1 + x * P / ((i + 1 : ℕ) : ℝ)
    have hstep : ((S + (t * v) / ((i + 1) * S) : ℕ) : ℝ) / (S : ℝ) ≤ P' := by
      have hdiv : (((t * v) / ((i + 1) * S) : ℕ) : ℝ) ≤ ((t * v : ℕ) : ℝ) / (((i + 1) * S : ℕ) : ℝ) :=
        nat_div_le_real_div _ _
      have h1 : ((S + (t * v) / ((i + 1) * S) : ℕ) : ℝ) / (S : ℝ) =
          1 + (((t * v) / ((i + 1) * S) : ℕ) : ℝ) / (S : ℝ) := by
        push_cast; field_simp [ne_of_gt S_pos]
      rw [h1]
      dsimp only [P', x]
      have h2 : (((t * v) / ((i + 1) * S) : ℕ) : ℝ) / (S : ℝ) ≤
          ((t : ℝ) / (S : ℝ)) * ((v : ℝ) / (S : ℝ)) / ((i + 1 : ℕ) : ℝ) := by
        calc (((t * v) / ((i + 1) * S) : ℕ) : ℝ) / (S : ℝ)
            ≤ (((t * v : ℕ) : ℝ) / (((i + 1) * S : ℕ) : ℝ)) / (S : ℝ) :=
              div_le_div_of_nonneg_right hdiv (le_of_lt S_pos)
          _ = ((t : ℝ) / (S : ℝ)) * ((v : ℝ) / (S : ℝ)) / ((i + 1 : ℕ) : ℝ) := by
              push_cast; field_simp [ne_of_gt S_pos]
      have h3 : ((t : ℝ) / (S : ℝ)) * ((v : ℝ) / (S : ℝ)) / ((i + 1 : ℕ) : ℝ) ≤
          ((t : ℝ) / (S : ℝ)) * P / ((i + 1 : ℕ) : ℝ) := by
        have hx_nn : 0 ≤ (t : ℝ) / (S : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt S_pos)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hP hx_nn) (Nat.cast_nonneg _)
      linarith
    have hih := ih (S + (t * v) / ((i + 1) * S)) P' hstep
    refine hih.trans_eq ?_
    rw [Finset.sum_range_succ]
    dsimp only [P', x]
    have hfac : (((i + 1).factorial : ℕ) : ℝ) = ((i + 1 : ℕ) : ℝ) * (i.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac, pow_succ]
    have hi_ne : ((i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
    have hfac_ne : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    field_simp [hi_ne, hfac_ne]
    ring

/-- Soundness of degree-10 Horner `expLowerFP`: `expLowerFP t / S ≤ Real.exp (t / S)`. -/
theorem expLowerFP_le_exp (t : ℕ) :
    ((expLowerFP t : ℕ) : ℝ) / (S : ℝ) ≤ Real.exp ((t : ℝ) / (S : ℝ)) := by
  have h1 := expLowerLoop_le 10 t S 1 (by rw [div_self (ne_of_gt S_pos)])
  have hsum : (∑ k ∈ Finset.range 10, (((t : ℝ) / (S : ℝ)) ^ k / (k.factorial : ℝ))) +
      (((t : ℝ) / (S : ℝ)) ^ 10 / ((10 : ℕ).factorial : ℝ)) * 1 =
      ∑ k ∈ Finset.range 11, (((t : ℝ) / (S : ℝ)) ^ k / (k.factorial : ℝ)) := by
    rw [Finset.sum_range_succ _ 10]; ring
  rw [hsum] at h1
  exact h1.trans (Real.sum_le_exp_of_nonneg (div_nonneg (Nat.cast_nonneg t) (le_of_lt S_pos)) 11)

/-- Elementary derivative proof of the degree-11 `atanh` upper bound on `[0, 1)`. -/
theorem log_ratio_le_atanh_poly {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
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
      have hnum : HasDerivAt (fun t : ℝ => t ^ 11) (11 * u ^ 10) u := by
        simpa using hasDerivAt_pow 11 u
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
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f
        (fun u => 4 * u ^ 12 / (11 * (1 - u ^ 2) ^ 2)) hpos hcont
        (fun u hu => hderiv u (Set.Ioo_subset_Icc_self hu))
      have hnn : 0 ≤ (f x - f 0) / (x - 0) := by
        rw [← hslope]
        positivity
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

/-- Soundness of `atanhUpperFP`: when `divUp (a * a) S < S`,
`Real.log ((1 + a/S)/(1 - a/S)) ≤ atanhUpperFP a / S`. -/
theorem log_ratio_le_atanhUpperFP (a : ℕ) (ha : divUp (a * a) S < S) :
    Real.log ((1 + (a : ℝ) / (S : ℝ)) / (1 - (a : ℝ) / (S : ℝ))) ≤
      ((atanhUpperFP a : ℕ) : ℝ) / (S : ℝ) := by
  let x : ℝ := (a : ℝ) / (S : ℝ)
  have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg a) (le_of_lt S_pos)
  set a2 := divUp (a * a) S
  have ha2_ge : x ^ 2 ≤ (a2 : ℝ) / (S : ℝ) := by
    have h1 := real_div_le_divUp (a * a) S (by unfold S; omega)
    have h2 : ((a * a : ℕ) : ℝ) / (S : ℝ) / (S : ℝ) ≤ (a2 : ℝ) / (S : ℝ) :=
      div_le_div_of_nonneg_right h1 (le_of_lt S_pos)
    refine le_trans ?_ h2
    dsimp only [x]; push_cast; ring_nf; exact le_rfl
  have ha2_lt1 : (a2 : ℝ) / (S : ℝ) < 1 := by
    rw [div_lt_one S_pos]; exact_mod_cast ha
  have hx2_lt1 : x ^ 2 < 1 := lt_of_le_of_lt ha2_ge ha2_lt1
  have hx1 : x < 1 := by nlinarith
  have hbase := log_ratio_le_atanh_poly hx0 hx1
  -- Unfold `atanhUpperFP a` (note `¬ a2 ≥ S`)
  have hnot : ¬ (a2 ≥ S) := not_le.mpr ha
  unfold atanhUpperFP
  simp only [show ¬ (divUp (a * a) S ≥ S) from hnot, ↓reduceIte]
  set s0 := divUp (S * S) (11 * (S - a2))
  set s1 := divUp S 9 + divUp (a2 * s0) S
  set s2 := divUp S 7 + divUp (a2 * s1) S
  set s3 := divUp S 5 + divUp (a2 * s2) S
  set s4 := divUp S 3 + divUp (a2 * s3) S
  set s5 := S + divUp (a2 * s4) S
  have hs0_ge : 1 / (11 * (1 - x ^ 2)) ≤ (s0 : ℝ) / (S : ℝ) := by
    have hden_pos : 0 < 11 * (S - a2) := by omega
    have h1 := real_div_le_divUp (S * S) (11 * (S - a2)) hden_pos
    have h2 : ((S * S : ℕ) : ℝ) / ((11 * (S - a2) : ℕ) : ℝ) / (S : ℝ) ≤ (s0 : ℝ) / (S : ℝ) :=
      div_le_div_of_nonneg_right h1 (le_of_lt S_pos)
    have hsub_r : ((S - a2 : ℕ) : ℝ) = (S : ℝ) - (a2 : ℝ) := Nat.cast_sub (le_of_lt ha)
    have hden_r : 0 < 1 - (a2 : ℝ) / (S : ℝ) := by linarith
    have heq : ((S * S : ℕ) : ℝ) / ((11 * (S - a2) : ℕ) : ℝ) / (S : ℝ) =
        1 / (11 * (1 - (a2 : ℝ) / (S : ℝ))) := by
      push_cast; rw [hsub_r]
      have hne : (S : ℝ) - (a2 : ℝ) ≠ 0 := by linarith [(show (a2 : ℝ) < (S : ℝ) by exact_mod_cast ha)]
      field_simp [ne_of_gt S_pos, hne]
    rw [heq] at h2
    have hmono : 1 / (11 * (1 - x ^ 2)) ≤ 1 / (11 * (1 - (a2 : ℝ) / (S : ℝ))) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    exact hmono.trans h2
  have hstep_horner : ∀ (d : ℕ) (hd : 0 < d) (sp : ℕ) (P : ℝ), 0 ≤ P → P ≤ (sp : ℝ) / (S : ℝ) →
      1 / (d : ℝ) + x ^ 2 * P ≤ ((divUp S d + divUp (a2 * sp) S : ℕ) : ℝ) / (S : ℝ) := by
    intro d hd sp P hP0 hP
    have h1 : 1 / (d : ℝ) ≤ ((divUp S d : ℕ) : ℝ) / (S : ℝ) := by
      have := real_div_le_divUp S d hd
      have h := div_le_div_of_nonneg_right this (le_of_lt S_pos)
      rwa [div_div, mul_comm (d : ℝ) (S : ℝ), ← div_div, div_self (ne_of_gt S_pos)] at h
    have h2 : x ^ 2 * P ≤ ((divUp (a2 * sp) S : ℕ) : ℝ) / (S : ℝ) := by
      have ha2_nn : 0 ≤ (a2 : ℝ) / (S : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt S_pos)
      have hmul : x ^ 2 * P ≤ ((a2 : ℝ) / (S : ℝ)) * ((sp : ℝ) / (S : ℝ)) :=
        mul_le_mul ha2_ge hP hP0 ha2_nn
      have hup := real_div_le_divUp (a2 * sp) S (by unfold S; omega)
      have hdiv := div_le_div_of_nonneg_right hup (le_of_lt S_pos)
      refine hmul.trans (le_trans ?_ hdiv)
      push_cast; ring_nf; exact le_rfl
    push_cast; rw [add_div]; linarith
  have hP0_nn : 0 ≤ 1 / (11 * (1 - x ^ 2)) := by positivity
  have hs1 := hstep_horner 9 (by omega) s0 _ hP0_nn hs0_ge
  have hs2 := hstep_horner 7 (by omega) s1 _ (by positivity) hs1
  have hs3 := hstep_horner 5 (by omega) s2 _ (by positivity) hs2
  have hs4 := hstep_horner 3 (by omega) s3 _ (by positivity) hs3
  have hs5 : 1 + x ^ 2 * (1 / 3 + x ^ 2 * (1 / 5 + x ^ 2 * (1 / 7 + x ^ 2 * (1 / 9 + x ^ 2 * (1 / (11 * (1 - x ^ 2))))))) ≤
      (s5 : ℝ) / (S : ℝ) := by
    have h2 : x ^ 2 * (1 / 3 + x ^ 2 * (1 / 5 + x ^ 2 * (1 / 7 + x ^ 2 * (1 / 9 + x ^ 2 * (1 / (11 * (1 - x ^ 2))))))) ≤
        ((divUp (a2 * s4) S : ℕ) : ℝ) / (S : ℝ) := by
      have ha2_nn : 0 ≤ (a2 : ℝ) / (S : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt S_pos)
      have hmul : x ^ 2 * _ ≤ ((a2 : ℝ) / (S : ℝ)) * ((s4 : ℝ) / (S : ℝ)) :=
        mul_le_mul ha2_ge hs4 (by positivity) ha2_nn
      have hup := real_div_le_divUp (a2 * s4) S (by unfold S; omega)
      have hdiv := div_le_div_of_nonneg_right hup (le_of_lt S_pos)
      refine hmul.trans (le_trans ?_ hdiv)
      push_cast; ring_nf; exact le_rfl
    dsimp only [s5]
    push_cast
    rw [add_div, div_self (ne_of_gt S_pos)]
    linarith
  have hpoly_eq : 1 + x ^ 2 / 3 + x ^ 4 / 5 + x ^ 6 / 7 + x ^ 8 / 9 + x ^ 10 / (11 * (1 - x ^ 2)) =
      1 + x ^ 2 * (1 / 3 + x ^ 2 * (1 / 5 + x ^ 2 * (1 / 7 + x ^ 2 * (1 / 9 + x ^ 2 * (1 / (11 * (1 - x ^ 2))))))) := by
    ring
  rw [hpoly_eq] at hbase
  have hfinal : 2 * x * ((s5 : ℝ) / (S : ℝ)) ≤ ((divUp (2 * a * s5) S : ℕ) : ℝ) / (S : ℝ) := by
    have hup := real_div_le_divUp (2 * a * s5) S (by unfold S; omega)
    have hdiv := div_le_div_of_nonneg_right hup (le_of_lt S_pos)
    refine le_trans ?_ hdiv
    dsimp only [x]; push_cast; ring_nf; exact le_rfl
  exact hbase.trans ((mul_le_mul_of_nonneg_left hs5 (by linarith)).trans hfinal)

/-- Soundness of `linearFlowFP`: returns `w ≥ v` satisfying
`w / S ≤ z/c + (v/S - z/c) * exp(c * n/S)`. -/
theorem linearFlowFP_sound {v n zUp cn cd : ℕ} (hcn : 0 < cn) (hcd : 0 < cd)
    (hpos : 0 < linearFlowFP v n zUp cn cd) :
    v ≤ linearFlowFP v n zUp cn cd ∧
    ((linearFlowFP v n zUp cn cd : ℕ) : ℝ) / (S : ℝ) ≤
      ((zUp : ℝ) / (S : ℝ)) / ((cn : ℝ) / (cd : ℝ)) +
        ((v : ℝ) / (S : ℝ) - ((zUp : ℝ) / (S : ℝ)) / ((cn : ℝ) / (cd : ℝ))) *
          Real.exp (((cn : ℝ) / (cd : ℝ)) * ((n : ℝ) / (S : ℝ))) := by
  unfold linearFlowFP at hpos ⊢
  by_cases h1 : v * cn ≥ zUp * cd
  · simp only [h1, ↓reduceIte] at hpos ⊢
    set cnn := (cn * n) / cd
    by_cases h2 : cnn ≤ S
    · simp only [h2, ↓reduceIte] at hpos ⊢
      constructor
      · exact Nat.le_add_right v _
      · set eLo := expLowerFP cnn
        have heLo_ge : S ≤ eLo := expLowerFP_ge_S cnn
        have heLo_exp : (eLo : ℝ) / (S : ℝ) ≤ Real.exp (((cn : ℝ) / (cd : ℝ)) * ((n : ℝ) / (S : ℝ))) := by
          refine (expLowerFP_le_exp cnn).trans (Real.exp_le_exp.mpr ?_)
          have hd := nat_div_le_real_div (cn * n) cd
          have h := div_le_div_of_nonneg_right hd (le_of_lt S_pos)
          refine h.trans_eq ?_
          push_cast; ring
        have hdiv := nat_div_le_real_div ((v * cn - zUp * cd) * (eLo - S)) (cn * S)
        have hdivS := div_le_div_of_nonneg_right hdiv (le_of_lt S_pos)
        have hcn_pos : (0 : ℝ) < cn := Nat.cast_pos.mpr hcn
        have hcd_pos : (0 : ℝ) < cd := Nat.cast_pos.mpr hcd
        have hsub1 : ((v * cn - zUp * cd : ℕ) : ℝ) = (v : ℝ) * (cn : ℝ) - (zUp : ℝ) * (cd : ℝ) := by
          rw [Nat.cast_sub h1]; push_cast; ring
        have hsub2 : ((eLo - S : ℕ) : ℝ) = (eLo : ℝ) - (S : ℝ) := Nat.cast_sub heLo_ge
        have hterm : ((((v * cn - zUp * cd) * (eLo - S) : ℕ) : ℝ) / ((cn * S : ℕ) : ℝ)) / (S : ℝ) =
            ((v : ℝ) / (S : ℝ) - ((zUp : ℝ) / (S : ℝ)) / ((cn : ℝ) / (cd : ℝ))) *
              ((eLo : ℝ) / (S : ℝ) - 1) := by
          push_cast
          rw [hsub1, hsub2]
          field_simp [ne_of_gt S_pos, ne_of_gt hcn_pos, ne_of_gt hcd_pos]
        have hdiff_nn' : 0 ≤ (v : ℝ) / (S : ℝ) - ((zUp : ℝ) / (S : ℝ)) / ((cn : ℝ) / (cd : ℝ)) := by
          have h1r : (zUp : ℝ) * (cd : ℝ) ≤ (v : ℝ) * (cn : ℝ) := by exact_mod_cast h1
          have : (v : ℝ) / (S : ℝ) - ((zUp : ℝ) / (S : ℝ)) / ((cn : ℝ) / (cd : ℝ)) =
              ((v : ℝ) * (cn : ℝ) - (zUp : ℝ) * (cd : ℝ)) / ((cn : ℝ) * (S : ℝ)) := by
            field_simp [ne_of_gt S_pos, ne_of_gt hcn_pos, ne_of_gt hcd_pos]
          rw [this]
          exact div_nonneg (by linarith) (mul_nonneg (le_of_lt hcn_pos) (le_of_lt S_pos))
        have hmul : ((v : ℝ) / (S : ℝ) - ((zUp : ℝ) / (S : ℝ)) / ((cn : ℝ) / (cd : ℝ))) *
              ((eLo : ℝ) / (S : ℝ) - 1) ≤
            ((v : ℝ) / (S : ℝ) - ((zUp : ℝ) / (S : ℝ)) / ((cn : ℝ) / (cd : ℝ))) *
              (Real.exp (((cn : ℝ) / (cd : ℝ)) * ((n : ℝ) / (S : ℝ))) - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hdiff_nn'
        push_cast
        rw [add_div]
        linarith
    · simp only [h2, ↓reduceIte] at hpos; omega
  · simp only [h1, ↓reduceIte] at hpos; omega

/-- Master Soundness Theorem for `flowFP`:
whenever `flowFP v n zUp eN capLo` succeeds (returns `w > 0`) with `zUp > 0`,
we have `v ≤ w` and `transitT zR eR MR (w/S) ≤ transitT zR eR MR (v/S) + n/S`. -/
theorem flowFP_sound {v n zUp eN capLo : ℕ} (hz : 0 < zUp)
    (hpos : 0 < flowFP v n zUp eN capLo) :
    let w := flowFP v n zUp eN capLo
    let vR : ℝ := (v : ℝ) / (S : ℝ)
    let nR : ℝ := (n : ℝ) / (S : ℝ)
    let zR : ℝ := (zUp : ℝ) / (S : ℝ)
    let eR : ℝ := (eN : ℝ) / (E_DEN : ℝ)
    let MR : ℝ := (capLo : ℝ) / (S : ℝ)
    v ≤ w ∧
    D_val ≤ eR ∧ zR < MR ∧ zR / D_val < vR ∧
    transitT zR eR MR ((w : ℝ) / (S : ℝ)) ≤ transitT zR eR MR vR + nR := by
  intro w vR nR zR eR MR
  -- Unpack top-level guards of `flowFP`
  have hguard : eN * D_DEN ≥ D_NUM * E_DEN ∧ v * D_NUM > zUp * D_DEN ∧ capLo > zUp := by
    by_contra hnot
    have h0 : flowFP v n zUp eN capLo = 0 := by
      unfold flowFP
      have hb : (decide (eN * D_DEN ≥ D_NUM * E_DEN) &&
          decide (v * D_NUM > zUp * D_DEN) && decide (capLo > zUp)) = false := by
        cases h1 : decide (eN * D_DEN ≥ D_NUM * E_DEN) <;>
        cases h2 : decide (v * D_NUM > zUp * D_DEN) <;>
        cases h3 : decide (capLo > zUp) <;> try rfl
        exfalso
        exact hnot ⟨of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h3⟩
      simp [hb]
    omega
  obtain ⟨heD_nat, hvD_nat, hcap_nat⟩ := hguard
  have hzR : 0 < zR := div_pos (Nat.cast_pos.mpr hz) S_pos
  have heD : D_val ≤ eR := by
    rw [D_val_eq_ratio]
    dsimp only [eR]
    rw [div_le_div_iff₀ D_DEN_pos E_DEN_pos]
    exact_mod_cast heD_nat
  have heR_pos : 0 < eR := lt_of_lt_of_le D_val_pos heD
  have heN_pos : 0 < eN := by
    have : 0 < (eN : ℝ) := by
      have := mul_pos heR_pos E_DEN_pos
      dsimp only [eR] at this
      rwa [div_mul_cancel₀ _ (ne_of_gt E_DEN_pos)] at this
    exact_mod_cast this
  have hMz : zR < MR := div_lt_div_of_pos_right (by exact_mod_cast hcap_nat) S_pos
  have hv_gt : zR / D_val < vR := by
    rw [div_lt_iff₀ D_val_pos, D_val_eq_ratio]
    dsimp only [zR, vR]
    rw [div_mul_div_comm, div_lt_div_iff₀ S_pos (mul_pos S_pos D_DEN_pos)]
    have h1 : (zUp : ℝ) * (D_DEN : ℝ) < (v : ℝ) * (D_NUM : ℝ) := by exact_mod_cast hvD_nat
    nlinarith [S_pos]
  have hguard_true : (decide (eN * D_DEN ≥ D_NUM * E_DEN) &&
      decide (v * D_NUM > zUp * D_DEN) && decide (capLo > zUp)) = true := by
    simp [heD_nat, hvD_nat, hcap_nat]
  -- Case n = 0
  by_cases hn0 : n = 0
  · subst hn0
    have hw_eq : w = v := by
      dsimp only [w]; unfold flowFP; simp [hguard_true]
    rw [hw_eq]
    refine ⟨le_rfl, heD, hMz, hv_gt, by simp [nR, vR]⟩
  -- Unfold flowFP past guard and n == 0
  have hn_ne : (n == 0) = false := by simp [hn0]
  -- Helper for Phase 2 + Phase 3 starting from `(v1, n1)` with invariant `u1 ≥ max v1R (MR/eR)`
  have hphase23 : ∀ (v1 n1 : ℕ) (u1 : ℝ),
      v ≤ v1 →
      (v1 : ℝ) / (S : ℝ) ≤ u1 →
      MR ≤ eR * u1 →
      transitT zR eR MR u1 ≤ transitT zR eR MR vR + (nR - (n1 : ℝ) / (S : ℝ)) →
      let (v2, n2, done2, res2) :=
        if v1 * D_NUM < capLo * D_DEN then
          let untilUp2 := divUp ((capLo * D_DEN - v1 * D_NUM) * S) (D_NUM * (capLo - zUp))
          if untilUp2 >= n1 then
            (v1, n1, true, v1 + (n1 * (capLo - zUp)) / S)
          else
            ((capLo * D_DEN) / D_NUM, n1 - untilUp2, false, 0)
        else (v1, n1, false, 0)
      let res := if done2 then res2 else linearFlowFP v2 n2 zUp D_NUM D_DEN
      0 < res →
      v ≤ res ∧ transitT zR eR MR ((res : ℝ) / (S : ℝ)) ≤ transitT zR eR MR vR + nR := by
    intro v1 n1 u1 hv_v1 hv1_u1 hMe_u1 hTu1
    have hv1_gt : zR / D_val < (v1 : ℝ) / (S : ℝ) :=
      lt_of_lt_of_le hv_gt (div_le_div_of_nonneg_right (Nat.cast_le.mpr hv_v1) (le_of_lt S_pos))
    have hu1_gt : zR / D_val < u1 := lt_of_lt_of_le hv1_gt hv1_u1
    -- Helper for Phase 3 from `(v2, n2)` and `u2`
    have hphase3 : ∀ (v2 n2 : ℕ) (u2 : ℝ),
        v ≤ v2 →
        (v2 : ℝ) / (S : ℝ) ≤ u2 →
        transitT zR eR MR u2 ≤ transitT zR eR MR vR + (nR - (n2 : ℝ) / (S : ℝ)) →
        0 < linearFlowFP v2 n2 zUp D_NUM D_DEN →
        v ≤ linearFlowFP v2 n2 zUp D_NUM D_DEN ∧
          transitT zR eR MR ((linearFlowFP v2 n2 zUp D_NUM D_DEN : ℝ) / (S : ℝ)) ≤
            transitT zR eR MR vR + nR := by
      intro v2 n2 u2 hv_v2 hv2_u2 hTu2 hlf_pos
      obtain ⟨hv2_le, hlf_le⟩ := linearFlowFP_sound (by unfold D_NUM; omega) (by unfold D_DEN; omega) hlf_pos
      refine ⟨hv_v2.trans hv2_le, ?_⟩
      set lf := linearFlowFP v2 n2 zUp D_NUM D_DEN
      have hv2_gt : zR / D_val < (v2 : ℝ) / (S : ℝ) :=
        lt_of_lt_of_le hv_gt (div_le_div_of_nonneg_right (Nat.cast_le.mpr hv_v2) (le_of_lt S_pos))
      have hu2_gt : zR / D_val < u2 := lt_of_lt_of_le hv2_gt hv2_u2
      have hlf_gt : zR / D_val < (lf : ℝ) / (S : ℝ) :=
        lt_of_lt_of_le hv2_gt (div_le_div_of_nonneg_right (Nat.cast_le.mpr hv2_le) (le_of_lt S_pos))
      by_cases hcmp : (lf : ℝ) / (S : ℝ) ≤ u2
      · have h1 := transitT_mono hzR heD hMz hlf_gt hcmp
        have hn2_nn : 0 ≤ (n2 : ℝ) / (S : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt S_pos)
        linarith
      · push Not at hcmp
        have hstep := transitT_le_linear_D hzR heD hMz hu2_gt (le_of_lt hcmp)
        rw [← D_val_eq_ratio] at hlf_le
        have hDu2_pos : 0 < D_val * u2 - zR := by
          have : zR < D_val * u2 := by rwa [div_lt_iff₀ D_val_pos, mul_comm] at hu2_gt
          linarith
        have hDlf_pos : 0 < D_val * ((lf : ℝ) / (S : ℝ)) - zR := by
          have : zR < D_val * ((lf : ℝ) / (S : ℝ)) := by rwa [div_lt_iff₀ D_val_pos, mul_comm] at hlf_gt
          linarith
        have hDlf_le : D_val * ((lf : ℝ) / (S : ℝ)) - zR ≤
            (D_val * u2 - zR) * Real.exp (D_val * ((n2 : ℝ) / (S : ℝ))) := by
          have hexp_nn : 0 ≤ Real.exp (D_val * ((n2 : ℝ) / (S : ℝ))) := le_of_lt (Real.exp_pos _)
          have h1 : (lf : ℝ) / (S : ℝ) ≤ zR / D_val + (u2 - zR / D_val) * Real.exp (D_val * ((n2 : ℝ) / (S : ℝ))) :=
            hlf_le.trans (by nlinarith)
          have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt D_val_pos)
          have hrhs : D_val * (zR / D_val + (u2 - zR / D_val) * Real.exp (D_val * ((n2 : ℝ) / (S : ℝ)))) =
              zR + (D_val * u2 - zR) * Real.exp (D_val * ((n2 : ℝ) / (S : ℝ))) := by
            field_simp [ne_of_gt D_val_pos]
          linarith
        have hlog_le : Real.log ((D_val * ((lf : ℝ) / (S : ℝ)) - zR) / (D_val * u2 - zR)) ≤
            D_val * ((n2 : ℝ) / (S : ℝ)) := by
          rw [← Real.log_exp (D_val * ((n2 : ℝ) / (S : ℝ)))]
          refine Real.log_le_log (div_pos hDlf_pos hDu2_pos) ?_
          rw [div_le_iff₀ hDu2_pos]
          linarith
        have hdiv_le : (1 / D_val) * Real.log ((D_val * ((lf : ℝ) / (S : ℝ)) - zR) / (D_val * u2 - zR)) ≤
            (n2 : ℝ) / (S : ℝ) := by
          have := mul_le_mul_of_nonneg_left hlog_le (le_of_lt (one_div_pos.mpr D_val_pos))
          have hrhs : (1 / D_val) * (D_val * ((n2 : ℝ) / (S : ℝ))) = (n2 : ℝ) / (S : ℝ) := by
            field_simp [ne_of_gt D_val_pos]
          linarith
        linarith
    by_cases h2cond : v1 * D_NUM < capLo * D_DEN
    · simp only [h2cond, ↓reduceIte]
      set untilUp2 := divUp ((capLo * D_DEN - v1 * D_NUM) * S) (D_NUM * (capLo - zUp))
      by_cases hu2cond : untilUp2 ≥ n1
      · simp only [hu2cond, ↓reduceIte]
        intro _
        set w2 := v1 + (n1 * (capLo - zUp)) / S
        refine ⟨hv_v1.trans (Nat.le_add_right v1 _), ?_⟩
        have hw2_gt : zR / D_val < (w2 : ℝ) / (S : ℝ) :=
          lt_of_lt_of_le hv1_gt (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right v1 _)) (le_of_lt S_pos))
        by_cases hcmp : (w2 : ℝ) / (S : ℝ) ≤ u1
        · have h1 := transitT_mono hzR heD hMz hw2_gt hcmp
          have hn1_nn : 0 ≤ (n1 : ℝ) / (S : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt S_pos)
          linarith
        · push Not at hcmp
          have hstep := transitT_le_cap_M hzR heD hMz hu1_gt hMe_u1 (le_of_lt hcmp)
          have hw2_le : (w2 : ℝ) / (S : ℝ) ≤ u1 + ((n1 : ℝ) / (S : ℝ)) * (MR - zR) := by
            have hdiv := nat_div_le_real_div (n1 * (capLo - zUp)) S
            have hdivS := div_le_div_of_nonneg_right hdiv (le_of_lt S_pos)
            have hsub : ((capLo - zUp : ℕ) : ℝ) = (capLo : ℝ) - (zUp : ℝ) := Nat.cast_sub (le_of_lt hcap_nat)
            have hterm : (((n1 * (capLo - zUp) : ℕ) : ℝ) / (S : ℝ)) / (S : ℝ) =
                ((n1 : ℝ) / (S : ℝ)) * (MR - zR) := by
              push_cast; rw [hsub]; dsimp only [MR, zR]; ring
            dsimp only [w2]; push_cast; rw [add_div]
            linarith
          have hfrac : ((w2 : ℝ) / (S : ℝ) - u1) / (MR - zR) ≤ (n1 : ℝ) / (S : ℝ) := by
            rw [div_le_iff₀ (by linarith)]
            linarith
          linarith
      · simp only [hu2cond, ↓reduceIte]
        intro hlf_pos
        have hlt_u2 : untilUp2 < n1 := not_le.mp hu2cond
        set v2 := (capLo * D_DEN) / D_NUM
        have hv1_le_v2 : v1 ≤ v2 := by
          dsimp only [v2]
          exact (Nat.le_div_iff_mul_le (by unfold D_NUM; omega)).mpr (le_of_lt h2cond)
        have hv2_le_MD : (v2 : ℝ) / (S : ℝ) ≤ MR / D_val := by
          have hd := nat_div_le_real_div (capLo * D_DEN) D_NUM
          have h := div_le_div_of_nonneg_right hd (le_of_lt S_pos)
          refine h.trans_eq ?_
          rw [D_val_eq_ratio]; dsimp only [MR]; push_cast; field_simp [ne_of_gt S_pos, ne_of_gt D_NUM_pos, ne_of_gt D_DEN_pos]
        have hu1_le_MD : u1 ≤ MR / D_val ∨ MR / D_val < u1 := le_or_gt u1 (MR / D_val)
        have hT_MD : transitT zR eR MR (max u1 (MR / D_val)) ≤
            transitT zR eR MR vR + (nR - ((n1 - untilUp2 : ℕ) : ℝ) / (S : ℝ)) := by
          have hsub_n : ((n1 - untilUp2 : ℕ) : ℝ) = (n1 : ℝ) - (untilUp2 : ℝ) := Nat.cast_sub (le_of_lt hlt_u2)
          rw [hsub_n]
          rcases hu1_le_MD with hle_MD | hgt_MD
          · rw [max_eq_right hle_MD]
            have hstep := transitT_le_cap_M hzR heD hMz hu1_gt hMe_u1 hle_MD
            have hup := real_div_le_divUp ((capLo * D_DEN - v1 * D_NUM) * S) (D_NUM * (capLo - zUp))
              (Nat.mul_pos (by unfold D_NUM; omega) (by omega))
            have hupS := div_le_div_of_nonneg_right hup (le_of_lt S_pos)
            have htime : (MR / D_val - (v1 : ℝ) / (S : ℝ)) / (MR - zR) ≤ (untilUp2 : ℝ) / (S : ℝ) := by
              refine le_trans ?_ hupS
              have hsub1 : ((capLo * D_DEN - v1 * D_NUM : ℕ) : ℝ) = (capLo : ℝ) * (D_DEN : ℝ) - (v1 : ℝ) * (D_NUM : ℝ) := by
                rw [Nat.cast_sub (le_of_lt h2cond)]; push_cast; ring
              have hsub2 : ((capLo - zUp : ℕ) : ℝ) = (capLo : ℝ) - (zUp : ℝ) := Nat.cast_sub (le_of_lt hcap_nat)
              push_cast; rw [hsub1, hsub2, D_val_eq_ratio]
              dsimp only [MR, zR]
              have hMz_ne : (capLo : ℝ) - (zUp : ℝ) ≠ 0 := by
                have : (zUp : ℝ) < (capLo : ℝ) := by exact_mod_cast hcap_nat
                linarith
              field_simp [ne_of_gt S_pos, ne_of_gt D_NUM_pos, ne_of_gt D_DEN_pos, hMz_ne]
              exact le_rfl
            have htime2 : (MR / D_val - u1) / (MR - zR) ≤ (MR / D_val - (v1 : ℝ) / (S : ℝ)) / (MR - zR) :=
              div_le_div_of_nonneg_right (by linarith) (by linarith)
            have hsub_div : ((n1 : ℝ) - (untilUp2 : ℝ)) / (S : ℝ) = (n1 : ℝ) / (S : ℝ) - (untilUp2 : ℝ) / (S : ℝ) := by ring
            rw [hsub_div]
            linarith
          · rw [max_eq_left (le_of_lt hgt_MD)]
            have hu2_nn : 0 ≤ (untilUp2 : ℝ) / (S : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt S_pos)
            have hsub_div : ((n1 : ℝ) - (untilUp2 : ℝ)) / (S : ℝ) = (n1 : ℝ) / (S : ℝ) - (untilUp2 : ℝ) / (S : ℝ) := by ring
            rw [hsub_div]
            linarith
        exact hphase3 v2 (n1 - untilUp2) (max u1 (MR / D_val)) (hv_v1.trans hv1_le_v2)
          (hv2_le_MD.trans (le_max_right _ _)) hT_MD hlf_pos
    · simp only [h2cond, ↓reduceIte]
      intro hlf_pos
      exact hphase3 v1 n1 u1 hv_v1 hv1_u1 hTu1 hlf_pos
  -- Now handle Phase 1
  dsimp only [w] at hpos ⊢
  unfold flowFP at hpos ⊢
  simp only [hguard_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hn_ne] at hpos ⊢
  by_cases h1cond : v * eN < capLo * E_DEN
  · simp only [h1cond, ↓reduceIte] at hpos ⊢
    set num := capLo * E_DEN - v * eN
    set den := capLo * E_DEN + v * eN - 2 * zUp * E_DEN
    have hnum_pos : 0 < num := by dsimp only [num]; omega
    have hve_gt : zUp * E_DEN < v * eN := by
      have h1 : (zUp : ℝ) * (E_DEN : ℝ) < (v : ℝ) * (eN : ℝ) := by
        have hDu : zR < D_val * vR := by rwa [div_lt_iff₀ D_val_pos, mul_comm] at hv_gt
        have hvR_pos : 0 < vR := lt_trans (div_pos hzR D_val_pos) hv_gt
        have heu : zR < eR * vR := lt_of_lt_of_le hDu (mul_le_mul_of_nonneg_right heD (le_of_lt hvR_pos))
        dsimp only [zR, eR, vR] at heu
        have hmul := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right heu S_pos) E_DEN_pos
        have hlhs : (zUp : ℝ) / (S : ℝ) * (S : ℝ) * (E_DEN : ℝ) = (zUp : ℝ) * (E_DEN : ℝ) := by
          field_simp [ne_of_gt S_pos]
        have hrhs : (eN : ℝ) / (E_DEN : ℝ) * ((v : ℝ) / (S : ℝ)) * (S : ℝ) * (E_DEN : ℝ) =
            (v : ℝ) * (eN : ℝ) := by
          field_simp [ne_of_gt S_pos, ne_of_gt E_DEN_pos]
        linarith
      exact_mod_cast h1
    have hcap_E : zUp * E_DEN < capLo * E_DEN :=
      Nat.mul_lt_mul_of_pos_right hcap_nat (by unfold E_DEN; omega)
    have h2z : 2 * zUp * E_DEN = 2 * (zUp * E_DEN) := by ring
    have hnum_lt_den : num < den := by dsimp only [num, den]; omega
    have hnd_true : (decide (0 < num) && decide (num < den)) = true := by simp [hnum_pos, hnum_lt_den]
    simp only [hnd_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpos ⊢
    set aUp := divUp (num * S) den
    have haUp_lt : aUp < S := by
      by_contra hge
      push Not at hge
      simp [hge] at hpos
    have haUp_not : ¬ (aUp ≥ S) := not_le.mpr haUp_lt
    simp only [haUp_not, ↓reduceIte] at hpos ⊢
    set untilUp := divUp (atanhUpperFP aUp * E_DEN) eN
    set capE := (capLo * E_DEN) / eN
    have hv_le_capE : v ≤ capE := (Nat.le_div_iff_mul_le heN_pos).mpr (le_of_lt h1cond)
    have hcapE_le_Me : (capE : ℝ) / (S : ℝ) ≤ MR / eR := by
      have hd := nat_div_le_real_div (capLo * E_DEN) eN
      have h := div_le_div_of_nonneg_right hd (le_of_lt S_pos)
      refine h.trans_eq ?_
      dsimp only [MR, eR]; push_cast
      field_simp [ne_of_gt S_pos, ne_of_gt E_DEN_pos, Nat.cast_ne_zero.mpr (ne_of_gt heN_pos)]
    by_cases hu1cond : untilUp ≥ n
    · -- Terminates in Phase 1: returns min capE (linearFlowFP v n zUp eN E_DEN)
      simp only [hu1cond, ↓reduceIte] at hpos ⊢
      set lf := linearFlowFP v n zUp eN E_DEN
      have hlf_pos : 0 < lf := lt_of_lt_of_le hpos (Nat.min_le_right _ _)
      obtain ⟨hv_lf, hlf_le⟩ := linearFlowFP_sound heN_pos (by unfold E_DEN; omega) hlf_pos
      set res := min capE lf
      have hv_res : v ≤ res := le_min hv_le_capE hv_lf
      have hres_le_Me : eR * ((res : ℝ) / (S : ℝ)) ≤ MR := by
        have h1 : (res : ℝ) / (S : ℝ) ≤ (capE : ℝ) / (S : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.min_le_left _ _)) (le_of_lt S_pos)
        have h2 := mul_le_mul_of_nonneg_left (h1.trans hcapE_le_Me) (le_of_lt heR_pos)
        rwa [mul_div_cancel₀ _ (ne_of_gt heR_pos)] at h2
      have hres_le_lf : (res : ℝ) / (S : ℝ) ≤ (lf : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.min_le_right _ _)) (le_of_lt S_pos)
      have hstep := transitT_eq_linear_e hzR heD hMz hv_gt
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hv_res) (le_of_lt S_pos)) hres_le_Me
      have hev_pos : 0 < eR * vR - zR := by
        have hDu : zR < D_val * vR := by rwa [div_lt_iff₀ D_val_pos, mul_comm] at hv_gt
        have hvR_pos : 0 < vR := lt_trans (div_pos hzR D_val_pos) hv_gt
        have := mul_le_mul_of_nonneg_right heD (le_of_lt hvR_pos)
        linarith
      have heres_pos : 0 < eR * ((res : ℝ) / (S : ℝ)) - zR := by
        have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr hv_res) (le_of_lt S_pos)) (le_of_lt heR_pos)
        linarith
      have heres_le : eR * ((res : ℝ) / (S : ℝ)) - zR ≤ (eR * vR - zR) * Real.exp (eR * nR) := by
        have h1 := hres_le_lf.trans hlf_le
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt heR_pos)
        change eR * ((res : ℝ) / (S : ℝ)) ≤ eR * (zR / eR + (vR - zR / eR) * Real.exp (eR * nR)) at h2
        have hrhs : eR * (zR / eR + (vR - zR / eR) * Real.exp (eR * nR)) =
            zR + (eR * vR - zR) * Real.exp (eR * nR) := by
          field_simp [ne_of_gt heR_pos]
        linarith
      have hlog_le : Real.log ((eR * ((res : ℝ) / (S : ℝ)) - zR) / (eR * vR - zR)) ≤ eR * nR := by
        rw [← Real.log_exp (eR * nR)]
        refine Real.log_le_log (div_pos heres_pos hev_pos) ?_
        rw [div_le_iff₀ hev_pos]; linarith
      have hdiv_le : (1 / eR) * Real.log ((eR * ((res : ℝ) / (S : ℝ)) - zR) / (eR * vR - zR)) ≤ nR := by
        have := mul_le_mul_of_nonneg_left hlog_le (le_of_lt (one_div_pos.mpr heR_pos))
        have hrhs : (1 / eR) * (eR * nR) = nR := by field_simp [ne_of_gt heR_pos]
        linarith
      exact ⟨hv_res, heD, hMz, hv_gt, by linarith⟩
    · -- Transitions out of Phase 1 into Phase 2+3!
      simp only [hu1cond, ↓reduceIte] at hpos ⊢
      have hlt_u1 : untilUp < n := not_le.mp hu1cond
      -- Prove transitT (MR / eR) ≤ transitT vR + untilUp / S
      have hT_Me : transitT zR eR MR (MR / eR) ≤ transitT zR eR MR vR + (untilUp : ℝ) / (S : ℝ) := by
        have hvR_le_Me : vR ≤ MR / eR :=
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr hv_le_capE) (le_of_lt S_pos)).trans hcapE_le_Me
        have hMe_eq : eR * (MR / eR) ≤ MR := by rw [mul_div_cancel₀ _ (ne_of_gt heR_pos)]
        have hstep := transitT_eq_linear_e hzR heD hMz hv_gt hvR_le_Me hMe_eq
        rw [mul_div_cancel₀ _ (ne_of_gt heR_pos)] at hstep
        -- Relate (MR - zR) / (eR * vR - zR) to (1 + a) / (1 - a)
        let aR : ℝ := (num : ℝ) / (den : ℝ)
        have hden_pos : (0 : ℝ) < den := Nat.cast_pos.mpr (by omega)
        have haR_lt1 : aR < 1 := by
          dsimp only [aR]; rw [div_lt_one hden_pos]; exact_mod_cast hnum_lt_den
        have haR_pos : 0 < aR := div_pos (Nat.cast_pos.mpr hnum_pos) hden_pos
        have hratio_eq : (MR - zR) / (eR * vR - zR) = (1 + aR) / (1 - aR) := by
          have hsub_num : (num : ℝ) = (capLo : ℝ) * (E_DEN : ℝ) - (v : ℝ) * (eN : ℝ) := by
            dsimp only [num]; rw [Nat.cast_sub (le_of_lt h1cond)]; push_cast; ring
          have hsub_den : (den : ℝ) = (capLo : ℝ) * (E_DEN : ℝ) + (v : ℝ) * (eN : ℝ) - 2 * (zUp : ℝ) * (E_DEN : ℝ) := by
            dsimp only [den]
            have hle_2z : 2 * zUp * E_DEN ≤ capLo * E_DEN + v * eN := by omega
            rw [Nat.cast_sub hle_2z]; push_cast; ring
          have h1ma_ne : (den : ℝ) - (num : ℝ) ≠ 0 := by
            have : (num : ℝ) < (den : ℝ) := by exact_mod_cast hnum_lt_den
            linarith
          have hstep1 : (1 + aR) / (1 - aR) = ((den : ℝ) + (num : ℝ)) / ((den : ℝ) - (num : ℝ)) := by
            dsimp only [aR]
            have h1 : 1 - (num : ℝ) / (den : ℝ) = ((den : ℝ) - (num : ℝ)) / (den : ℝ) := by
              field_simp [ne_of_gt hden_pos]
            have h2 : 1 + (num : ℝ) / (den : ℝ) = ((den : ℝ) + (num : ℝ)) / (den : ℝ) := by
              field_simp [ne_of_gt hden_pos]
            rw [h1, h2, div_div_div_cancel_right₀ (ne_of_gt hden_pos)]
          rw [hstep1, hsub_num, hsub_den]
          dsimp only [MR, zR, eR, vR]
          have hdn_ne : (capLo : ℝ) * (E_DEN : ℝ) + (v : ℝ) * (eN : ℝ) - 2 * (zUp : ℝ) * (E_DEN : ℝ) -
              ((capLo : ℝ) * (E_DEN : ℝ) - (v : ℝ) * (eN : ℝ)) ≠ 0 := by
            rw [← hsub_num, ← hsub_den]; exact h1ma_ne
          have hlhs_eq : ((capLo : ℝ) / (S : ℝ) - (zUp : ℝ) / (S : ℝ)) /
              ((eN : ℝ) / (E_DEN : ℝ) * ((v : ℝ) / (S : ℝ)) - (zUp : ℝ) / (S : ℝ)) =
              ((capLo : ℝ) * (E_DEN : ℝ) - (zUp : ℝ) * (E_DEN : ℝ)) /
              ((v : ℝ) * (eN : ℝ) - (zUp : ℝ) * (E_DEN : ℝ)) := by
            have hnum_l : (capLo : ℝ) / (S : ℝ) - (zUp : ℝ) / (S : ℝ) =
                ((capLo : ℝ) * (E_DEN : ℝ) - (zUp : ℝ) * (E_DEN : ℝ)) / ((E_DEN : ℝ) * (S : ℝ)) := by
              field_simp [ne_of_gt S_pos, ne_of_gt E_DEN_pos]
            have hden_l : (eN : ℝ) / (E_DEN : ℝ) * ((v : ℝ) / (S : ℝ)) - (zUp : ℝ) / (S : ℝ) =
                ((v : ℝ) * (eN : ℝ) - (zUp : ℝ) * (E_DEN : ℝ)) / ((E_DEN : ℝ) * (S : ℝ)) := by
              field_simp [ne_of_gt S_pos, ne_of_gt E_DEN_pos]
            rw [hnum_l, hden_l, div_div_div_cancel_right₀ (ne_of_gt (mul_pos E_DEN_pos S_pos))]
          rw [hlhs_eq]
          have hve_ne' : (v : ℝ) * (eN : ℝ) - (zUp : ℝ) * (E_DEN : ℝ) ≠ 0 := by
            have : (zUp : ℝ) * (E_DEN : ℝ) < (v : ℝ) * (eN : ℝ) := by exact_mod_cast hve_gt
            linarith
          rw [div_eq_div_iff hve_ne' hdn_ne]
          ring
        have haR_le_aUp : aR ≤ (aUp : ℝ) / (S : ℝ) := by
          have h1 := real_div_le_divUp (num * S) den (by omega)
          have h2 := div_le_div_of_nonneg_right h1 (le_of_lt S_pos)
          refine le_trans ?_ h2
          dsimp only [aR]; push_cast; field_simp [ne_of_gt S_pos, ne_of_gt hden_pos]; exact le_rfl
        have haUp_lt1 : (aUp : ℝ) / (S : ℝ) < 1 := by
          rw [div_lt_one S_pos]; exact_mod_cast haUp_lt
        have haUp2_lt : divUp (aUp * aUp) S < S := by
          have hS_pos : 0 < S := by unfold S; omega
          have hle1 : aUp ≤ S - 1 := Nat.le_sub_one_of_lt haUp_lt
          have h1 : aUp * aUp ≤ (S - 1) * (S - 1) := Nat.mul_le_mul hle1 hle1
          have h2 : (S - 1) * (S - 1) + S - 1 < S * S := by
            set k := S - 1
            have hk : 1 ≤ k := by dsimp only [k]; unfold S; omega
            have hS1 : S = k + 1 := by dsimp only [k]; omega
            rw [hS1]
            have hsq : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by ring
            omega
          unfold divUp
          exact (Nat.div_lt_iff_lt_mul hS_pos).mpr (by omega)
        have hlog_mono : Real.log ((1 + aR) / (1 - aR)) ≤
            Real.log ((1 + (aUp : ℝ) / (S : ℝ)) / (1 - (aUp : ℝ) / (S : ℝ))) := by
          refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith
        have hlog_up := log_ratio_le_atanhUpperFP aUp haUp2_lt
        have hup_until := real_div_le_divUp (atanhUpperFP aUp * E_DEN) eN heN_pos
        have hup_S := div_le_div_of_nonneg_right hup_until (le_of_lt S_pos)
        have h1e_le : (1 / eR) * (((atanhUpperFP aUp : ℕ) : ℝ) / (S : ℝ)) ≤ (untilUp : ℝ) / (S : ℝ) := by
          refine le_trans ?_ hup_S
          dsimp only [eR]; push_cast
          field_simp [ne_of_gt S_pos, ne_of_gt E_DEN_pos, Nat.cast_ne_zero.mpr (ne_of_gt heN_pos)]
          exact le_rfl
        have hmul_e := mul_le_mul_of_nonneg_left (hlog_mono.trans hlog_up) (le_of_lt (one_div_pos.mpr heR_pos))
        rw [hratio_eq] at hstep
        linarith
      have hsub_n : nR - ((n - untilUp : ℕ) : ℝ) / (S : ℝ) = (untilUp : ℝ) / (S : ℝ) := by
        rw [Nat.cast_sub (le_of_lt hlt_u1)]; dsimp only [nR]; ring
      have hT_u1 : transitT zR eR MR (MR / eR) ≤ transitT zR eR MR vR + (nR - ((n - untilUp : ℕ) : ℝ) / (S : ℝ)) := by
        rw [hsub_n]; exact hT_Me
      obtain ⟨hres1, hres2⟩ := hphase23 capE (n - untilUp) (MR / eR) hv_le_capE hcapE_le_Me
        (by rw [mul_div_cancel₀ _ (ne_of_gt heR_pos)]) hT_u1 hpos
      exact ⟨hres1, heD, hMz, hv_gt, hres2⟩
  · -- Skipped Phase 1: capLo * E_DEN ≤ v * eN, i.e., MR ≤ eR * vR
    simp only [h1cond, ↓reduceIte] at hpos ⊢
    have hMe_vR : MR ≤ eR * vR := by
      have h1 : (capLo : ℝ) * (E_DEN : ℝ) ≤ (v : ℝ) * (eN : ℝ) := by exact_mod_cast not_lt.mp h1cond
      dsimp only [MR, eR, vR]
      rw [div_mul_div_comm, div_le_div_iff₀ S_pos (mul_pos E_DEN_pos S_pos)]
      nlinarith [S_pos]
    obtain ⟨hres1, hres2⟩ := hphase23 v n vR le_rfl le_rfl hMe_vR (by simp [nR]) hpos
    exact ⟨hres1, heD, hMz, hv_gt, hres2⟩

/-- Real-valued covering lemma from `coversChain`. -/
lemma mem_of_coversChain {a b : ℕ} {L : List (ℕ × ℕ)} (h : coversChain a b L = true)
    (hab : a < b) {x : ℝ} (hax : (a : ℝ) ≤ x) (hxb : x ≤ (b : ℝ)) :
    ∃ p ∈ L, (p.1 : ℝ) ≤ x ∧ x ≤ (p.2 : ℝ) := by
  induction L generalizing a with
  | nil =>
    simp only [coversChain, beq_iff_eq] at h
    omega
  | cons p rest ih =>
    rcases p with ⟨lo, hi⟩
    simp only [coversChain, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hlt⟩, hrest⟩ := h
    by_cases hx : x ≤ (hi : ℝ)
    · exact ⟨(lo, hi), List.mem_cons_self .., hax, hx⟩
    · push Not at hx
      cases rest with
      | nil =>
        simp only [coversChain, beq_iff_eq] at hrest
        subst hrest
        linarith
      | cons q rest' =>
        have hhi_lt : hi < b := by
          have hq := hrest
          -- First element of rest has q.1 = hi < q.2 ≤ b! Actually prove `coversChain c d M = true → c ≤ d`!
          have hle : ∀ (c d : ℕ) (M : List (ℕ × ℕ)), coversChain c d M = true → c ≤ d := by
            intro c d M
            induction M generalizing c with
            | nil => intro hc; simp only [coversChain, beq_iff_eq] at hc; omega
            | cons r rs ihr =>
              rcases r with ⟨r1, r2⟩
              intro hc
              simp only [coversChain, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
              have := ihr r2 hc.2
              omega
          rcases q with ⟨q1, q2⟩
          simp only [coversChain, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
          have := hle q2 b rest' hq.2
          omega
        obtain ⟨r, hr, hr1, hr2⟩ := ih hrest hhi_lt (le_of_lt hx)
        exact ⟨r, List.mem_cons_of_mem _ hr, hr1, hr2⟩

lemma valid_of_mem_checkOuterList {L : List OuterEntry} (h : checkOuterList L = true)
    {e : OuterEntry} (he : e ∈ L) : e.valid = true := by
  induction L with
  | nil => cases he
  | cons hd tl ih =>
    simp only [checkOuterList, Bool.and_eq_true] at h
    rcases List.mem_cons.mp he with rfl | htl
    · exact h.1
    · exact ih h.2 htl

lemma checkJointBox_of_mem {jp : JointParams} {L : List (ℕ × ℕ)} (h : checkJointBoxes jp L = true)
    {p : ℕ × ℕ} (hp : p ∈ L) : checkJointBox jp p.1 p.2 = true := by
  induction L with
  | nil => cases hp
  | cons hd tl ih =>
    rcases hd with ⟨aN, bN⟩
    simp only [checkJointBoxes, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hp with rfl | htl
    · exact h.1
    · exact ih h.2 htl

end

end RandomizedMakespan1913.Cert
