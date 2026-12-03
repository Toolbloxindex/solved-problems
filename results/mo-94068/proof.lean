-- sprint: S76
-- The strip reduction and finite trapezoid increment build on an earlier Lane B attempt.
import OMAStatements.S_mo_94068
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

open OMA.S_mo_94068
open Complex Set

private theorem mo94068_green (a b : ℝ) (f f₁ f₂ g g₁ g₂ : ℝ → ℂ)
    (hf : ∀ x ∈ uIcc a b, HasDerivAt f (f₁ x) x)
    (hf₁ : ∀ x ∈ uIcc a b, HasDerivAt f₁ (f₂ x) x)
    (hg : ∀ x ∈ uIcc a b, HasDerivAt g (g₁ x) x)
    (hg₁ : ∀ x ∈ uIcc a b, HasDerivAt g₁ (g₂ x) x)
    (hf₂ : ContinuousOn f₂ (uIcc a b)) (hg₂ : ContinuousOn g₂ (uIcc a b)) :
    (∫ x in a..b, g x * f₂ x) - (∫ x in a..b, g₂ x * f x) =
      (g b * f₁ b - g₁ b * f b) - (g a * f₁ a - g₁ a * f a) := by
  have hfc : ContinuousOn f (uIcc a b) := fun x hx =>
    (hf x hx).continuousAt.continuousWithinAt
  have hgc : ContinuousOn g (uIcc a b) := fun x hx =>
    (hg x hx).continuousAt.continuousWithinAt
  have hsub := intervalIntegral.integral_sub (μ := MeasureTheory.volume) (hgc.mul hf₂).intervalIntegrable
    (hg₂.mul hfc).intervalIntegrable
  change (∫ x in a..b, g x * f₂ x - g₂ x * f x) =
    (∫ x in a..b, g x * f₂ x) - (∫ x in a..b, g₂ x * f x) at hsub
  rw [← hsub]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    have hh := ((hg x hx).mul (hf₁ x hx)).sub ((hg₁ x hx).mul (hf x hx))
    have he : (g₁ x * f₁ x + g x * f₂ x) - (g₂ x * f x + g₁ x * f₁ x) =
        g x * f₂ x - g₂ x * f x := by ring
    change HasDerivAt (fun y => g y * f₁ y - g₁ y * f y)
      ((g₁ x * f₁ x + g x * f₂ x) - (g₂ x * f x + g₁ x * f₁ x)) x at hh
    rwa [he] at hh
  · exact ((hgc.mul hf₂).sub (hg₂.mul hfc)).intervalIntegrable

private theorem mo94068_trapezoid (f f₁ f₂ : ℝ → ℂ)
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f (f₁ x) x)
    (hf₁ : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f₁ (f₂ x) x)
    (hf₂ : ContinuousOn f₂ (Icc (0 : ℝ) 1)) :
    (∫ x in (0 : ℝ)..1, ((x : ℂ) * (1 - (x : ℂ)) / 2) * f₂ x) =
      (f 0 + f 1) / 2 - ∫ x in (0 : ℝ)..1, f x := by
  have he : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x :=
    by simpa using (hasDerivAt_id (x : ℂ)).comp_ofReal
  have hg (x : ℝ) : HasDerivAt (fun y : ℝ => (y : ℂ) * (1 - (y : ℂ)) / 2)
      (1 / 2 - (x : ℂ)) x := by
    have hx := hasDerivAt_id (x : ℂ)
    have h := (hx.mul ((hasDerivAt_const (x : ℂ) (1 : ℂ)).sub hx)).div_const 2
    change HasDerivAt (fun y : ℂ => y * (1 - y) / 2)
      ((1 * (1 - (x : ℂ)) + (x : ℂ) * (0 - 1)) / 2) (x : ℂ) at h
    have hh : (1 * (1 - (x : ℂ)) + (x : ℂ) * (0 - 1)) / 2 =
        1 / 2 - (x : ℂ) := by ring
    rw [hh] at h
    exact h.comp_ofReal
  have hg₁ (x : ℝ) : HasDerivAt (fun y : ℝ => 1 / 2 - (y : ℂ)) (-1) x := by
    simpa [Pi.sub_def] using (hasDerivAt_const x (1 / 2 : ℂ)).sub (hd x)
  have h := mo94068_green 0 1 f f₁ f₂ _ _ _
    (he ▸ hf) (he ▸ hf₁) (fun x _ => hg x) (fun x _ => hg₁ x)
    (he ▸ hf₂) continuousOn_const
  simp only [neg_one_mul, intervalIntegral.integral_neg] at h
  norm_num at h
  linear_combination h


private noncomputable def mo94068_approx (s : ℂ) (n : ℕ) : ℂ :=
  (∑ k ∈ Finset.range n, ((k : ℂ) + 1) ^ (-s)) +
    ((n : ℂ) + 1) ^ (1 - s) / (s - 1) + ((n : ℂ) + 1) ^ (-s) / 2

private theorem mo94068_approx_increment (s : ℂ) (n : ℕ) (hs : s ≠ 1) :
    mo94068_approx s (n + 1) - mo94068_approx s n =
      ∫ u in (0 : ℝ)..1, ((u : ℂ) * (1 - (u : ℂ)) / 2) *
        ((-s) * (-s - 1) * ((n : ℂ) + 1 + (u : ℂ)) ^ (-s - 2)) := by
  let f (u : ℝ) := ((n : ℂ) + 1 + (u : ℂ)) ^ (-s)
  let f₁ (u : ℝ) := (-s) * ((n : ℂ) + 1 + (u : ℂ)) ^ (-s - 1)
  let f₂ (u : ℝ) := (-s) * (-s - 1) * ((n : ℂ) + 1 + (u : ℂ)) ^ (-s - 2)
  have he (u : ℝ) (hu : 0 ≤ u) (c : ℂ) :
      HasDerivAt (fun v : ℝ => ((n : ℂ) + 1 + (v : ℂ)) ^ c)
        (c * ((n : ℂ) + 1 + (u : ℂ)) ^ (c - 1)) u := by
    have hc : (n : ℂ) + 1 + (u : ℂ) ∈ Complex.slitPlane := by
      have hh : (0 : ℝ) < (n : ℝ) + 1 + u := by positivity
      have h := Complex.ofReal_mem_slitPlane.mpr hh
      push_cast at h
      exact h
    have hd : HasDerivAt (fun v : ℂ => (n : ℂ) + 1 + v) 1 (u : ℂ) := by
      simpa [id] using (hasDerivAt_id (u : ℂ)).const_add ((n : ℂ) + 1)
    simpa only [mul_one] using (hd.cpow_const (c := c) hc).comp_ofReal
  have hf (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : HasDerivAt f (f₁ u) u :=
    he u hu.1 (-s)
  have hf₁ (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : HasDerivAt f₁ (f₂ u) u := by
    have h := (he u hu.1 (-s - 1)).const_mul (-s)
    change HasDerivAt f₁ ((-s) * ((-s - 1) * ((n : ℂ) + 1 + (u : ℂ)) ^ ((-s - 1) - 1))) u at h
    rw [← mul_assoc, show -s - 1 - 1 = -s - 2 by ring] at h
    exact h
  have hf₂ : ContinuousOn f₂ (Icc (0 : ℝ) 1) := by
    intro u hu
    have h := (he u hu.1 (-s - 2)).const_mul ((-s) * (-s - 1))
    exact h.continuousAt.continuousWithinAt
  have ht := mo94068_trapezoid f f₁ f₂ hf hf₁ hf₂
  let P (u : ℝ) := ((n : ℂ) + 1 + (u : ℂ)) ^ (1 - s) / (1 - s)
  have hP (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) 1) : HasDerivAt P (f u) u := by
    rw [uIcc_of_le zero_le_one] at hu
    have hh := (he u hu.1 (1 - s)).div_const (1 - s)
    change HasDerivAt P ((1 - s) * ((n : ℂ) + 1 + (u : ℂ)) ^ (1 - s - 1) / (1 - s)) u at hh
    rw [show 1 - s - 1 = -s by ring, mul_comm, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hs.symm)] at hh
    exact hh
  have hfc : ContinuousOn f (uIcc (0 : ℝ) 1) :=
    fun u hu => ((he u (by rw [uIcc_of_le zero_le_one] at hu; exact hu.1) (-s)).continuousAt).continuousWithinAt
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hP hfc.intervalIntegrable
  change _ = _ at ht
  rw [ht, hint]
  simp only [mo94068_approx, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, f, P, ofReal_zero,
    ofReal_one, add_zero]
  have hneg : (1 - s)⁻¹ = -(s - 1)⁻¹ := by
    rw [show 1 - s = -(s - 1) by ring, inv_neg]
  simp only [div_eq_mul_inv, hneg]
  ring


open Filter
open scoped Topology

private noncomputable def eulerConstant (s : ℂ) : ℝ :=
  ‖s‖ * ‖s + 1‖ / (8 * (1 + s.re))

private noncomputable def eulerTail (s : ℂ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) ^ (-s.re - 1)

private theorem mo94068_increment_bound (s : ℂ) (hpos : 0 < s.re) (hs : s ≠ 1) (n : ℕ) :
    ‖mo94068_approx s (n + 1) - mo94068_approx s n‖ ≤
      eulerConstant s * (eulerTail s n - eulerTail s (n + 1)) := by
  let a : ℝ := (n : ℝ) + 1
  let F (u : ℝ) : ℂ := ((u : ℂ) * (1 - (u : ℂ)) / 2) *
    ((-s) * (-s - 1) * ((n : ℂ) + 1 + (u : ℂ)) ^ (-s - 2))
  let C := ‖s‖ * ‖s + 1‖ / 8
  let G (u : ℝ) : ℝ := C * (a + u) ^ (-s.re - 2)
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a ≤ a + 1 := by linarith
  have hh (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : 0 < a + u := by linarith [hu.1]
  have hFi : ContinuousOn F (uIcc (0 : ℝ) 1) := by
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    have hz : (n : ℂ) + 1 + (u : ℂ) ∈ slitPlane := by
      convert ofReal_mem_slitPlane.mpr (hh u hu) using 1 <;> simp [a]
    have hcont : ContinuousAt (fun v : ℝ => ((n : ℂ) + 1 + (v : ℂ)) ^ (-s - 2)) u := by
      have hd : HasDerivAt (fun v : ℂ => (n : ℂ) + 1 + v) 1 (u : ℂ) := by
        simpa [id] using (hasDerivAt_id (u : ℂ)).const_add ((n : ℂ) + 1)
      exact ((hd.cpow_const (c := -s - 2) hz).comp_ofReal).continuousAt
    have hfirst : Continuous (fun v : ℝ => (v : ℂ) * (1 - (v : ℂ)) / 2) := by fun_prop
    exact (hfirst.continuousAt.mul (continuousAt_const.mul hcont)).continuousWithinAt
  have hGi : ContinuousOn G (uIcc (0 : ℝ) 1) := by
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    exact (continuousAt_const.mul
      ((continuous_const.add continuous_id).continuousAt.rpow_const (Or.inl (hh u hu).ne'))).continuousWithinAt
  have hf_bound (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : ‖F u‖ ≤ G u := by
    have hweight : 0 ≤ u * (1 - u) / 2 := by
      apply div_nonneg
      · exact mul_nonneg hu.1 (sub_nonneg.mpr hu.2)
      · norm_num
    have hw : u * (1 - u) / 2 ≤ 1 / 8 := by nlinarith [sq_nonneg (u - 1 / 2)]
    have hwu : (u : ℂ) * (1 - (u : ℂ)) / 2 = ((u * (1 - u) / 2 : ℝ) : ℂ) := by push_cast; ring
    have hcu : (n : ℂ) + 1 + (u : ℂ) = ((a + u : ℝ) : ℂ) := by simp [a, Complex.ofReal_add]
    unfold F G C
    rw [norm_mul, norm_mul, norm_mul, hwu, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hweight,
      norm_neg, show -s - 1 = -(s + 1) by ring, norm_neg, hcu,
      norm_cpow_eq_rpow_re_of_pos (hh u hu), sub_re, neg_re, show (2 : ℂ).re = 2 by simp]
    have hnn : 0 ≤ ‖s‖ * ‖s + 1‖ * (a + u) ^ (-s.re - 2) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (hh u hu).le _)
    have h := mul_le_mul_of_nonneg_right hw hnn
    nlinarith only [h]
  have hg_int :
      (∫ u in (0 : ℝ)..1, G u) =
        eulerConstant s * (eulerTail s n - eulerTail s (n + 1)) := by
    unfold G
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_left (f := fun x : ℝ => x ^ (-s.re - 2)) a]
    rw [add_zero, integral_rpow (Or.inr ⟨by linarith, by
      rw [uIcc_of_le ha1]
      exact fun h => (not_le_of_gt ha) h.1⟩)]
    unfold eulerConstant eulerTail C
    rw [show -s.re - 2 + 1 = -s.re - 1 by ring]
    have he : a + 1 = ((n + 1 : ℕ) : ℝ) + 1 := by simp [a]
    rw [he]
    dsimp [a]
    have hn : -s.re - 1 ≠ 0 := by linarith
    have hp : 1 + s.re ≠ 0 := by linarith
    field_simp [hn, hp] <;> ring
  rw [mo94068_approx_increment s n hs, ← hg_int]
  exact (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    (intervalIntegral.integral_mono_on zero_le_one hFi.norm.intervalIntegrable
      hGi.intervalIntegrable hf_bound)

private theorem mo94068_approx_bound (s : ℂ) (hpos : 0 < s.re) (hs : s ≠ 1)
    (n m : ℕ) (hnm : n ≤ m) :
    ‖mo94068_approx s m - mo94068_approx s n‖ ≤
      eulerConstant s * (eulerTail s n - eulerTail s m) := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [show mo94068_approx s (m + 1) - mo94068_approx s n =
      (mo94068_approx s (m + 1) - mo94068_approx s m) +
        (mo94068_approx s m - mo94068_approx s n) by ring]
    refine (norm_add_le _ _).trans ?_
    have h := add_le_add (mo94068_increment_bound s hpos hs m) ih
    linear_combination h

private theorem mo94068_approx_uniform_bound (s : ℂ) (hpos : 0 < s.re) (hs : s ≠ 1)
    (n m : ℕ) (hnm : n ≤ m) :
    ‖mo94068_approx s m - mo94068_approx s n‖ ≤ (‖s‖ * ‖s + 1‖ / 8) / ((n : ℝ) + 1) := by
  have hB := mo94068_approx_bound s hpos hs n m hnm
  have hc : 0 ≤ eulerConstant s := by unfold eulerConstant; positivity
  have htn (k : ℕ) : 0 ≤ eulerTail s k := by unfold eulerTail; positivity
  have htn' : eulerTail s n ≤ ((n : ℝ) + 1)⁻¹ := by
    unfold eulerTail
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_left (Nat.cast_nonneg n)) (by linarith)
  have hconst : eulerConstant s ≤ (‖s‖ * ‖s + 1‖ / 8) := by
    unfold eulerConstant
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    linarith
  calc
    _ ≤ eulerConstant s * (eulerTail s n - eulerTail s m) := hB
    _ ≤ eulerConstant s * ((n : ℝ) + 1)⁻¹ :=
      mul_le_mul_of_nonneg_left ((sub_le_self _ (htn m)).trans htn') hc
    _ ≤ (‖s‖ * ‖s + 1‖ / 8) * ((n : ℝ) + 1)⁻¹ :=
      mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = _ := (div_eq_mul_inv _ _).symm

private def eulerDomain : Set ℂ := {s | 0 < s.re ∧ s ≠ 1}

private theorem eulerDomain_open : IsOpen eulerDomain :=
  (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne

private theorem eulerDomain_preconnected : IsPreconnected eulerDomain := by
  let R : Set ℂ := {z | 0 < z.re}
  let A : Set ℂ := R ∩ {z | z.re < 1}
  let B : Set ℂ := R ∩ {z | 0 < z.im}
  let C : Set ℂ := R ∩ {z | z.im < 0}
  let D : Set ℂ := {z | 1 < z.re}
  have hR : Convex ℝ R := convex_halfSpace_re_gt 0
  have hA : Convex ℝ A := hR.inter (convex_halfSpace_re_lt 1)
  have hB : Convex ℝ B := hR.inter (convex_halfSpace_im_gt 0)
  have hC : Convex ℝ C := hR.inter (convex_halfSpace_im_lt 0)
  have hD : Convex ℝ D := convex_halfSpace_re_gt 1
  have hAB : IsPreconnected (A ∪ B) := IsPreconnected.union (⟨1/2, 1⟩ : ℂ)
    (by norm_num [A, R]) (by norm_num [B, R]) hA.isPreconnected hB.isPreconnected
  have hABC : IsPreconnected ((A ∪ B) ∪ C) := IsPreconnected.union (⟨1/2, -1⟩ : ℂ)
    (Or.inl (by norm_num [A, R])) (by norm_num [C, R]) hAB hC.isPreconnected
  have hABCD : IsPreconnected (((A ∪ B) ∪ C) ∪ D) := IsPreconnected.union (⟨2, 1⟩ : ℂ)
    (Or.inl (Or.inr (by norm_num [B, R]))) (by norm_num [D, R]) hABC hD.isPreconnected
  have hEq : eulerDomain = ((A ∪ B) ∪ C) ∪ D := by
    ext z
    change (0 < z.re ∧ z ≠ 1) ↔
      (((0 < z.re ∧ z.re < 1) ∨ (0 < z.re ∧ 0 < z.im)) ∨
        (0 < z.re ∧ z.im < 0)) ∨ 1 < z.re
    constructor
    · intro ⟨hp, hz⟩
      rcases lt_trichotomy z.re 1 with hlt | heq | hgt
      · exact Or.inl (Or.inl (Or.inl ⟨hp, hlt⟩))
      · rcases lt_trichotomy z.im 0 with hi | hi | hi
        · exact Or.inl (Or.inr ⟨hp, hi⟩)
        · exact (hz (Complex.ext heq hi)).elim
        · exact Or.inl (Or.inl (Or.inr ⟨hp, hi⟩))
      · exact Or.inr hgt
    · rintro (((⟨hp, hz⟩ | ⟨hp, hz⟩) | ⟨hp, hz⟩) | hz)
      · exact ⟨hp, fun h => by simpa [h] using hz⟩
      · exact ⟨hp, fun h => by simpa [h] using hz⟩
      · exact ⟨hp, fun h => by simpa [h] using hz⟩
      · exact ⟨by linarith, fun h => by simpa [h] using hz⟩
  rw [hEq]
  exact hABCD

private noncomputable def eulerLimit (s : ℂ) : ℂ :=
  limUnder atTop (mo94068_approx s)

private theorem mo94068_reciprocal_small (C ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, C / ((n : ℝ) + 1) < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  refine ⟨N, fun n hn => ?_⟩
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ := (div_lt_iff₀ hε).mp hN
  have h₂ : ε * (N : ℝ) ≤ ε * (n + 1) := by
    exact mul_le_mul_of_nonneg_left (by linarith) hε.le
  apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
  linarith

private theorem mo94068_tendsto_approx (s : ℂ) (hs : s ∈ eulerDomain) :
    Tendsto (mo94068_approx s) atTop (𝓝 (eulerLimit s)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := mo94068_reciprocal_small (‖s‖ * ‖s + 1‖ / 8) ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  exact (mo94068_approx_uniform_bound s hs.1 hs.2 N n hn).trans_lt (hN N le_rfl)

private theorem mo94068_limit_error (s : ℂ) (hs : s ∈ eulerDomain) (n : ℕ) :
    ‖eulerLimit s - mo94068_approx s n‖ ≤ eulerConstant s * eulerTail s n := by
  apply le_of_tendsto ((mo94068_tendsto_approx s hs).sub_const (mo94068_approx s n)).norm
  filter_upwards [eventually_ge_atTop n] with m hm
  refine (mo94068_approx_bound s hs.1 hs.2 n m hm).trans ?_
  have hc : 0 ≤ eulerConstant s := by
    have hpos : 0 < s.re := hs.1
    unfold eulerConstant
    positivity
  have ht : 0 ≤ eulerTail s m := by unfold eulerTail; positivity
  exact mul_le_mul_of_nonneg_left (sub_le_self _ ht) hc

private theorem mo94068_limit_uniform_error (s : ℂ) (hs : s ∈ eulerDomain) (n : ℕ) :
    ‖eulerLimit s - mo94068_approx s n‖ ≤ (‖s‖ * ‖s + 1‖ / 8) / ((n : ℝ) + 1) := by
  apply le_of_tendsto ((mo94068_tendsto_approx s hs).sub_const (mo94068_approx s n)).norm
  filter_upwards [eventually_ge_atTop n] with m hm
  exact mo94068_approx_uniform_bound s hs.1 hs.2 n m hm

private theorem mo94068_approx_differentiable (n : ℕ) :
    DifferentiableOn ℂ (fun s => mo94068_approx s n) eulerDomain := by
  have hp (k : ℕ) : ((k : ℂ) + 1) ≠ 0 := by
    intro h
    have hz := congrArg Complex.re h
    have hh : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    simp at hz
    linarith
  have hf (k : ℕ) : Differentiable ℂ (fun s : ℂ => ((k : ℂ) + 1) ^ (-s)) :=
    differentiable_neg.const_cpow (Or.inl (hp k))
  have hg : Differentiable ℂ (fun s : ℂ => ((n : ℂ) + 1) ^ (1 - s)) :=
    ((differentiable_const (1 : ℂ)).sub differentiable_id).const_cpow (Or.inl (hp n))
  have hsum : Differentiable ℂ (fun s : ℂ =>
      ∑ k ∈ Finset.range n, ((k : ℂ) + 1) ^ (-s)) :=
    Differentiable.fun_sum fun k _ => hf k
  have hdiv : DifferentiableOn ℂ (fun s : ℂ => ((n : ℂ) + 1) ^ (1 - s) / (s - 1))
      eulerDomain := hg.differentiableOn.div (differentiable_id.sub_const _).differentiableOn
        (fun s hs => sub_ne_zero.mpr hs.2)
  exact (hsum.differentiableOn.add hdiv).add ((hf n).div_const 2).differentiableOn

private theorem mo94068_limit_differentiable :
    DifferentiableOn ℂ eulerLimit eulerDomain := by
  have hu : TendstoLocallyUniformlyOn (fun (n : ℕ) s => mo94068_approx s n)
      eulerLimit atTop eulerDomain := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact eulerDomain_open]
    intro K hKU hK
    obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
    let A := max B 0
    have hA : 0 ≤ A := le_max_right _ _
    have hAB (z : ℂ) (hz : z ∈ K) : ‖z‖ ≤ A := (hB z hz).trans (le_max_left _ _)
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := mo94068_reciprocal_small (A * (A+1) / 8) ε hε
    filter_upwards [eventually_ge_atTop N] with n hn z hz
    rw [dist_eq_norm]
    have hn' : ‖z + 1‖ ≤ A + 1 := (norm_add_le z 1).trans
      (by simpa using add_le_add_right (hAB z hz) 1)
    have hnum := mul_le_mul (hAB z hz) hn' (norm_nonneg _) hA
    refine (mo94068_limit_uniform_error z (hKU hz) n).trans_lt ?_
    exact ((div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right hnum (by norm_num)) (by positivity))).trans_lt (hN n hn)
  exact hu.differentiableOn (Eventually.of_forall mo94068_approx_differentiable) eulerDomain_open

private theorem mo94068_cpow_tendsto_zero (c : ℂ) (hc : c.re < 0) :
    Tendsto (fun n : ℕ => ((n : ℂ) + 1) ^ c) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hcast : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b => ?_
    obtain ⟨N, hN⟩ := exists_nat_ge b
    refine ⟨N, fun n hn => hN.trans ?_⟩
    have h : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h := (tendsto_rpow_neg_atTop (neg_pos.mpr hc)).comp hcast
  apply h.congr'
  filter_upwards with n
  change ((n : ℝ) + 1) ^ (-(-c.re)) = ‖((n : ℂ) + 1) ^ c‖
  rw [neg_neg, ← Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : 0 < (n : ℝ) + 1)]
  push_cast
  rfl

private theorem mo94068_limit_eq_zeta_right (s : ℂ) (hs : 1 < s.re) :
    eulerLimit s = riemannZeta s := by
  have hne : s ≠ 1 := fun h => by simpa [h] using hs
  have h₁ := (Complex.summable_one_div_nat_cpow.mpr hs).comp_injective Nat.succ_injective
  have h₂ := h₁.hasSum.tendsto_sum_nat
  have hconv : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, ((k : ℂ) + 1) ^ (-s))
      atTop (𝓝 (riemannZeta s)) := by
    simpa [Nat.succ_eq_add_one, one_div, Complex.cpow_neg, zeta_eq_tsum_one_div_nat_add_one_cpow hs]
      using h₂
  have hrem := (mo94068_cpow_tendsto_zero (1 - s) (by simp [sub_re]; linarith)).div_const (s - 1)
  have hhalf := (mo94068_cpow_tendsto_zero (-s) (by simp [neg_re]; linarith)).div_const 2
  have h' : Tendsto (mo94068_approx s) atTop (𝓝 (riemannZeta s)) := by
    change Tendsto (fun n => mo94068_approx s n) atTop (𝓝 (riemannZeta s))
    simpa only [mo94068_approx, zero_div, add_zero] using (hconv.add hrem).add hhalf
  exact tendsto_nhds_unique (mo94068_tendsto_approx s ⟨by linarith, hne⟩) h'

private theorem mo94068_limit_eq_zeta (s : ℂ) (hs : s ∈ eulerDomain) :
    eulerLimit s = riemannZeta s := by
  have hA := mo94068_limit_differentiable.analyticOnNhd eulerDomain_open
  have hZ : AnalyticOnNhd ℂ riemannZeta eulerDomain :=
    (differentiableOn_riemannZeta.mono (fun _ hz => hz.2)).analyticOnNhd eulerDomain_open
  have h2 : (2 : ℂ) ∈ eulerDomain := by norm_num [eulerDomain]
  refine hA.eqOn_of_preconnected_of_eventuallyEq hZ eulerDomain_preconnected h2 ?_ hs
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
  exact mo94068_limit_eq_zeta_right z hz

private theorem mo94068_zeta_error (s : ℂ) (hpos : 0 < s.re) (h₁ : s ≠ 1) (n : ℕ) :
    ‖riemannZeta s - mo94068_approx s n‖ ≤ eulerConstant s * eulerTail s n := by
  have hs : s ∈ eulerDomain := ⟨hpos, h₁⟩
  simpa only [mo94068_limit_eq_zeta s hs] using mo94068_limit_error s hs n

private theorem mo94068_low_euler (s : ℂ) (hpos : 0 < s.re) (h₁ : s.re < 1) :
    ‖riemannZeta s - (1 / (s - 1) + 1 / 2)‖ ≤ ‖s‖ * ‖s + 1‖ / (8 * (1 + s.re)) := by
  have hs : s ≠ 1 := fun h => by simpa [h] using h₁
  simpa [eulerConstant, eulerTail, mo94068_approx] using mo94068_zeta_error s hpos hs 0

open OMA.S_mo_94068
open Complex Set

private theorem mo94068_rectangle_vertical (f : ℂ → ℂ) (a b t : ℝ)
    (hd : DifferentiableOn ℂ f (uIcc a b ×ℂ uIcc 0 t))
    (hreal : (∫ u in a..b, f (u : ℂ)).im = 0) :
    (∫ v in (0 : ℝ)..t, f ((a : ℂ) + (v : ℂ) * I)).re =
      (∫ v in (0 : ℝ)..t, f ((b : ℂ) + (v : ℂ) * I)).re -
        (∫ u in a..b, f ((u : ℂ) + (t : ℂ) * I)).im := by
  let z : ℂ := a
  let w : ℂ := (b : ℂ) + (t : ℂ) * I
  have hwre : w.re = b := by simp [w, add_re, mul_re]
  have hwim : w.im = t := by simp [w, add_im, mul_im]
  have hd' : DifferentiableOn ℂ f (uIcc z.re w.re ×ℂ uIcc z.im w.im) := by
    simpa [z, hwre, hwim] using hd
  have h := congrArg Complex.im (Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z w hd')
  simp [z, hwre, hwim, smul_eq_mul, sub_im, add_im, mul_im, hreal] at h
  linarith


private def bandPoint (a t : ℝ) : ℂ := (a : ℂ) + (t : ℂ) * I

@[local simp] private theorem bandPoint_re (a t : ℝ) : (bandPoint a t).re = a := by
  simp [bandPoint, add_re, mul_re]

@[local simp] private theorem bandPoint_im (a t : ℝ) : (bandPoint a t).im = t := by
  simp [bandPoint, add_im, mul_im]

private noncomputable def zetaVertical (a t : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..t, (riemannZeta (bandPoint a v)).re

private theorem pole_antiderivative (a b k d : ℝ) (hk : k ≠ 0) :
    (∫ x in a..b, k / (k ^ 2 + (x-d) ^ 2)) =
      Real.arctan ((b-d)/k) - Real.arctan ((a-d)/k) := by
  have hn (x : ℝ) : k ^ 2 + (x - d) ^ 2 ≠ 0 := by positivity
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x _
    have hd := ((hasDerivAt_id x).sub_const d).div_const k
    have h := (Real.hasDerivAt_arctan ((x-d)/k)).comp x hd
    change HasDerivAt (fun y : ℝ => Real.arctan ((y-d)/k))
      (1 / (1 + ((x-d)/k)^2) * (1/k)) x at h
    have he : 1 + ((x-d)/k)^2 ≠ 0 := by positivity
    have heq : 1 / (1 + ((x-d)/k)^2) * (1/k) = k / (k ^ 2 + (x-d)^2) := by
      field_simp [hk, hn x, he] <;> ring
    rwa [heq] at h
  · refine (continuous_const.div (by fun_prop) hn).intervalIntegrable _ _

private theorem bandPoint_ne_one_left {a t : ℝ} (ha : a ≠ 1) : bandPoint a t ≠ 1 := by
  intro h
  apply ha
  simpa using congrArg Complex.re h

private theorem bandPoint_ne_one_high {a t : ℝ} (ht : t ≠ 0) : bandPoint a t ≠ 1 := by
  intro h
  apply ht
  simpa using congrArg Complex.im h

private theorem zetaRegular_real (a : ℝ) : (riemannZeta₀ (a : ℂ)).im = 0 := by
  by_cases ha : a = 1
  · simp [ha]
  have hζ := congrArg Complex.im (riemannZeta_conj (a : ℂ))
  have hstar : (starRingEnd ℂ) (a : ℂ) = (a : ℂ) := by simp
  rw [hstar, conj_im] at hζ
  have hzero : (riemannZeta (a : ℂ)).im = 0 := by linarith
  have hne : (a : ℂ) ≠ 1 := by exact_mod_cast ha
  rw [riemannZeta_eq_inv_sub_add hne, add_im] at hzero
  simpa [inv_im, sub_im] using hzero

private theorem regular_vertical (a t : ℝ) (ha : a ≠ 1) :
    (∫ v in (0 : ℝ)..t, (riemannZeta₀ (bandPoint a v)).re) =
      zetaVertical a t - Real.arctan (t/(a-1)) := by
  let R (v : ℝ) := (riemannZeta₀ (bandPoint a v)).re
  let P (v : ℝ) := (a - 1) / ((a - 1)^2 + (v - 0)^2)
  have hR : Continuous R :=
    Complex.continuous_re.comp (differentiable_riemannZeta₀.continuous.comp (by fun_prop [bandPoint]))
  have hP : Continuous P := continuous_const.div (by fun_prop) (by
    intro v
    have : a - 1 ≠ 0 := sub_ne_zero.mpr ha
    positivity)
  have hsplit (v : ℝ) : (riemannZeta (bandPoint a v)).re = P v + R v := by
    rw [riemannZeta_eq_inv_sub_add (bandPoint_ne_one_left ha), add_re]
    simp [P, R, inv_re, normSq_apply, sub_re, sub_im, pow_two]
  have hJ : zetaVertical a t = ∫ v in (0 : ℝ)..t, P v + R v := by
    unfold zetaVertical
    exact intervalIntegral.integral_congr fun v _ => hsplit v
  have hp := pole_antiderivative 0 t (a-1) 0 (sub_ne_zero.mpr ha)
  change (∫ v in (0 : ℝ)..t, P v) = _ at hp
  simp only [sub_zero, zero_div, Real.arctan_zero] at hp
  rw [hJ, intervalIntegral.integral_add (hP.intervalIntegrable _ _) (hR.intervalIntegrable _ _), hp]
  exact (add_sub_cancel_left _ _).symm

private theorem regular_top (a t : ℝ) (ht : 0 < t) :
    (∫ u in a..(2 : ℝ), (riemannZeta₀ (bandPoint u t)).im) =
      (∫ u in a..(2 : ℝ), (riemannZeta (bandPoint u t)).im) +
      (Real.arctan (1/t) - Real.arctan ((a-1)/t)) := by
  let R (u : ℝ) := (riemannZeta₀ (bandPoint u t)).im
  let P (u : ℝ) := t / (t ^ 2 + (u - 1)^2)
  have hR : Continuous R :=
    Complex.continuous_im.comp (differentiable_riemannZeta₀.continuous.comp (by fun_prop [bandPoint]))
  have hP : Continuous P := continuous_const.div (by fun_prop) (by
    intro u
    positivity)
  have hsplit (u : ℝ) : (riemannZeta (bandPoint u t)).im = R u - P u := by
    rw [riemannZeta_eq_inv_sub_add (bandPoint_ne_one_high ht.ne'), add_im]
    simp [P, R, inv_im, normSq_apply, sub_re, sub_im, pow_two, add_comm]
    ring
  have hJ : (∫ u in a..(2 : ℝ), (riemannZeta (bandPoint u t)).im) =
        ∫ u in a..(2 : ℝ), R u - P u :=
    intervalIntegral.integral_congr fun u _ => hsplit u
  have hp := pole_antiderivative a 2 t 1 ht.ne'
  change (∫ u in a..(2 : ℝ), P u) = _ at hp
  rw [show (2 : ℝ) - 1 = 1 by norm_num] at hp
  change (∫ u in a..(2 : ℝ), R u) = _
  rw [hJ, intervalIntegral.integral_sub (hR.intervalIntegrable _ _) (hP.intervalIntegrable _ _), hp]
  ring

private theorem arctan_reciprocal (x t : ℝ) (hx : 0 < x) (ht : 0 < t) :
    Real.arctan (x/t) + Real.arctan (t/x) = Real.pi / 2 := by
  have hxt : 0 < x / t := div_pos hx ht
  have hr := Real.arctan_inv_of_pos hxt
  rw [inv_div, eq_sub_iff_add_eq'] at hr
  linarith

private theorem zeta_pole_contour (a t : ℝ) (ha : a < 1) (ht : 0 < t) :
    zetaVertical a t = zetaVertical 2 t -
      (∫ u in a..(2 : ℝ), (riemannZeta (bandPoint u t)).im) - Real.pi := by
  have hreal : (∫ u in a..(2 : ℝ), riemannZeta₀ (u : ℂ)).im = 0 := by
    have hcont : Continuous fun u : ℝ => riemannZeta₀ (u : ℂ) :=
      differentiable_riemannZeta₀.continuous.comp Complex.continuous_ofReal
    have h := Complex.imCLM.intervalIntegral_comp_comm (μ := MeasureTheory.volume)
      (hcont.intervalIntegrable a 2)
    change (∫ u in a..(2 : ℝ), (riemannZeta₀ (u : ℂ)).im) =
      (∫ u in a..(2 : ℝ), riemannZeta₀ (u : ℂ)).im at h
    rw [← h]
    simp [zetaRegular_real]
  have hrect := mo94068_rectangle_vertical riemannZeta₀ a 2 t
    differentiable_riemannZeta₀.differentiableOn hreal
  change (∫ v in (0 : ℝ)..t, riemannZeta₀ (bandPoint a v)).re =
    (∫ v in (0 : ℝ)..t, riemannZeta₀ (bandPoint 2 v)).re -
      (∫ u in a..(2 : ℝ), riemannZeta₀ (bandPoint u t)).im at hrect
  have hVi (x : ℝ) : IntervalIntegrable (fun v : ℝ => riemannZeta₀ (bandPoint x v))
      MeasureTheory.volume 0 t :=
    (differentiable_riemannZeta₀.continuous.comp
      (by fun_prop [bandPoint] : Continuous (bandPoint x))).intervalIntegrable _ _
  have hHi : IntervalIntegrable (fun u : ℝ => riemannZeta₀ (bandPoint u t))
      MeasureTheory.volume a 2 :=
    (differentiable_riemannZeta₀.continuous.comp
      (by fun_prop [bandPoint] : Continuous (fun u => bandPoint u t))).intervalIntegrable _ _
  have hVA := Complex.reCLM.intervalIntegral_comp_comm (μ := MeasureTheory.volume) (hVi a)
  have hVB := Complex.reCLM.intervalIntegral_comp_comm (μ := MeasureTheory.volume) (hVi 2)
  have hH := Complex.imCLM.intervalIntegral_comp_comm (μ := MeasureTheory.volume) hHi
  change (∫ v in (0 : ℝ)..t, (riemannZeta₀ (bandPoint a v)).re) =
    (∫ v in (0 : ℝ)..t, riemannZeta₀ (bandPoint a v)).re at hVA
  change (∫ v in (0 : ℝ)..t, (riemannZeta₀ (bandPoint 2 v)).re) =
    (∫ v in (0 : ℝ)..t, riemannZeta₀ (bandPoint 2 v)).re at hVB
  change (∫ u in a..(2 : ℝ), (riemannZeta₀ (bandPoint u t)).im) =
    (∫ u in a..(2 : ℝ), riemannZeta₀ (bandPoint u t)).im at hH
  rw [← hVA, ← hVB, ← hH, regular_vertical a t ha.ne,
    regular_vertical 2 t (by norm_num), regular_top a t ht] at hrect
  rw [show (2 : ℝ) - 1 = 1 by norm_num, div_one] at hrect
  have hneg : a - 1 = -(1 - a) := by ring
  rw [hneg, div_neg, neg_div, Real.arctan_neg, Real.arctan_neg] at hrect
  have hA := arctan_reciprocal (1-a) t (sub_pos.mpr ha) ht
  have hB := arctan_reciprocal 1 t one_pos ht
  rw [div_one] at hB
  linarith

open Filter
open scoped Topology

private theorem log_two_lower : 2 / 3 < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

private theorem log_three_lower : 13 / 12 < Real.log 3 := by
  linarith [Real.log_three_gt_d9]

private theorem log_four_lower : 4 / 3 < Real.log 4 := by
  rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith [log_two_lower]

private noncomputable def zetaCos (n : ℕ) (v : ℝ) : ℝ :=
  (1 / ((n : ℝ) + 1)^2) * Real.cos (v * Real.log ((n : ℝ) + 1))

private theorem zetaCos_eq (n : ℕ) (a t : ℝ) :
    ((((n : ℂ) + 1) ^ (-bandPoint a t)) : ℂ).re =
      ((n : ℝ) + 1)^(-a) * Real.cos (t * Real.log ((n : ℝ) + 1)) := by
  let N := (n : ℝ) + 1
  have hn : 0 < N := by dsimp [N]; positivity
  have hN : (↑N : ℂ) = (n : ℂ) + 1 := by simp [N, Complex.ofReal_add]
  rw [← hN, cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn.ne'),
    ← Complex.ofReal_log hn.le, Complex.exp_re,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, neg_re, neg_im,
    bandPoint_re, bandPoint_im]
  rw [zero_mul, sub_zero, zero_mul, add_zero, Real.rpow_def_of_pos hn]
  rw [show Real.log N * -t = -(t * Real.log N) by ring, Real.cos_neg]

private theorem zetaAtTwo_tsum (t : ℝ) :
    (riemannZeta (bandPoint 2 t)).re = ∑' n : ℕ, zetaCos n t := by
  let s := bandPoint 2 t
  have hs : 1 < s.re := by norm_num [s]
  have h₁ := (Complex.summable_one_div_nat_cpow.mpr hs).comp_injective Nat.succ_injective
  have h₂ : HasSum (fun n : ℕ => ((n : ℂ)+1)^(-s)) (riemannZeta s) := by
    simpa [Function.comp_def, Nat.succ_eq_add_one, one_div, Complex.cpow_neg,
      zeta_eq_tsum_one_div_nat_add_one_cpow hs]
      using h₁.hasSum
  have hr := Complex.reCLM.hasSum h₂
  have hreal (n : ℕ) : (((n : ℂ)+1)^(-s)).re = zetaCos n t := by
    change (((n : ℂ)+1)^(-bandPoint 2 t)).re = _
    rw [zetaCos_eq, zetaCos]
    have hn : 0 ≤ (n : ℝ) + 1 := by positivity
    rw [Real.rpow_neg hn, Real.rpow_two, one_div]
  have hr' : HasSum (fun n : ℕ => zetaCos n t) (riemannZeta s).re := by
    simpa only [Complex.reCLM_apply, Function.comp_def, hreal] using hr
  exact hr'.tsum_eq.symm

private theorem zetaCos_continuous (n : ℕ) : Continuous (zetaCos n) := by
  unfold zetaCos
  fun_prop

private theorem zetaCos_integral_zero (t : ℝ) : (∫ v in (0 : ℝ)..t, zetaCos 0 v) = t := by
  simp [zetaCos]

private theorem zetaCos_integral_tail (t : ℝ) (n : ℕ) (hn : 0 < n) :
    |∫ v in (0 : ℝ)..t, zetaCos n v| ≤
      (1 / ((n : ℝ) + 1)^2) / Real.log ((n : ℝ) + 1) := by
  let N : ℝ := (n : ℝ)+1
  let L : ℝ := Real.log N
  have hN : 1 < N := by dsimp [N]; exact lt_add_of_pos_left _ (Nat.cast_pos.mpr hn)
  have hl : 0 < L := Real.log_pos hN
  have hd (v : ℝ) :
      HasDerivAt (fun x : ℝ => (1/N^2) * Real.sin (x*L) / L) (zetaCos n v) v := by
    have h := ((((Real.hasDerivAt_sin (v*L)).comp v
      ((hasDerivAt_id v).mul_const L)).const_mul (1/N^2))).div_const L
    change HasDerivAt (fun x : ℝ => (1/N^2) * Real.sin (x*L) / L)
      ((1/N^2) * (Real.cos (v*L) * (1*L)) / L) v at h
    have hq : (1/N^2) * (Real.cos (v*L) * (1*L)) / L = zetaCos n v := by
      change _ = (1/N^2) * Real.cos (v*L)
      field_simp [hl.ne', (zero_lt_one.trans hN).ne']
    rwa [hq] at h
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
    ((zetaCos_continuous n).intervalIntegrable 0 t)
  rw [hh]
  simp only [zero_mul, Real.sin_zero, mul_zero, zero_div, sub_zero, abs_div, abs_mul,
    abs_of_pos hl, abs_of_nonneg (by positivity : 0 ≤ 1 / N ^ 2)]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)) hl.le

private theorem zetaCos_summable (t : ℝ) :
    Tendsto (fun n : ℕ => ∫ v in (0 : ℝ)..t, ∑ k ∈ Finset.range n, zetaCos k v)
      atTop (𝓝 (zetaVertical 2 t)) := by
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ)+1)^2) := by
    have h : Summable (fun n : ℕ => 1 / (n : ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by decide)
    simpa [Function.comp_def, Nat.cast_succ] using h.comp_injective Nat.succ_injective
  have hb (n : ℕ) (v : ℝ) : ‖zetaCos n v‖ ≤ 1 / ((n : ℝ)+1)^2 := by
    rw [zetaCos, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hu := tendstoUniformlyOn_tsum_nat (s := uIcc (0 : ℝ) t) hs (fun n x _ => hb n x)
  have hc : ∀ᶠ n : ℕ in atTop,
      ContinuousOn (fun v : ℝ => ∑ k ∈ Finset.range n, zetaCos k v) (uIcc 0 t) :=
    Eventually.of_forall fun n => (continuous_finsetSum _ fun k _ => zetaCos_continuous k).continuousOn
  have hv := hu.tendsto_intervalIntegral_of_continuousOn (μ := MeasureTheory.volume) hc
  change Tendsto _ _ (𝓝 (∫ v in (0 : ℝ)..t, ∑' n : ℕ, zetaCos n v)) at hv
  simpa only [← zetaAtTwo_tsum, zetaVertical] using hv

private theorem zetaCos_finite_lower (t : ℝ) (n : ℕ) :
    t - (3 / 8 + 4 / 39) - 3 / 4 * (1 / 3 - 1 / ((n : ℝ)+3)) ≤
      ∫ v in (0 : ℝ)..t, ∑ k ∈ Finset.range (n+3), zetaCos k v := by
  let A (m : ℕ) := ∫ v in (0 : ℝ)..t, ∑ k ∈ Finset.range m, zetaCos k v
  let T (k : ℕ) := ∫ v in (0 : ℝ)..t, zetaCos k v
  have ha (m : ℕ) : A (m + 1) = A m + T m := by
    unfold A T
    simp only [Finset.sum_range_succ]
    exact intervalIntegral.integral_add
      ((continuous_finsetSum _ fun k _ => zetaCos_continuous k).intervalIntegrable _ _)
      ((zetaCos_continuous _).intervalIntegrable _ _)
  have h0 : A 0 = 0 := by simp [A]
  have ht0 : T 0 = t := zetaCos_integral_zero _
  have ht1 : -(3/8 : ℝ) ≤ T 1 := by
    have h := (abs_le.mp (zetaCos_integral_tail t 1 (by decide))).1
    norm_num at h
    have h' : (1 / 4 : ℝ) / Real.log 2 ≤ 3 / 8 := by
      apply (div_le_iff₀ (by linarith [log_two_lower])).mpr
      linarith [log_two_lower]
    linarith
  have ht2 : -(4/39 : ℝ) ≤ T 2 := by
    have h := (abs_le.mp (zetaCos_integral_tail t 2 (by decide))).1
    norm_num at h
    have h' : (1 / 9 : ℝ) / Real.log 3 ≤ 4 / 39 := by
      apply (div_le_iff₀ (by linarith [log_three_lower])).mpr
      linarith [log_three_lower]
    linarith
  have htail (k : ℕ) (hk : 3 ≤ k) :
      -(3 / 4 : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ)+1)) ≤ T k := by
    have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have hlog : (4 / 3 : ℝ) ≤ Real.log ((k : ℝ)+1) := log_four_lower.le.trans
      (Real.strictMonoOn_log.monotoneOn (by norm_num) (by
        change (0 : ℝ) < (k : ℝ) + 1
        positivity) (by linarith))
    have hbound := (abs_le.mp (zetaCos_integral_tail t k (by omega))).1
    have hfactor : (1 / ((k : ℝ)+1)^2) / Real.log ((k : ℝ)+1) ≤
        (1 / ((k : ℝ)+1)^2) * (3/4) := by
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← one_div (Real.log ((k : ℝ)+1))]
      exact (div_le_iff₀ (by linarith : 0 < Real.log ((k : ℝ)+1))).mpr (by linarith)
    have htel : (1 / ((k : ℝ)+1)^2) ≤ 1 / (k : ℝ) - 1 / ((k : ℝ)+1) := by
      have hkp : (0 : ℝ) < k := by linarith
      have hnp : (0 : ℝ) < (k : ℝ)+1 := by linarith
      field_simp
      nlinarith
    have htel' := mul_le_mul_of_nonneg_right htel (show (0 : ℝ) ≤ 3/4 by norm_num)
    linarith
  change _ ≤ A (n+3)
  induction n with
  | zero =>
    rw [show 0 + 3 = (((0 : ℕ)+1)+1)+1 by decide, ha, ha, ha, h0, ht0]
    push_cast
    norm_num
    linarith
  | succ n ih =>
    rw [show n.succ + 3 = (n+3)+1 by omega, ha]
    have hh := htail (n+3) (by omega)
    push_cast at hh ⊢
    rw [show (n : ℝ) + 1 + 3 = (n : ℝ) + 3 + 1 by ring]
    linarith

private theorem zetaVertical_two_lower (t : ℝ) : t - 3 / 4 ≤ zetaVertical 2 t := by
  apply ge_of_tendsto (zetaCos_summable t)
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 3 k]
  have hb := zetaCos_finite_lower t k
  have hp : (0 : ℝ) ≤ 1 / ((k : ℝ)+3) := by positivity
  linarith

private theorem rpow_neg_continuous (q : ℝ) (hq : 0 < q) :
    Continuous (fun u : ℝ => q ^ (-u)) := by
  simp only [Real.rpow_def_of_pos hq]
  fun_prop

private theorem rpow_neg_integral (q a b : ℝ) (hq : 1 < q) :
    (∫ u in a..b, q ^ (-u)) = (q ^ (-a) - q ^ (-b)) / Real.log q := by
  have hpos : 0 < q := zero_lt_one.trans hq
  have hl := Real.log_pos hq
  have hc := (rpow_neg_continuous q hpos).intervalIntegrable (μ := MeasureTheory.volume) a b
  have hd (u : ℝ) :
      HasDerivAt (fun v : ℝ => -q^(-v) / Real.log q) (q^(-u)) u := by
    have hlin := (hasDerivAt_id u).neg.const_mul (Real.log q)
    have h := (((Real.hasDerivAt_exp (Real.log q * -u)).comp u hlin).neg).div_const
      (Real.log q)
    change HasDerivAt (fun v : ℝ => -Real.exp (Real.log q * -v) / Real.log q)
      (-(Real.exp (Real.log q * -u) * (Real.log q * -1)) / Real.log q) u at h
    have hcoef : -(Real.exp (Real.log q * -u) * (Real.log q * -1)) / Real.log q =
        Real.exp (Real.log q * -u) := by
      field_simp [hl.ne'] <;> ring
    rw [hcoef] at h
    simpa only [Real.rpow_def_of_pos hpos] using h
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) hc
  rw [h]
  ring

private theorem rpow_decay3 (q a : ℝ) (hq : 3 ≤ q) (ha : 0 ≤ a) :
    q ^ (-a) ≤ (3 : ℝ)^(-a) :=
  Real.rpow_le_rpow_of_nonpos (by norm_num) hq (neg_nonpos.mpr ha)

private theorem rpow_two_full : (∫ u in (0 : ℝ)..2, (2 : ℝ)^(-u)) = 3/4 / Real.log 2 := by
  rw [rpow_neg_integral 2 0 2 (by norm_num), neg_zero, Real.rpow_zero,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
  norm_num

private theorem rpow_three_full : (∫ u in (0 : ℝ)..2, (3 : ℝ)^(-u)) = 8/9 / Real.log 3 := by
  rw [rpow_neg_integral 3 0 2 (by norm_num), neg_zero, Real.rpow_zero,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_two]
  norm_num

private theorem rpow_three_left : (∫ u in (0 : ℝ)..1, (3 : ℝ)^(-u)) = 2/3 / Real.log 3 := by
  rw [rpow_neg_integral 3 0 1 (by norm_num), neg_zero, Real.rpow_zero,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_one]
  norm_num

private theorem rpow_three_right : (∫ u in (1 : ℝ)..2, (3 : ℝ)^(-u)) = 2/9 / Real.log 3 := by
  rw [rpow_neg_integral 3 1 2 (by norm_num),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_one, Real.rpow_two]
  norm_num

private theorem decayWeight_integrable (q a b : ℝ) (hq : 0 < q) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun u : ℝ => q ^ (-u) / (1 + u)) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  refine (rpow_neg_continuous q hq).continuousOn.div (by fun_prop) ?_
  intro u hu
  linarith [ha.trans hu.1]

private theorem decay_trunc_mono {f : ℝ → ℝ} (a : ℝ) (ha : 0 ≤ a) (h2 : a ≤ 2)
    (hi : IntervalIntegrable f MeasureTheory.volume 0 2)
    (hn : ∀ u ∈ Icc (0 : ℝ) 2, 0 ≤ f u) :
    (∫ u in a..(2 : ℝ), f u) ≤ ∫ u in (0 : ℝ)..2, f u := by
  have hau : uIcc a (2 : ℝ) ⊆ uIcc 0 2 := by
    rw [uIcc_of_le h2, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    exact Icc_subset_Icc_left ha
  have h0a : uIcc (0 : ℝ) a ⊆ uIcc 0 2 := by
    rw [uIcc_of_le ha, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    exact Icc_subset_Icc_right h2
  have h := intervalIntegral.integral_add_adjacent_intervals (hi.mono_set h0a) (hi.mono_set hau)
  have hnon : 0 ≤ ∫ u in (0 : ℝ)..a, f u :=
    intervalIntegral.integral_nonneg ha fun u hu => hn u (Icc_subset_Icc_right h2 hu)
  linarith

private theorem decay_bound2 (a : ℝ) (ha : 0 ≤ a) (h2 : a ≤ 2) :
    (∫ u in a..(2 : ℝ), (2 : ℝ)^(-u)) ≤ 9/8 := by
  refine (decay_trunc_mono a ha h2
    ((rpow_neg_continuous 2 (by norm_num)).intervalIntegrable _ _)
    (fun u _ => Real.rpow_nonneg (by norm_num) _)).trans ?_
  rw [rpow_two_full]
  apply (div_le_iff₀ (by linarith [log_two_lower])).mpr
  linarith [log_two_lower]

private theorem decay_bound (q a : ℝ) (hq : 3 ≤ q) (ha : 0 ≤ a) (h2 : a ≤ 2) :
    (∫ u in a..(2 : ℝ), q^(-u)) ≤ 32/39 := by
  have hq' : 0 < q := by linarith
  have hc (z : ℝ) (hz : 0 < z) : IntervalIntegrable
      (fun u : ℝ => z^(-u)) MeasureTheory.volume a (2 : ℝ) :=
    (rpow_neg_continuous z hz).intervalIntegrable a 2
  refine (intervalIntegral.integral_mono_on h2 (hc q hq') (hc 3 (by norm_num))
      (fun u hu => rpow_decay3 q u hq (ha.trans hu.1))).trans ?_
  refine (decay_trunc_mono a ha h2
    ((rpow_neg_continuous 3 (by norm_num)).intervalIntegrable _ _)
    (fun u _ => Real.rpow_nonneg (by norm_num) _)).trans ?_
  rw [rpow_three_full]
  apply (div_le_iff₀ (by linarith [log_three_lower])).mpr
  linarith [log_three_lower]

private theorem decay_weighted_bound (q a : ℝ) (hq : 3 ≤ q) (ha : 0 ≤ a) (h2 : a ≤ 2) :
    (∫ u in a..(2 : ℝ), q^(-u)/(1+u)) ≤ 28/39 := by
  have hq' : 0 < q := by linarith
  refine (intervalIntegral.integral_mono_on h2 (decayWeight_integrable q a 2 hq' ha h2)
    (decayWeight_integrable 3 a 2 (by norm_num) ha h2) (fun u hu =>
      div_le_div_of_nonneg_right (rpow_decay3 q u hq (ha.trans hu.1)) (by linarith [ha.trans hu.1]))).trans ?_
  refine (decay_trunc_mono a ha h2
    (decayWeight_integrable 3 0 2 (by norm_num) (by norm_num) (by norm_num))
    (fun u hu => div_nonneg (Real.rpow_nonneg (by norm_num) _) (by linarith [hu.1]))).trans ?_
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (decayWeight_integrable 3 0 1 (by norm_num) (by norm_num) (by norm_num))
    (decayWeight_integrable 3 1 2 (by norm_num) (by norm_num) (by norm_num))]
  have h₁ : ∫ u in (0 : ℝ)..1, (3 : ℝ)^(-u)/(1+u) ≤ ∫ u in (0 : ℝ)..1, (3 : ℝ)^(-u) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      (decayWeight_integrable 3 0 1 (by norm_num) (by norm_num) (by norm_num))
      ((rpow_neg_continuous 3 (by norm_num)).intervalIntegrable _ _) ?_
    intro u hu
    exact div_le_self (Real.rpow_nonneg (by norm_num) _) (by linarith [hu.1])
  have h₂ : ∫ u in (1 : ℝ)..2, (3 : ℝ)^(-u)/(1+u) ≤ ∫ u in (1 : ℝ)..2, (3 : ℝ)^(-u)/2 := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      (decayWeight_integrable 3 1 2 (by norm_num) (by norm_num) (by norm_num))
      (((rpow_neg_continuous 3 (by norm_num)).div_const 2).intervalIntegrable _ _) ?_
    intro u hu
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg (by norm_num) _) (by norm_num) (by linarith [hu.1])
  rw [rpow_three_left] at h₁
  rw [intervalIntegral.integral_div, rpow_three_right] at h₂
  have hb : (7 / 9 : ℝ) / Real.log 3 ≤ 28 / 39 :=
    (div_le_iff₀ (by linarith [log_three_lower])).mpr (by linarith [log_three_lower])
  refine (add_le_add h₁ h₂).trans ?_
  calc
    (2 / 3 : ℝ) / Real.log 3 + (2 / 9) / Real.log 3 / 2 = (7 / 9) / Real.log 3 := by ring
    _ ≤ _ := hb

private theorem band_cpow_norm (q : ℝ) (hq : 0 < q) (u t : ℝ) :
    ‖(q : ℂ)^(-bandPoint u t)‖ = q ^ (-u) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hq, neg_re, bandPoint_re]

private noncomputable def decaySummand (k : ℕ) (u : ℝ) : ℝ :=
  if k = 0 then 0 else ((k : ℝ)+1)^(-u)

private theorem decaySummand_continuous (k : ℕ) : Continuous (decaySummand k) := by
  unfold decaySummand
  split_ifs
  · exact continuous_const
  · exact rpow_neg_continuous _ (by positivity)

private theorem decay_sum_integral (a : ℝ) (ha : 0 ≤ a) (h2 : a ≤ 2) (n : ℕ) (hn : 2 ≤ n) :
    (∫ u in a..(2 : ℝ), ∑ k ∈ Finset.range n, decaySummand k u) ≤ (n : ℝ) - 2 + 9/8 := by
  let A (m : ℕ) := ∫ u in a..(2 : ℝ), ∑ k ∈ Finset.range m, decaySummand k u
  let T (k : ℕ) := ∫ u in a..(2 : ℝ), decaySummand k u
  have hadd (m : ℕ) : A (m+1) = A m + T m := by
    unfold A T
    simp only [Finset.sum_range_succ]
    exact intervalIntegral.integral_add
      ((continuous_finsetSum _ fun k _ => decaySummand_continuous k).intervalIntegrable _ _)
      ((decaySummand_continuous _).intervalIntegrable _ _)
  have h0 : A 0 = 0 := by simp [A]
  have hT0 : T 0 = 0 := by simp [T, decaySummand]
  have hT1 : T 1 ≤ 9/8 := by
    simpa [T, decaySummand, show (1 : ℝ) + 1 = 2 by norm_num] using decay_bound2 a ha h2
  have hT (k : ℕ) (hk : 2 ≤ k) : T k ≤ 1 := by
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hr := decay_bound ((k : ℝ)+1) a (by linarith) ha h2
    simpa [T, decaySummand, show k ≠ 0 by omega] using hr.trans (by norm_num : (32 : ℝ)/39 ≤ 1)
  change A n ≤ _
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show (2 : ℕ) = (0 + 1)+1 by decide, hadd, hadd, h0, hT0]
    norm_num
    exact hT1
  | succ m hm ih =>
    rw [hadd]
    push_cast
    linarith [hT m hm]

private theorem band_norm_product (u t : ℝ) (hu : 0 ≤ u) (h2 : u ≤ 2) :
    ‖bandPoint u t‖ * ‖bandPoint u t + 1‖ ≤ t^2 + 13/2 := by
  have h₀ : ‖bandPoint u t‖ ^ 2 = u^2 + t^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, bandPoint_re, bandPoint_im]
    ring
  have h₁ : ‖bandPoint u t + 1‖ ^ 2 = (u+1)^2 + t^2 := by
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply, add_re, add_im, pow_two]
  nlinarith [sq_nonneg (‖bandPoint u t‖ - ‖bandPoint u t + 1‖),
    mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ 2 + u by linarith)]

private theorem zeta_top_bound (a t : ℝ) (ha : 0 < a) (h2 : a ≤ 2) (ht : 0 < t)
    (n : ℕ) (hn : 2 ≤ n) :
    (∫ u in a..(2 : ℝ), (riemannZeta (bandPoint u t)).im) ≤
      ((n : ℝ) - 2 + 9/8) +
      (((n : ℝ)+1)/t + 1/2) * (32/39) +
      ((t^2 + 13/2)/(8 * ((n : ℝ)+1))) * (28/39) := by
  let N := (n : ℝ) + 1
  have hN3 : 3 ≤ N := by
    have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [N]
    linarith
  have hN : 0 < N := by linarith
  let S (u : ℝ) := ∑ k ∈ Finset.range n, decaySummand k u
  let W (u : ℝ) := N^(-u)
  let V (u : ℝ) := N^(-u)/(1+u)
  let C := N/t + 1/2
  let D := (t^2+13/2)/(8*N)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hS : IntervalIntegrable S MeasureTheory.volume a 2 :=
    (continuous_finsetSum _ fun k _ => decaySummand_continuous k).intervalIntegrable _ _
  have hW : IntervalIntegrable W MeasureTheory.volume a 2 :=
    (rpow_neg_continuous _ hN).intervalIntegrable _ _
  have hV : IntervalIntegrable V MeasureTheory.volume a 2 :=
    decayWeight_integrable _ _ _ hN ha.le h2
  have hζ : Continuous (fun u : ℝ => (riemannZeta (bandPoint u t)).im) := by
    have hc : Continuous (fun u : ℝ => bandPoint u t) := by fun_prop [bandPoint]
    apply continuous_iff_continuousAt.mpr
    intro u
    have hd : ContinuousAt riemannZeta (bandPoint u t) :=
      (differentiableAt_riemannZeta (bandPoint_ne_one_high ht.ne')).continuousAt
    have hdz : ContinuousAt (fun v : ℝ => riemannZeta (bandPoint v t)) u :=
      hd.comp (f := fun v : ℝ => bandPoint v t) (x := u) hc.continuousAt
    exact Complex.continuous_im.continuousAt.comp hdz
  have him (u : ℝ) (hu : u ∈ Icc a 2) :
      (riemannZeta (bandPoint u t)).im ≤ S u + C * W u + D * V u := by
    let z := bandPoint u t
    have hz : z ≠ 1 := bandPoint_ne_one_high ht.ne'
    have hupos : 0 < u := ha.trans_le hu.1
    have hzr : z.re = u := bandPoint_re _ _
    have hzi : z.im = t := bandPoint_im _ _
    have hNcast : ((n : ℂ)+1) = (N : ℂ) := by simp [N, Complex.ofReal_add]
    have hnorm : 0 ≤ N^(-u) := Real.rpow_nonneg hN.le _
    have hzden : t ≤ ‖z-1‖ := by
      simpa [sub_im, hzi, abs_of_pos ht] using Complex.abs_im_le_norm (z - 1)
    have hterm (k : ℕ) : (((k : ℂ)+1) ^ (-z)).im ≤ decaySummand k u := by
      by_cases hk : k = 0
      · simp [hk, decaySummand]
      · have hk' : (0 : ℝ) < (k : ℝ)+1 := by positivity
        have hcast : ((k : ℂ)+1) = (((k : ℝ)+1 : ℝ) : ℂ) := by push_cast; rfl
        refine (Complex.im_le_norm _).trans ?_
        rw [hcast, band_cpow_norm _ hk', decaySummand, if_neg hk]
    have hsum : (∑ k ∈ Finset.range n, ((k : ℂ)+1)^(-z)).im ≤ S u := by
      rw [← Complex.imCLM_apply, map_sum]
      exact Finset.sum_le_sum fun k _ => hterm k
    have hpole : (((n : ℂ)+1)^(1-z)/(z-1)).im ≤ (N/t) * W u := by
      refine (Complex.im_le_norm _).trans ?_
      rw [norm_div, hNcast, norm_cpow_eq_rpow_re_of_pos hN, sub_re, one_re, hzr,
        sub_eq_add_neg, Real.rpow_add hN, Real.rpow_one]
      calc
        _ ≤ N * N ^ (-u) / t :=
          div_le_div_of_nonneg_left (mul_nonneg hN.le hnorm) ht hzden
        _ = _ := by dsimp [W]; ring
    have hh : (((n : ℂ)+1)^(-z)/2).im ≤ 1/2 * W u := by
      refine (Complex.im_le_norm _).trans ?_
      rw [norm_div, hNcast, band_cpow_norm _ hN]
      norm_num [W, div_eq_mul_inv, mul_comm]
    have he := mo94068_zeta_error z (by rwa [hzr]) hz n
    have he' : (riemannZeta z - mo94068_approx z n).im ≤ D * V u := by
      refine (Complex.im_le_norm _).trans (he.trans ?_)
      unfold eulerConstant eulerTail D V
      change ‖z‖ * ‖z+1‖ / (8*(1+z.re)) * N^(-z.re-1) ≤ _
      rw [hzr, sub_eq_add_neg, Real.rpow_add hN, Real.rpow_neg_one]
      have hB := band_norm_product u t hupos.le hu.2
      have hS : 0 ≤ 1 / (8*(1+u)) * (N^(-u)*N⁻¹) := by positivity
      have hb := mul_le_mul_of_nonneg_right hB hS
      calc
        _ = (‖z‖ * ‖z+1‖) * (1 / (8*(1+u)) * (N^(-u)*N⁻¹)) := by ring
        _ ≤ (t^2+13/2) * (1 / (8*(1+u)) * (N^(-u)*N⁻¹)) := hb
        _ = _ := by field_simp [hN.ne', show 1+u ≠ 0 by linarith] <;> ring
    change (riemannZeta z).im ≤ _
    unfold mo94068_approx at he'
    simp only [sub_im, add_im] at he'
    dsimp [C]
    nlinarith only [he', hsum, hpole, hh]
  have hi := intervalIntegral.integral_mono_on h2 (hζ.intervalIntegrable _ _)
    ((hS.add (hW.const_mul C)).add (hV.const_mul D)) him
  rw [intervalIntegral.integral_add (hS.add (hW.const_mul C)) (hV.const_mul D),
    intervalIntegral.integral_add hS (hW.const_mul C), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hi
  refine hi.trans ?_
  exact add_le_add (add_le_add (decay_sum_integral a ha.le h2 n hn)
    (mul_le_mul_of_nonneg_left (decay_bound N a hN3 ha.le h2) hC))
    (mul_le_mul_of_nonneg_left (decay_weighted_bound N a hN3 ha.le h2) hD)

private theorem zetaVertical_pos_large (a t : ℝ) (ha : 0 < a) (ha' : a < 1)
    (ht : 8 < t) : 0 < zetaVertical a t := by
  have ht0 : 0 < t := by linarith
  have ha2 : a ≤ 2 := by linarith
  have hpi : Real.pi < 22/7 := by linarith [Real.pi_lt_d20]
  have h2 := zetaVertical_two_lower t
  rw [zeta_pole_contour a t ha' ht0]
  by_cases ht11 : t ≤ 11
  · have hb := zeta_top_bound a t ha ha2 ht0 2 le_rfl
    norm_num at hb
    have hh : (3 : ℝ)/t ≤ 3/8 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht.le
    have hprod := mul_le_mul_of_nonneg_right hh (show 0 ≤ (32:ℝ)/39 by norm_num)
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.le) (sub_nonneg.mpr ht11)]
  · have ht11' : 11 ≤ t := le_of_lt (lt_of_not_ge ht11)
    let M : ℕ := ⌈t/3⌉₊
    have hmlo : t/3 ≤ (M : ℝ) := Nat.le_ceil _
    have hmhi : (M : ℝ) ≤ t/3+1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ t/3)).le
    have hm3 : 3 ≤ M := by exact_mod_cast (show (3 : ℝ) ≤ (M : ℝ) by linarith)
    let n := M-1
    have hn : 2 ≤ n := by omega
    have hnM : (n : ℝ)+1 = (M : ℝ) := by
      exact_mod_cast (Nat.sub_add_cancel (show 1 ≤ M by omega))
    have hN : 0 < (M : ℝ) := by linarith
    have hh := zeta_top_bound a t ha ha2 ht0 n hn
    rw [hnM] at hh
    have he : (n : ℝ) - 2 = (M : ℝ) - 3 := by linarith
    rw [he] at hh
    have hterm : ((M : ℝ)/t+1/2)*(32/39) ≤ (M : ℝ)/t+1/2 :=
      mul_le_of_le_one_right (by positivity) (by norm_num)
    have hfrac : (M : ℝ) / t ≤ 1/3 + 1/t := by
      calc
        _ ≤ (t/3+1)/t := div_le_div_of_nonneg_right hmhi ht0.le
        _ = _ := by field_simp [ht0.ne'] <;> ring
    have hr : ((t^2+13/2)/(8*(M : ℝ)))*(28/39) ≤ 7/24*t+91/(48*t) := by
      have hb₁ : ((t^2+13/2)/(8*(M : ℝ)))*(28/39)
          ≤ ((t^2+13/2)/(8*(M : ℝ)))*(7/9) :=
        mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      have hb₂ : (t^2+13/2)/(8*(M : ℝ)) ≤ (t^2+13/2)/(8*(t/3)) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        linarith
      calc
        _ ≤ ((t^2+13/2)/(8*(M : ℝ)))*(7/9) := hb₁
        _ ≤ ((t^2+13/2)/(8*(t/3)))*(7/9) :=
          mul_le_mul_of_nonneg_right hb₂ (by norm_num)
        _ = _ := by field_simp [ht0.ne'] <;> ring
    have hinv : (1:ℝ)/t ≤ 1/11 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht11'
    have hlast : (91:ℝ)/(48*t) = 91/48*(1/t) := by ring
    rw [hlast] at hr
    linarith

private theorem band_zeta_conj (x v : ℝ) :
    (riemannZeta (1 - bandPoint x v)).re =
      (riemannZeta (bandPoint (1-x) v)).re := by
  have h : (starRingEnd ℂ) (bandPoint (1-x) v) = 1 - bandPoint x v := by
    apply Complex.ext
    · simp [sub_re]
    · simp [sub_im]
  rw [← h, riemannZeta_conj, conj_re]

private theorem band_average_positive (x t : ℝ) (hx : 0 < x) (hxh : x < 1/2)
    (ht : 8 < t) :
    0 < ∫ u in (0 : ℝ)..1, (riemannZeta (1 - bandPoint x (u*t)) +
      riemannZeta (bandPoint x (u*t))).re := by
  have ht0 : 0 < t := by linarith
  have hx1 : x < 1 := by linarith
  let f (v : ℝ) := (riemannZeta (bandPoint (1-x) v)).re
  let g (v : ℝ) := (riemannZeta (bandPoint x v)).re
  have he : (∫ u in (0 : ℝ)..1, (riemannZeta (1 - bandPoint x (u*t)) +
      riemannZeta (bandPoint x (u*t))).re) =
      ∫ u in (0 : ℝ)..1, (f+g) (u*t) := by
    apply intervalIntegral.integral_congr
    intro u _
    simp [f, g, add_im, add_re, band_zeta_conj]
  have hc (a : ℝ) (ha : a ≠ 1) : Continuous (fun v => (riemannZeta (bandPoint a v)).re) := by
    have hp : Continuous (bandPoint a) := by fun_prop [bandPoint]
    exact continuous_iff_continuousAt.mpr fun v => Complex.continuous_re.continuousAt.comp
      ((differentiableAt_riemannZeta (bandPoint_ne_one_left ha)).continuousAt.comp hp.continuousAt)
  have fI : IntervalIntegrable f MeasureTheory.volume 0 t :=
    (hc (1-x) (by linarith)).intervalIntegrable 0 t
  have gI : IntervalIntegrable g MeasureTheory.volume 0 t :=
    (hc x hx1.ne).intervalIntegrable 0 t
  rw [he, intervalIntegral.integral_comp_mul_right (f+g) ht0.ne', zero_mul, one_mul, smul_eq_mul]
  change 0 < t⁻¹ * (∫ v in (0 : ℝ)..t, f v + g v)
  rw [intervalIntegral.integral_add fI gI]
  change 0 < t⁻¹ * (zetaVertical (1-x) t + zetaVertical x t)
  exact mul_pos (inv_pos.mpr ht0)
    (add_pos (zetaVertical_pos_large _ _ (by linarith) (by linarith) ht)
      (zetaVertical_pos_large _ _ hx hx1 ht))

private theorem mo94068_segment_in_strip (s : ℂ) (hs : 0 < s.re ∧ s.re < 1)
    (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < (s + (u : ℂ) * (1 - 2 * s)).re ∧
      (s + (u : ℂ) * (1 - 2 * s)).re < 1 := by
  have he : (s + (u : ℂ) * (1 - 2 * s)).re =
      (1 - u) * s.re + u * (1 - s.re) := by
    simp [add_re, sub_re, mul_re]
    ring
  rw [he]
  have h₁ := mul_nonneg (sub_nonneg.mpr hu.2) (le_of_lt hs.1)
  have h₂ := mul_nonneg hu.1 (sub_nonneg.mpr (le_of_lt hs.2))
  have h₃ : (1 - u) * s.re + u * (1 - s.re) +
      ((1 - u) * (1 - s.re) + u * s.re) = 1 := by ring
  have hp (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 0 < (1 - u) * x + u * y := by
    rcases eq_or_lt_of_le hu.1 with h | h
    · simp [← h, hx]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu.2) hx.le) (mul_pos h hy)
  exact ⟨hp _ _ hs.1 (sub_pos.mpr hs.2), by linarith [hp _ _ (sub_pos.mpr hs.2) hs.1]⟩

private theorem mo94068_average_eq_zero {s : ℂ} (hs : s.re ≠ 1 / 2)
    (hz : criticalStripIntegral s = 0) :
    (∫ u in (0 : ℝ)..1, riemannZeta (s + (u : ℂ) * (1 - 2 * s))) = 0 := by
  unfold criticalStripIntegral at hz
  rw [intervalIntegral.integral_const_mul] at hz
  apply (mul_eq_zero.mp hz).resolve_left
  intro h
  apply hs
  have hr := congrArg Complex.re h
  simp [sub_re, mul_re] at hr
  linarith

private theorem mo94068_continuous_zeta_left :
    ContinuousOn riemannZeta {z : ℂ | z.re < 1} := by
  intro z hz
  have hn : z ≠ 1 := by
    intro he
    subst z
    change (1 : ℂ).re < 1 at hz
    norm_num at hz
  exact (differentiableAt_riemannZeta hn).continuousAt.continuousWithinAt

private theorem mo94068_antisymm (s : ℂ) :
    criticalStripIntegral (1 - s) = -criticalStripIntegral s := by
  unfold criticalStripIntegral
  have he : (∫ u in (0 : ℝ)..1,
      (1 - 2 * (1 - s)) * riemannZeta (1 - s + (u : ℂ) * (1 - 2 * (1 - s)))) =
      (∫ u in (0 : ℝ)..1,
      -((1 - 2 * s) * riemannZeta (s + ((1 - u : ℝ) : ℂ) * (1 - 2 * s)))) := by
    apply intervalIntegral.integral_congr
    intro u _
    push_cast
    have h₁ : 1 - s + (u : ℂ) * (1 - 2 * (1 - s)) =
        s + (1 - (u : ℂ)) * (1 - 2 * s) := by ring
    rw [h₁]
    ring
  rw [he, intervalIntegral.integral_neg]
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
    (fun u : ℝ => (1 - 2 * s) * riemannZeta (s + (u : ℂ) * (1 - 2 * s))) 1
  simpa only [sub_self, sub_zero] using congrArg Neg.neg h

private theorem mo94068_average_continuous (s : ℂ) (hs : 0 < s.re ∧ s.re < 1) :
    ContinuousOn (fun u : ℝ => riemannZeta (s + (u : ℂ) * (1 - 2 * s)))
      (Icc (0 : ℝ) 1) := by
  apply mo94068_continuous_zeta_left.comp (by fun_prop)
  intro u hu
  exact (mo94068_segment_in_strip s hs u hu).2

private theorem mo94068_line_FTC {P f : ℂ → ℂ} {U : Set ℂ} {a b : ℝ}
    (z d : ℂ) (hc : ContinuousOn f U)
    (hP : ∀ w ∈ U, HasDerivAt P (f w) w)
    (hU : ∀ u ∈ uIcc a b, z + (u : ℂ) * d ∈ U) :
    (∫ u in a..b, d * f (z + (u : ℂ) * d)) =
      P (z + (b : ℂ) * d) - P (z + (a : ℂ) * d) := by
  have hcf := hc.comp (f := fun u : ℝ => z + (u : ℂ) * d) (by fun_prop) hU
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (continuousOn_const.mul hcf).intervalIntegrable
  intro u hu
  have hd : HasDerivAt (fun v : ℂ => z + v * d) d (u : ℂ) := by
    simpa [id] using ((hasDerivAt_id (u : ℂ)).mul_const d).const_add z
  simpa [Function.comp_def, mul_comm] using
    (((hP _ (hU u hu)).comp (u : ℂ) hd).comp_ofReal)

private theorem mo94068_conj_integral
    (s : ℂ) (hs : 0 < s.re ∧ s.re < 1) :
    criticalStripIntegral (star s) = star (criticalStripIntegral s) := by
  unfold criticalStripIntegral
  have hcont : ContinuousOn
      (fun u : ℝ => (1 - 2 * s) * riemannZeta (s + (u : ℂ) * (1 - 2 * s)))
      (Icc (0 : ℝ) 1) := continuousOn_const.mul (mo94068_average_continuous s hs)
  rw [← uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hcont
  have h := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
    (μ := MeasureTheory.volume) hcont.intervalIntegrable
  change (∫ u in (0 : ℝ)..1, star ((1 - 2 * s) * riemannZeta (s + (u : ℂ) * (1 - 2 * s)))) =
    star (∫ u in (0 : ℝ)..1, (1 - 2 * s) * riemannZeta (s + (u : ℂ) * (1 - 2 * s))) at h
  rw [← h]
  apply intervalIntegral.integral_congr
  intro u _
  change _ = (starRingEnd ℂ) ((1 - 2 * s) *
    riemannZeta (s + (u : ℂ) * (1 - 2 * s)))
  rw [map_mul, ← riemannZeta_conj]
  have htwo : (starRingEnd ℂ) (2 : ℂ) = 2 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num]
    simp only [map_add, map_one]
  have h₁ : (starRingEnd ℂ) (1 - 2 * s) = 1 - 2 * star s := by
    change (starRingEnd ℂ) (1 - 2 * s) = 1 - 2 * (starRingEnd ℂ) s
    simp [htwo]
  have h₂ : (starRingEnd ℂ) (s + (u : ℂ) * (1 - 2 * s)) =
      star s + (u : ℂ) * (1 - 2 * star s) := by
    rw [map_add, map_mul, h₁]
    simp
  rw [h₁, h₂]

private theorem mo94068_ball (s : ℂ) (hs : 0 < s.re ∧ s.re < 1) :
    ∃ c : ℂ, ∃ R : ℝ, s ∈ Metric.ball c R ∧ 1 - s ∈ Metric.ball c R ∧
      Metric.ball c R ⊆ {w : ℂ | w.re < 1} := by
  let δ : ℝ := min s.re (1 - s.re)
  have hδ : 0 < δ := lt_min hs.1 (sub_pos.mpr hs.2)
  have hδ₁ : δ ≤ s.re := min_le_left _ _
  have hδ₂ : δ ≤ 1 - s.re := min_le_right _ _
  let M := (s.im ^ 2 + 1) / δ
  have hM : 0 < M := div_pos (by positivity) hδ
  have he : M * δ = s.im ^ 2 + 1 := div_mul_cancel₀ _ hδ.ne'
  have hm (w : ℂ) (hw₀ : 0 ≤ w.re) (hw₁ : w.re ≤ 1 - δ)
      (hwi : w.im ^ 2 = s.im ^ 2) : w ∈ Metric.ball (-(M : ℂ)) (M + 1) := by
    rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add]
    by_contra! h
    have hh := pow_le_pow_left₀ (show 0 ≤ M + 1 by linarith) h 2
    rw [Complex.sq_norm, Complex.normSq_apply] at hh
    simp only [add_re, add_im, ofReal_re, ofReal_im, add_zero] at hh
    have hh' := mul_nonneg (show 0 ≤ 1 - w.re - δ by linarith)
      (show 0 ≤ 2 * M + 1 + w.re by linarith)
    nlinarith
  refine ⟨-(M : ℂ), M + 1, ?_, ?_, ?_⟩
  · exact hm s hs.1.le (by linarith) rfl
  · refine hm (1 - s) ?_ ?_ ?_
    · simpa only [sub_re, one_re] using (sub_nonneg.mpr hs.2.le)
    · simpa only [sub_re, one_re] using (sub_le_sub_left hδ₁ 1)
    · simp
  · intro w hw
    rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] at hw
    have h := (Complex.re_le_norm (w + (M : ℂ))).trans_lt hw
    simp only [add_re, ofReal_re] at h
    exact (show w.re < 1 by linarith)

private theorem mo94068_hasDerivAt_integral (s : ℂ) (hs : 0 < s.re ∧ s.re < 1) :
    HasDerivAt criticalStripIntegral (-(riemannZeta (1 - s) + riemannZeta s)) s := by
  obtain ⟨c, R, hsc, hs'c, hsub⟩ := mo94068_ball s hs
  have hd : DifferentiableOn ℂ riemannZeta (Metric.ball c R) := by
    intro w hw
    have hn : w ≠ 1 := by
      intro h
      subst w
      have hh := hsub hw
      change (1 : ℂ).re < 1 at hh
      norm_num at hh
    exact (differentiableAt_riemannZeta hn).differentiableWithinAt
  obtain ⟨P, hP⟩ := hd.isExactOn_ball
  have hP' (z : ℂ) (hz : z ∈ Metric.ball c R) :
      HasDerivAt P (riemannZeta z) z := by
    exact hP z hz
  have heq (w : ℂ) (hw : w ∈ Metric.ball c R) (hw' : 1 - w ∈ Metric.ball c R) :
      criticalStripIntegral w = P (1 - w) - P w := by
    unfold criticalStripIntegral
    have hU (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) 1) :
        w + (u : ℂ) * (1 - 2 * w) ∈ Metric.ball c R := by
      rw [uIcc_of_le zero_le_one] at hu
      have hc := (convex_ball c R) hw hw' (sub_nonneg.mpr hu.2) hu.1
        (show 1 - u + u = 1 by ring)
      convert hc using 1
      simp [Algebra.smul_def]
      ring
    have h := mo94068_line_FTC w (1 - 2 * w)
      (mo94068_continuous_zeta_left.mono hsub) hP' hU
    have hr : w + (1 - 2 * w) = 1 - w := by ring
    simpa only [ofReal_zero, ofReal_one, zero_mul, one_mul, add_zero, hr] using h
  have h₁ : ∀ᶠ w in nhds s, w ∈ Metric.ball c R := Metric.isOpen_ball.mem_nhds hsc
  have h₂ : ∀ᶠ w in nhds s, 1 - w ∈ Metric.ball c R := by
    apply (continuous_const.sub continuous_id).continuousAt
    exact Metric.isOpen_ball.mem_nhds hs'c
  have he : (fun w : ℂ => P (1 - w) - P w) =ᶠ[nhds s] criticalStripIntegral := by
    filter_upwards [h₁, h₂] with w hw hw'
    exact (heq w hw hw').symm
  have hlin : HasDerivAt (fun w : ℂ => 1 - w) (-1) s := by
    simpa [Pi.sub_def, id] using (hasDerivAt_const s (1 : ℂ)).sub (hasDerivAt_id s)
  have hD : HasDerivAt (fun w : ℂ => P (1 - w) - P w)
      (-(riemannZeta (1 - s) + riemannZeta s)) s := by
    have h := ((hP' _ hs'c).comp s hlin).sub (hP' _ hsc)
    change HasDerivAt (fun w : ℂ => P (1 - w) - P w)
      (riemannZeta (1 - s) * (-1) - riemannZeta s) s at h
    convert h using 1
    ring
  exact hD.congr_of_eventuallyEq he.symm

private noncomputable def mo94068_point (x t : ℝ) : ℂ := (x : ℂ) + (t : ℂ) * I

@[local simp] private theorem mo94068_point_re (x t : ℝ) :
    (mo94068_point x t).re = x := by simp [mo94068_point, add_re, mul_re]

@[local simp] private theorem mo94068_point_im (x t : ℝ) :
    (mo94068_point x t).im = t := by simp [mo94068_point, add_im, mul_im]

private theorem mo94068_point_eta (s : ℂ) : mo94068_point s.re s.im = s := by
  apply Complex.ext <;> simp

private theorem mo94068_re_at_midpoint
 (t : ℝ) :
    (criticalStripIntegral (mo94068_point (1 / 2) t)).re = 0 := by
  let s := mo94068_point (1 / 2) t
  have hs : 0 < s.re ∧ s.re < 1 := by norm_num [s, mo94068_point, add_re, mul_re]
  have he : 1 - s = star s := by
    apply Complex.ext
    · norm_num [sub_re, s]
    · simp [sub_im]
  have h := mo94068_antisymm s
  rw [he, mo94068_conj_integral s hs] at h
  have hr := congrArg Complex.re h
  simp at hr
  change (criticalStripIntegral s).re = 0
  linarith

private theorem mo94068_im_at_real

    (x : ℝ) (hx : 0 < x ∧ x < 1) :
    (criticalStripIntegral (mo94068_point x 0)).im = 0 := by
  let s := mo94068_point x 0
  have hs : 0 < s.re ∧ s.re < 1 := by simpa [s] using hx
  have he : star s = s := by apply Complex.ext <;> simp [s]
  have h := mo94068_conj_integral s hs
  rw [he] at h
  have hi := congrArg Complex.im h
  simp at hi
  change (criticalStripIntegral s).im = 0
  linarith

private theorem mo94068_horizontal_re
    (hd : ∀ s : ℂ, 0 < s.re ∧ s.re < 1 →
      HasDerivAt criticalStripIntegral (-(riemannZeta (1 - s) + riemannZeta s)) s)
    (x t : ℝ) (hx : 0 < x) (hxh : x < 1 / 2)
    (hpos : ∀ r ∈ Icc x (1 / 2),
      0 < (riemannZeta (1 - mo94068_point r t) + riemannZeta (mo94068_point r t)).re) :
    (criticalStripIntegral (mo94068_point (1 / 2) t)).re <
      (criticalStripIntegral (mo94068_point x t)).re := by
  let g : ℝ → ℝ := fun r => -(criticalStripIntegral (mo94068_point r t)).re
  have hg (r : ℝ) (hr : r ∈ Icc x (1 / 2)) :
      HasDerivAt g
        (riemannZeta (1 - mo94068_point r t) + riemannZeta (mo94068_point r t)).re r := by
    have hr' : 0 < r ∧ r < 1 := ⟨hx.trans_le hr.1, by linarith [hr.2]⟩
    have hlin : HasDerivAt (fun z : ℂ => z + (t : ℂ) * I) 1 (r : ℂ) := by
      simpa [id] using (hasDerivAt_id (r : ℂ)).add_const ((t : ℂ) * I)
    have h := ((hd _ (by simpa using hr')).comp (r : ℂ) hlin).comp_ofReal
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r h
    have hn := hre.neg
    change HasDerivAt g (-(Complex.reCLM (-(riemannZeta (1 - mo94068_point r t) +
      riemannZeta (mo94068_point r t)) * 1))) r at hn
    simpa only [mul_one, Complex.reCLM_apply, Complex.neg_re, neg_neg] using hn
  have hm : StrictMonoOn g (Icc x (1 / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun r hr => (hg r hr).continuousAt.continuousWithinAt
    · intro r hr
      have hr' := interior_subset hr
      rw [(hg r hr').deriv]
      exact hpos r hr'
  have h := hm (left_mem_Icc.mpr hxh.le) (right_mem_Icc.mpr hxh.le) hxh
  exact neg_lt_neg_iff.mp h

private noncomputable def mo94068_pole (a v : ℝ) : ℝ := a / (a ^ 2 + v ^ 2)

private theorem mo94068_pole_continuous {a : ℝ} (ha : 0 < a) (t : ℝ) :
    Continuous (fun u : ℝ => mo94068_pole a (u * t)) := by
  unfold mo94068_pole
  apply continuous_const.div (by fun_prop)
  intro u
  positivity

private theorem mo94068_pole_integral {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (∫ u in (0 : ℝ)..1, mo94068_pole a (u * t)) = Real.arctan (t / a) / t := by
  have hd (u : ℝ) : HasDerivAt (fun v => Real.arctan (v * (t / a)) / t)
      (mo94068_pole a (u * t)) u := by
    have hh := ((Real.hasDerivAt_arctan (u * (t / a))).comp u
      ((hasDerivAt_id u).mul_const (t / a))).div_const t
    change HasDerivAt (fun v => Real.arctan (v * (t / a)) / t)
      (1 / (1 + (u * (t / a)) ^ 2) * (1 * (t / a)) / t) u at hh
    have hh' : 1 / (1 + (u * (t / a)) ^ 2) * (1 * (t / a)) / t =
        mo94068_pole a (u * t) := by
      unfold mo94068_pole
      have hn : a ^ 2 + (u * t) ^ 2 ≠ 0 := by positivity
      have hn' : 1 + (u * (t / a)) ^ 2 ≠ 0 := by positivity
      field_simp [ha.ne', ht.ne', hn, hn']
    rwa [hh'] at hh
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hd u) ((mo94068_pole_continuous ha t).intervalIntegrable (0 : ℝ) 1)

private theorem mo94068_arctan_le {a : ℝ} (ha : 0 ≤ a) : Real.arctan a ≤ a := by
  let f : ℝ → ℝ := fun x => x - Real.arctan x
  have hd (x : ℝ) : HasDerivAt f (1 - 1 / (1 + x ^ 2)) x :=
    (hasDerivAt_id x).sub (Real.hasDerivAt_arctan x)
  have h : MonotoneOn f (Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact (continuous_id.sub Real.continuous_arctan).continuousOn
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hd x).deriv, sub_nonneg]
      apply (div_le_iff₀ (by positivity : 0 < 1 + x ^ 2)).mpr
      nlinarith
  have hh := h (mem_Ici.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr ha) ha
  simpa [f, sub_nonneg] using hh

private theorem mo94068_pole_mass (x t : ℝ) (hx : 0 < x ∧ x < 1)
    (ht : 0 ≤ t ∧ t ≤ 5 / 4) :
    5 / 3 < (∫ u in (0 : ℝ)..1, mo94068_pole x (u * t)) +
       ∫ u in (0 : ℝ)..1, mo94068_pole (1 - x) (u * t) := by
  have hmono (a : ℝ) (ha : 0 < a) :
      (∫ u in (0 : ℝ)..1, mo94068_pole a (u * (5 / 4))) ≤
        ∫ u in (0 : ℝ)..1, mo94068_pole a (u * t) := by
    apply intervalIntegral.integral_mono_on zero_le_one
      ((mo94068_pole_continuous ha (5 / 4)).intervalIntegrable (0 : ℝ) 1)
      ((mo94068_pole_continuous ha t).intervalIntegrable (0 : ℝ) 1)
    intro u hu
    have hm : 0 ≤ u * t := mul_nonneg hu.1 ht.1
    have hm' : u * t ≤ u * (5 / 4) := mul_le_mul_of_nonneg_left ht.2 hu.1
    unfold mo94068_pole
    exact div_le_div_of_nonneg_left ha.le (by positivity)
      (by linarith [pow_le_pow_left₀ hm hm' 2])
  have hy : 0 < 1 - x := sub_pos.mpr hx.2
  have h₁ := hmono x hx.1
  have h₂ := hmono (1 - x) hy
  rw [mo94068_pole_integral hx.1 (by norm_num : (0 : ℝ) < 5 / 4)] at h₁
  rw [mo94068_pole_integral hy (by norm_num : (0 : ℝ) < 5 / 4)] at h₂
  have harctan (a : ℝ) (ha : 0 < a) : Real.pi / 2 - a / (5 / 4) ≤
      Real.arctan ((5 / 4) / a) := by
    have hpos : 0 < a / (5 / 4) := by positivity
    have he : (a / (5 / 4 : ℝ))⁻¹ = (5 / 4) / a := by
      field_simp
    rw [← he, Real.arctan_inv_of_pos hpos]
    linarith [mo94068_arctan_le hpos.le]
  linarith [harctan x hx.1, harctan (1-x) hy, Real.pi_gt_three]

private theorem mo94068_zeta_vertical_average_negative
    (hlow : ∀ z : ℂ, 0 < z.re → z.re < 1 → |z.im| ≤ 5 / 4 →
        (riemannZeta z).re ≤ 5 / 6 - mo94068_pole (1 - z.re) z.im)
    (x t : ℝ) (hx : 0 < x ∧ x < 1) (ht : 0 ≤ t ∧ t ≤ 5 / 4) :
    (∫ u in (0 : ℝ)..1, (riemannZeta (1 - mo94068_point x (u * t)) +
      riemannZeta (mo94068_point x (u * t))).re) < 0 := by
  let f : ℝ → ℝ := fun u => (riemannZeta (1 - mo94068_point x (u * t)) +
    riemannZeta (mo94068_point x (u * t))).re
  let g : ℝ → ℝ := fun u => 5 / 3 -
    (mo94068_pole x (u * t) + mo94068_pole (1 - x) (u * t))
  have he (u : ℝ) : (1 - mo94068_point x (u * t)).re = 1 - x := by simp [sub_re]
  have hi (u : ℝ) : (1 - mo94068_point x (u * t)).im = -(u * t) := by simp [sub_im]
  have hf₁ := mo94068_continuous_zeta_left.comp (s := Icc (0 : ℝ) 1)
    (f := fun u : ℝ => 1 - mo94068_point x (u * t)) (by unfold mo94068_point; fun_prop)
    (fun u _ => show (1 - mo94068_point x (u * t)).re < 1 by rw [he]; linarith [hx.1])
  have hf₂ := mo94068_continuous_zeta_left.comp (s := Icc (0 : ℝ) 1)
    (f := fun u : ℝ => mo94068_point x (u * t)) (by unfold mo94068_point; fun_prop)
    (fun u _ => show (mo94068_point x (u * t)).re < 1 by simpa using hx.2)
  have hf : ContinuousOn f (Icc (0 : ℝ) 1) :=
    Complex.continuous_re.comp_continuousOn (hf₁.add hf₂)
  have hga := mo94068_pole_continuous hx.1 t
  have hgb := mo94068_pole_continuous (sub_pos.mpr hx.2) t
  have hg : Continuous g := continuous_const.sub (hga.add hgb)
  have hfg : (∫ u in (0 : ℝ)..1, f u) ≤ ∫ u in (0 : ℝ)..1, g u := by
    apply intervalIntegral.integral_mono_on zero_le_one
    · rw [← uIcc_of_le zero_le_one] at hf
      exact hf.intervalIntegrable
    · exact hg.intervalIntegrable _ _
    · intro u hu
      have h_ut : |u * t| ≤ 5 / 4 := by
        rw [abs_of_nonneg (mul_nonneg hu.1 ht.1)]
        exact (mul_le_of_le_one_left ht.1 hu.2).trans ht.2
      have h₁ := hlow (mo94068_point x (u * t)) (by simpa using hx.1)
        (by simpa using hx.2) (by simpa using h_ut)
      have h₂ := hlow (1 - mo94068_point x (u * t)) (by rw [he]; linarith [hx.2])
        (by rw [he]; linarith [hx.1]) (by simpa [hi] using h_ut)
      simp only [mo94068_point_re, mo94068_point_im] at h₁
      simp only [he, hi, sub_sub_cancel, mo94068_pole, neg_sq] at h₂
      dsimp only [f, g]
      rw [add_re]
      simp only [mo94068_pole] at h₁ ⊢
      linarith [h₁, h₂]
  have hg' : (∫ u in (0 : ℝ)..1, g u) = 5 / 3 -
      ((∫ u in (0 : ℝ)..1, mo94068_pole x (u * t)) +
        ∫ u in (0 : ℝ)..1, mo94068_pole (1-x) (u * t)) := by
    unfold g
    have hadd := intervalIntegral.integral_add
      (hga.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) 1)
      (hgb.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) 1)
    change (∫ u in (0 : ℝ)..1, mo94068_pole x (u * t) + mo94068_pole (1 - x) (u * t)) =
      (∫ u in (0 : ℝ)..1, mo94068_pole x (u * t)) +
        ∫ u in (0 : ℝ)..1, mo94068_pole (1 - x) (u * t) at hadd
    have hsub := intervalIntegral.integral_sub
      (f := fun _ : ℝ => (5 / 3 : ℝ))
      intervalIntegrable_const
      ((hga.add hgb).intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) 1)
    change (∫ u in (0 : ℝ)..1, 5 / 3 -
        (mo94068_pole x (u * t) + mo94068_pole (1 - x) (u * t))) =
      (∫ _ in (0 : ℝ)..1, (5 / 3 : ℝ)) -
        (∫ u in (0 : ℝ)..1, mo94068_pole x (u * t) + mo94068_pole (1 - x) (u * t)) at hsub
    rw [hsub, hadd]
    norm_num
  rw [hg'] at hfg
  exact hfg.trans_lt (sub_neg.mpr (mo94068_pole_mass x t hx ht))

private theorem mo94068_vertical_im (x t : ℝ) (hx : 0 < x ∧ x < 1) :
    (criticalStripIntegral (mo94068_point x t)).im =
      -t * ∫ u in (0 : ℝ)..1, (riemannZeta (1 - mo94068_point x (u * t)) +
        riemannZeta (mo94068_point x (u * t))).re := by
  let z : ℝ → ℂ := fun u => mo94068_point x (u * t)
  let q : ℝ → ℂ := fun u => riemannZeta (1 - z u) + riemannZeta (z u)
  have hz : Continuous z := by dsimp [z, mo94068_point]; fun_prop
  have hzre (u : ℝ) : (z u).re = x := mo94068_point_re _ _
  have hq : Continuous q := by
    apply Continuous.add
    · apply ContinuousOn.comp_continuous mo94068_continuous_zeta_left (continuous_const.sub hz)
      intro u
      change (1 - z u).re < 1
      simp only [sub_re, one_re, hzre]
      linarith [hx.1]
    · apply ContinuousOn.comp_continuous mo94068_continuous_zeta_left hz
      intro u
      change (z u).re < 1
      simpa only [hzre] using hx.2
  have hd (u : ℝ) :
      HasDerivAt (fun v => (criticalStripIntegral (z v)).im) (-t * (q u).re) u := by
    have hu : 0 < (z u).re ∧ (z u).re < 1 := by rw [hzre]; exact hx
    have hlin : HasDerivAt (fun v : ℂ => (x : ℂ) + v * ((t : ℂ) * I))
        ((t : ℂ) * I) (u : ℂ) := by
      simpa [id] using ((hasDerivAt_id (u : ℂ)).mul_const ((t : ℂ) * I)).const_add (x : ℂ)
    have h : HasDerivAt (fun v : ℝ => criticalStripIntegral (z v))
        (-(q u) * ((t : ℂ) * I)) u := by
      have he : z u = (x : ℂ) + (u : ℂ) * ((t : ℂ) * I) := by
        simp [z, mo94068_point, ofReal_mul, mul_assoc]
      have hF := mo94068_hasDerivAt_integral (z u) hu
      rw [he] at hF
      have hh := ((hF.comp (u : ℂ) hlin).comp_ofReal)
      simpa [z, q, mo94068_point, ofReal_mul, mul_assoc, Function.comp_def] using hh
    have hh := Complex.imCLM.hasFDerivAt.comp_hasDerivAt u h
    simpa [Function.comp_def, mul_im, mul_re, mul_comm] using hh
  have hc : Continuous (fun u => -t * (q u).re) :=
    continuous_const.mul (Complex.continuous_re.comp hq)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (hc.intervalIntegrable (0 : ℝ) 1)
  rw [intervalIntegral.integral_const_mul] at h
  simpa [z, q, mo94068_im_at_real x hx] using h.symm

private theorem mo94068_no_real_zero
    (hlow : ∀ z : ℂ, 0 < z.re → z.re < 1 → |z.im| ≤ 5 / 4 →
        (riemannZeta z).re ≤ 5 / 6 - mo94068_pole (1 - z.re) z.im)
    (x : ℝ) (hx : 0 < x) (hxh : x < 1 / 2) :
    criticalStripIntegral (mo94068_point x 0) ≠ 0 := by
  intro hz
  let s := mo94068_point x 0
  have hs : 0 < s.re ∧ s.re < 1 := by simpa [s] using And.intro hx (show x < 1 by linarith)
  have hn : s.re ≠ 1 / 2 := by simpa [s] using hxh.ne
  have ha := mo94068_average_eq_zero hn hz
  let f : ℝ → ℂ := fun u => riemannZeta (s + (u : ℂ) * (1 - 2 * s))
  have hc : ContinuousOn f (Icc (0 : ℝ) 1) := mo94068_average_continuous s hs
  have hneg (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : 0 < -(f u).re := by
    let w := s + (u : ℂ) * (1 - 2 * s)
    have hw : 0 < w.re ∧ w.re < 1 := mo94068_segment_in_strip s hs u hu
    have hwi : w.im = 0 := by simp [w, s, add_im, sub_im, mul_im]
    have h := hlow w hw.1 hw.2 (by rw [hwi, abs_zero]; norm_num)
    have ha' : 0 < 1 - w.re := sub_pos.mpr hw.2
    have hp : 1 < mo94068_pole (1 - w.re) w.im := by
      unfold mo94068_pole
      rw [hwi]
      simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
      apply (lt_div_iff₀ (by positivity)).mpr
      nlinarith [mul_pos (sub_pos.mpr hw.2) hw.1]
    change 0 < -(riemannZeta w).re
    linarith
  have hpos := intervalIntegral.integral_pos (show (0 : ℝ) < 1 by norm_num)
    (Complex.continuous_re.comp_continuousOn hc).neg
    (fun u hu => (hneg u ⟨hu.1.le, hu.2⟩).le) ⟨0, left_mem_Icc.mpr zero_le_one,
      hneg 0 (left_mem_Icc.mpr zero_le_one)⟩
  rw [← uIcc_of_le zero_le_one] at hc
  have hlin := Complex.reCLM.intervalIntegral_comp_comm (μ := MeasureTheory.volume) hc.intervalIntegrable
  change (∫ u in (0 : ℝ)..1, (f u).re) = (∫ u in (0 : ℝ)..1, f u).re at hlin
  change 0 < ∫ u in (0 : ℝ)..1, -(f u).re at hpos
  rw [intervalIntegral.integral_neg, hlin] at hpos
  change (∫ u in (0 : ℝ)..1, f u) = 0 at ha
  simp [ha] at hpos

private theorem mo94068_of_bounds
    (hlow : ∀ z : ℂ, 0 < z.re → z.re < 1 → |z.im| ≤ 5 / 4 →
        (riemannZeta z).re ≤ 5 / 6 - mo94068_pole (1 - z.re) z.im)
    (hmid : ∀ z : ℂ, 0 < z.re → z.re < 1 → 5 / 4 ≤ |z.im| → |z.im| ≤ 8 →
        0 < (riemannZeta z).re)
    (hhigh : ∀ x t : ℝ, 0 < x → x < 1 / 2 → 8 < t →
        0 < ∫ u in (0 : ℝ)..1, (riemannZeta (1 - mo94068_point x (u * t)) +
          riemannZeta (mo94068_point x (u * t))).re) :
    ∀ s : ℂ, 0 < s.re ∧ s.re < 1 → criticalStripIntegral s = 0 → s.re = 1 / 2 := by
  have hquadrant (x t : ℝ) (hx : 0 < x) (hxh : x < 1 / 2) (ht : 0 ≤ t) :
      criticalStripIntegral (mo94068_point x t) ≠ 0 := by
    have hx' : 0 < x ∧ x < 1 := ⟨hx, by linarith⟩
    rcases eq_or_lt_of_le ht with hzero | ht'
    · simpa [← hzero] using mo94068_no_real_zero hlow x hx hxh
    by_cases htl : t ≤ 5 / 4
    · have h := mo94068_zeta_vertical_average_negative hlow x t hx' ⟨ht, htl⟩
      intro hz
      have hg := mul_pos (neg_pos.mpr h) ht'
      have hi := congrArg Complex.im hz
      rw [mo94068_vertical_im x t hx', Complex.zero_im] at hi
      exact (mul_ne_zero (neg_ne_zero.mpr ht'.ne') h.ne) hi
    by_cases hth : t ≤ 8
    · have hp (r : ℝ) (hr : r ∈ Icc x (1 / 2)) :
          0 < (riemannZeta (1 - mo94068_point r t) + riemannZeta (mo94068_point r t)).re := by
        have hr₀ : 0 < r := hx.trans_le hr.1
        have hr₁ : r < 1 := by linarith [hr.2]
        have h₁ := hmid (mo94068_point r t)
          (by simpa using hr₀) (by simpa using hr₁)
          (by simpa [abs_of_nonneg ht] using le_of_lt (lt_of_not_ge htl))
          (by simpa [abs_of_nonneg ht] using hth)
        have h₂ := hmid (1 - mo94068_point r t)
          (by simpa [sub_re] using sub_pos.mpr hr₁)
          (by simp [sub_re]; linarith)
          (by simpa [sub_im, abs_of_nonneg ht] using le_of_lt (lt_of_not_ge htl))
          (by simpa [sub_im, abs_of_nonneg ht] using hth)
        simpa only [add_re] using add_pos h₂ h₁
      have h := mo94068_horizontal_re mo94068_hasDerivAt_integral x t hx hxh hp
      rw [mo94068_re_at_midpoint] at h
      intro hz
      simp [hz] at h
    · have h := hhigh x t hx hxh (lt_of_not_ge hth)
      have hi : (criticalStripIntegral (mo94068_point x t)).im < 0 := by
        rw [mo94068_vertical_im x t hx']
        exact mul_neg_of_neg_of_pos (neg_neg_of_pos ht') h
      intro hz
      simp [hz] at hi
  have hleft (s : ℂ) (hx : 0 < s.re) (hxh : s.re < 1 / 2) :
      criticalStripIntegral s ≠ 0 := by
    by_cases ht : 0 ≤ s.im
    · rw [← mo94068_point_eta s]
      exact hquadrant _ _ hx hxh ht
    · intro hz
      have hconj := mo94068_conj_integral s ⟨hx, by linarith⟩
      have ht' : 0 ≤ (star s).im := by simpa using le_of_lt (lt_of_not_ge ht)
      have hn := hquadrant (star s).re (star s).im (by simpa using hx) (by simpa using hxh) ht'
      rw [mo94068_point_eta, hconj, hz, star_zero] at hn
      exact hn rfl
  intro s hs hz
  rcases lt_trichotomy s.re (1 / 2) with h | h | h
  · exact (hleft s hs.1 h hz).elim
  · exact h
  · have hr : (1 - s).re = 1 - s.re := by simp
    have hz' : criticalStripIntegral (1 - s) = 0 := by
      rw [mo94068_antisymm, hz, neg_zero]
    exact (hleft (1 - s) (by linarith) (by linarith) hz').elim

private theorem mo94068_pole_re (z : ℂ) :
    (1 / (z - 1)).re = -mo94068_pole (1 - z.re) z.im := by
  rw [one_div, Complex.inv_re, Complex.normSq_apply]
  simp only [sub_re, one_re, sub_im, one_im, sub_zero, mo94068_pole]
  rw [← neg_div]
  congr 1 <;> ring

private theorem mo94068_low_from_trapezoid
    (he : ∀ z : ℂ, 0 < z.re → z.re < 1 →
      ‖riemannZeta z - (1 / (z - 1) + 1 / 2)‖ ≤
        ‖z‖ * ‖z + 1‖ / (8 * (1 + z.re)))
    (z : ℂ) (h₀ : 0 < z.re) (h₁ : z.re < 1) (ht : |z.im| ≤ 5 / 4) :
    (riemannZeta z).re ≤ 5 / 6 - mo94068_pole (1 - z.re) z.im := by
  have ht2 := pow_le_pow_left₀ (abs_nonneg z.im) ht 2
  rw [sq_abs] at ht2
  have hz0 : ‖z‖ ≤ 13 / 8 := by
    by_contra! h
    have hc := mul_pos (sub_pos.mpr h)
        (show 0 < ‖z‖ + 13 / 8 by positivity)
    have hsq := Complex.sq_norm z
    rw [Complex.normSq_apply] at hsq
    have hre := mul_nonneg (sub_nonneg.mpr h₁.le)
      (show 0 ≤ 1 + z.re by positivity)
    nlinarith
  have hz1 : ‖z + 1‖ ≤ (13 / 8) * (1 + z.re) := by
    by_contra! h
    have hc := mul_pos (sub_pos.mpr h)
      (show 0 < ‖z + 1‖ + (13 / 8) * (1 + z.re) by positivity)
    have hsq := Complex.sq_norm (z + 1)
    rw [Complex.normSq_apply] at hsq
    simp only [add_re, add_im, one_re, one_im, add_zero] at hsq
    nlinarith [sq_nonneg z.re]
  have hnorm := he z h₀ h₁
  have hden : 0 < 8 * (1 + z.re) := by positivity
  have h₃ : ‖z‖ * ‖z + 1‖ ≤ (13 / 8) * ((13 / 8) * (1 + z.re)) :=
    mul_le_mul hz0 hz1 (norm_nonneg _) (by norm_num)
  have hub : ‖z‖ * ‖z + 1‖ / (8 * (1 + z.re)) ≤ 1 / 3 := by
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hr' : (riemannZeta z).re - ((1 / (z - 1)).re + (1 / 2 : ℂ).re) ≤ 1 / 3 := by
    simpa only [sub_re, add_re] using
      (Complex.re_le_norm _).trans (hnorm.trans hub)
  rw [mo94068_pole_re] at hr'
  norm_num [Complex.div_re, Complex.normSq_apply] at hr'
  linarith


/-- With the intermediate strip positivity estimate, the audited claim follows. -/
theorem mo94068_of_intermediate
    (hmid : ∀ z : ℂ, 0 < z.re → z.re < 1 → 5 / 4 ≤ |z.im| → |z.im| ≤ 8 →
      0 < (riemannZeta z).re) : type_of% @OMA.S_mo_94068.main := by
  apply mo94068_of_bounds (mo94068_low_from_trapezoid mo94068_low_euler) hmid
  intro x t hx hxh ht
  exact band_average_positive x t hx hxh ht
open scoped Complex
open Complex Set

private def mo94068_rectangle : Set ℂ :=
  Ioo (0 : ℝ) 1 ×ℂ Ioo (5 / 4 : ℝ) 8

private theorem mo94068_mem_rectangle_closure (z : ℂ) :
    z ∈ closure mo94068_rectangle ↔
      z.re ∈ Icc (0 : ℝ) 1 ∧ z.im ∈ Icc (5 / 4 : ℝ) 8 := by
  rw [mo94068_rectangle, closure_reProdIm, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1),
    closure_Ioo (by norm_num : (5 / 4 : ℝ) ≠ 8), mem_reProdIm]

/-- A uniform real-part bound on the four closed edges extends to the strip rectangle. -/
theorem mo94068_of_rectangle_edges (δ : ℝ)
    (hedge : ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 → z.im ∈ Icc (5 / 4 : ℝ) 8 →
      ((z.re = 0 ∨ z.re = 1) ∨ (z.im = 5 / 4 ∨ z.im = 8)) →
      δ ≤ (riemannZeta z).re)
    (z : ℂ) (hx : z.re ∈ Icc (0 : ℝ) 1) (hy : z.im ∈ Icc (5 / 4 : ℝ) 8) :
    δ ≤ (riemannZeta z).re := by
  let f (z : ℂ) := Complex.exp (-riemannZeta z)
  have hD : DiffContOnCl ℂ f mo94068_rectangle := by
    apply DifferentiableOn.diffContOnCl
    apply DifferentiableOn.cexp
    apply DifferentiableOn.neg
    apply differentiableOn_riemannZeta.mono
    intro w hw
    have him := ((mo94068_mem_rectangle_closure w).mp hw).2.1
    intro e
    subst w
    norm_num at him
  have hb : Bornology.IsBounded mo94068_rectangle :=
    (Metric.isBounded_Ioo _ _).reProdIm (Metric.isBounded_Ioo _ _)
  have hf (w : ℂ) (hw : w ∈ frontier mo94068_rectangle) :
      ‖f w‖ ≤ Real.exp (-δ) := by
    have ⟨hwx, hwy⟩ := (mo94068_mem_rectangle_closure w).mp (frontier_subset_closure hw)
    have hwe : (w.re = 0 ∨ w.re = 1) ∨ (w.im = 5 / 4 ∨ w.im = 8) := by
      rw [mo94068_rectangle, frontier_reProdIm,
        frontier_Ioo (by norm_num : (0 : ℝ) < 1),
        frontier_Ioo (by norm_num : (5 / 4 : ℝ) < 8), mem_union,
        mem_reProdIm, mem_reProdIm, mem_insert_iff, mem_singleton_iff,
        mem_insert_iff, mem_singleton_iff] at hw
      rcases hw with h | h
      · exact Or.inr h.2
      · exact Or.inl h.1
    simp only [f, Complex.norm_exp, Complex.neg_re, Real.exp_le_exp, neg_le_neg_iff]
    exact hedge w hwx hwy hwe

  have h := Complex.norm_le_of_forall_mem_frontier_norm_le hb hD hf
    ((mo94068_mem_rectangle_closure z).mpr ⟨hx, hy⟩)
  simpa only [f, Complex.norm_exp, Complex.neg_re, Real.exp_le_exp, neg_le_neg_iff] using h

theorem mo94068_of_positive_edges (δ : ℝ) (hδ : 0 < δ)
    (hedge : ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 → z.im ∈ Icc (5 / 4 : ℝ) 8 →
      ((z.re = 0 ∨ z.re = 1) ∨ (z.im = 5 / 4 ∨ z.im = 8)) →
      δ ≤ (riemannZeta z).re) : type_of% @OMA.S_mo_94068.main := by
  apply mo94068_of_intermediate
  intro z hx hx' hy hy'
  by_cases hh : 0 ≤ z.im
  · rw [abs_of_nonneg hh] at hy hy'
    exact hδ.trans_le (mo94068_of_rectangle_edges δ hedge z ⟨hx.le, hx'.le⟩ ⟨hy, hy'⟩)
  · rw [abs_of_neg (lt_of_not_ge hh)] at hy hy'
    have h := mo94068_of_rectangle_edges δ hedge ((starRingEnd ℂ) z)
      (by simpa only [mem_Icc, Complex.conj_re] using And.intro hx.le hx'.le)
      (by simpa only [mem_Icc, Complex.conj_im] using And.intro hy hy')
    rw [riemannZeta_conj, Complex.conj_re] at h
    exact hδ.trans_le h

namespace Mo94068Boundary

open Complex Set Filter
open scoped Complex Topology

private noncomputable def expTerm (k : ℕ) (s : ℂ) : ℂ :=
  Complex.exp (-s * (Real.log (k : ℝ) : ℂ))

private noncomputable def poleWeight (s : ℂ) : ℂ := 8 / (s - 1) + 1 / 2

private noncomputable def approx8 (s : ℂ) : ℂ :=
  (∑ k ∈ Finset.range 7, expTerm (k+1) s) + expTerm 8 s * poleWeight s

private noncomputable def remainder (y : ℝ) : ℝ := (y ^ 2 + 5 / 4) / 64

private theorem cpow_neg_eq_expTerm (k : ℕ) (hk : k ≠ 0) (s : ℂ) :
    (k : ℂ) ^ (-s) = expTerm k s := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hk), expTerm,
    ← ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg k), mul_comm]

private theorem approx8_eq (s : ℂ) : mo94068_approx s 7 = approx8 s := by
  unfold mo94068_approx approx8 poleWeight
  have hk (k : ℕ) : ((k : ℂ) + 1) ^ (-s) = expTerm (k+1) s := by
    simpa only [Nat.cast_add, Nat.cast_one] using cpow_neg_eq_expTerm (k+1) (by omega) s
  simp_rw [hk]
  norm_num only [show (7 : ℂ) + 1 = 8 by norm_num]
  rw [sub_eq_add_neg (1 : ℂ) s, Complex.cpow_add _ _ (by norm_num : (8 : ℂ) ≠ 0),
    Complex.cpow_one, show (8 : ℂ) ^ (-s) = expTerm 8 s by
      exact cpow_neg_eq_expTerm 8 (by decide) s]
  ring

private theorem ne_one_of_im_lb {s : ℂ} (hy : 5 / 4 ≤ s.im) : s ≠ 1 := by
  intro h
  subst s
  norm_num at hy

private theorem approx8_continuousAt {s : ℂ} (hs : s ≠ 1) : ContinuousAt approx8 s := by
  unfold approx8 poleWeight expTerm
  have h : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  fun_prop (disch := assumption)

private theorem remainder_bound_of_pos {s : ℂ} (hx : s.re ∈ Ioc (0 : ℝ) 1)
    (hy : 5 / 4 ≤ s.im) : ‖riemannZeta s - approx8 s‖ ≤ remainder s.im := by
  have h := mo94068_zeta_error s hx.1 (ne_one_of_im_lb hy) 7
  rw [approx8_eq] at h
  have hsq := Complex.sq_norm s
  have hsq' := Complex.sq_norm (s + 1)
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im, add_zero] at hsq hsq'
  have hp : ‖s‖ * ‖s + 1‖ ≤ s.im ^ 2 + s.re ^ 2 + s.re + 1 / 2 := by
    nlinarith [sq_nonneg (‖s‖ - ‖s + 1‖)]
  have hp' : s.im ^ 2 + s.re ^ 2 + s.re + 1 / 2 ≤
      (1 + s.re) * (s.im ^ 2 + 5 / 4) := by
    have := mul_nonneg hx.1.le (sub_nonneg.mpr hx.2)
    have := mul_nonneg hx.1.le (sq_nonneg s.im)
    nlinarith [hx.2]
  have hc : eulerConstant s ≤ (s.im ^ 2 + 5 / 4) / 8 := by
    unfold eulerConstant
    apply (div_le_iff₀ (by linarith [hx.1])).mpr
    convert hp.trans hp' using 1
    ring
  have ht : eulerTail s 7 ≤ 1 / 8 := by
    unfold eulerTail
    norm_num only [Nat.cast_ofNat, show (7 : ℝ) + 1 = 8 by norm_num]
    calc
      (8 : ℝ) ^ (-s.re - 1) ≤ (8 : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hx.1])
      _ = 1 / 8 := by rw [Real.rpow_neg_one, one_div]
  refine h.trans ((mul_le_mul hc ht (by unfold eulerTail; positivity) (by positivity)).trans_eq ?_)
  unfold remainder
  ring

private theorem remainder_bound {s : ℂ} (hx : s.re ∈ Icc (0 : ℝ) 1)
    (hy : s.im ∈ Icc (5 / 4 : ℝ) 8) : ‖riemannZeta s - approx8 s‖ ≤ remainder s.im := by
  let B := Ioc (0 : ℝ) 1 ×ℂ Icc (5 / 4 : ℝ) 8
  have hB : s ∈ closure B := by
    dsimp only [B]
    rw [closure_reProdIm, closure_Ioc (by norm_num : (0 : ℝ) ≠ 1), isClosed_Icc.closure_eq,
      mem_reProdIm]
    exact ⟨hx, hy⟩
  letI : NeBot (𝓝[B] s) := mem_closure_iff_nhdsWithin_neBot.mp hB
  have h₁ : ContinuousAt (fun z : ℂ => ‖riemannZeta z - approx8 z‖) s :=
    ((differentiableAt_riemannZeta (ne_one_of_im_lb hy.1)).continuousAt.sub
      (approx8_continuousAt (ne_one_of_im_lb hy.1))).norm
  have h₂ : ContinuousAt (fun z : ℂ => remainder z.im) s := by
    unfold remainder
    fun_prop
  refine le_of_tendsto_of_tendsto (b := 𝓝[B] s)
    h₁.continuousWithinAt h₂.continuousWithinAt ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  obtain ⟨hₓ, hᵧ⟩ := mem_reProdIm.mp hz
  exact remainder_bound_of_pos hₓ hᵧ.1

end Mo94068Boundary

namespace Mo94068Boundary

open Complex Set
open scoped Complex

private noncomputable def expTermD (k : ℕ) (s : ℂ) : ℂ :=
  -(Real.log (k : ℝ) : ℂ) * expTerm k s

private noncomputable def poleWeightD (s : ℂ) : ℂ := -8 / (s - 1) ^ 2

private noncomputable def approx8D (s : ℂ) : ℂ :=
  (∑ k ∈ Finset.range 7, expTermD (k+1) s) +
    (expTermD 8 s * poleWeight s + expTerm 8 s * poleWeightD s)

private theorem expTerm_hasDerivAt (k : ℕ) (s : ℂ) :
    HasDerivAt (expTerm k) (expTermD k s) s := by
  unfold expTermD expTerm
  simpa [mul_comm] using
    (((hasDerivAt_id s).neg.mul_const (Real.log (k : ℝ) : ℂ)).cexp)

private theorem poleWeight_hasDerivAt {s : ℂ} (hs : s ≠ 1) :
    HasDerivAt poleWeight (poleWeightD s) s := by
  unfold poleWeight poleWeightD
  have h := (hasDerivAt_const s (8 : ℂ)).fun_div ((hasDerivAt_id s).sub_const 1)
    (sub_ne_zero.mpr hs)
  simpa using h.add_const (1 / 2)

private theorem approx8_hasDerivAt {s : ℂ} (hs : s ≠ 1) :
    HasDerivAt approx8 (approx8D s) s := by
  exact (HasDerivAt.fun_sum fun k _ => expTerm_hasDerivAt (k+1) s).add
      ((expTerm_hasDerivAt 8 s).mul (poleWeight_hasDerivAt hs))

private theorem expTerm_norm_le_one (k : ℕ) (hk : 1 ≤ k) {s : ℂ} (hx : 0 ≤ s.re) :
    ‖expTerm k s‖ ≤ 1 := by
  rw [expTerm, Complex.norm_exp, Real.exp_le_one_iff]
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero]
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ k by exact_mod_cast hk)
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) hl

private theorem expTermD_norm_le (k : ℕ) (hk : 1 ≤ k) {s : ℂ} (hx : 0 ≤ s.re) :
    ‖expTermD k s‖ ≤ Real.log (k : ℝ) := by
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ k by exact_mod_cast hk)
  rw [expTermD, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (expTerm_norm_le_one k hk hx) hl

private theorem mid_log_eight : Real.log 8 ≤ 21 / 10 := by
  rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
  nlinarith [Real.log_two_lt_d9]

private theorem mid_sum_logs : (∑ k ∈ Finset.range 7, Real.log ((k+1 : ℕ) : ℝ)) ≤ 9 := by
  norm_num [Finset.sum_range_succ, Real.log_one]
  rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h₇ := (Real.log_le_log (by norm_num : (0 : ℝ) < 7) (by norm_num : (7 : ℝ) ≤ 8)).trans mid_log_eight
  linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]

private theorem poleWeight_norm_le {s : ℂ} (hy : 5 / 4 ≤ s.im) :
    ‖poleWeight s‖ ≤ 69 / 10 := by
  have hn : 5 / 4 ≤ ‖s - 1‖ := hy.trans (by simpa using Complex.im_le_norm (s-1))
  refine (norm_add_le _ _).trans ?_
  norm_num [poleWeight, norm_div]
  have h : 8 / ‖s - 1‖ ≤ 8 / (5 / 4 : ℝ) := by gcongr
  linarith

private theorem poleWeightD_norm_le {s : ℂ} (hy : 5 / 4 ≤ s.im) :
    ‖poleWeightD s‖ ≤ 128 / 25 := by
  have hn : 5 / 4 ≤ ‖s - 1‖ := hy.trans (by simpa using Complex.im_le_norm (s-1))
  norm_num [poleWeightD, norm_div, norm_pow]
  calc
    (8 : ℝ) / ‖s - 1‖ ^ 2 ≤ 8 / (5 / 4 : ℝ) ^ 2 := by gcongr
    _ = _ := by norm_num

private theorem approx8D_norm_le {s : ℂ} (hx : 0 ≤ s.re) (hy : 5 / 4 ≤ s.im) :
    ‖approx8D s‖ ≤ 30 := by
  have hsum : ‖∑ k ∈ Finset.range 7, expTermD (k+1) s‖ ≤ 9 := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans mid_sum_logs)
    intro k hk
    exact expTermD_norm_le (k+1) (by omega) hx
  have hd := (expTermD_norm_le 8 (by decide) hx).trans mid_log_eight
  have h₁ := mul_le_mul hd (poleWeight_norm_le hy) (norm_nonneg _) (by norm_num)
  have h₂ := mul_le_mul (expTerm_norm_le_one 8 (by decide) hx) (poleWeightD_norm_le hy)
    (norm_nonneg _) zero_le_one
  have h : ‖expTermD 8 s * poleWeight s + expTerm 8 s * poleWeightD s‖ ≤ 21 / 10 * (69 / 10) + 128 / 25 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    linarith
  unfold approx8D
  linarith [norm_add_le (∑ k ∈ Finset.range 7, expTermD (k+1) s)
    (expTermD 8 s * poleWeight s + expTerm 8 s * poleWeightD s)]

private theorem approx8_lipschitz {s z : ℂ}
    (hs : s.re ∈ Icc (0 : ℝ) 1 ∧ s.im ∈ Icc (5 / 4 : ℝ) 8)
    (hz : z.re ∈ Icc (0 : ℝ) 1 ∧ z.im ∈ Icc (5 / 4 : ℝ) 8) :
    ‖approx8 z - approx8 s‖ ≤ 30 * ‖z - s‖ := by
  let B := Icc (0 : ℝ) 1 ×ℂ Icc (5 / 4 : ℝ) 8
  have hc : Convex ℝ B :=
    ((convex_Icc 0 1).linear_preimage Complex.reCLM.toLinearMap).inter
      ((convex_Icc (5/4) 8).linear_preimage Complex.imCLM.toLinearMap)
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw => (approx8_hasDerivAt (ne_one_of_im_lb (mem_reProdIm.mp hw).2.1)).hasDerivWithinAt)
    (fun w hw => approx8D_norm_le (mem_reProdIm.mp hw).1.1 (mem_reProdIm.mp hw).2.1)
    hc (mem_reProdIm.mpr hs) (mem_reProdIm.mpr hz)

private theorem remainder_lipschitz {a b : ℝ}
    (ha : a ∈ Icc (5 / 4 : ℝ) 8) (hb : b ∈ Icc (5 / 4 : ℝ) 8) :
    |remainder a - remainder b| ≤ (1 / 4) * |a - b| := by
  have h : remainder a - remainder b = (a - b) * ((a + b) / 64) := by
    unfold remainder
    ring
  rw [h, abs_mul, abs_of_nonneg (by linarith [ha.1, hb.1] : 0 ≤ (a + b) / 64)]
  linarith [mul_le_mul_of_nonneg_left (show (a+b)/64 ≤ 1/4 by linarith [ha.2, hb.2])
    (abs_nonneg (a-b))]

private theorem gap_lipschitz {s z : ℂ}
    (hs : s.re ∈ Icc (0 : ℝ) 1 ∧ s.im ∈ Icc (5 / 4 : ℝ) 8)
    (hz : z.re ∈ Icc (0 : ℝ) 1 ∧ z.im ∈ Icc (5 / 4 : ℝ) 8) :
    (approx8 z).re - remainder z.im ≤
      (approx8 s).re - remainder s.im + (121 / 4) * ‖z - s‖ := by
  have h₀ := (Complex.re_le_norm (approx8 z - approx8 s)).trans (approx8_lipschitz hs hz)
  have h₁ := (le_abs_self (remainder s.im - remainder z.im)).trans (remainder_lipschitz hs.2 hz.2)
  have h₂ := Complex.abs_im_le_norm (z-s)
  simp only [Complex.sub_re, Complex.sub_im] at h₀ h₂
  rw [abs_sub_comm s.im z.im] at h₁
  linarith

end Mo94068Boundary

/- Rational certificate for the intermediate-height boundary estimates.
The sums are evaluated by Lean on Gaussian integers with a common denominator. -/
namespace Mo94068Boundary

private def grid : ℤ := 768
private def logScale : ℤ := 100000
private def expScale : ℤ := grid * logScale * 32

private def logNum : ℕ → ℤ
  | 2 => 69315
  | 3 => 109861
  | 4 => 138629
  | 5 => 160944
  | 6 => 179176
  | 7 => 194591
  | 8 => 207944
  | _ => 0

private def taylorCoefficient (j : ℕ) : GaussianInt :=
  ((expScale ^ (8 - j) * (40320 / (j.factorial : ℤ)) : ℤ) : GaussianInt)

private def taylorNumerator (z : GaussianInt) : GaussianInt :=
  (List.range 9).foldr (fun j acc => taylorCoefficient j + z * acc) 0

private theorem taylorNumerator_sum (z : GaussianInt) :
    taylorNumerator z = ∑ j ∈ Finset.range 9, z ^ j * taylorCoefficient j := by
  simp only [taylorNumerator, List.range_succ, List.foldr_append, List.foldr_cons,
    List.foldr_nil, List.range_zero, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

private def fifthSquare (z : GaussianInt) : GaussianInt :=
  let z2 := z * z
  let z4 := z2 * z2
  let z8 := z4 * z4
  let z16 := z8 * z8
  z16 * z16

private theorem fifthSquare_pow (z : GaussianInt) : fifthSquare z = z ^ 32 := by
  simp only [fifthSquare]
  ring

private def expNumerator (x y : ℤ) (k : ℕ) : GaussianInt :=
  fifthSquare (taylorNumerator ⟨-x * logNum k, -y * logNum k⟩)

private def expDenom : ℤ := (expScale ^ 8 * 40320) ^ 32

private def numAt (x y : ℤ) : ℤ :=
  let u := x - grid
  let q := u ^ 2 + y ^ 2
  let sum := ∑ k ∈ Finset.range 7, (expNumerator x y (k + 1)).re
  let z := expNumerator x y 8
  (2 * sum + z.re) * q + 16 * grid * (z.re * u + z.im * y)

private def good (x y m : ℤ) : Bool :=
  let q := (x - grid) ^ 2 + y ^ 2
  let d := 256 * grid ^ 2
  decide (2 * q * expDenom * (1000 * (4 * y ^ 2 + 5 * grid ^ 2) + m * d) ≤
    numAt x y * (1000 * d))

private def lowSide (j : ℕ) : Bool :=
  good 0 (961 + 2 * j) 55 && good grid (961 + 2 * j) 55

private def highSide (j : ℕ) : Bool :=
  good 0 (1539 + 6 * j) 137 && good grid (1539 + 6 * j) 137

private def lowBase (j : ℕ) : Bool := good (1 + 2 * j) 960 55
private def highBase (j : ℕ) : Bool := good (3 + 6 * j) 6144 137

private structure EdgeCertificate : Prop where
  lowSides : (List.range 288).all lowSide = true
  highSides : (List.range 768).all highSide = true
  lowBase : (List.range 384).all Mo94068Boundary.lowBase = true
  highBase : (List.range 128).all Mo94068Boundary.highBase = true

private theorem join_certificate_ranges (p : ℕ → Bool) {s m n : ℕ}
    (h₁ : (List.range' s m).all p = true)
    (h₂ : (List.range' (s + m) n).all p = true) :
    (List.range' s (m + n)).all p = true := by
  rw [← List.range'_append_1, List.all_append, h₁, h₂] <;> rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem good_low_sides_from_0 : (List.range' 0 64).all lowSide = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem good_low_sides_from_64 : (List.range' 64 64).all lowSide = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem good_low_sides_from_128 : (List.range' 128 64).all lowSide = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem good_low_sides_from_192 : (List.range' 192 64).all lowSide = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem good_low_sides_from_256 : (List.range' 256 32).all lowSide = true := by
  decide +kernel

private theorem good_low_sides : (List.range 288).all lowSide = true := by
  rw [List.range_eq_range']
  have h1 := join_certificate_ranges lowSide good_low_sides_from_0 good_low_sides_from_64
  have h2 := join_certificate_ranges lowSide h1 good_low_sides_from_128
  have h3 := join_certificate_ranges lowSide h2 good_low_sides_from_192
  have h4 := join_certificate_ranges lowSide h3 good_low_sides_from_256
  exact h4

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem good_high_sides_from_0 : (List.range' 0 64).all highSide = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem good_high_sides_from_64 : (List.range' 64 64).all highSide = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem good_high_sides_from_128 : (List.range' 128 64).all highSide = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem good_high_sides_from_192 : (List.range' 192 64).all highSide = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem good_high_sides_from_256 : (List.range' 256 64).all highSide = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem good_high_sides_from_320 : (List.range' 320 64).all highSide = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem good_high_sides_from_384 : (List.range' 384 64).all highSide = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem good_high_sides_from_448 : (List.range' 448 64).all highSide = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem good_high_sides_from_512 : (List.range' 512 64).all highSide = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem good_high_sides_from_576 : (List.range' 576 64).all highSide = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem good_high_sides_from_640 : (List.range' 640 64).all highSide = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem good_high_sides_from_704 : (List.range' 704 64).all highSide = true := by
  decide +kernel

private theorem good_high_sides : (List.range 768).all highSide = true := by
  rw [List.range_eq_range']
  have h1 := join_certificate_ranges highSide good_high_sides_from_0 good_high_sides_from_64
  have h2 := join_certificate_ranges highSide h1 good_high_sides_from_128
  have h3 := join_certificate_ranges highSide h2 good_high_sides_from_192
  have h4 := join_certificate_ranges highSide h3 good_high_sides_from_256
  have h5 := join_certificate_ranges highSide h4 good_high_sides_from_320
  have h6 := join_certificate_ranges highSide h5 good_high_sides_from_384
  have h7 := join_certificate_ranges highSide h6 good_high_sides_from_448
  have h8 := join_certificate_ranges highSide h7 good_high_sides_from_512
  have h9 := join_certificate_ranges highSide h8 good_high_sides_from_576
  have h10 := join_certificate_ranges highSide h9 good_high_sides_from_640
  have h11 := join_certificate_ranges highSide h10 good_high_sides_from_704
  exact h11

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem good_low_base_from_0 : (List.range' 0 64).all lowBase = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem good_low_base_from_64 : (List.range' 64 64).all lowBase = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem good_low_base_from_128 : (List.range' 128 64).all lowBase = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem good_low_base_from_192 : (List.range' 192 64).all lowBase = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem good_low_base_from_256 : (List.range' 256 64).all lowBase = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem good_low_base_from_320 : (List.range' 320 64).all lowBase = true := by
  decide +kernel

private theorem good_low_base : (List.range 384).all lowBase = true := by
  rw [List.range_eq_range']
  have h1 := join_certificate_ranges lowBase good_low_base_from_0 good_low_base_from_64
  have h2 := join_certificate_ranges lowBase h1 good_low_base_from_128
  have h3 := join_certificate_ranges lowBase h2 good_low_base_from_192
  have h4 := join_certificate_ranges lowBase h3 good_low_base_from_256
  have h5 := join_certificate_ranges lowBase h4 good_low_base_from_320
  exact h5

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem good_high_base_from_0 : (List.range' 0 64).all highBase = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem good_high_base_from_64 : (List.range' 64 64).all highBase = true := by
  decide +kernel

private theorem good_high_base : (List.range 128).all highBase = true := by
  rw [List.range_eq_range']
  have h1 := join_certificate_ranges highBase good_high_base_from_0 good_high_base_from_64
  exact h1

private theorem edgeCertificate : EdgeCertificate :=
  ⟨good_low_sides, good_high_sides, good_low_base, good_high_base⟩

end Mo94068Boundary

namespace Mo94068Boundary

open Complex Set

private noncomputable def logApprox (k : ℕ) : ℝ := (logNum k : ℝ) / 100000

private theorem logApprox_bounds (k : ℕ) (h₁ : 1 ≤ k) (h₂ : k ≤ 8) :
    0 ≤ logApprox k ∧ logApprox k ≤ 21 / 10 := by
  interval_cases k <;> norm_num [logApprox, logNum]

private theorem logApprox_error (k : ℕ) (h₁ : 1 ≤ k) (h₂ : k ≤ 8) :
    |Real.log (k : ℝ) - logApprox k| ≤ 1 / 100000 := by
  have h₄ : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  have h₆ : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h₈ : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have h₇ : Real.log 7 = Real.log 8 + Real.log (7 / 8) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    congr 1
    norm_num
  have htail := Real.abs_log_sub_add_sum_range_le (x := (1 / 8 : ℝ)) (by norm_num) 6
  norm_num [Finset.sum_range_succ, abs_le] at htail
  interval_cases k <;>
    norm_num [logApprox, logNum, Real.log_one, abs_le] <;> constructor <;>
    linarith [Real.log_two_lt_d9, Real.log_two_gt_d9,
      Real.log_three_lt_d9, Real.log_three_gt_d9, Real.log_five_lt_d9, Real.log_five_gt_d9,
      htail.1, htail.2]

private noncomputable def gridPoint (x y : ℤ) : ℂ :=
  ⟨(x : ℝ) / grid, (y : ℝ) / grid⟩

private noncomputable def taylor (z : ℂ) : ℂ := ∑ m ∈ Finset.range 9, z^m / m.factorial

private theorem taylor_error {z : ℂ} (hz : ‖z‖ ≤ 19 / 32) :
    ‖taylor z - Complex.exp z‖ ≤ 1 / 20000000 := by
  rw [norm_sub_rev]
  have h := Complex.exp_bound (n := 9) (hz.trans (by norm_num)) (by decide)
  unfold taylor
  refine h.trans ?_
  have hpow := pow_le_pow_left₀ (norm_nonneg z) hz 9
  calc
    ‖z‖ ^ 9 * ((↑(Nat.succ 9) : ℝ) * (↑(Nat.factorial 9) * 9)⁻¹) ≤
        (19 / 32 : ℝ) ^ 9 * ((↑(Nat.succ 9) : ℝ) * (↑(Nat.factorial 9) * 9)⁻¹) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ ≤ _ := by norm_num [Nat.factorial]

private theorem square_error (a b : ℂ) (hb : ‖b‖ ≤ 1) {d : ℝ} (hd : 0 ≤ d)
    (hd' : d ≤ 1) (hab : ‖a - b‖ ≤ d) : ‖a ^ 2 - b ^ 2‖ ≤ 3 * d := by
  have hA : ‖a‖ ≤ 1 + d := by
    have h := norm_add_le (a - b) b
    rw [sub_add_cancel] at h
    linarith
  rw [show a^2-b^2 = (a-b)*(a+b) by ring, norm_mul]
  have hB : ‖a+b‖ ≤ 3 := by linarith [norm_add_le a b]
  linarith [mul_le_mul hab hB (norm_nonneg _) hd]

private theorem powTwo_error (a b : ℂ) (hb : ‖b‖ ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hab : ‖a - b‖ ≤ ε) (n : ℕ) (hn : (3 : ℝ)^n * ε ≤ 1) :
    ‖a ^ (2^n : ℕ) - b ^ (2^n : ℕ)‖ ≤ (3 : ℝ)^n * ε := by
  induction n with
  | zero => simpa using hab
  | succ n ih =>
    have hd : 0 ≤ (3 : ℝ)^n * ε := by positivity
    have hDN : (3 : ℝ)^n * ε ≤ 1 := by
      rw [pow_succ] at hn
      nlinarith
    have h := square_error (a ^ (2^n : ℕ)) (b ^ (2^n : ℕ))
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb)
      hd hDN (ih hDN)
    rw [pow_succ (2 : ℕ) n, pow_mul a, pow_mul b, pow_succ (3 : ℝ) n]
    exact h.trans_eq (by ring)

private theorem exp_real_scale_error (s : ℂ) (hs : 0 ≤ s.re) (hn : ‖s‖ ≤ 9)
    (k : ℕ) (hk : 1 ≤ k) (hK : k ≤ 8) :
    ‖(taylor ((-s * (logApprox k : ℂ)) / 32))^32 - expTerm k s‖ ≤ 1 / 5000 := by
  let w : ℂ := -s * (logApprox k : ℂ)
  have hc := logApprox_bounds k hk hK
  have hw : w.re ≤ 0 := by
    simp only [w, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hc.1
  have hwn : ‖w / 32‖ ≤ 19 / 32 := by
    simp only [w, norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hc.1, Complex.norm_ofNat]
    have h := mul_le_mul hn hc.2 hc.1 (by norm_num : (0 : ℝ) ≤ 9)
    linarith
  have hex : ‖Complex.exp (w / 32)‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have h : (w / 32 : ℂ).re = w.re / 32 := by
      rw [div_eq_mul_inv]
      simp [Complex.mul_re]
      ring
    rw [h]
    exact div_nonpos_of_nonpos_of_nonneg hw (by norm_num)
  have hpow := powTwo_error (taylor (w / 32)) (Complex.exp (w / 32)) hex
    (by norm_num) (taylor_error hwn) 5 (by norm_num)
  have h32 : Complex.exp (w / 32) ^ (2 ^ 5 : ℕ) = Complex.exp w := by
    rw [← Complex.exp_nat_mul]
    congr 1
    norm_num <;> ring
  rw [h32] at hpow
  have hexp : ‖Complex.exp w‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    exact hw
  let diff : ℂ := -s * ((Real.log (k : ℝ) - logApprox k : ℝ) : ℂ)
  have hdiff : ‖diff‖ ≤ 9 / 100000 := by
    simp only [diff, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have h := mul_le_mul hn (logApprox_error k hk hK) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 9)
    linarith
  have heq : expTerm k s = Complex.exp w * Complex.exp diff := by
    rw [← Complex.exp_add, expTerm]
    congr 1
    simp [w, diff]
    ring
  have hlog : ‖Complex.exp w - expTerm k s‖ ≤ 18 / 100000 := by
    rw [heq, show Complex.exp w - Complex.exp w * Complex.exp diff =
      Complex.exp w * (1 - Complex.exp diff) by ring, norm_mul, norm_sub_rev]
    have h := Complex.norm_exp_sub_one_le (hdiff.trans (by norm_num))
    calc
      _ ≤ 1 * (2 * ‖diff‖) := mul_le_mul hexp h (norm_nonneg _) zero_le_one
      _ ≤ _ := by linarith
  have h := norm_sub_le_norm_sub_add_norm_sub
    (taylor (w / 32) ^ (32 : ℕ)) (Complex.exp w) (expTerm k s)
  change ‖taylor (w / 32) ^ (32 : ℕ) - expTerm k s‖ ≤ _
  norm_num at hpow
  linarith

end Mo94068Boundary

namespace Mo94068Boundary

open Complex Set

private noncomputable def rationalExp (x y : ℤ) (k : ℕ) : ℂ :=
  (expNumerator x y k : ℂ) / (expDenom : ℂ)

private theorem taylorNumerator_eq (z : GaussianInt) :
    (taylorNumerator z : ℂ) / ((expScale ^ 8 * 40320 : ℤ) : ℂ) =
      taylor ((z : ℂ) / (expScale : ℂ)) := by
  change GaussianInt.toComplex (taylorNumerator z) / _ = _
  rw [taylorNumerator_sum]
  unfold taylor
  rw [map_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have hh := Finset.mem_range.mp hj
  simp only [taylorCoefficient, map_mul, map_pow, map_intCast]
  interval_cases j <;> norm_num [expScale, grid, logScale, Nat.factorial] <;> ring

private theorem gridScale_eq (x y : ℤ) (k : ℕ) :
    ((⟨-x * logNum k, -y * logNum k⟩ : GaussianInt) : ℂ) / (expScale : ℂ) =
      (-gridPoint x y * (logApprox k : ℂ)) / 32 := by
  apply Complex.ext <;>
    simp [gridPoint, logApprox, expScale, grid, logScale, Complex.mul_re, Complex.mul_im,
      Complex.div_natCast_re, Complex.div_natCast_im] <;> ring

private theorem rationalExp_eq (x y : ℤ) (k : ℕ) :
    rationalExp x y k = (taylor ((-gridPoint x y * (logApprox k : ℂ)) / 32)) ^ 32 := by
  unfold rationalExp expNumerator expDenom
  rw [fifthSquare_pow]
  change GaussianInt.toComplex (_ ^ 32) / _ = _
  rw [map_pow, Int.cast_pow, ← div_pow, taylorNumerator_eq, gridScale_eq]

private noncomputable def rationalApprox8 (x y : ℤ) : ℂ :=
  (∑ k ∈ Finset.range 7, rationalExp x y (k+1)) +
    rationalExp x y 8 * poleWeight (gridPoint x y)

private theorem rationalApprox8_error (x y : ℤ)
    (hx : (gridPoint x y).re ∈ Icc (0 : ℝ) 1) (hy : (gridPoint x y).im ∈ Icc (5 / 4 : ℝ) 8) :
    ‖rationalApprox8 x y - approx8 (gridPoint x y)‖ ≤ 3 / 1000 := by
  let s := gridPoint x y
  have hn : ‖s‖ ≤ 9 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_nonneg hx.1, abs_of_nonneg (by linarith [hy.1])]
    linarith [hx.2, hy.2]
  have h (k : ℕ) (hk : k ∈ Finset.range 8) :
      ‖rationalExp x y (k+1) - expTerm (k+1) s‖ ≤ 1 / 5000 := by
    rw [rationalExp_eq]
    exact exp_real_scale_error s hx.1 hn (k+1) (by omega) (by
      have hh := Finset.mem_range.mp hk
      omega)
  unfold rationalApprox8 approx8
  change ‖((∑ k ∈ Finset.range 7, rationalExp x y (k+1)) +
    rationalExp x y 8 * poleWeight s) -
    ((∑ k ∈ Finset.range 7, expTerm (k+1) s) + expTerm 8 s * poleWeight s)‖ ≤ _
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← sub_mul]
  have hsum : ‖∑ k ∈ Finset.range 7, (rationalExp x y (k+1) - expTerm (k+1) s)‖ ≤ 7 / 5000 := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => (1 / 5000 : ℝ)) ?_).trans ?_)
    · intro k hk
      exact h k (Finset.range_mono (by decide : 7 ≤ 8) hk)
    · norm_num
  have hmul := mul_le_mul (h 7 (by decide)) (poleWeight_norm_le hy.1) (norm_nonneg _)
    (by norm_num : (0 : ℝ) ≤ 1 / 5000)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  linarith

private theorem poleWeight_components (x y : ℤ) (hy : y ≠ 0) :
    let u : ℝ := x - (grid : ℝ)
    let q : ℝ := u ^ 2 + (y : ℝ) ^ 2
    (poleWeight (gridPoint x y)).re = 8 * (grid : ℝ) * u / q + 1 / 2 ∧
    (poleWeight (gridPoint x y)).im = -(8 * (grid : ℝ) * y / q) := by
  have hy' : (y : ℝ) ≠ 0 := by exact_mod_cast hy
  have hq : (0 : ℝ) < ((x : ℝ) - grid) ^ 2 + (y : ℝ) ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy')
  have hp : (0 : ℝ) < ((x : ℝ) / grid - 1) * ((x : ℝ) / grid - 1) +
      ((y : ℝ) / grid) * ((y : ℝ) / grid) := by
    have hh : (y : ℝ) / grid ≠ 0 := div_ne_zero hy' (by norm_num [grid])
    nlinarith [sq_pos_of_ne_zero hh, sq_nonneg ((x : ℝ) / grid - 1)]
  dsimp only
  constructor <;> simp [poleWeight, gridPoint, Complex.div_re, Complex.div_im,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im] <;>
    field_simp [hq.ne', hp.ne', grid] <;> ring

private theorem rationalApprox8_re (x y : ℤ) (hy : y ≠ 0) :
    (rationalApprox8 x y).re =
      (numAt x y : ℝ) / (2 * (((x : ℝ) - grid)^2 + (y : ℝ)^2) * (expDenom : ℝ)) := by
  have hq : (0 : ℝ) < ((x : ℝ) - grid)^2 + (y : ℝ)^2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (by exact_mod_cast hy))
  have hd : (0 : ℝ) < expDenom := by
    exact_mod_cast (show 0 < expDenom by norm_num [expDenom, expScale, grid, logScale])
  have ⟨hre, him⟩ := poleWeight_components x y hy
  unfold rationalApprox8 numAt rationalExp
  simp only [Complex.add_re, Complex.mul_re, Complex.div_intCast_re, Complex.div_intCast_im,
    ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
  have hs : (∑ k ∈ Finset.range 7, ((expNumerator x y (k + 1) : ℂ) / (expDenom : ℂ))).re =
      (∑ k ∈ Finset.range 7, ((expNumerator x y (k + 1)).re : ℝ)) / (expDenom : ℝ) := by
    rw [← Complex.reCLM_apply, map_sum, Finset.sum_div]
    simp only [Complex.reCLM_apply, Complex.div_intCast_re, ← GaussianInt.intCast_re]
  rw [hs, hre, him]
  push_cast
  field_simp [hq.ne', hd.ne']
  ring

private theorem good_lower_bound (x y m : ℤ) (hy : y ≠ 0) (h : good x y m = true) :
    (m : ℝ) / 1000 + remainder (gridPoint x y).im ≤ (rationalApprox8 x y).re := by
  let u := (x : ℝ) - (grid : ℝ)
  let q := u ^ 2 + (y : ℝ) ^ 2
  let d : ℝ := 256 * (grid : ℝ) ^ 2
  have hq : 0 < q := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (by exact_mod_cast hy))
  have hd : 0 < d := by norm_num [d, grid]
  have hden : (0 : ℝ) < expDenom := by
    exact_mod_cast (show 0 < expDenom by norm_num [expDenom, expScale, grid, logScale])
  have hh : 2 * q * (expDenom : ℝ) * (1000 * (4 * (y : ℝ)^2 + 5 * (grid : ℝ)^2) + (m : ℝ) * d) ≤
      (numAt x y : ℝ) * (1000 * d) := by
    have hi : 2 * ((x - grid)^2 + y^2) * expDenom *
        (1000 * (4*y^2 + 5*grid^2) + m * (256*grid^2)) ≤ numAt x y * (1000 * (256*grid^2)) :=
      of_decide_eq_true h
    have hc : ((2 * ((x - grid)^2 + y^2) * expDenom *
        (1000 * (4*y^2 + 5*grid^2) + m * (256*grid^2)) : ℤ) : ℝ) ≤
          ((numAt x y * (1000 * (256*grid^2)) : ℤ) : ℝ) := by
      exact_mod_cast hi
    push_cast at hc
    exact hc
  rw [rationalApprox8_re x y hy]
  change (m : ℝ) / 1000 + remainder (gridPoint x y).im ≤
    (numAt x y : ℝ) / (2 * q * (expDenom : ℝ))
  have he : (m : ℝ) / 1000 + remainder (gridPoint x y).im =
      (1000 * (4 * (y : ℝ)^2 + 5 * (grid : ℝ)^2) + (m : ℝ) * d) / (1000 * d) := by
    unfold remainder gridPoint d
    dsimp
    field_simp [show (grid : ℝ) ≠ 0 by norm_num [grid]]
    ring
  rw [he, div_le_div_iff₀ (by positivity) (by positivity)]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hh

private theorem center_gap (x y m : ℤ) (h : good x y m = true)
    (hx : (gridPoint x y).re ∈ Icc (0 : ℝ) 1) (hy : (gridPoint x y).im ∈ Icc (5 / 4 : ℝ) 8) :
    (m : ℝ) / 1000 - 3 / 1000 ≤
      (approx8 (gridPoint x y)).re - remainder (gridPoint x y).im := by
  have hy' : y ≠ 0 := by
    intro hy'
    norm_num [gridPoint, hy'] at hy
  have hn := (Complex.re_le_norm (rationalApprox8 x y - approx8 (gridPoint x y))).trans
    (rationalApprox8_error x y hx hy)
  have hc := good_lower_bound x y m hy' h
  rw [Complex.sub_re] at hn
  linarith

end Mo94068Boundary

namespace Mo94068Boundary

open Complex Set

private theorem choose_cell (m : ℕ) {u : ℝ} (hm : 0 < m) (hu : 0 ≤ u) (hv : u ≤ m) :
    ∃ j < m, |u - ((j : ℝ) + 1 / 2)| ≤ 1 / 2 := by
  by_cases he : u = (m : ℝ)
  · refine ⟨m - 1, by omega, ?_⟩
    rw [he, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, abs_le]
    constructor <;> linarith
  · let j := ⌊u⌋₊
    have hl : (j : ℝ) ≤ u := Nat.floor_le hu
    have hr : u < (j : ℝ) + 1 := Nat.lt_floor_add_one u
    have hj : j < m := by exact_mod_cast hl.trans_lt (lt_of_le_of_ne hv he)
    refine ⟨j, hj, abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith

private theorem choose_grid_center (a w : ℝ) (hw : 0 < w) (m : ℕ) (hm : m ≠ 0) {t : ℝ}
    (ht₁ : a / 768 ≤ t) (ht₂ : t ≤ (a + 2 * w * m) / 768) :
    ∃ j < m, |t - (a + w + 2 * w * (j : ℝ)) / 768| ≤ w / 768 := by
  let u := (t * 768 - a) / (2 * w)
  have hu : 0 ≤ u := div_nonneg (by linarith) (by positivity)
  have hv : u ≤ m := (div_le_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨j, hj, h⟩ := choose_cell m (Nat.pos_of_ne_zero hm) hu hv
  refine ⟨j, hj, ?_⟩
  have he : t - (a + w + 2 * w * (j : ℝ)) / 768 =
      (2 * w / 768) * (u - ((j : ℝ) + 1 / 2)) := by
    unfold u
    field_simp [hw.ne']
    ring
  rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * w / 768)]
  linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * w / 768 by positivity)]

private theorem gridPoint_rectangle {x y : ℤ} (hx₁ : 0 ≤ x) (hx₂ : x ≤ 768)
    (hy₁ : 960 ≤ y) (hy₂ : y ≤ 6144) :
    (gridPoint x y).re ∈ Icc (0 : ℝ) 1 ∧ (gridPoint x y).im ∈ Icc (5 / 4 : ℝ) 8 := by
  have hx₁' : (0 : ℝ) ≤ x := by exact_mod_cast hx₁
  have hx₂' : (x : ℝ) ≤ 768 := by exact_mod_cast hx₂
  have hy₁' : (960 : ℝ) ≤ y := by exact_mod_cast hy₁
  have hy₂' : (y : ℝ) ≤ 6144 := by exact_mod_cast hy₂
  simp only [gridPoint, grid, Int.cast_ofNat, mem_Icc]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem bound_from_center {s : ℂ} {x y m : ℤ} (h : good x y m = true)
    (hs : s.re ∈ Icc (0 : ℝ) 1 ∧ s.im ∈ Icc (5 / 4 : ℝ) 8)
    (hxy : (gridPoint x y).re ∈ Icc (0 : ℝ) 1 ∧ (gridPoint x y).im ∈ Icc (5 / 4 : ℝ) 8)
    (hsmall : (121 / 4) * ‖gridPoint x y - s‖ + 3 / 1000 + 1 / 100 ≤ (m : ℝ) / 1000) :
    1 / 100 ≤ (riemannZeta s).re := by
  have hcen := center_gap x y m h hxy.1 hxy.2
  have hlip := gap_lipschitz hs hxy
  have hr := remainder_bound hs.1 hs.2
  have hreal := (Complex.re_le_norm (approx8 s - riemannZeta s)).trans (by
    rw [norm_sub_rev] <;> exact hr)
  rw [Complex.sub_re] at hreal
  linarith

private theorem bound_on_vertical (cert : EdgeCertificate) {s : ℂ} (hx : s.re ∈ Icc (0 : ℝ) 1)
    (hy : s.im ∈ Icc (5 / 4 : ℝ) 8) (he : s.re = 0 ∨ s.re = 1) :
    1 / 100 ≤ (riemannZeta s).re := by
  let x : ℤ := if s.re = 0 then 0 else grid
  have hx' : x = 0 ∨ x = grid := by
    unfold x
    split <;> simp
  have hx₁ : 0 ≤ x := by rcases hx' with h|h <;> norm_num [h, grid]
  have hx₂ : x ≤ 768 := by rcases hx' with h|h <;> norm_num [h, grid]
  have hcoord (y : ℤ) : (gridPoint x y).re = s.re := by
    rcases he with h|h <;> simp [h, gridPoint, x, grid]
  by_cases hlow : s.im ≤ 2
  · obtain ⟨j, hj, hd⟩ := choose_grid_center 960 1 (by norm_num) 288 (by decide)
      (by norm_num; exact hy.1) (by norm_num; exact hlow)
    let y : ℤ := 961 + 2 * (j : ℤ)
    have hgood : good x y 55 = true := by
      have hh := List.all_eq_true.mp cert.lowSides j (List.mem_range.mpr hj)
      simp only [lowSide, Bool.and_eq_true] at hh
      rcases hx' with h|h
      · simpa only [h, y] using hh.1
      · simpa only [h, y] using hh.2
    have hb := gridPoint_rectangle hx₁ hx₂ (show 960 ≤ y by dsimp [y]; omega)
      (show y ≤ 6144 by dsimp [y]; omega)
    have hn : ‖gridPoint x y - s‖ ≤ 1 / 768 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [Complex.sub_re, Complex.sub_im, hcoord, sub_self, abs_zero, zero_add, abs_sub_comm]
      change |s.im - (y : ℝ) / 768| ≤ _
      dsimp only [y]
      push_cast
      norm_num at hd ⊢
      exact hd
    apply bound_from_center hgood ⟨hx, hy⟩ hb
    norm_num
    linarith
  · obtain ⟨j, hj, hd⟩ := choose_grid_center 1536 3 (by norm_num) 768 (by decide)
      (by norm_num; exact le_of_not_ge hlow) (by norm_num; exact hy.2)
    let y : ℤ := 1539 + 6 * (j : ℤ)
    have hgood : good x y 137 = true := by
      have hh := List.all_eq_true.mp cert.highSides j (List.mem_range.mpr hj)
      simp only [highSide, Bool.and_eq_true] at hh
      rcases hx' with h|h
      · simpa only [h, y] using hh.1
      · simpa only [h, y] using hh.2
    have hb := gridPoint_rectangle hx₁ hx₂ (show 960 ≤ y by dsimp [y]; omega)
      (show y ≤ 6144 by dsimp [y]; omega)
    have hn : ‖gridPoint x y - s‖ ≤ 3 / 768 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [Complex.sub_re, Complex.sub_im, hcoord, sub_self, abs_zero, zero_add, abs_sub_comm]
      change |s.im - (y : ℝ) / 768| ≤ _
      dsimp only [y]
      push_cast
      norm_num at hd ⊢
      exact hd
    apply bound_from_center hgood ⟨hx, hy⟩ hb
    norm_num
    linarith

private theorem bound_on_horizontal (cert : EdgeCertificate) {s : ℂ} (hx : s.re ∈ Icc (0 : ℝ) 1)
    (hy : s.im ∈ Icc (5 / 4 : ℝ) 8) (he : s.im = 5 / 4 ∨ s.im = 8) :
    1 / 100 ≤ (riemannZeta s).re := by
  rcases he with hlow | hhigh
  · obtain ⟨j, hj, hd⟩ := choose_grid_center 0 1 (by norm_num) 384 (by decide)
      (by norm_num; exact hx.1) (by norm_num; exact hx.2)
    let x : ℤ := 1 + 2 * (j : ℤ)
    have hgood : good x 960 55 = true := List.all_eq_true.mp cert.lowBase j (List.mem_range.mpr hj)
    have hb := gridPoint_rectangle (show 0 ≤ x by dsimp [x]; omega)
      (show x ≤ 768 by dsimp [x]; omega) (by decide : (960 : ℤ) ≤ 960) (by decide : (960 : ℤ) ≤ 6144)
    have hn : ‖gridPoint x 960 - s‖ ≤ 1 / 768 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have heq : (gridPoint x 960).im = s.im := by norm_num [gridPoint, grid, hlow]
      rw [Complex.sub_re, Complex.sub_im, heq, sub_self, abs_zero, add_zero, abs_sub_comm]
      change |s.re - (x : ℝ) / 768| ≤ _
      dsimp only [x]
      push_cast
      norm_num at hd ⊢
      exact hd
    apply bound_from_center hgood ⟨hx, hy⟩ hb
    norm_num
    linarith
  · obtain ⟨j, hj, hd⟩ := choose_grid_center 0 3 (by norm_num) 128 (by decide)
      (by norm_num; exact hx.1) (by norm_num; exact hx.2)
    let x : ℤ := 3 + 6 * (j : ℤ)
    have hgood : good x 6144 137 = true := List.all_eq_true.mp cert.highBase j (List.mem_range.mpr hj)
    have hb := gridPoint_rectangle (show 0 ≤ x by dsimp [x]; omega)
      (show x ≤ 768 by dsimp [x]; omega) (by decide : (960 : ℤ) ≤ 6144) (by decide : (6144 : ℤ) ≤ 6144)
    have hn : ‖gridPoint x 6144 - s‖ ≤ 3 / 768 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have heq : (gridPoint x 6144).im = s.im := by norm_num [gridPoint, grid, hhigh]
      rw [Complex.sub_re, Complex.sub_im, heq, sub_self, abs_zero, add_zero, abs_sub_comm]
      change |s.re - (x : ℝ) / 768| ≤ _
      dsimp only [x]
      push_cast
      norm_num at hd ⊢
      exact hd
    apply bound_from_center hgood ⟨hx, hy⟩ hb
    norm_num
    linarith

private theorem boundary_positive (cert : EdgeCertificate) : type_of% @OMA.S_mo_94068.main := by
  refine mo94068_of_positive_edges (1 / 100) (by norm_num) ?_
  intro s hx hy he
  rcases he with h | h
  · exact bound_on_vertical cert hx hy h
  · exact bound_on_horizontal cert hx hy h

end Mo94068Boundary


theorem OMA.solution : type_of% @OMA.S_mo_94068.main :=
  Mo94068Boundary.boundary_positive Mo94068Boundary.edgeCertificate
