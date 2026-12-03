import OMAStatements.S_mo_195491

open MvPolynomial OMA.S_mo_195491

theorem mo195491Eval_smul {q : MvPolynomial (Fin 3) ℝ} {m : ℕ}
    (hm : q.IsHomogeneous m) (x : Fin 3 → ℝ) (t : ℝ) :
    q.eval (fun j => t * x j) = t ^ m * q.eval x := by
  classical
  rw [eval_eq, eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hc : d.degree = m := by
    rw [Finsupp.degree_eq_weight_one]
    exact hm (mem_support_iff.mp hd)
  simp only [mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, hc]
  ring

theorem mo195491Map_smul {q : Fin 3 → MvPolynomial (Fin 3) ℝ} {m : ℕ}
    (hm : ∀ i, (q i).IsHomogeneous m) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    polynomialMap q (t • x) = t ^ m • polynomialMap q x := by
  apply PiLp.ext
  intro i
  exact mo195491Eval_smul (hm i) (fun j => x j) t

theorem mo195491Global_injective {q : Fin 3 → MvPolynomial (Fin 3) ℝ} {m : ℕ}
    (hm : ∀ i, (q i).IsHomogeneous m)
    (hi : Set.InjOn (polynomialMap q) (Metric.ball 0 1)) :
    Function.Injective (polynomialMap q) := by
  intro x y he
  let t : ℝ := (‖x‖ + ‖y‖ + 1)⁻¹
  have hd : 0 < ‖x‖ + ‖y‖ + 1 := by positivity
  have ht : 0 < t := inv_pos.mpr hd
  have hn (z : EuclideanSpace ℝ (Fin 3)) (hz : ‖z‖ ≤ ‖x‖ + ‖y‖) :
      t • z ∈ Metric.ball 0 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    change (‖x‖ + ‖y‖ + 1)⁻¹ * ‖z‖ < 1
    rw [← div_eq_inv_mul, div_lt_iff₀ hd]
    linarith
  have hxy := hi (hn x (le_add_of_nonneg_right (norm_nonneg y)))
    (hn y (le_add_of_nonneg_left (norm_nonneg x))) (by
      rw [mo195491Map_smul hm, mo195491Map_smul hm, he])
  simpa [smul_smul, inv_mul_cancel₀ ht.ne'] using
    congrArg (fun z : EuclideanSpace ℝ (Fin 3) => t⁻¹ • z) hxy

abbrev mo195491Space := EuclideanSpace ℝ (Fin 3)

theorem mo195491Eval_contDiff (q : MvPolynomial (Fin 3) ℝ) :
    ContDiff ℝ ⊤ (fun x : mo195491Space => q.eval fun i => x i) := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using
      (contDiff_const : ContDiff ℝ ⊤ (fun _ : mo195491Space => a))
  | add p q hp hq => simpa only [map_add, Pi.add_def] using hp.add hq
  | mul_X p i hp =>
      have hi : ContDiff ℝ ⊤ (fun x : mo195491Space => x i) :=
        (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).contDiff
      simpa only [map_mul, eval_X] using hp.mul hi

theorem mo195491Eval_line_hasDeriv (q : MvPolynomial (Fin 3) ℝ)
    (x : mo195491Space) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => q.eval (fun i => (x + t • EuclideanSpace.single j (1 : ℝ)).ofLp i))
      ((pderiv j q).eval (fun i => x i)) 0 := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa only [eval_C, pderiv_C, map_zero] using hasDerivAt_const (0 : ℝ) a
  | add p q hp hq => simpa only [map_add, Pi.add_def] using hp.add hq
  | mul_X p i hp =>
      have hv : HasDerivAt (fun t : ℝ => (x + t • EuclideanSpace.single j (1 : ℝ)).ofLp i)
          ((EuclideanSpace.single j (1 : ℝ)) i) 0 := by
        simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_mul, id_eq] using
          (((hasDerivAt_id (0 : ℝ)).mul_const ((EuclideanSpace.single j (1 : ℝ)) i)).const_add (x i))
      by_cases hji : j = i
      · subst i
        simpa [pderiv_mul, pderiv_X, PiLp.single_apply, Pi.single_apply, Pi.mul_def, add_comm, mul_comm] using hp.mul hv
      · have hij := Ne.symm hji
        simpa [pderiv_mul, pderiv_X, PiLp.single_apply, Pi.single_apply, Pi.mul_def, add_comm, mul_comm, hji, hij] using hp.mul hv

theorem mo195491Eval_lineDeriv (q : MvPolynomial (Fin 3) ℝ)
    (x : mo195491Space) (j : Fin 3) :
    lineDeriv ℝ (fun y : mo195491Space => q.eval (fun i => y i)) x (EuclideanSpace.single j 1) =
      (pderiv j q).eval (fun i => x i) :=
  (mo195491Eval_line_hasDeriv q x j).deriv

theorem mo195491Map_continuous (p : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    Continuous (polynomialMap p) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (continuous_pi fun i => (mo195491Eval_contDiff (p i)).continuous)

open InnerProductSpace
open scoped Laplacian

theorem mo195491Eval_laplacian (q : MvPolynomial (Fin 3) ℝ) (x : mo195491Space) :
    (Δ (fun y : mo195491Space => q.eval fun i => y i)) x =
      (polynomialLaplacian q).eval (fun i => x i) := by
  let f : mo195491Space → ℝ := fun y => q.eval (fun i => y i)
  have hf : ContDiff ℝ ⊤ f := mo195491Eval_contDiff q
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have hg : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := ⊤) le_top).differentiable (by simp)
  change (Δ f) x = _
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [polynomialLaplacian, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  let e : mo195491Space := EuclideanSpace.single j (1 : ℝ)
  rw [iteratedFDeriv_two_apply]
  simp only [EuclideanSpace.basisFun_apply]
  change (fderiv ℝ (fderiv ℝ f) x e) e = _
  let ev : (mo195491Space →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e
  have h := (ev.hasFDerivAt.comp x (hg x).hasFDerivAt).hasLineDerivAt e
  have hline := h.lineDeriv
  change lineDeriv ℝ (fun z => fderiv ℝ f z e) x e = (fderiv ℝ (fderiv ℝ f) x e) e at hline
  have heq : (fun z => fderiv ℝ f z e) =
      fun z => (pderiv j q).eval (fun i => z i) := by
    funext z
    calc
      fderiv ℝ f z e = lineDeriv ℝ f z e :=
        ((hd z).hasFDerivAt.hasLineDerivAt e).lineDeriv.symm
      _ = _ := mo195491Eval_lineDeriv q z j
  rw [heq] at hline
  exact hline.symm.trans (mo195491Eval_lineDeriv (pderiv j q) x j)

theorem mo195491Second_comp {f : mo195491Space → ℝ} (hf : ContDiff ℝ ⊤ f)
    {g g' : ℝ → mo195491Space} (hg : ∀ s, HasDerivAt g (g' s) s)
    {t : ℝ} {a : mo195491Space} (ha : HasDerivAt g' a t) :
    deriv (deriv (fun s => f (g s))) t =
      (fderiv ℝ (fderiv ℝ f) (g t) (g' t)) (g' t) + fderiv ℝ f (g t) a := by
  have hd := hf.differentiable (by simp)
  have heq : deriv (fun s => f (g s)) = fun s => fderiv ℝ f (g s) (g' s) := by
    funext s
    exact ((hd (g s)).hasFDerivAt.comp_hasDerivAt s (hg s)).deriv
  rw [heq]
  have hdf := (hf.fderiv_right (m := ⊤) le_top).differentiable (by simp)
  have hchain := (hdf (g t)).hasFDerivAt.comp_hasDerivAt t (hg t)
  exact (hchain.clm_apply ha).deriv

theorem mo195491Radial_derivatives {f : mo195491Space → ℝ} {m : ℕ}
    (hf : ContDiff ℝ ⊤ f) (x : mo195491Space)
    (hscale : ∀ t : ℝ, f (t • x) = t ^ m * f x) :
    fderiv ℝ f x x = (m : ℝ) * f x ∧
      (fderiv ℝ (fderiv ℝ f) x x) x = (m : ℝ) * (↑(m - 1) : ℝ) * f x := by
  have hg (t : ℝ) : HasDerivAt (fun s : ℝ => s • x) x t := by
    simpa only [one_smul, id_eq] using (hasDerivAt_id t).smul_const x
  have heq : (fun t : ℝ => f (t • x)) = fun t => t ^ m * f x :=
    funext hscale
  have heq' : deriv (fun t : ℝ => f (t • x)) =
      fun t => (m : ℝ) * t ^ (m - 1) * f x := by
    rw [heq]
    exact funext fun t => ((hasDerivAt_pow m t).mul_const (f x)).deriv
  constructor
  · have hd := hf.differentiable (by simp)
    have h := ((hd ((1 : ℝ) • x)).hasFDerivAt.comp_hasDerivAt 1 (hg 1)).deriv
    change deriv (fun t : ℝ => f (t • x)) 1 = _ at h
    rw [heq'] at h
    simpa only [one_smul, one_pow, mul_one] using h.symm
  · have h := mo195491Second_comp hf (g := fun s : ℝ => s • x) (g' := fun _ => x)
      hg (hasDerivAt_const (1 : ℝ) x)
    rw [heq'] at h
    have h' := (((hasDerivAt_pow (m - 1) (1 : ℝ)).const_mul (m : ℝ)).mul_const (f x)).deriv
    rw [h'] at h
    simpa only [one_smul, map_zero, add_zero, one_pow, mul_one] using h.symm

theorem mo195491GreatCircle_second {f : mo195491Space → ℝ} (hf : ContDiff ℝ ⊤ f)
    (x v : mo195491Space) :
    deriv (deriv (fun t : ℝ => f (Real.cos t • x + Real.sin t • v))) 0 =
      (fderiv ℝ (fderiv ℝ f) x v) v - fderiv ℝ f x x := by
  let g (t : ℝ) := Real.cos t • x + Real.sin t • v
  let g' (t : ℝ) := (-Real.sin t) • x + Real.cos t • v
  have hg (t : ℝ) : HasDerivAt g (g' t) t :=
    ((Real.hasDerivAt_cos t).smul_const x).add ((Real.hasDerivAt_sin t).smul_const v)
  have hg' : HasDerivAt g' (-x) 0 := by
    simpa [g', Pi.add_def] using
      (((Real.hasDerivAt_sin 0).neg).smul_const x).add ((Real.hasDerivAt_cos 0).smul_const v)
  simpa [g, g', sub_eq_add_neg] using mo195491Second_comp hf hg hg'

theorem mo195491GreatCircle_eigen {q : MvPolynomial (Fin 3) ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hhom : q.IsHomogeneous m) (hharm : polynomialLaplacian q = 0)
    (b : OrthonormalBasis (Fin 3) ℝ mo195491Space) :
    let f : mo195491Space → ℝ := fun x => q.eval (fun i => x i)
    deriv (deriv (fun t : ℝ => f (Real.cos t • b 2 + Real.sin t • b 0))) 0 +
      deriv (deriv (fun t : ℝ => f (Real.cos t • b 2 + Real.sin t • b 1))) 0 =
        -(m : ℝ) * ((m : ℝ) + 1) * f (b 2) := by
  let f : mo195491Space → ℝ := fun x => q.eval (fun i => x i)
  have hf : ContDiff ℝ ⊤ f := mo195491Eval_contDiff q
  have hlap : (Δ f) (b 2) = 0 := by
    change (Δ (fun y : mo195491Space => q.eval (fun i => y i))) (b 2) = 0
    rw [mo195491Eval_laplacian, hharm, map_zero]
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f b] at hlap
  simp only [Fin.sum_univ_three, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hlap
  have hrad := mo195491Radial_derivatives hf (b 2)
    (fun t => mo195491Eval_smul hhom (fun i => (b 2) i) t)
  rw [hrad.2, Nat.cast_sub hm, Nat.cast_one] at hlap
  change deriv (deriv (fun t : ℝ => f (Real.cos t • b 2 + Real.sin t • b 0))) 0 +
      deriv (deriv (fun t : ℝ => f (Real.cos t • b 2 + Real.sin t • b 1))) 0 = _
  rw [mo195491GreatCircle_second hf, mo195491GreatCircle_second hf, hrad.1]
  nlinarith only [hlap]

open Matrix

def mo195491Trace (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  A 0 0 + A 1 1 + A 2 2

def mo195491Det2 (A B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  mo195491Trace B + 2 * (A 0 0 * A 1 1 + A 0 0 * A 2 2 + A 1 1 * A 2 2
    - A 0 1 * A 1 0 - A 0 2 * A 2 0 - A 1 2 * A 2 1)

theorem mo195491Jet_shape (B : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (k : ℝ)
    (hs : ∀ l i j, B l i j = B j i l)
    (hr : ∀ i j, B 2 i j = k * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
    (htr : ∀ i, B 0 i 0 + B 1 i 1 + B 2 i 2 = 0) :
    ∃ a b c d e f : ℝ,
      B 0 = !![a, d, k; b, e, 0; c, f, 0] ∧
      B 1 = !![d, -a, 0; e, -b, k; f, -k-c, 0] := by
  have hcol (l i : Fin 3) : B l i 2 = k * (1 : Matrix (Fin 3) (Fin 3) ℝ) i l :=
    (hs l i 2).trans (hr i l)
  have hc₀ (i : Fin 3) : B 1 i 0 = B 0 i 1 := hs 1 i 0
  have hc₁ (i : Fin 3) : B 1 i 1 = -B 0 i 0 - k * (1 : Matrix (Fin 3) (Fin 3) ℝ) i 2 := by
    have hh := htr i
    rw [hr i 2] at hh
    linarith only [hh]
  refine ⟨B 0 0 0, B 0 1 0, B 0 2 0, B 0 0 1, B 0 1 1, B 0 2 1, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hcol, Matrix.one_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hc₀, hc₁, hcol, Matrix.one_apply, sub_eq_add_neg, add_comm]

theorem mo195491No_triod {X : Type*} (f : X → ℝ) (hf : Function.Injective f)
    (γ : Fin 3 → ℝ → X) (x : X)
    (hc : ∀ i, ContinuousOn (fun t => f (γ i t)) (Set.Icc 0 1))
    (hz : ∀ i, γ i 0 = x) (hne : ∀ i, γ i 1 ≠ x)
    (hdisj : ∀ i j, i ≠ j → ∀ s t : ℝ, s ∈ Set.Ioc 0 1 → t ∈ Set.Ioc 0 1 →
      γ i s ≠ γ j t) : False := by
  let g (i : Fin 3) (t : ℝ) := f (γ i t) - f x
  have gzero (i) : g i 0 = 0 := by simp [g, hz]
  have gne (i) : g i 1 ≠ 0 := fun h => hne i (hf (sub_eq_zero.mp h))
  have hpair (i j : Fin 3) (hij : i ≠ j) (a : ℝ) (ha : a ≠ 0)
      (hi : 0 < a * g i 1) (hj : 0 < a * g j 1) : False := by
    let w := min (a * g i 1) (a * g j 1)
    have hw : 0 < w := lt_min hi hj
    have find (k : Fin 3) (hk : w ≤ a * g k 1) :
        ∃ s ∈ Set.Ioc (0 : ℝ) 1, a * g k s = w := by
      have hkcont : ContinuousOn (fun s => a * g k s) (Set.Icc 0 1) :=
        continuousOn_const.mul ((hc k).sub continuousOn_const)
      obtain ⟨s, hs, hval⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
        hkcont ⟨by simpa only [gzero, mul_zero] using hw.le, hk⟩
      refine ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, hs.2⟩, hval⟩
      intro h
      change a * g k s = w at hval
      rw [← h, gzero, mul_zero] at hval
      exact hw.ne' hval.symm
    obtain ⟨s, hs, hys⟩ := find i (min_le_left _ _)
    obtain ⟨t, ht, hyt⟩ := find j (min_le_right _ _)
    have hgt : g i s = g j t := mul_left_cancel₀ ha (hys.trans hyt.symm)
    exact hdisj i j hij s t hs ht (hf ((sub_left_inj (a := f x)).mp hgt))
  have hp (i j : Fin 3) (hij : i ≠ j) (hi : 0 < g i 1) (hj : 0 < g j 1) : False :=
    hpair i j hij 1 one_ne_zero (by simpa using hi) (by simpa using hj)
  have hn (i j : Fin 3) (hij : i ≠ j) (hi : g i 1 < 0) (hj : g j 1 < 0) : False :=
    hpair i j hij (-1) (by norm_num) (by simpa using hi) (by simpa using hj)
  rcases lt_or_gt_of_ne (gne 0) with h0 | h0
  · rcases lt_or_gt_of_ne (gne 1) with h1 | h1
    · exact hn 0 1 (by decide) h0 h1
    · rcases lt_or_gt_of_ne (gne 2) with h2 | h2
      · exact hn 0 2 (by decide) h0 h2
      · exact hp 1 2 (by decide) h1 h2
  · rcases lt_or_gt_of_ne (gne 1) with h1 | h1
    · rcases lt_or_gt_of_ne (gne 2) with h2 | h2
      · exact hn 1 2 (by decide) h1 h2
      · exact hp 0 2 (by decide) h0 h2
    · exact hp 0 1 (by decide) h0 h1

theorem mo195491Ratio_injOn {p : Fin 3 → MvPolynomial (Fin 3) ℝ} {m : ℕ}
    (hm : m ≠ 0) (hhom : ∀ i, (p i).IsHomogeneous m)
    (hi : Function.Injective (polynomialMap p))
    (L : mo195491Space →ₗ[ℝ] ℝ) (out : mo195491Space ≃ₗ[ℝ] mo195491Space) :
    Set.InjOn (fun z => (out (polynomialMap p z)) 1 / (out (polynomialMap p z)) 0)
      {z : mo195491Space | L z = 1 ∧
        (out (polynomialMap p z)) 2 = 0 ∧ 0 < (out (polynomialMap p z)) 0} := by
  intro z hz w hw he
  change L z = 1 ∧ _ ∧ _ at hz
  change L w = 1 ∧ _ ∧ _ at hw
  let a := out (polynomialMap p z)
  let b := out (polynomialMap p w)
  change a 1 / a 0 = b 1 / b 0 at he
  have ha0 : 0 < a 0 := hz.2.2
  have hb0 : 0 < b 0 := hw.2.2
  let t := a 0 / b 0
  have ht : 0 < t := div_pos ha0 hb0
  have hab : a = t • b := by
    apply PiLp.ext
    intro i
    fin_cases i
    · change a 0 = a 0 / b 0 * b 0
      exact (div_mul_cancel₀ _ hb0.ne').symm
    · change a 1 = a 0 / b 0 * b 1
      have he' := (div_eq_div_iff ha0.ne' hb0.ne').mp he
      apply mul_right_cancel₀ hb0.ne'
      calc
        a 1 * b 0 = a 0 * b 1 := by rw [he', mul_comm (b 1)]
        _ = (a 0 / b 0 * b 1) * b 0 := by
          rw [mul_right_comm, div_mul_cancel₀ _ hb0.ne']
    · change a 2 = t * b 2
      have ha2 : a 2 = 0 := hz.2.1
      have hb2 : b 2 = 0 := hw.2.1
      rw [ha2, hb2, mul_zero]
  have hp : polynomialMap p z = t • polynomialMap p w := out.injective (by
    simpa only [map_smul] using hab)
  let r : ℝ := t ^ (m : ℝ)⁻¹
  have hr : r ^ m = t := Real.rpow_inv_natCast_pow ht.le hm
  have hzw : z = r • w := hi (by rwa [mo195491Map_smul hhom, hr])
  have hL := congrArg L hzw
  rw [map_smul, hz.1, hw.1, smul_eq_mul, mul_one] at hL
  simpa [← hL] using hzw

theorem mo195491No_ratio_triod {p : Fin 3 → MvPolynomial (Fin 3) ℝ} {m : ℕ}
    (hm : m ≠ 0) (hhom : ∀ i, (p i).IsHomogeneous m)
    (hi : Function.Injective (polynomialMap p))
    (L : mo195491Space →ₗ[ℝ] ℝ) (out : mo195491Space ≃ₗ[ℝ] mo195491Space)
    (γ : Fin 3 → ℝ → mo195491Space) (x : mo195491Space)
    (hc : ∀ i, ContinuousOn (γ i) (Set.Icc 0 1))
    (hchart : ∀ i t, t ∈ Set.Icc (0 : ℝ) 1 →
        L (γ i t) = 1 ∧ (out (polynomialMap p (γ i t))) 2 = 0 ∧
          0 < (out (polynomialMap p (γ i t))) 0)
    (hz : ∀ i, γ i 0 = x) (hne : ∀ i, γ i 1 ≠ x)
    (hdisj : ∀ i j, i ≠ j → ∀ s t : ℝ, s ∈ Set.Ioc 0 1 → t ∈ Set.Ioc 0 1 →
      γ i s ≠ γ j t) : False := by
  let S : Set mo195491Space :=
    {z | L z = 1 ∧ (out (polynomialMap p z)) 2 = 0 ∧ 0 < (out (polynomialMap p z)) 0}
  let f (z : mo195491Space) := (out (polynomialMap p z)) 1 / (out (polynomialMap p z)) 0
  have hs : Set.InjOn f S := mo195491Ratio_injOn hm hhom hi L out
  have hxc : x ∈ S := by simpa [S, hz] using hchart 0 0 (by norm_num)
  let gx : S := ⟨x, hxc⟩
  let δ (i : Fin 3) (t : ℝ) : S :=
    if ht : t ∈ Set.Icc (0 : ℝ) 1 then ⟨γ i t, hchart i t ht⟩ else gx
  have hδ (i t) (ht : t ∈ Set.Icc (0 : ℝ) 1) : (δ i t).val = γ i t := by
    unfold δ
    rw [dif_pos ht]
  have hcont : Continuous fun z : mo195491Space => out (polynomialMap p z) :=
    out.toLinearMap.continuous_of_finiteDimensional.comp (mo195491Map_continuous p)
  have hc' (i : Fin 3) : ContinuousOn (fun t => f (γ i t)) (Set.Icc 0 1) := by
    have hc₀ (j : Fin 3) : ContinuousOn
        (fun t => (out (polynomialMap p (γ i t))) j) (Set.Icc 0 1) :=
      ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) j).continuous.comp hcont).comp_continuousOn (hc i)
    exact (hc₀ 1).div (hc₀ 0) (fun t ht => (hchart i t ht).2.2.ne')
  have hf : Function.Injective (fun z : S => f z.val) := by
    intro z w he
    exact Subtype.ext (hs z.property w.property he)
  apply mo195491No_triod (fun z : S => f z.val) hf δ gx
  · intro i
    apply (hc' i).congr
    intro t ht
    exact congrArg f (hδ i t ht)
  · intro i
    apply Subtype.ext
    rw [hδ i 0 (by norm_num), hz]
  · intro i h
    apply hne i
    have he := congrArg Subtype.val h
    rwa [hδ i 1 (by norm_num)] at he
  · intro i j hij s t hs' ht' h
    apply hdisj i j hij s t hs' ht'
    have he := congrArg Subtype.val h
    rwa [hδ i s ⟨hs'.1.le, hs'.2⟩, hδ j t ⟨ht'.1.le, ht'.2⟩] at he


abbrev mo195491Poly := MvPolynomial (Fin 3) ℝ

noncomputable def mo195491D (v : mo195491Space) (q : mo195491Poly) : mo195491Poly :=
  ∑ j : Fin 3, C (v j) * pderiv j q

theorem mo195491D_add (v : mo195491Space) (p q : mo195491Poly) :
    mo195491D v (p + q) = mo195491D v p + mo195491D v q := by
  simp [mo195491D, mul_add, Finset.sum_add_distrib]

theorem mo195491D_Cmul (v : mo195491Space) (a : ℝ) (q : mo195491Poly) :
    mo195491D v (C a * q) = C a * mo195491D v q := by
  simp [mo195491D, pderiv_mul, Finset.mul_sum, mul_left_comm]

theorem mo195491D_sum {ι : Type*} (v : mo195491Space) (s : Finset ι) (p : ι → mo195491Poly) :
    mo195491D v (∑ i ∈ s, p i) = ∑ i ∈ s, mo195491D v (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mo195491D]
  | insert i s hi ih => simp [hi, mo195491D_add, ih]

theorem mo195491Deval (q : mo195491Poly) (x v : mo195491Space) :
    (mo195491D v q).eval (fun j => x j) =
      fderiv ℝ (fun y : mo195491Space => q.eval (fun j => y j)) x v := by
  let f (z : mo195491Space) := q.eval fun j => z j
  have hd : Differentiable ℝ f := (mo195491Eval_contDiff q).differentiable (by simp)
  have he (j : Fin 3) : fderiv ℝ f x (EuclideanSpace.single j 1) =
      (pderiv j q).eval (fun i => x i) :=
    ((hd x).hasFDerivAt.hasLineDerivAt _).lineDeriv.symm.trans (mo195491Eval_lineDeriv q x j)
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hv := b.sum_repr v
  change _ = fderiv ℝ f x v
  conv_rhs => rw [← hv, map_sum]
  simp [mo195491D, b, he, map_smul]

theorem mo195491D_hom {q : mo195491Poly} {m : ℕ} (hm : q.IsHomogeneous m) (v : mo195491Space) :
    (mo195491D v q).IsHomogeneous (m - 1) := by
  unfold mo195491D
  apply MvPolynomial.IsHomogeneous.sum
  intro i hi
  exact hm.pderiv.C_mul _

noncomputable def mo195491Jac (p : Fin 3 → mo195491Poly) (x : mo195491Space) :
    Matrix (Fin 3) (Fin 3) ℝ := fun i j => (pderiv j (p i)).eval (fun l => x l)

theorem mo195491Jac_cont (p : Fin 3 → mo195491Poly) :
    Continuous (fun x => (mo195491Jac p x).det) := by
  apply Continuous.matrix_det
  exact continuous_pi fun i => continuous_pi fun j => (mo195491Eval_contDiff _).continuous


theorem mo195491Partial_comm (i j : Fin 3) (q : mo195491Poly) :
    pderiv i (pderiv j q) = pderiv j (pderiv i q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p l hp =>
    simp only [pderiv_mul, map_add, pderiv_X, hp]
    simp only [Pi.single_apply, Function.update_apply]
    split_ifs <;> simp <;> ring


theorem mo195491DD_comm (v w : mo195491Space) (q : mo195491Poly) :
    mo195491D v (mo195491D w q) = mo195491D w (mo195491D v q) := by
  classical
  unfold mo195491D
  simp only [map_sum, pderiv_mul, pderiv_C, zero_mul, zero_add, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [mo195491Partial_comm]
  ring

theorem mo195491PartialD_comm (i : Fin 3) (v : mo195491Space) (q : mo195491Poly) :
    pderiv i (mo195491D v q) = mo195491D v (pderiv i q) := by
  simp only [mo195491D, map_sum, pderiv_mul, pderiv_C, zero_mul, zero_add]
  exact Finset.sum_congr rfl fun j _ => congrArg (C (v j) * ·) (mo195491Partial_comm i j q)

theorem mo195491D_harm {q : mo195491Poly} (hq : polynomialLaplacian q = 0) (v : mo195491Space) :
    polynomialLaplacian (mo195491D v q) = 0 := by
  simp only [polynomialLaplacian, mo195491PartialD_comm, ← mo195491D_sum]
  change mo195491D v (polynomialLaplacian q) = 0
  simp [hq, mo195491D]


noncomputable def mo195491Output (N : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → mo195491Poly)
    (i : Fin 3) : mo195491Poly := ∑ l : Fin 3, C (N i l) * p l

theorem mo195491Out_hom {m : ℕ} {p : Fin 3 → mo195491Poly} (hp : ∀ i, (p i).IsHomogeneous m)
    (N : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) : (mo195491Output N p i).IsHomogeneous m := by
  apply IsHomogeneous.sum
  intro l hl
  exact (hp l).C_mul _

theorem mo195491Out_harm {p : Fin 3 → mo195491Poly} (hp : ∀ i, polynomialLaplacian (p i) = 0)
    (N : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    polynomialLaplacian (mo195491Output N p i) = 0 := by
  classical
  simp only [mo195491Output, polynomialLaplacian, map_sum, pderiv_mul, pderiv_C, zero_mul,
    zero_add]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  change ∑ l : Fin 3, C (N i l) * polynomialLaplacian (p l) = 0
  simp [hp]

noncomputable def mo195491Frame (b : OrthonormalBasis (Fin 3) ℝ mo195491Space) :
    Matrix (Fin 3) (Fin 3) ℝ := fun i j => b j i

theorem mo195491Frame_orth (b : OrthonormalBasis (Fin 3) ℝ mo195491Space) :
    (mo195491Frame b).transpose * mo195491Frame b = 1 := by
  ext i j
  change (∑ l : Fin 3, b i l * b j l) = _
  have h := b.inner_eq_ite i j
  simpa [PiLp.inner_apply, RCLike.inner_apply, mul_comm, Matrix.one_apply] using h

noncomputable def mo195491Entries (N : Matrix (Fin 3) (Fin 3) ℝ)
    (b : OrthonormalBasis (Fin 3) ℝ mo195491Space) (p : Fin 3 → mo195491Poly) (i j : Fin 3) :
    mo195491Poly := mo195491D (b j) (mo195491Output N p i)

theorem mo195491Entry_matrix (N : Matrix (Fin 3) (Fin 3) ℝ)
    (b : OrthonormalBasis (Fin 3) ℝ mo195491Space) (p : Fin 3 → mo195491Poly) (x : mo195491Space) :
    (fun i j => (mo195491Entries N b p i j).eval (fun l => x l)) =
      (N * mo195491Jac p x * mo195491Frame b : Matrix (Fin 3) (Fin 3) ℝ) := by
  classical
  ext i j
  simp only [mo195491Entries, mo195491D, mo195491Output, map_sum, pderiv_mul, pderiv_C, zero_mul,
    zero_add, map_mul, eval_C, Matrix.mul_apply, mo195491Jac, mo195491Frame]
  apply Finset.sum_congr rfl
  intro l hl
  ring

theorem mo195491Frame_unit (b : OrthonormalBasis (Fin 3) ℝ mo195491Space) :
    IsUnit (mo195491Frame b).det := by
  have he := congrArg Matrix.det (mo195491Frame_orth b)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at he
  apply isUnit_iff_ne_zero.mpr
  intro h
  simp [h] at he


theorem mo195491DD_trace (b : OrthonormalBasis (Fin 3) ℝ mo195491Space) (q : mo195491Poly) :
    ∑ l : Fin 3, mo195491D (b l) (mo195491D (b l) q) = polynomialLaplacian q := by
  classical
  have he := mul_eq_one_comm.mp (mo195491Frame_orth b)
  have hc (i j : Fin 3) : (∑ l : Fin 3, b l i * b l j) = if i = j then 1 else 0 := by
    simpa [mo195491Frame, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun he i) j
  simp only [mo195491D, map_sum, pderiv_mul, pderiv_C, zero_mul, zero_add, Finset.mul_sum,
    ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  unfold polynomialLaplacian
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← map_sum, hc]
  simp [apply_ite]

theorem mo195491EulerD {q : mo195491Poly} {k : ℕ} (h : q.IsHomogeneous k) (x : mo195491Space) :
    (mo195491D x q).eval (fun j => x j) = (k : ℝ) * q.eval (fun j => x j) := by
  rw [mo195491Deval]
  exact (mo195491Radial_derivatives (mo195491Eval_contDiff q) x
    (fun t => mo195491Eval_smul h (fun j => x j) t)).1


theorem mo195491Basis_at (x : mo195491Space) (hx : ‖x‖ = 1) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ mo195491Space, b 2 = x := by
  classical
  let S : Set mo195491Space := {x}
  have hon : Orthonormal ℝ (fun i : S => i.val) := by
    apply orthonormal_iff_ite.mpr
    intro i j
    have hi : i.val = x := i.property
    have hj : j.val = x := j.property
    have hij := Subtype.ext (hi.trans hj.symm)
    simp [hi, hj, hij, real_inner_self_eq_norm_sq, hx]
  obtain ⟨T, b, hST, hb⟩ := hon.exists_orthonormalBasis_extension
  let i : T := ⟨x, hST (Set.mem_singleton x)⟩
  let e := b.toBasis.indexEquiv (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let c := b.reindex e
  refine ⟨c.reindex (Equiv.swap (e i) 2), ?_⟩
  simp [c, OrthonormalBasis.reindex_apply, hb, i]


structure Mo195491CurveJet (f : ℝ → ℝ) (a b c : ℝ) : Prop where
  val : f 0 = a
  diff : Differentiable ℝ f
  first : HasDerivAt f b 0
  second : HasDerivAt (deriv f) c 0

theorem Mo195491CurveJet.mul {f g : ℝ → ℝ} {a b c u v w : ℝ}
    (h : Mo195491CurveJet f a b c) (k : Mo195491CurveJet g u v w) :
    Mo195491CurveJet (fun t => f t * g t) (a * u) (b * u + a * v)
      ((c * u + b * v) + (b * v + a * w)) := by
  refine ⟨by rw [h.val, k.val], h.diff.mul k.diff, ?_, ?_⟩
  · simpa only [Pi.mul_def, Pi.add_def, h.val, k.val] using h.first.mul k.first
  · have eq : deriv (fun t => f t * g t) =
        fun t => deriv f t * g t + f t * deriv g t :=
      funext fun t => deriv_mul (h.diff t) (k.diff t)
    rw [eq]
    simpa only [Pi.mul_def, Pi.add_def, h.val, k.val, h.first.deriv, k.first.deriv] using
      (h.second.mul k.first).add (h.first.mul k.second)

theorem Mo195491CurveJet.add {f g : ℝ → ℝ} {a b c u v w : ℝ}
    (h : Mo195491CurveJet f a b c) (k : Mo195491CurveJet g u v w) :
    Mo195491CurveJet (fun t => f t + g t) (a + u) (b + v) (c + w) := by
  refine ⟨by rw [h.val, k.val], h.diff.add k.diff, h.first.add k.first, ?_⟩
  have eq : deriv (fun t => f t + g t) = fun t => deriv f t + deriv g t :=
    funext fun t => deriv_add (h.diff t) (k.diff t)
  rw [eq]
  exact h.second.add k.second

theorem Mo195491CurveJet.sub {f g : ℝ → ℝ} {a b c u v w : ℝ}
    (h : Mo195491CurveJet f a b c) (k : Mo195491CurveJet g u v w) :
    Mo195491CurveJet (fun t => f t - g t) (a - u) (b - v) (c - w) := by
  refine ⟨by rw [h.val, k.val], h.diff.sub k.diff, h.first.sub k.first, ?_⟩
  have eq : deriv (fun t => f t - g t) = fun t => deriv f t - deriv g t :=
    funext fun t => deriv_sub (h.diff t) (k.diff t)
  rw [eq]
  exact h.second.sub k.second

theorem mo195491CurveDet (f : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (B C : Matrix (Fin 3) (Fin 3) ℝ)
    (h : ∀ i j, Mo195491CurveJet (fun t => f t i j) ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
      (B i j) (C i j)) :
    Mo195491CurveJet (fun t => (f t).det) 1 (mo195491Trace B) (mo195491Det2 B C) := by
  simp only [Matrix.det_fin_three]
  let T (i j k : Fin 3) := (((h 0 i).mul (h 1 j)).mul (h 2 k))
  have H := (((((T 0 1 2).sub (T 0 2 1)).sub (T 1 0 2)).add (T 1 2 0)).add (T 2 0 1)).sub (T 2 1 0)
  convert H using 1 <;> simp [Matrix.one_apply, mo195491Det2, mo195491Trace] <;> ring

theorem mo195491Second_nonneg {g : ℝ → ℝ} {a b c : ℝ} (h : Mo195491CurveJet g a b c)
    (hm : IsLocalMin g 0) : 0 ≤ c := by
  by_contra! hneg
  have he := h.second.tendsto_slope_zero_right.eventually_lt_const hneg
  have hd : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), deriv g t < 0 := by
    filter_upwards [he, self_mem_nhdsWithin] with t ht ht'
    have htpos : 0 < t := ht'
    simp only [zero_add, hm.deriv_eq_zero, sub_zero, smul_eq_mul] at ht
    exact lt_of_not_ge (fun hn => ht.not_ge (mul_nonneg (inv_pos.mpr htpos).le hn))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    ((eventually_nhdsWithin_iff.mp hd).and hm)
  let t := r / 2
  have ht : 0 < t := half_pos hr
  have htr : t < r := half_lt_self hr
  have hh (s : ℝ) (hs : 0 ≤ s) (hsr : s < r) := hball (y := s)
    (by simpa [Real.dist_eq, abs_of_nonneg hs] using hsr)
  have hg := (hh t ht.le htr).2
  obtain ⟨u, hu, heq⟩ := exists_deriv_eq_slope g ht h.diff.continuous.continuousOn h.diff.differentiableOn
  have hdu := (hh u hu.1.le (hu.2.trans htr)).1 hu.1
  rw [heq] at hdu
  exact hdu.not_ge (div_nonneg (sub_nonneg.mpr hg) (by linarith))


noncomputable def mo195491Circle (b : OrthonormalBasis (Fin 3) ℝ mo195491Space) (l : Fin 3) (t : ℝ) :
    mo195491Space := Real.cos t • b 2 + Real.sin t • b l

theorem mo195491Circle_norm (b : OrthonormalBasis (Fin 3) ℝ mo195491Space) {l : Fin 3}
    (hl : 2 ≠ l) (t : ℝ) : ‖mo195491Circle b l t‖ = 1 := by
  have he := b.inner_eq_ite 2 l
  have hnorm := norm_add_sq_real (Real.cos t • b 2) (Real.sin t • b l)
  simp [norm_smul, b.norm_eq_one, real_inner_smul_left, real_inner_smul_right,
    he, hl, sq_abs] at hnorm
  change ‖Real.cos t • b 2 + Real.sin t • b l‖ = 1
  rcases hnorm with hh | hh
  · exact hh
  · linarith [norm_nonneg (Real.cos t • b 2 + Real.sin t • b l)]

theorem mo195491Circle_jet (q : mo195491Poly)
    (b : OrthonormalBasis (Fin 3) ℝ mo195491Space) (l : Fin 3) :
    let f := fun t => q.eval fun j => mo195491Circle b l t j
    Mo195491CurveJet f (q.eval (fun j => b 2 j)) ((mo195491D (b l) q).eval (fun j => b 2 j))
      (deriv (deriv f) 0) := by
  let g := mo195491Circle b l
  let f (z : mo195491Space) := q.eval fun j => z j
  have hg : ContDiff ℝ ⊤ g := (Real.contDiff_cos.smul contDiff_const).add
    (Real.contDiff_sin.smul contDiff_const)
  have hf : ContDiff ℝ ⊤ (f ∘ g) := (mo195491Eval_contDiff q).comp hg
  have hz : g 0 = b 2 := by simp [g, mo195491Circle]
  have hgd : HasDerivAt g (b l) 0 := by
    change HasDerivAt (fun t : ℝ => Real.cos t • b 2 + Real.sin t • b l) (b l) 0
    simpa only [Pi.add_def, Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, one_smul, zero_add] using
      (((Real.hasDerivAt_cos 0).smul_const (b 2)).add ((Real.hasDerivAt_sin 0).smul_const (b l)))
  change Mo195491CurveJet (f ∘ g) _ _ _
  refine ⟨by simp [Function.comp_def, hz, f], hf.differentiable (by simp), ?_, ?_⟩
  · have h := (((mo195491Eval_contDiff q).differentiable (by simp) (g 0)).hasFDerivAt).comp_hasDerivAt
      0 hgd
    simpa only [hz, mo195491Deval, Function.comp_def, f] using h
  · exact (((hf.of_le le_top).deriv' (n := 1)).differentiable (by simp) 0).hasDerivAt

noncomputable def mo195491At (A : Fin 3 → Fin 3 → mo195491Poly) (x : mo195491Space) :
    Matrix (Fin 3) (Fin 3) ℝ := fun i j => (A i j).eval (fun l => x l)

theorem mo195491Minimum_impossible (k : ℕ) (hk : 1 ≤ k)
    (b : OrthonormalBasis (Fin 3) ℝ mo195491Space) (q : Fin 3 → mo195491Poly)
    (hq : ∀ i, (q i).IsHomogeneous (k + 1)) (hqh : ∀ i, polynomialLaplacian (q i) = 0)
    (A : Fin 3 → Fin 3 → mo195491Poly)
    (ha : ∀ i j, A i j = mo195491D (b j) (q i))
    (hid : mo195491At A (b 2) = 1)
    (hmin : ∀ x : mo195491Space, ‖x‖ = 1 → 1 ≤ |(mo195491At A x).det|) : False := by
  let B (l : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
    fun i j => (mo195491D (b l) (A i j)).eval (fun s => b 2 s)
  let C (l : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
    fun i j => deriv (deriv (fun t => mo195491At A (mo195491Circle b l t) i j)) 0
  have hi (i j : Fin 3) : (A i j).eval (fun s => b 2 s) = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j :=
    congrFun (congrFun hid i) j
  have hhom (i j) : (A i j).IsHomogeneous k := by simpa [ha] using mo195491D_hom (hq i) (b j)
  have hharm (i j) : polynomialLaplacian (A i j) = 0 := by rw [ha]; exact mo195491D_harm (hqh i) _
  have hsym (l i j) : B l i j = B j i l := by
    change (mo195491D _ (A i j)).eval _ = (mo195491D _ (A i l)).eval _
    rw [ha, ha, mo195491DD_comm]
  have hrad (i j) : B 2 i j = (k : ℝ) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j :=
    (mo195491EulerD (hhom i j) (b 2)).trans (by rw [hi])
  have htrace (i) : B 0 i 0 + B 1 i 1 + B 2 i 2 = 0 := by
    have h := congrArg (eval (fun s => b 2 s)) ((mo195491DD_trace b (q i)).trans (hqh i))
    simpa [B, ha, Fin.sum_univ_three] using h
  obtain ⟨a, a₁, c, d, e, f, he₀, he₁⟩ := mo195491Jet_shape B k hsym hrad htrace
  have hc (i j : Fin 3) : C 0 i j + C 1 i j =
      -(k : ℝ) * ((k : ℝ) + 1) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    simpa only [C, mo195491At, mo195491Circle, hi] using
      mo195491GreatCircle_eigen hk (hhom i j) (hharm i j) b
  have ht : mo195491Trace (C 0) + mo195491Trace (C 1) = -3 * (k : ℝ) * (k + 1) := by
    have h0 := hc 0 0
    have h1 := hc 1 1
    have h2 := hc 2 2
    simp at h0 h1 h2
    unfold mo195491Trace
    linarith
  have hjet (l : Fin 3) := mo195491CurveDet (fun t => mo195491At A (mo195491Circle b l t))
    (B l) (C l) (fun i j => by rw [← hi i j]; exact mo195491Circle_jet (A i j) b l)
  have hcrit (l : Fin 3) (hl : 2 ≠ l) :
      mo195491Trace (B l) = 0 ∧ 0 ≤ mo195491Det2 (B l) (C l) := by
    let g (t : ℝ) := (mo195491At A (mo195491Circle b l t)).det
    have h : Mo195491CurveJet g 1 _ _ := hjet l
    have hp : ∀ᶠ t in nhds (0 : ℝ), 0 < g t :=
      h.diff.continuous.continuousAt.eventually (lt_mem_nhds (by rw [h.val]; norm_num))
    have hm : IsLocalMin g 0 := by
      filter_upwards [hp] with t hgt
      rw [h.val]
      rw [← abs_of_pos hgt]
      exact hmin (mo195491Circle b l t) (mo195491Circle_norm b hl t)
    exact ⟨h.first.deriv.symm.trans hm.deriv_eq_zero, mo195491Second_nonneg h hm⟩
  obtain ⟨ht0, hs0⟩ := hcrit 0 (by decide)
  obtain ⟨ht1, hs1⟩ := hcrit 1 (by decide)
  rw [he₀] at ht0 hs0
  rw [he₁] at ht1 hs1
  simp [mo195491Trace] at ht0 ht1
  simp [mo195491Det2] at hs0 hs1
  have he : e = -a := by linarith
  have hd : d = a₁ := by linarith
  rw [he, hd] at hs0 hs1
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  nlinarith only [ht, hs0, hs1, sq_nonneg (k : ℝ), sq_nonneg a, sq_nonneg a₁, hk']

theorem mo195491Singular {m : ℕ} (hm : 3 ≤ m) {p : Fin 3 → mo195491Poly}
    (hhom : ∀ i, (p i).IsHomogeneous m) (hharm : ∀ i, polynomialLaplacian (p i) = 0) :
    ∃ x : mo195491Space, ‖x‖ = 1 ∧ (mo195491Jac p x).det = 0 := by
  obtain ⟨x, hx, hmin⟩ := (isCompact_sphere (0 : mo195491Space) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr (by norm_num)) (mo195491Jac_cont p).abs.continuousOn
  have hx' : ‖x‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hx
  refine ⟨x, hx', ?_⟩
  by_contra hn
  obtain ⟨b, hb⟩ := mo195491Basis_at x hx'
  let M := mo195491Jac p x * mo195491Frame b
  let N := M⁻¹
  have hM : IsUnit M.det := by
    change IsUnit (_ * _ : Matrix (Fin 3) (Fin 3) ℝ).det
    rw [Matrix.det_mul]
    exact (isUnit_iff_ne_zero.mpr hn).mul (mo195491Frame_unit b)
  let A := mo195491Entries N b p
  have he (y) : mo195491At A y = N * mo195491Jac p y * mo195491Frame b :=
    mo195491Entry_matrix N b p y
  have hid : mo195491At A x = 1 := by
    rw [he, Matrix.mul_assoc]
    exact Matrix.nonsing_inv_mul M hM
  have hs (y : mo195491Space) (hy : ‖y‖ = 1) : 1 ≤ |(mo195491At A y).det| := by
    have hc : |(mo195491Jac p x).det| ≤ |(mo195491Jac p y).det| :=
      isMinOn_iff.mp hmin y (by simpa only [Metric.mem_sphere, dist_zero_right] using hy)
    calc
      1 = |(mo195491At A x).det| := by rw [hid, Matrix.det_one, abs_one]
      _ ≤ |(mo195491At A y).det| := by
        simp only [he, Matrix.det_mul, abs_mul]
        gcongr
  cases m with
  | zero => omega
  | succ k =>
    exact mo195491Minimum_impossible k (by omega) b (mo195491Output N p)
      (mo195491Out_hom hhom N) (mo195491Out_harm hharm N) A (fun _ _ => rfl) (hb.symm ▸ hid) hs


noncomputable def mo195491Line (v x : mo195491Space) : mo195491Poly →+* Polynomial ℝ :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (v i) + Polynomial.X * Polynomial.C (x i))

theorem mo195491Line_eval (v x : mo195491Space) (q : mo195491Poly) (t : ℝ) :
    (mo195491Line v x q).eval t = q.eval (fun i => (v + t • x) i) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [mo195491Line]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul, eval_X]
    apply congrArg (fun z : ℝ => p.eval (fun j => (v + t • x) j) * z)
    simp [mo195491Line, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

theorem mo195491D_mul (x : mo195491Space) (p q : mo195491Poly) :
    mo195491D x (p * q) = mo195491D x p * q + p * mo195491D x q := by
  simp only [mo195491D, pderiv_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  apply congrArg₂ (· + ·) <;> apply Finset.sum_congr rfl <;> intros <;> ring

theorem mo195491Line_deriv (v x : mo195491Space) (q : mo195491Poly) :
    Polynomial.derivative (mo195491Line v x q) = mo195491Line v x (mo195491D x q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [mo195491Line, mo195491D]
  | add p q hp hq => simp [mo195491D_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, mo195491D_mul, map_add, map_mul, map_mul]
    congr 2
    simp [mo195491Line, mo195491D, pderiv_X, Pi.single_apply, Finset.sum_ite_eq']

noncomputable def mo195491Coeff (x : mo195491Space) (j : ℕ) (q : mo195491Poly) : mo195491Poly :=
  (mo195491D x)^[j] q

theorem mo195491Coeff_succ (x : mo195491Space) (j : ℕ) (q : mo195491Poly) :
    mo195491Coeff x (j + 1) q = mo195491D x (mo195491Coeff x j q) :=
  Function.iterate_succ_apply' _ _ _

theorem mo195491Coeff_hom {q : mo195491Poly} {m : ℕ} (hm : q.IsHomogeneous m) (x : mo195491Space)
    (j : ℕ) : (mo195491Coeff x j q).IsHomogeneous (m - j) := by
  induction j with
  | zero => simpa [mo195491Coeff] using hm
  | succ j ih => rw [mo195491Coeff_succ]; exact mo195491D_hom ih _

theorem mo195491Coeff_harm {q : mo195491Poly} (hh : polynomialLaplacian q = 0) (x : mo195491Space)
    (j : ℕ) : polynomialLaplacian (mo195491Coeff x j q) = 0 := by
  induction j with
  | zero => exact hh
  | succ j ih => rw [mo195491Coeff_succ]; exact mo195491D_harm ih _

theorem mo195491Line_coeff (x v : mo195491Space) (q : mo195491Poly) (j : ℕ) :
    (mo195491Line v x q).coeff j * (j.factorial : ℝ) =
      (mo195491Coeff x j q).eval (fun i => v i) := by
  induction j generalizing q with
  | zero => simpa [mo195491Coeff, Polynomial.coeff_zero_eq_eval_zero] using mo195491Line_eval v x q 0
  | succ j ih =>
    have h := ih (mo195491D x q)
    rw [← mo195491Line_deriv, Polynomial.coeff_derivative] at h
    change _ = (mo195491Coeff x j (mo195491D x q)).eval _
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    convert h using 1 <;> ring


theorem mo195491Const_D {q : mo195491Poly} (hq : q.IsHomogeneous 0) (x : mo195491Space) :
    mo195491D x q = 0 := by
  have he : q = C (q.eval (fun _ => 0)) := by
    apply MvPolynomial.funext
    intro v
    simpa using (mo195491Eval_smul hq v 0).symm
  rw [he]
  simp [mo195491D]

theorem mo195491Top {q : mo195491Poly} {m : ℕ} (hm : q.IsHomogeneous m) (hne : q ≠ 0)
    (x : mo195491Space) : ∃ s ≤ m, mo195491Coeff x s q ≠ 0 ∧ mo195491Coeff x (s+1) q = 0 := by
  classical
  have hex : ∃ n, mo195491Coeff x n q = 0 := by
    refine ⟨m+1, ?_⟩
    rw [mo195491Coeff_succ]
    exact mo195491Const_D (by simpa using mo195491Coeff_hom hm x m) x
  have hb : Nat.find hex ≤ m+1 := Nat.find_min' hex (by
    rw [mo195491Coeff_succ]
    exact mo195491Const_D (by simpa using mo195491Coeff_hom hm x m) x)
  obtain ⟨s, hs⟩ : ∃ s, Nat.find hex = s + 1 := by
    cases hn : Nat.find hex with
    | zero =>
      have h0 : mo195491Coeff x (Nat.find hex) q = 0 := Nat.find_spec hex
      rw [hn] at h0
      exact (hne h0).elim
    | succ k => exact ⟨k, rfl⟩
  exact ⟨s, by omega, Nat.find_min hex (m := s) (by omega), hs ▸ Nat.find_spec hex⟩

theorem mo195491Coeff_vanish {q : mo195491Poly} {x : mo195491Space} {s : ℕ}
    (hs : mo195491Coeff x (s+1) q = 0) {j : ℕ} (hj : s < j) : mo195491Coeff x j q = 0 := by
  induction j, hj using Nat.le_induction with
  | base => exact hs
  | succ j hj ih => simp [mo195491Coeff_succ, ih, mo195491D]

noncomputable def mo195491Blow (q : mo195491Poly) (x : mo195491Space) (s : ℕ) (r : ℝ)
    (v : mo195491Space) : ℝ :=
  ∑ j ∈ Finset.range (s+1), (mo195491Coeff x j q).eval (fun i => v i) / (j.factorial : ℝ) * r^(s-j)

theorem mo195491Blow_eq {q : mo195491Poly} {m s : ℕ} (hm : q.IsHomogeneous m) (x : mo195491Space)
    (hs : s ≤ m) (hz : mo195491Coeff x (s+1) q = 0) (v : mo195491Space) (r : ℝ) :
    q.eval (fun i => (x + r • v) i) = r^(m-s) * mo195491Blow q x s r v := by
  let f := mo195491Line (r • v) x q
  have hdeg : f.natDegree ≤ s := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    have H := mo195491Line_coeff x (r • v) q j
    rw [mo195491Coeff_vanish hz hj, map_zero] at H
    exact (mul_eq_zero.mp H).resolve_right (by positivity)
  have he : q.eval (fun i => (x + r • v) i) = f.eval 1 := by
    simp [f, mo195491Line_eval, add_comm]
  rw [he, Polynomial.eval_eq_sum, f.sum_over_range' (f := fun e a => a * (1:ℝ)^e)
    (by simp) (s+1) (by omega), mo195491Blow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ s := by simpa using hj
  have h := mo195491Line_coeff x (r • v) q j
  change f.coeff j * _ = _ at h
  change f.coeff j * _ = (mo195491Coeff x j q).eval (fun i => r * v i) at h
  rw [mo195491Eval_smul (mo195491Coeff_hom hm x j)] at h
  have hpow : m - j = (m-s) + (s-j) := by omega
  rw [hpow, pow_add] at h
  simp only [one_pow, mul_one]
  field_simp
  nlinarith only [h]

theorem mo195491Blow_zero (q : mo195491Poly) (x v : mo195491Space) (s : ℕ) :
    mo195491Blow q x s 0 v = (mo195491Coeff x s q).eval (fun i => v i) / (s.factorial : ℝ) := by
  rw [mo195491Blow, Finset.sum_eq_single s]
  · simp
  · intro j hj hjs
    have hj' : j < s := by have := Finset.mem_range.mp hj; omega
    simp [zero_pow (show s-j ≠ 0 by omega)]
  · simp

theorem mo195491Blow_smooth (q : mo195491Poly) (x : mo195491Space) (s : ℕ)
    (v : ℝ → mo195491Space) (hv : ContDiff ℝ ⊤ v) :
    ContDiff ℝ ⊤ (fun z : ℝ × ℝ => mo195491Blow q x s z.1 (v z.2)) := by
  apply ContDiff.sum
  intro i hi
  exact ((((mo195491Eval_contDiff _).comp (hv.comp contDiff_snd)).div_const _).mul
    (contDiff_fst.pow _))


theorem mo195491Top_order {q : mo195491Poly} {m s : ℕ} (hm : q.IsHomogeneous m) (x : mo195491Space)
    (hs : s ≤ m) (hn : mo195491Coeff x s q ≠ 0) (hz : mo195491Coeff x (s+1) q = 0)
    (hx : q.eval (fun i => x i) = 0)
    (hd : ∀ i, (pderiv i q).eval (fun j => x j) = 0) : 2 ≤ m - s := by
  by_contra! hsmall
  apply hn
  apply MvPolynomial.funext
  intro w
  let v : mo195491Space := WithLp.toLp 2 w
  have he (r : ℝ) := mo195491Blow_eq hm x hs hz v r
  have hb : mo195491Blow q x s 0 v = 0 := by
    rcases (show m-s = 0 ∨ m-s = 1 by omega) with h | h
    · simpa [h, hx] using (he 0).symm
    · let f (z : mo195491Space) := q.eval fun i => z i
      have hg : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
        simpa [Pi.add_def] using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add x)
      have hd' := (((mo195491Eval_contDiff q).differentiable (by simp) (x + (0:ℝ) • v)).hasFDerivAt).comp_hasDerivAt 0 hg
      have hd0 : HasDerivAt (fun r : ℝ => f (x + r • v)) 0 0 := by
        simpa only [zero_smul, add_zero, ← mo195491Deval, mo195491D, map_sum, map_mul, hd, mul_zero,
          Finset.sum_const_zero, Function.comp_def, f] using hd'
      have hsm := (mo195491Blow_smooth q x s (fun _ => v) contDiff_const).comp
        (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ))))
      have hb' : DifferentiableAt ℝ (fun r : ℝ => mo195491Blow q x s r v) 0 :=
        hsm.differentiable (by simp) 0
      have H := (hasDerivAt_id (0:ℝ)).mul hb'.hasDerivAt
      have eq : (fun r : ℝ => f (x + r • v)) = fun r => r * mo195491Blow q x s r v :=
        funext fun r => by simpa [f, h] using he r
      rw [eq] at hd0
      simpa using H.unique hd0
  rw [mo195491Blow_zero, div_eq_zero_iff] at hb
  exact (hb.resolve_right (by positivity)).trans (map_zero _).symm


theorem mo195491No_germs {p : Fin 3 → mo195491Poly} {m : ℕ}
    (hm : m ≠ 0) (hhom : ∀ i, (p i).IsHomogeneous m) (hi : Function.Injective (polynomialMap p))
    (L : mo195491Space →ₗ[ℝ] ℝ) (out : mo195491Space ≃ₗ[ℝ] mo195491Space)
    (x : mo195491Space) (hx : L x = 1) (hpos : 0 < out (polynomialMap p x) 0)
    (v : Fin 3 → ℝ → mo195491Space)
    (hc : ∀ i, ∀ᶠ r in nhds (0 : ℝ), ContinuousAt (v i) r)
    (hsep : Function.Injective (fun i => v i 0))
    (hn : ∀ i r, ‖v i r‖ = 1) (hL : ∀ i r, L (v i r) = 0)
    (hz : ∀ i, ∀ᶠ r in nhds (0 : ℝ), out (polynomialMap p (x + r • v i r)) 2 = 0) : False := by
  let g (i : Fin 3) (r : ℝ) := x + r • v i r
  have hc0 (i : Fin 3) := (hc i).self_of_nhds
  have hgc (i : Fin 3) (r : ℝ) (h : ContinuousAt (v i) r) : ContinuousAt (g i) r :=
    continuousAt_const.add (continuousAt_id.smul h)
  have he (i : Fin 3) : ∀ᶠ r in nhds (0 : ℝ), 0 < out (polynomialMap p (g i r)) 0 := by
    have H := ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) 0).continuous.comp
      (out.toLinearMap.continuous_of_finiteDimensional.comp (mo195491Map_continuous p))).continuousAt.comp
      (hgc i 0 (hc0 i))
    exact H.eventually (lt_mem_nhds (by simpa [g] using hpos))
  have hs (i j : Fin 3) : ∀ᶠ r in nhds (0 : ℝ), i ≠ j → v i r ≠ v j r := by
    by_cases hij : i = j
    · simp [hij]
    · have hne : v i 0 ≠ v j 0 := fun h => hij (hsep h)
      filter_upwards [((hc0 i).sub (hc0 j)).eventually
        (isOpen_ne.mem_nhds (sub_ne_zero.mpr hne))] with r hr
      exact fun _ => sub_ne_zero.mp hr
  have hall := ((Filter.eventually_all.mpr hc).and (Filter.eventually_all.mpr hz)).and
    ((Filter.eventually_all.mpr he).and (Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hs i)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hall
  let a := ε / 2
  have ha : 0 < a := half_pos hε
  have hsmall (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : dist (a * t) 0 < ε := by
    have hn' := mul_nonneg ha.le ht.1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hn']
    exact (mul_le_of_le_one_right ha.le ht.2).trans_lt (half_lt_self hε)
  let γ (i : Fin 3) (t : ℝ) := g i (a * t)
  have hdist (i : Fin 3) (t : ℝ) (ht : 0 ≤ t) : ‖γ i t - x‖ = a * t := by
    simp only [γ, g, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hn, mul_one, abs_of_nonneg (mul_nonneg ha.le ht)]
  apply mo195491No_ratio_triod hm hhom hi L out γ x
  · intro i t ht
    exact ((hgc i _ ((hball (hsmall t ht)).1.1 i)).comp
      (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  · intro i t ht
    exact ⟨by simp [γ, g, map_add, map_smul, hx, hL],
      (hball (hsmall t ht)).1.2 i, (hball (hsmall t ht)).2.1 i⟩
  · intro i
    simp [γ, g]
  · intro i hh
    have hd := hdist i 1 (by norm_num)
    rw [hh, sub_self, norm_zero, mul_one] at hd
    exact ha.ne hd
  · intro i j hij s t hs' ht' hEq
    have hst : s = t := by
      have h := hdist i s hs'.1.le
      rw [hEq, hdist j t ht'.1.le] at h
      exact mul_left_cancel₀ ha.ne' h.symm
    subst t
    have hnz : a * s ≠ 0 := (mul_pos ha hs'.1).ne'
    have hvs : (a * s) • v i (a * s) = (a * s) • v j (a * s) := add_left_cancel hEq
    have hv := congrArg (fun z : mo195491Space => (a * s)⁻¹ • z) hvs
    simp only [smul_smul, inv_mul_cancel₀ hnz, one_smul] at hv
    exact (hball (hsmall s ⟨hs'.1.le, hs'.2⟩)).2.2 i j hij hv


noncomputable def mo195491U (b : OrthonormalBasis (Fin 3) ℝ mo195491Space) (t : ℝ) :
    mo195491Space := Real.cos t • b 0 + Real.sin t • b 1

noncomputable def mo195491W (b : OrthonormalBasis (Fin 3) ℝ mo195491Space) (t : ℝ) :
    mo195491Space := (-Real.sin t) • b 0 + Real.cos t • b 1

theorem mo195491U_smooth (b : OrthonormalBasis (Fin 3) ℝ mo195491Space) :
    ContDiff ℝ ⊤ (mo195491U b) :=
  (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

theorem mo195491U_diff (b : OrthonormalBasis (Fin 3) ℝ mo195491Space) (t : ℝ) :
    HasDerivAt (mo195491U b) (mo195491W b t) t :=
  ((Real.hasDerivAt_cos t).smul_const (b 0)).add ((Real.hasDerivAt_sin t).smul_const (b 1))

theorem mo195491W_diff (b : OrthonormalBasis (Fin 3) ℝ mo195491Space) (t : ℝ) :
    HasDerivAt (mo195491W b) (-mo195491U b t) t := by
  change HasDerivAt (fun s : ℝ => (-Real.sin s) • b 0 + Real.cos s • b 1)
    (-(Real.cos t • b 0 + Real.sin t • b 1)) t
  simpa only [Pi.neg_apply, Pi.add_def, neg_add, neg_smul] using
    (((Real.hasDerivAt_sin t).neg).smul_const (b 0)).add ((Real.hasDerivAt_cos t).smul_const (b 1))

theorem mo195491U_norm (b : OrthonormalBasis (Fin 3) ℝ mo195491Space) (t : ℝ) :
    ‖mo195491U b t‖ = 1 := by
  have hh := norm_add_sq_real (Real.cos t • b 0) (Real.sin t • b 1)
  simp [norm_smul, b.norm_eq_one, real_inner_smul_left, real_inner_smul_right,
    b.inner_eq_ite, sq_abs] at hh
  rcases hh with hh | hh
  · exact hh
  · linarith [norm_nonneg (Real.cos t • b 0 + Real.sin t • b 1)]

theorem mo195491Hessian_apply {f : mo195491Space → ℝ} (hf : ContDiff ℝ ⊤ f)
    (v x : mo195491Space) :
    (fderiv ℝ (fderiv ℝ f) x v) v = fderiv ℝ (fun y => fderiv ℝ f y v) x v := by
  have H : Differentiable ℝ (fderiv ℝ f) := (hf.fderiv_right (m := ⊤) le_top).differentiable (by simp)
  let ev : (mo195491Space →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have h := (ev.hasFDerivAt.comp x (H x).hasFDerivAt).fderiv
  exact (congrArg (fun L : mo195491Space →L[ℝ] ℝ => L v) h).symm

theorem mo195491DD_hessian (v x : mo195491Space) (q : mo195491Poly) :
    let f := fun y : mo195491Space => q.eval fun i => y i
    (fderiv ℝ (fderiv ℝ f) x v) v = (mo195491D v (mo195491D v q)).eval (fun i => x i) := by
  let f := fun y : mo195491Space => q.eval fun i => y i
  have heq : (fun y => fderiv ℝ f y v) = (fun y : mo195491Space => (mo195491D v q).eval (fun i => y i)) :=
    funext fun y => (mo195491Deval q y v).symm
  have H := mo195491Hessian_apply (mo195491Eval_contDiff q) v x
  change _ = fderiv ℝ (fun y => fderiv ℝ f y v) x v at H
  rw [heq] at H
  exact H.trans (mo195491Deval (mo195491D v q) x v).symm

theorem mo195491D_lin (a c : ℝ) (u v : mo195491Space) (q : mo195491Poly) :
    mo195491D (a • u + c • v) q = C a * mo195491D u q + C c * mo195491D v q := by
  simp only [mo195491D, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, map_add, map_mul, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem mo195491DD_rotate (b : OrthonormalBasis (Fin 3) ℝ mo195491Space) (q : mo195491Poly) (t : ℝ) :
    mo195491D (mo195491U b t) (mo195491D (mo195491U b t) q) +
      mo195491D (mo195491W b t) (mo195491D (mo195491W b t) q) =
      mo195491D (b 0) (mo195491D (b 0) q) + mo195491D (b 1) (mo195491D (b 1) q) := by
  have hh : (C (Real.cos t) : mo195491Poly)^2 + (C (Real.sin t))^2 = 1 := by
    rw [← map_pow, ← map_pow, ← map_add, Real.cos_sq_add_sin_sq, map_one]
  simp only [mo195491U, mo195491W, mo195491D_lin, mo195491D_add, mo195491D_Cmul]
  simp only [map_neg]
  linear_combination (mo195491D (b 0) (mo195491D (b 0) q) + mo195491D (b 1) (mo195491D (b 1) q)) * hh

theorem mo195491Polar_ode {q : mo195491Poly} {d : ℕ} (hm : q.IsHomogeneous d)
    (hd : 1 ≤ d) (hh : polynomialLaplacian q = 0)
    (b : OrthonormalBasis (Fin 3) ℝ mo195491Space) (hz : mo195491D (b 2) q = 0) (t : ℝ) :
    let g (s : ℝ) := q.eval fun i => mo195491U b s i
    deriv (deriv g) t = -(d : ℝ)^2 * g t := by
  let u := mo195491U b t
  let w := mo195491W b t
  have he := mo195491Second_comp (mo195491Eval_contDiff q) (mo195491U_diff b) (mo195491W_diff b t)
  have ht := mo195491DD_trace b q
  rw [Fin.sum_univ_three, hh, hz] at ht
  simp only [mo195491D, map_zero, mul_zero, Finset.sum_const_zero, add_zero] at ht
  have hs : mo195491D u (mo195491D u q) + mo195491D w (mo195491D w q) = 0 :=
    (mo195491DD_rotate b q t).trans ht
  have H := congrArg (eval (fun i => u i)) hs
  rw [map_add, map_zero, mo195491EulerD (mo195491D_hom hm _) u, mo195491EulerD hm u,
    Nat.cast_sub hd, Nat.cast_one] at H
  dsimp only
  rw [he, mo195491DD_hessian, map_neg, ← mo195491Deval, mo195491EulerD hm]
  change _ = -(d : ℝ)^2 * q.eval (fun i => u i)
  change _ + (mo195491D w (mo195491D w q)).eval (fun i => u i) = 0 at H
  dsimp only [u, w] at H
  nlinarith only [H]


theorem mo195491Pole_invariant {q : mo195491Poly} (x : mo195491Space) (hx : mo195491D x q = 0)
    (v : mo195491Space) (t : ℝ) :
    q.eval (fun i => (v + t • x) i) = q.eval (fun i => v i) := by
  let f := mo195491Line v x q
  have he : f.natDegree ≤ 0 := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro N hN
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
    have h := congrArg (fun P : Polynomial ℝ => P.coeff j) (mo195491Line_deriv v x q)
    rw [hx, map_zero] at h
    simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (by positivity)
  have he0 : f.natDegree = 0 := by omega
  rw [← mo195491Line_eval v x q t]
  change f.eval t = _
  rw [Polynomial.eval_eq_sum_range, he0]
  simpa [f, mo195491Coeff] using mo195491Line_coeff x v q 0

theorem mo195491Polar_nonzero {q : mo195491Poly} {d : ℕ} (hm : q.IsHomogeneous d)
    (hn : q ≠ 0) (b : OrthonormalBasis (Fin 3) ℝ mo195491Space) (hz : mo195491D (b 2) q = 0) :
    ∃ t : ℝ, q.eval (fun i => mo195491U b t i) ≠ 0 := by
  by_contra! h
  apply hn
  apply MvPolynomial.funext
  intro y
  let w : mo195491Space := WithLp.toLp 2 y
  let z : ℂ := ⟨b.repr w 0, b.repr w 1⟩
  have hw : w = ‖z‖ • mo195491U b z.arg + (b.repr w 2) • b 2 := by
    rw [mo195491U, smul_add, smul_smul, smul_smul, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
    simpa [Fin.sum_univ_three, z] using (b.sum_repr w).symm
  change q.eval (fun i => w i) = _
  conv_lhs => rw [hw]
  rw [mo195491Pole_invariant _ hz]
  change q.eval (fun i => ‖z‖ * mo195491U b z.arg i) = _
  rw [mo195491Eval_smul hm, h, mul_zero, map_zero]


theorem mo195491ODE_repr {g : ℝ → ℝ} (h : ContDiff ℝ ⊤ g) (d : ℝ) (hd : d ≠ 0)
    (hoe : ∀ t, deriv (deriv g) t = -d^2 * g t) (t : ℝ) :
    g t = g 0 * Real.cos (d*t) + (deriv g 0 / d) * Real.sin (d*t) := by
  let c (s : ℝ) := Real.cos (d*s)
  let v (s : ℝ) := Real.sin (d*s)
  let A (s : ℝ) := g s * c s - deriv g s / d * v s
  let B (s : ℝ) := g s * v s + deriv g s / d * c s
  have H (s : ℝ) : HasDerivAt g (deriv g s) s := (h.differentiable (by simp) s).hasDerivAt
  have H' (s : ℝ) : HasDerivAt (deriv g) (-d^2 * g s) s := by
    rw [← hoe]
    exact (((h.of_le le_top).deriv' (n := 1)).differentiable (by simp) s).hasDerivAt
  have hc (s : ℝ) : HasDerivAt c (-v s*d) s := by
    simpa [c, v, Function.comp_def] using (Real.hasDerivAt_cos (d*s)).comp s ((hasDerivAt_id s).const_mul d)
  have hv (s : ℝ) : HasDerivAt v (c s*d) s := by
    simpa [c, v, Function.comp_def] using (Real.hasDerivAt_sin (d*s)).comp s ((hasDerivAt_id s).const_mul d)
  have hA (s : ℝ) : HasDerivAt A 0 s := by
    have hh : deriv g s * c s + g s * (-v s*d) -
        ((-d^2 * g s / d) * v s + deriv g s / d * (c s*d)) = 0 := by field_simp; ring
    simpa only [A, Pi.mul_def, Pi.sub_def, hh] using
      ((H s).mul (hc s)).sub (((H' s).div_const d).mul (hv s))
  have hB (s : ℝ) : HasDerivAt B 0 s := by
    have hh : deriv g s * v s + g s * (c s*d) +
        ((-d^2 * g s / d) * c s + deriv g s / d * (-v s*d)) = 0 := by field_simp; ring
    simpa only [B, Pi.mul_def, Pi.add_def, hh] using
      ((H s).mul (hv s)).add (((H' s).div_const d).mul (hc s))
  have hA' := is_const_of_deriv_eq_zero (fun s => (hA s).differentiableAt) (fun s => (hA s).deriv) t 0
  have hB' := is_const_of_deriv_eq_zero (fun s => (hB s).differentiableAt) (fun s => (hB s).deriv) t 0
  have Ht : c t ^ 2 + v t ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  simp [A, B, c, v] at hA' hB'
  change g t = g 0 * c t + deriv g 0 / d * v t
  change g t * c t - deriv g t / d * v t = g 0 at hA'
  change g t * v t + deriv g t / d * c t = deriv g 0 / d at hB'
  linear_combination (c t) * hA' + (v t) * hB' - g t * Ht

theorem mo195491U_inj {b : OrthonormalBasis (Fin 3) ℝ mo195491Space} {r s : ℝ}
    (h₁ : r < s) (h₂ : s-r < 2 * Real.pi) : mo195491U b r ≠ mo195491U b s := by
  intro he
  have hcos := congrArg (fun z : mo195491Space => inner ℝ (b 0) z) he
  have hsin := congrArg (fun z : mo195491Space => inner ℝ (b 1) z) he
  simp [mo195491U, inner_add_right, real_inner_smul_right, b.inner_eq_ite] at hcos hsin
  have ht : Real.cos (s-r) = 1 := by
    rw [Real.cos_sub, ← hcos, ← hsin]
    nlinarith [Real.cos_sq_add_sin_sq r]
  have hpos := Real.sin_pos_of_pos_of_lt_pi (show 0 < (s-r)/2 by linarith)
    (show (s-r)/2 < Real.pi by linarith)
  have he' := Real.cos_two_mul ((s-r)/2)
  rw [show 2 * ((s-r)/2) = s-r by ring, ht] at he'
  nlinarith [Real.cos_sq_add_sin_sq ((s-r)/2), sq_pos_of_pos hpos]

theorem mo195491Zeros {g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g) {d : ℕ} (hd : 2 ≤ d)
    (hoe : ∀ t, deriv (deriv g) t = -(d : ℝ)^2 * g t) (hn : ∃ t, g t ≠ 0)
    (b : OrthonormalBasis (Fin 3) ℝ mo195491Space) :
    ∃ a : Fin 3 → ℝ, Function.Injective (fun i => mo195491U b (a i)) ∧
      ∀ i, g (a i) = 0 ∧ deriv g (a i) ≠ 0 := by
  have hdp : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  let z : ℂ := ⟨g 0, deriv g 0 / d⟩
  have eq (t : ℝ) : g t = ‖z‖ * Real.cos ((d:ℝ)*t - z.arg) := by
    rw [mo195491ODE_repr hg d hdp.ne' hoe t, Real.cos_sub, mul_add]
    change z.re * _ + z.im * _ = _
    rw [mul_left_comm ‖z‖, Complex.norm_mul_cos_arg, mul_left_comm ‖z‖, Complex.norm_mul_sin_arg]
    ring
  have hnz : ‖z‖ ≠ 0 := by
    obtain ⟨t, ht⟩ := hn
    intro hn'
    exact ht (by rw [eq, hn', zero_mul])
  let a (i : Fin 3) := (Real.pi/2 + i.val * Real.pi + z.arg) / d
  have ha (i : Fin 3) : (d:ℝ)*a i - z.arg = Real.pi/2 + i.val * Real.pi := by
    dsimp [a]
    field_simp
    ring
  refine ⟨a, ?_, ?_⟩
  · have hh (i j : Fin 3) (hij : i < j) : mo195491U b (a i) ≠ mo195491U b (a j) := by
      apply mo195491U_inj
      · apply (div_lt_div_iff_of_pos_right hdp).mpr
        have h : (i.val:ℝ) < j.val := by exact_mod_cast hij
        linarith [mul_lt_mul_of_pos_right h Real.pi_pos]
      · dsimp [a]
        rw [← sub_div, div_lt_iff₀ hdp]
        have hj : (j.val:ℝ) ≤ 2 := by exact_mod_cast (show j.val ≤ 2 by omega)
        have hi : (0:ℝ) ≤ i.val := by positivity
        have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
        nlinarith [mul_nonneg (sub_nonneg.mpr hj) Real.pi_pos.le,
          mul_nonneg hi Real.pi_pos.le, mul_nonneg (sub_nonneg.mpr hd') Real.pi_pos.le, Real.pi_pos]
    intro i j he
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (hh i j hij he).elim
    · exact hij
    · exact (hh j i hij he.symm).elim
  · intro i
    have H := ((Real.hasDerivAt_cos ((d:ℝ)*a i-z.arg)).comp (a i)
      (((hasDerivAt_id (a i)).const_mul (d:ℝ)).sub_const z.arg)).const_mul ‖z‖
    have hh := H.deriv
    have eq' : g = fun t => ‖z‖ * Real.cos ((d:ℝ)*t - z.arg) := funext eq
    rw [eq']
    constructor
    · change ‖z‖ * Real.cos ((d:ℝ)*a i - z.arg) = 0
      rw [ha, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero, mul_zero]
    · change deriv (fun t => ‖z‖ * Real.cos ((d:ℝ)*t-z.arg)) (a i) ≠ 0
      rw [show deriv (fun t => ‖z‖ * Real.cos ((d:ℝ)*t-z.arg)) (a i) = _ from hh, ha,
        Real.sin_add_nat_mul_pi, Real.sin_pi_div_two]
      exact mul_ne_zero hnz (mul_ne_zero (neg_ne_zero.mpr (by simp)) (by simpa using hdp.ne'))


theorem mo195491Kernel_chart {p : Fin 3 → mo195491Poly} {m : ℕ} (hm : 0 < m)
    (hhom : ∀ i, (p i).IsHomogeneous m) (hharm : ∀ i, polynomialLaplacian (p i) = 0)
    (x : mo195491Space) (hs : (mo195491Jac p x).det = 0) (hn : polynomialMap p x ≠ 0) :
    ∃ (q : mo195491Poly) (out : mo195491Space ≃ₗ[ℝ] mo195491Space),
      q.IsHomogeneous m ∧ polynomialLaplacian q = 0 ∧ q.eval (fun i => x i) = 0 ∧
      (∀ j, (pderiv j q).eval (fun i => x i) = 0) ∧ 0 < out (polynomialMap p x) 0 ∧
      ∀ y : mo195491Space, q.eval (fun i => y i) = 0 → out (polynomialMap p y) 2 = 0 := by
  classical
  obtain ⟨n, hn', hker⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hs
  let N : Matrix (Fin 3) (Fin 3) ℝ := fun _ j => n j
  let q := mo195491Output N p 2
  have hh := mo195491Out_hom hhom N 2
  have hq := mo195491Out_harm hharm N 2
  have hd (j : Fin 3) : (pderiv j q).eval (fun i => x i) = 0 := by
    simpa [q, mo195491Output, N, Matrix.vecMul, dotProduct, mo195491Jac, pderiv_mul] using congrFun hker j
  have hx : q.eval (fun i => x i) = 0 := by
    have H := mo195491EulerD hh x
    change (mo195491D x q).eval _ = _ * q.eval _ at H
    simp [mo195491D, hd] at H
    exact H.resolve_left hm.ne'
  let u : mo195491Space := WithLp.toLp 2 n
  have hu : u ≠ 0 := fun h => hn' (congrArg (fun z : mo195491Space => z.ofLp) h)
  obtain ⟨b, hb⟩ := mo195491Basis_at (‖u‖⁻¹ • u) (by simp [norm_smul, hu])
  have he (y : mo195491Space) (hy : q.eval (fun i => y i) = 0) : b.repr (polynomialMap p y) 2 = 0 := by
    rw [OrthonormalBasis.repr_apply_apply, hb, real_inner_smul_left]
    have h : inner ℝ u (polynomialMap p y) = 0 := by
      simpa [PiLp.inner_apply, RCLike.inner_apply, polynomialMap, q, mo195491Output, N, u, mul_comm] using hy
    rw [h, mul_zero]
  let w := b.repr (polynomialMap p x)
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, w i ≠ 0 := by
    by_contra! h
    apply hn
    apply b.repr.injective
    rw [map_zero]
    exact PiLp.ext (fun i => h i)
  have hi2 : i ≠ 2 := fun h => hi (h ▸ he x hx)
  let c := b.reindex (Equiv.swap i 0)
  have hc (z : mo195491Space) (j : Fin 3) : c.repr z j = b.repr z ((Equiv.swap i 0) j) := by
    simp [c, OrthonormalBasis.repr_apply_apply, OrthonormalBasis.reindex_apply]
  have hcp : c.repr (polynomialMap p x) 0 ≠ 0 := by simpa [hc] using hi
  have hcz (y : mo195491Space) (hy : q.eval (fun j => y j) = 0) : c.repr (polynomialMap p y) 2 = 0 := by
    rw [hc, Equiv.swap_apply_of_ne_of_ne hi2.symm (by decide)]
    exact he y hy
  rcases lt_or_gt_of_ne hcp with h | h
  · refine ⟨q, c.repr.toLinearEquiv.trans (LinearEquiv.neg ℝ), hh, hq, hx, hd, ?_, ?_⟩
    · simpa using h
    · intro y hy
      simpa using hcz y hy
  · exact ⟨q, c.repr.toLinearEquiv, hh, hq, hx, hd, h, hcz⟩


theorem mo195491Implicit (F : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ⊤ F) (t : ℝ)
    (hz : F (0,t) = 0) (hd : deriv (fun s => F (0,s)) t ≠ 0) :
    ∃ φ : ℝ → ℝ, φ 0 = t ∧ (∀ᶠ r in nhds (0 : ℝ), ContinuousAt φ r) ∧
      ∀ᶠ r in nhds (0 : ℝ), F (r, φ r) = 0 := by
  let y : ℝ × ℝ := (0,t)
  let D := fderiv ℝ F y
  let K := D.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)
  have he : K 1 = deriv (fun s => F (0,s)) t := by
    have H := ((hf.differentiable (by simp) y).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t (0:ℝ)).prodMk (hasDerivAt_id t))).deriv
    exact H.symm
  have hn : K 1 ≠ 0 := he.trans_ne hd
  have hK : K.IsInvertible := by
    let e := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (K 1) hn)
    exact ⟨e, ContinuousLinearMap.ext_ring (by simp [e])⟩
  have H := hf.contDiffAt (x := y)
  let φ := H.implicitFunction (by simp) hK
  have HC : ContDiffAt ℝ (1 : WithTop ℕ∞) φ 0 :=
    (H.contDiffAt_implicitFunction (by simp) hK).of_le le_top
  have HE := H.eventually_apply_implicitFunction (by simp) hK
  exact ⟨φ, H.implicitFunction_apply_self (by simp) hK,
    (HC.eventually (by norm_num)).mono fun _ h => h.continuousAt, by simpa only [y, hz] using HE⟩

theorem mo195491Branches {q : mo195491Poly} {m : ℕ} (hm : q.IsHomogeneous m)
    (hh : polynomialLaplacian q = 0) (b : OrthonormalBasis (Fin 3) ℝ mo195491Space)
    (hx : q.eval (fun i => b 2 i) = 0) (hd : ∀ i, (pderiv i q).eval (fun j => b 2 j) = 0) :
    ∃ v : Fin 3 → ℝ → mo195491Space, (∀ i, ∀ᶠ r in nhds (0:ℝ), ContinuousAt (v i) r) ∧
      Function.Injective (fun i => v i 0) ∧ (∀ i r, ‖v i r‖ = 1) ∧
      (∀ i r, b.repr (v i r) 2 = 0) ∧
      ∀ i, ∀ᶠ r in nhds (0:ℝ), q.eval (fun j => (b 2 + r • v i r) j) = 0 := by
  have hL (s : ℝ) : b.repr (mo195491U b s) 2 = 0 := by simp [mo195491U, OrthonormalBasis.repr_self]
  by_cases hn : q = 0
  · let a (i : Fin 3) := (i.val : ℝ)
    refine ⟨fun i _ => mo195491U b (a i), fun _ => Filter.Eventually.of_forall fun _ => continuousAt_const,
      ?_, fun _ _ => mo195491U_norm _ _, fun _ _ => hL _, fun i => by simp [hn]⟩
    have hne (i j : Fin 3) (h : i < j) : mo195491U b (a i) ≠ mo195491U b (a j) := by
      apply mo195491U_inj
      · change (i.val : ℝ) < j.val
        exact_mod_cast (show i.val < j.val from h)
      · change (j.val:ℝ) - i.val < 2 * Real.pi
        have hj : (j.val:ℝ) ≤ 2 := by exact_mod_cast (show j.val ≤ 2 by omega)
        have hi : (0:ℝ) ≤ i.val := by positivity
        linarith [Real.pi_gt_three]
    intro i j he
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (hne _ _ hij he).elim
    · exact hij
    · exact (hne _ _ hij he.symm).elim
  obtain ⟨s, hs, hne, hz⟩ := mo195491Top hm hn (b 2)
  let Q := mo195491Coeff (b 2) s q
  let d := m-s
  have hdeg : 2 ≤ d := mo195491Top_order hm (b 2) hs hne hz hx hd
  have hDQ : mo195491D (b 2) Q = 0 := by simpa only [mo195491Coeff_succ, Q] using hz
  have hH : Q.IsHomogeneous d := mo195491Coeff_hom hm _ _
  let g (t : ℝ) := Q.eval (fun i => mo195491U b t i)
  have H : ContDiff ℝ ⊤ g := (mo195491Eval_contDiff Q).comp (mo195491U_smooth b)
  obtain ⟨a, ha, hroots⟩ := mo195491Zeros H hdeg
    (mo195491Polar_ode hH (by omega) (mo195491Coeff_harm hh _ s) b hDQ)
    (mo195491Polar_nonzero hH hne b hDQ) b
  let F (z : ℝ × ℝ) := mo195491Blow q (b 2) s z.1 (mo195491U b z.2)
  have he : (fun t => F (0,t)) = fun t => g t / (s.factorial : ℝ) :=
    funext fun _ => mo195491Blow_zero _ _ _ _
  have roots (i : Fin 3) := mo195491Implicit F (mo195491Blow_smooth _ _ _ _ (mo195491U_smooth b)) (a i)
    (by change (fun t => F (0,t)) (a i) = 0; rw [he]; simp [(hroots i).1])
    (by rw [he, deriv_div_const]; exact div_ne_zero (hroots i).2 (by positivity))
  choose φ hφ hc hz' using roots
  refine ⟨fun i r => mo195491U b (φ i r), fun i => (hc i).mono fun r hr =>
    (mo195491U_smooth b).continuous.continuousAt.comp hr, ?_, fun _ _ => mo195491U_norm _ _,
    fun _ _ => hL _, ?_⟩
  · simpa only [hφ] using ha
  · intro i
    filter_upwards [hz' i] with r hr
    rw [mo195491Blow_eq hm (b 2) hs hz, show mo195491Blow q (b 2) s r (mo195491U b (φ i r)) = 0 from hr,
      mul_zero]


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195491.main) := by
  rintro ⟨m, p, hm, hodd, hzero, hpoly, hinj⟩
  have hhom : ∀ i, (p i).IsHomogeneous m := fun i => (hpoly i).1
  have hharm : ∀ i, polynomialLaplacian (p i) = 0 := fun i => (hpoly i).2
  have hglobal := mo195491Global_injective hhom hinj
  obtain ⟨x, hx, hsing⟩ := mo195491Singular hm hhom hharm
  have hn : polynomialMap p x ≠ 0 := by
    intro he
    have h := hglobal (he.trans hzero.symm)
    simp [h] at hx
  obtain ⟨q, out, hq, hh, hv, hpd, hp, he⟩ := mo195491Kernel_chart (by omega) hhom hharm x hsing hn
  obtain ⟨b, hb⟩ := mo195491Basis_at x hx
  subst x
  obtain ⟨v, hc, hsep, hnorm, hL, hz⟩ := mo195491Branches hq hh b hv hpd
  let L : mo195491Space →ₗ[ℝ] ℝ := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) 2).toLinearMap.comp
    b.repr.toLinearEquiv.toLinearMap
  exact mo195491No_germs (by omega) hhom hglobal L out (b 2)
    (by simp [L, OrthonormalBasis.repr_self]) hp v hc hsep hnorm hL
    (fun i => (hz i).mono fun r hr => he _ hr)
