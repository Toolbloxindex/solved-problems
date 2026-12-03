import OMAStatements.S_mo_351946

open NormedSpace
open scoped Topology BigOperators

namespace BCH351946

section Algebra
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

noncomputable def conjugate (x y : R) : R := exp x * y * exp (-x)

theorem exp_inv (x : R) : exp x * exp (-x) = 1 := by
  let := NormedAlgebra.restrictScalars ℚ ℝ R
  rw [← exp_add_of_commute (Commute.refl x).neg_right, add_neg_cancel, exp_zero]

theorem exp_conjugate (x y : R) : exp (conjugate x y) = conjugate x (exp y) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ R
  let u : Rˣ := ⟨exp x, exp (-x), exp_inv x, by simpa using exp_inv (-x)⟩
  exact exp_units_conj u y

theorem exp_line (x : R) : HasDerivAt (fun t : ℝ => exp (t • x)) x 0 := by
  have h := (hasDerivAt_id (0 : ℝ)).smul_const x
  simp only [one_smul] at h
  have he : HasFDerivAt exp (1 : R →L[ℝ] R) ((id (0 : ℝ)) • x) := by
    simpa using (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := R))
  simpa only [Function.comp_def, id_eq, one_apply_eq_self] using
    he.comp_hasDerivAt 0 h

theorem exp_line_neg (x : R) : HasDerivAt (fun t : ℝ => exp (-(t • x))) (-x) 0 := by
  simpa only [smul_neg] using exp_line (-x)

theorem conjugate_line (x y : R) :
    HasDerivAt (fun t : ℝ => conjugate (t • x) y) (x * y - y * x) 0 := by
  have h := ((exp_line x).mul_const y).mul (exp_line_neg x)
  simpa [conjugate, Pi.mul_def, sub_eq_add_neg] using h

theorem small_commute :
    ∃ r : ℝ, 0 < r ∧ ∀ x : R, ‖x‖ < r → ∀ y : R,
      Commute y (exp x) → Commute y x := by
  have h : HasStrictFDerivAt exp
      (↑(ContinuousLinearEquiv.refl ℝ R) : R →L[ℝ] R) (0 : R) :=
    hasStrictFDerivAt_exp_zero
  let e := h.toOpenPartialHomeomorph exp
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (e.open_source.mem_nhds h.mem_toOpenPartialHomeomorph_source)
  refine ⟨r, hr, ?_⟩
  intro x hx y hy
  have hx' : x ∈ e.source := hball (by simpa [Metric.mem_ball, dist_zero_right] using hx)
  have hc : ∀ᶠ t : ℝ in 𝓝 0, conjugate (t • y) x ∈ e.source := by
    have hn : e.source ∈ 𝓝 (conjugate ((0 : ℝ) • y) x) :=
      e.open_source.mem_nhds (by simpa [conjugate, exp_zero] using hx')
    exact (conjugate_line y x).continuousAt hn
  have heq : ∀ᶠ t : ℝ in 𝓝 0, conjugate (t • y) x = x := by
    filter_upwards [hc] with t ht
    apply e.injOn ht hx'
    change exp (conjugate (t • y) x) = exp x
    rw [exp_conjugate, conjugate, ((hy.smul_left t).exp_left).eq, mul_assoc,
      exp_inv, mul_one]
  have hz : y * x - x * y = 0 :=
    (conjugate_line y x).unique ((hasDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq heq)
  exact sub_eq_zero.mp hz

omit [CompleteSpace R] in
theorem power_left_apply (x y : R) (n : ℕ) :
    ((ContinuousLinearMap.mul ℝ R x) ^ n) y = x ^ n * y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_assoc]
    rfl

omit [CompleteSpace R] in
theorem power_right_apply (x y : R) (n : ℕ) :
    (((ContinuousLinearMap.mul ℝ R).flip x) ^ n) y = y * x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply', pow_succ, mul_assoc]

theorem exp_left_apply (x y : R) :
    exp (ContinuousLinearMap.mul ℝ R x) y = exp x * y := by
  simp only [exp_eq_tsum ℝ]
  have h₁ := expSeries_summable (𝕂 := ℝ) (ContinuousLinearMap.mul ℝ R x)
  have h₂ := expSeries_summable (𝕂 := ℝ) x
  simp only [expSeries_apply_eq] at h₁ h₂
  change ContinuousLinearMap.apply ℝ R y
    (∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • (ContinuousLinearMap.mul ℝ R x)^n) =
    (ContinuousLinearMap.mul ℝ R).flip y (∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • x^n)
  rw [((ContinuousLinearMap.mul ℝ R).flip y).map_tsum h₂]
  rw [(ContinuousLinearMap.apply ℝ R y).map_tsum h₁]
  simp only [map_smul, ContinuousLinearMap.apply_apply, ContinuousLinearMap.flip_apply,
    power_left_apply, ContinuousLinearMap.mul_apply']

theorem exp_right_apply (x y : R) :
    exp ((ContinuousLinearMap.mul ℝ R).flip x) y = y * exp x := by
  simp only [exp_eq_tsum ℝ]
  have h₁ := expSeries_summable (𝕂 := ℝ) ((ContinuousLinearMap.mul ℝ R).flip x)
  have h₂ := expSeries_summable (𝕂 := ℝ) x
  simp only [expSeries_apply_eq] at h₁ h₂
  change ContinuousLinearMap.apply ℝ R y
    (∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • ((ContinuousLinearMap.mul ℝ R).flip x)^n) =
    ContinuousLinearMap.mul ℝ R y (∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • x^n)
  rw [(ContinuousLinearMap.mul ℝ R y).map_tsum h₂]
  rw [(ContinuousLinearMap.apply ℝ R y).map_tsum h₁]
  simp only [map_smul, ContinuousLinearMap.apply_apply, power_right_apply,
    ContinuousLinearMap.mul_apply']

-- The exponential of the commutator action is conjugation.
theorem conjugate_mem (S : Submodule ℝ R) (hS : IsClosed (S : Set R))
    (hbr : ∀ {x y : R}, x ∈ S → y ∈ S → x * y - y * x ∈ S)
    {x y : R} (hx : x ∈ S) (hy : y ∈ S) : conjugate x y ∈ S := by
  let L := ContinuousLinearMap.mul ℝ R x
  let M := (ContinuousLinearMap.mul ℝ R).flip x
  have hc : Commute L M := by
    ext1 z
    change x * (z * x) = (x * z) * x
    exact (mul_assoc _ _ _).symm
  have he : exp (L - M) y = conjugate x y := by
    let := NormedAlgebra.restrictScalars ℚ ℝ (R →L[ℝ] R)
    rw [sub_eq_add_neg, exp_add_of_commute hc.neg_right, mul_apply_eq_comp]
    have hm : -M = (ContinuousLinearMap.mul ℝ R).flip (-x) := by
      ext1 z
      change -(z * x) = z * (-x)
      rw [mul_neg]
    rw [hm, exp_right_apply, exp_left_apply]
    exact (mul_assoc _ _ _).symm
  have hp (n : ℕ) : ((L-M)^n) y ∈ S := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact hbr hx ih
  rw [← he, exp_eq_tsum ℝ]
  have hs := expSeries_summable (𝕂 := ℝ) (L-M)
  simp only [expSeries_apply_eq] at hs
  change ContinuousLinearMap.apply ℝ R y (∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • (L-M)^n) ∈ S
  rw [(ContinuousLinearMap.apply ℝ R y).map_tsum hs]
  apply hS.mem_of_tendsto
    ((ContinuousLinearMap.apply ℝ R y).summable hs).hasSum
  exact Filter.Eventually.of_forall fun s => S.sum_mem fun n _ => by
    rw [map_smul]
    exact S.smul_mem _ (hp n)

end Algebra

section Variation
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
variable (p : R →L[ℝ] ℝ)

theorem inv_exp (x : R) : exp (-x) * exp x = 1 := by
  simpa only [neg_neg] using exp_inv (-x)

theorem mul_conjugate_neg (x z : R) :
    exp x * conjugate (-x) z = z * exp x := by
  simp only [conjugate, neg_neg, ← mul_assoc, exp_inv, one_mul]

theorem conjugate_mul (x a b : R) :
    conjugate x a * conjugate x b = conjugate x (a * b) := by
  simp only [conjugate, mul_assoc]
  rw [← mul_assoc (exp (-x)), inv_exp, one_mul]

theorem cyclic_conjugate (cyclic : ∀ a b, p (a*b) = p (b*a)) (x z : R) : p (conjugate x z) = p z := by
  rw [conjugate, cyclic (exp x * z) (exp (-x)), ← mul_assoc, inv_exp, one_mul]

theorem cyclic_mul_conjugate (cyclic : ∀ a b, p (a*b) = p (b*a)) (x w v : R) (h : Commute w (exp x)) :
    p (w * conjugate x v) = p (w * v) := by
  rw [conjugate, ← mul_assoc, ← mul_assoc, h.eq, mul_assoc (exp x)]
  exact cyclic_conjugate p cyclic x (w*v)

theorem variation (cyclic : ∀ a b, p (a*b) = p (b*a))
    (S : Submodule ℝ R) [FiniteDimensional ℝ S]
    (hbr : ∀ {x y : R}, x ∈ S → y ∈ S → x * y - y * x ∈ S)
    (posq : ∀ x ∈ S, x ≠ 0 → 0 < p (x*x)) (r : ℝ)
    (comm : ∀ x : R, ‖x‖ < r → ∀ y : R, Commute y (exp x) → Commute y x)
    {x z : R} (hx : x ∈ S) (hz : z ∈ S) (hr : ‖x‖ < r) :
    ∃ f : ℝ → R, (∀ t, f t ∈ S) ∧ f 0 = x ∧ Continuous f ∧
      HasDerivAt (fun t => exp (f t)) (exp x * z) 0 ∧
      HasDerivAt (fun t => p (f t * f t)) (2 * p (x*z)) 0 := by
  let := NormedAlgebra.restrictScalars ℚ ℝ R
  have hc {a b : R} (ha : a ∈ S) (hb : b ∈ S) : conjugate a b ∈ S :=
    conjugate_mem S S.closed_of_finiteDimensional hbr ha hb
  -- The kernel consists of commuting directions. The range gives conjugation directions.
  let F : S →ₗ[ℝ] S := LinearMap.codRestrict S
    (((ContinuousLinearMap.mulLeftRight ℝ R (exp (-x)) (exp x)).toLinearMap).comp
      S.subtype - S.subtype) (fun v => by
        change exp (-x) * (v : R) * exp x - (v : R) ∈ S
        simpa only [conjugate, neg_neg] using S.sub_mem (hc (S.neg_mem hx) v.property) v.property)
  have Fval (v : S) : (F v : R) = conjugate (-x) (v : R) - v := by
    simp only [conjugate, neg_neg]
    rfl
  have ker_comm (w : S) (hw : w ∈ F.ker) : Commute (w : R) (exp (-x)) := by
    have he : conjugate (-x) (w : R) = w := by
      have hh := congrArg Subtype.val (LinearMap.mem_ker.mp hw)
      rw [Fval] at hh
      exact sub_eq_zero.mp hh
    change (w : R) * exp (-x) = exp (-x) * w
    calc
      (w : R) * exp (-x) = conjugate (-x) (w : R) * exp (-x) := by rw [he]
      _ = exp (-x) * w := by rw [conjugate, neg_neg, mul_assoc, exp_inv, mul_one]
  have orth (w v : S) (hw : Commute (w : R) (exp (-x))) :
      p ((w : R) * (F v : R)) = 0 := by
    rw [Fval, mul_sub, map_sub, cyclic_mul_conjugate p cyclic _ _ _ hw, sub_self]
  have hd : Disjoint F.ker F.range := by
    rw [Submodule.disjoint_def]
    intro w hw hwr
    obtain ⟨v, hv⟩ := hwr
    by_contra hn
    have hwn : (w : R) ≠ 0 := fun h => hn (Subtype.ext h)
    have hh := orth w v (ker_comm w hw)
    rw [hv] at hh
    exact (ne_of_gt (posq w w.property hwn)) hh
  have htop : F.ker ⊔ F.range = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h := Submodule.finrank_sup_add_finrank_inf_eq F.ker F.range
    rw [hd.eq_bot, finrank_bot, add_zero, add_comm] at h
    exact h.trans F.finrank_range_add_finrank_ker
  have zz : (⟨z, hz⟩ : S) ∈ F.ker ⊔ F.range := by simp [htop]
  obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp zz
  obtain ⟨v, hv⟩ := hw
  have hsum : (u : R) + (conjugate (-x) (v : R) - v) = z := by
    have h := congrArg Subtype.val (show u + F v = ⟨z, hz⟩ by rw [hv, huw])
    change (u : R) + (F v : R) = z at h
    simpa only [Fval] using h
  have hcomm : Commute x (u : R) := by
    have h := comm (-x) (by simpa only [norm_neg] using hr) u (ker_comm u hu)
    simpa only [neg_neg] using h.neg_right.symm
  have hpair : p (x * (u : R)) = p (x*z) := by
    rw [← hsum, mul_add, map_add]
    have h := orth ⟨x, hx⟩ v ((Commute.refl x).neg_right.exp_right)
    change p (x * (F v : R)) = 0 at h
    rw [Fval] at h
    rw [h, add_zero]
  let a := fun t : ℝ => x + t • (u : R)
  let f := fun t : ℝ => conjugate (t • (v : R)) (a t)
  have ha : HasDerivAt a (u : R) 0 := by
    simpa only [a, id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (u : R)).const_add x
  have ha0 : a 0 = x := by simp [a]
  refine ⟨f, fun t => hc (S.smul_mem t v.property) (S.add_mem hx (S.smul_mem t u.property)),
    ?_, ?_, ?_, ?_⟩
  · simp [f, ha0, conjugate, exp_zero]
  · unfold f conjugate a
    fun_prop (disch := exact exp_continuous)
  · have hh := ((exp_line (v : R)).mul ((exp_line (u : R)).const_mul (exp x))).mul
        (exp_line_neg (v : R))
    have heq : ∀ t : ℝ, exp (f t) =
        exp (t • (v : R)) * (exp x * exp (t • (u : R))) * exp (-(t • (v : R))) := by
      intro t
      change exp (conjugate (t • (v : R)) (x + t • (u : R))) = _
      rw [exp_conjugate, conjugate, exp_add_of_commute (hcomm.smul_right t)]
    have hval : (v : R) * exp x + exp x * (u : R) + exp x * (-(v : R)) = exp x * z := by
      rw [← hsum, mul_add, mul_sub, mul_conjugate_neg]
      noncomm_ring
    apply (hh.congr_of_eventuallyEq (Filter.Eventually.of_forall heq)).congr_deriv
    simp only [Pi.mul_def, zero_smul, neg_zero, exp_zero, mul_one, one_mul, hval]
  · have heq : ∀ t, p (f t * f t) = p (a t * a t) := by
      intro t
      change p (conjugate (t • (v : R)) (a t) * conjugate (t • (v : R)) (a t)) = _
      rw [conjugate_mul, cyclic_conjugate p cyclic]
    have hh := p.hasFDerivAt.comp_hasDerivAt 0 (ha.mul ha)
    have hval : p ((u : R) * x + x * u) = 2 * p (x*z) := by
      rw [map_add, cyclic (u : R) x, hpair, two_mul]
    simpa only [Function.comp_def, Pi.mul_def, ha0, hval] using
      hh.congr_of_eventuallyEq (Filter.Eventually.of_forall heq)

end Variation

section Minimize
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
variable (S : Submodule ℝ R) [FiniteDimensional ℝ S]
variable (p : R →L[ℝ] ℝ)
noncomputable def energy (l : List S) : ℝ := (l.map fun x : S => p ((x : R)*x)).sum

noncomputable def endpoint (l : List S) : R := (l.map fun x : S => exp (x : R)).prod

omit [CompleteSpace R] [FiniteDimensional ℝ S] in
theorem q_nonneg (posq : ∀ x ∈ S, x ≠ 0 → 0 < p (x*x)) (x : S) : 0 ≤ p ((x : R)*x) := by
  by_cases hx : (x : R) = 0
  · simp [hx]
  · exact (posq x x.property hx).le

omit [CompleteSpace R] [FiniteDimensional ℝ S] in
theorem energy_nonneg (posq : ∀ x ∈ S, x ≠ 0 → 0 < p (x*x)) (l : List S) : 0 ≤ energy S p l := by
  induction l with
  | nil => simp [energy]
  | cons x l ih => exact add_nonneg (q_nonneg S p posq x) ih

omit [CompleteSpace R] [FiniteDimensional ℝ S] in
theorem energy_le (posq : ∀ x ∈ S, x ≠ 0 → 0 < p (x*x)) (l : List S) (x : S) (hx : x ∈ l) :
    p ((x : R)*x) ≤ energy S p l := by
  obtain ⟨a, b, rfl⟩ := List.mem_iff_append.mp hx
  have ha := energy_nonneg S p posq a
  have hb := energy_nonneg S p posq b
  simp only [energy, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at *
  linarith

omit [FiniteDimensional ℝ S] in
theorem endpoint_continuous (n : ℕ) :
    Continuous (fun f : Fin n → S => endpoint S (List.ofFn f)) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ R
  induction n with
  | zero =>
    simp only [endpoint, List.ofFn_zero, List.map_nil, List.prod_nil]
    exact continuous_const
  | succ n ih =>
    have h₀ : Continuous (fun f : Fin (n+1) → S => f 0) := continuous_apply 0
    have hₛ : Continuous (fun f : Fin (n+1) → S => fun i : Fin n => f i.succ) :=
      continuous_pi fun i => continuous_apply i.succ
    have h₁ := exp_continuous.comp ((continuous_subtype_val : Continuous ((↑) : S → R)).comp h₀)
    rw [show (fun f : Fin (n+1) → S => endpoint S (List.ofFn f)) =
      (fun f => exp (f 0 : R) * endpoint S (List.ofFn fun i : Fin n => f i.succ)) from by
        funext f
        rw [endpoint, List.ofFn_succ]
        rfl]
    exact h₁.mul (ih.comp hₛ)

omit [CompleteSpace R] [FiniteDimensional ℝ S] in
theorem energy_continuous (n : ℕ) :
    Continuous (fun f : Fin n → S => energy S p (List.ofFn f)) := by
  induction n with
  | zero =>
    simp only [energy, List.ofFn_zero, List.map_nil, List.sum_nil]
    exact continuous_const
  | succ n ih =>
    have h₀ : Continuous (fun f : Fin (n+1) → S => f 0) := continuous_apply 0
    have hₛ : Continuous (fun f : Fin (n+1) → S => fun i : Fin n => f i.succ) :=
      continuous_pi fun i => continuous_apply i.succ
    have h := (continuous_subtype_val : Continuous ((↑) : S → R)).comp h₀
    rw [show (fun f : Fin (n+1) → S => energy S p (List.ofFn f)) =
      (fun f => p ((f 0 : R) * f 0) + energy S p (List.ofFn fun i : Fin n => f i.succ)) from by
        funext f
        rw [energy, List.ofFn_succ]
        rfl]
    exact (p.continuous.comp (h.mul h)).add (ih.comp hₛ)

theorem pair_equal
    (cyclic : ∀ a b, p (a*b) = p (b*a))
    (posq : ∀ x ∈ S, x ≠ 0 → 0 < p (x*x))
    (hbr : ∀ {x y : R}, x ∈ S → y ∈ S → x * y - y * x ∈ S)
    (r : ℝ) (comm : ∀ x : R, ‖x‖ < r → ∀ y : R, Commute y (exp x) → Commute y x)
    (D : R → ℝ) (hD : Differentiable ℝ D) (k : ℝ)
    (a b : S) (pre post : List S) (ha : ‖(a : R)‖ < r) (hb : ‖(b : R)‖ < r)
    (minim : ∀ a' b' : S, ‖(a' : R)‖ ≤ r → ‖(b' : R)‖ ≤ r →
      energy S p (pre ++ a :: b :: post) + k * D (endpoint S (pre ++ a :: b :: post)) ≤
      energy S p (pre ++ a' :: b' :: post) + k * D (endpoint S (pre ++ a' :: b' :: post))) :
    a = b := by
  -- These two variations cancel the endpoint derivative while testing the energy.
  let z : R := (a : R) - b
  have hz : z ∈ S := S.sub_mem a.property b.property
  have hz' : -conjugate (-(b : R)) z ∈ S :=
    S.neg_mem (conjugate_mem S S.closed_of_finiteDimensional hbr (S.neg_mem b.property) hz)
  obtain ⟨f, hf, hf0, hfc, hfe, hfq⟩ :=
    variation p cyclic S hbr posq r comm a.property hz ha
  obtain ⟨g, hg, hg0, hgc, hge, hgq⟩ :=
    variation p cyclic S hbr posq r comm b.property hz' hb
  have hge' : HasDerivAt (fun t => exp (g t)) (-(z * exp (b : R))) 0 := by
    simpa only [mul_neg, mul_conjugate_neg] using hge
  have hgq' : HasDerivAt (fun t => p (g t * g t)) (-(2 * p ((b : R) * z))) 0 := by
    simpa only [mul_neg, map_neg, cyclic_mul_conjugate p cyclic _ _ _
      ((Commute.refl (b : R)).neg_right.exp_right)] using hgq
  let W := fun t : ℝ => endpoint S pre * (exp (f t) * exp (g t)) * endpoint S post
  let en := fun t : ℝ => energy S p pre + (p (f t * f t) + p (g t * g t) + energy S p post)
  have hw : HasDerivAt W 0 0 := by
    have hh := ((hfe.mul hge').const_mul (endpoint S pre)).mul_const (endpoint S post)
    simpa only [W, Pi.mul_def, hf0, hg0, mul_neg, ← mul_assoc, add_neg_cancel, mul_zero,
      zero_mul] using hh
  have hd : HasDerivAt (fun t => D (W t)) 0 0 := by
    simpa only [Function.comp_def, map_zero] using
      (hD (W 0)).hasFDerivAt.comp_hasDerivAt 0 hw
  have he : HasDerivAt en (2 * p (z*z)) 0 := by
    have hh := ((hfq.add hgq').add_const (energy S p post)).const_add (energy S p pre)
    have hval : 2 * p ((a : R) * z) + -(2 * p ((b : R) * z)) = 2 * p (z*z) := by
      rw [show z*z = (a : R)*z - (b : R)*z from sub_mul _ _ _, map_sub]
      ring
    simpa only [en, Pi.add_def, hval] using hh
  have hloc : IsLocalMin (fun t => en t + k * D (W t)) 0 := by
    have ha' : ∀ᶠ t : ℝ in 𝓝 0, ‖f t‖ < r :=
      hfc.continuousAt.norm.eventually_lt continuousAt_const (by simpa only [hf0] using ha)
    have hb' : ∀ᶠ t : ℝ in 𝓝 0, ‖g t‖ < r :=
      hgc.continuousAt.norm.eventually_lt continuousAt_const (by simpa only [hg0] using hb)
    filter_upwards [ha', hb'] with t ht ht'
    have hh := minim ⟨f t, hf t⟩ ⟨g t, hg t⟩ ht.le ht'.le
    simpa only [en, W, hf0, hg0, energy, endpoint, List.map_append, List.map_cons,
      List.sum_append, List.sum_cons, List.prod_append, List.prod_cons,
      ← add_assoc, ← mul_assoc] using hh
  have hzero := hloc.hasDerivAt_eq_zero (he.add (hd.const_mul k))
  simp only [mul_zero, add_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at hzero
  by_contra hn
  have hn' : z ≠ 0 := fun h => hn (Subtype.ext (sub_eq_zero.mp h))
  exact (ne_of_gt (posq z hz hn')) hzero

omit [CompleteSpace R] [FiniteDimensional ℝ S] in
theorem uniform_list (l : List S)
    (h : ∀ (pre post : List S) (a b : S), l = pre ++ a :: b :: post → a = b) :
    ∃ a : S, l = List.replicate l.length a := by
  induction l with
  | nil => exact ⟨0, rfl⟩
  | cons a t ih =>
    cases t with
    | nil => exact ⟨a, rfl⟩
    | cons b t =>
      obtain ⟨c, hc⟩ := ih (fun pre post x y hh =>
        h (a :: pre) post x y (congrArg (List.cons a) hh))
      have hab := h [] t a b rfl
      have hbc : b = c := (List.eq_replicate_iff.mp hc).2 b (by simp)
      refine ⟨c, ?_⟩
      change a :: (b :: t) = c :: List.replicate (b :: t).length c
      exact congrArg₂ List.cons (hab.trans hbc) hc

theorem minimize_list (r : ℝ) (hr : 0 ≤ r) (D : R → ℝ) (hD : Continuous D)
    (k : ℝ) (n : ℕ) :
    ∃ l : List S, l.length = n ∧ (∀ x ∈ l, ‖(x : R)‖ ≤ r) ∧
      ∀ m : List S, m.length = n → (∀ x ∈ m, ‖(x : R)‖ ≤ r) →
        energy S p l + k * D (endpoint S l) ≤ energy S p m + k * D (endpoint S m) := by
  let : ProperSpace (Fin n → S) := FiniteDimensional.proper ℝ (Fin n → S)
  let K := Metric.closedBall (0 : Fin n → S) r
  have hK : IsCompact K := isCompact_closedBall _ _
  have hnK : K.Nonempty := ⟨0, by simpa [K, Metric.mem_closedBall] using hr⟩
  have hchar (f : Fin n → S) : f ∈ K ↔ ∀ i, ‖((f i : S) : R)‖ ≤ r := by
    change f ∈ Metric.closedBall (0 : Fin n → S) r ↔ _
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr]
    rfl
  have hC : Continuous (fun f : Fin n → S =>
      energy S p (List.ofFn f) + k * D (endpoint S (List.ofFn f))) :=
    (energy_continuous S p n).add (continuous_const.mul (hD.comp (endpoint_continuous S n)))
  obtain ⟨f, hf, hmin⟩ := hK.exists_isMinOn hnK hC.continuousOn
  refine ⟨List.ofFn f, List.length_ofFn, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact (hchar f).mp hf i
  · intro m hm hm'
    let g : Fin n → S := fun i => m.get (i.cast hm.symm)
    have hg : List.ofFn g = m := by
      subst n
      exact List.ofFn_get _
    have hgK : g ∈ K := (hchar g).mpr fun i => hm' _ (List.get_mem _ _)
    have h := hmin hgK
    change energy S p (List.ofFn f) + k * D (endpoint S (List.ofFn f)) ≤
      energy S p (List.ofFn g) + k * D (endpoint S (List.ofFn g)) at h
    simpa only [hg] using h

end Minimize

section Global
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
variable [FiniteDimensional ℝ R]
variable (S : Submodule ℝ R) (p : R →L[ℝ] ℝ)
variable (A B : S)

theorem bch_from_cyclic
    (cyclic : ∀ a b, p (a*b) = p (b*a))
    (posq : ∀ x ∈ S, x ≠ 0 → 0 < p (x*x))
    (hbr : ∀ {x y : R}, x ∈ S → y ∈ S → x * y - y * x ∈ S) :
    ∃ c ∈ S, exp c = exp (A : R) * exp (B : R) := by
  let : ProperSpace S := FiniteDimensional.proper ℝ S
  let := NormedAlgebra.restrictScalars ℚ ℝ R
  obtain ⟨r, hr, hcomm⟩ := small_commute (R := R)
  have hq (x : S) : 0 ≤ p ((x : R)*x) := q_nonneg S p posq x
  have hcq : Continuous (fun x : S => p ((x : R)*x)) :=
    p.continuous.comp (continuous_subtype_val.mul continuous_subtype_val)
  obtain ⟨δ, hδ, hbound⟩ : ∃ δ > 0, ∀ x : S, ‖(x : R)‖ = r → δ ≤ p ((x : R)*x) := by
    by_cases hn : (Metric.sphere (0 : S) r).Nonempty
    · obtain ⟨w, hw, hwmin⟩ := (isCompact_sphere (0 : S) r).exists_isMinOn hn hcq.continuousOn
      have hw' : ‖(w : R)‖ = r := by simpa only [Metric.mem_sphere, dist_zero_right, Submodule.norm_coe] using hw
      have hwn : (w : R) ≠ 0 := by
        intro he
        rw [he, norm_zero] at hw'
        linarith
      refine ⟨_, posq w w.property hwn, fun x hx => hwmin ?_⟩
      simpa only [Metric.mem_sphere, dist_zero_right, Submodule.norm_coe] using hx
    · refine ⟨1, zero_lt_one, fun x hx => False.elim (hn ⟨x, ?_⟩)⟩
      simpa only [Metric.mem_sphere, dist_zero_right, Submodule.norm_coe] using hx
  let U := exp (A : R) * exp (B : R)
  let b := Module.finBasis ℝ R
  let c : Fin (Module.finrank ℝ R) → R →L[ℝ] ℝ := fun i =>
    LinearMap.toContinuousLinearMap ((LinearMap.proj i).comp b.equivFun.toLinearMap)
  let D := fun x : R => ∑ i, (c i (x - U)) ^ 2
  have hD : Differentiable ℝ D := by
    unfold D
    fun_prop
  have hDn (x : R) : 0 ≤ D x := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hDU : D U = 0 := by simp [D]
  have hDz (x : R) (h : D x = 0) : x = U := by
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (c i (x - U)))).mp h
    apply sub_eq_zero.mp
    apply b.equivFun.injective
    ext i
    have hi := hh i (Finset.mem_univ _)
    change c i (x - U) = b.equivFun 0 i
    rw [map_zero, Pi.zero_apply]
    exact sq_eq_zero_iff.mp hi
  -- Split both starting factors into enough pieces to keep every minimizer in the interior.
  obtain ⟨n, hn⟩ := exists_nat_gt
    (max (max (‖(A : R)‖ / r) (‖(B : R)‖ / r))
      ((p ((A : R)*A) + p ((B : R)*B)) / δ))
  have hnA : ‖(A : R)‖ / r < n := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hn)
  have hnB : ‖(B : R)‖ / r < n := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hn)
  have hnE : (p ((A : R)*A) + p ((B : R)*B)) / δ < n := (le_max_right _ _).trans_lt hn
  have hn0 : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hnA
  let a : S := (n : ℝ)⁻¹ • A
  let b₁ : S := (n : ℝ)⁻¹ • B
  have hsmall (x : S) (hx : ‖(x : R)‖ / r < n) :
      ‖((((n : ℝ)⁻¹ • x) : S) : R)‖ < r := by
    change ‖(n : ℝ)⁻¹ • (x : R)‖ < r
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn0.le), inv_mul_eq_div]
    exact (div_lt_iff₀ hn0).mpr (by simpa only [mul_comm] using (div_lt_iff₀ hr).mp hx)
  let l₀ := List.replicate n a ++ List.replicate n b₁
  let N := n + n
  have hl₀n : l₀.length = N := by simp [l₀, N]
  have hl₀r : ∀ x ∈ l₀, ‖(x : R)‖ ≤ r := by
    intro x h
    simp only [l₀, List.mem_append] at h
    rcases h with h | h
    · rw [(List.mem_replicate.mp h).2]
      exact (hsmall A hnA).le
    · rw [(List.mem_replicate.mp h).2]
      exact (hsmall B hnB).le
  have hscale (x : S) : n • ((n : ℝ)⁻¹ • (x : R)) = (x : R) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn0.ne', one_smul]
  have hEnd : endpoint S l₀ = U := by
    simp only [endpoint, l₀, List.map_append, List.map_replicate, List.prod_append,
      List.prod_replicate, ← exp_nsmul]
    exact congrArg₂ (fun x y : R => exp x * exp y) (hscale A) (hscale B)
  have hE : energy S p l₀ < δ := by
    simp only [energy, l₀, List.map_append, List.map_replicate, List.sum_append,
      List.sum_replicate, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul]
    change (n : ℝ) * p (((n : ℝ)⁻¹ • (A : R))*((n : ℝ)⁻¹ • (A : R))) +
      (n : ℝ) * p (((n : ℝ)⁻¹ • (B : R))*((n : ℝ)⁻¹ • (B : R))) < δ
    simp only [smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]
    have eq (z : ℝ) : (n : ℝ) * ((n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * z)) = z / n := by
      field_simp
    rw [eq, eq, ← add_div]
    apply (div_lt_iff₀ hn0).mpr
    simpa only [mul_comm] using (div_lt_iff₀ hδ).mp hnE
  -- If every constant list misses the endpoint, compactness gives a positive minimum penalty.
  by_contra hno
  let K := Metric.closedBall (0 : S) r
  let F := fun x : S => D (exp (N • (x : R)))
  have hF : Continuous F := by
    exact hD.continuous.comp (exp_continuous.comp (continuous_subtype_val.nsmul N))
  obtain ⟨w, hw, hwm⟩ := (isCompact_closedBall (0 : S) r).exists_isMinOn
    (show K.Nonempty from ⟨0, by simpa [K, Metric.mem_closedBall] using hr.le⟩) hF.continuousOn
  have hwpos : 0 < F w := by
    refine lt_of_le_of_ne (hDn _) ?_
    intro h
    exact hno ⟨N • (w : R), S.nsmul_mem w.property N, hDz _ h.symm⟩
  let k := (δ + 1) / F w
  have hk : 0 ≤ k := by dsimp [k]; positivity
  obtain ⟨l, hln, hlr, hlmin⟩ := minimize_list S p r hr.le D hD.continuous k N
  have hlobj : energy S p l + k * D (endpoint S l) < δ := by
    have hh := hlmin l₀ hl₀n hl₀r
    rw [hEnd, hDU, mul_zero, add_zero] at hh
    exact hh.trans_lt hE
  have hlE : energy S p l < δ :=
    (le_add_of_nonneg_right (mul_nonneg hk (hDn _))).trans_lt hlobj
  have hinterior (x : S) (hx : x ∈ l) : ‖(x : R)‖ < r := by
    refine lt_of_le_of_ne (hlr x hx) ?_
    exact fun he => (not_le_of_gt hlE) ((hbound x he).trans (energy_le S p posq l x hx))
  obtain ⟨x, hrep⟩ := uniform_list S l (fun pre post a' b' hh => by
    have ha' : a' ∈ l := by simp [hh]
    have hb' : b' ∈ l := by simp [hh]
    apply pair_equal S p cyclic posq hbr r hcomm D hD k a' b' pre post
      (hinterior a' ha') (hinterior b' hb')
    intro c' d' hc' hd'
    have hlen : (pre ++ c' :: d' :: post).length = N := by
      rw [hh] at hln
      simpa only [List.length_append, List.length_cons] using hln
    have hmem : ∀ y ∈ pre ++ c' :: d' :: post, ‖(y : R)‖ ≤ r := by
      intro y hy
      simp only [List.mem_append, List.mem_cons] at hy
      rcases hy with hy | rfl | rfl | hy
      · exact hlr y (by simp [hh, hy])
      · exact hc'
      · exact hd'
      · exact hlr y (by simp [hh, hy])
    rw [← hh]
    exact hlmin _ hlen hmem)
  have hxK : x ∈ K := by
    have hn' : 0 < n := by exact_mod_cast hn0
    have hx : x ∈ l := by
      rw [hrep, hln]
      simp [N, hn'.ne']
    exact Metric.mem_closedBall.mpr (by simpa only [dist_zero_right, Submodule.norm_coe] using hlr x hx)
  have hobj : F w ≤ D (endpoint S l) := by
    have hh := hwm hxK
    change F w ≤ F x at hh
    rw [hrep, hln, endpoint, List.map_replicate, List.prod_replicate, ← exp_nsmul]
    exact hh
  have hh := mul_le_mul_of_nonneg_left hobj hk
  have hkw : k * F w = δ + 1 := div_mul_cancel₀ _ hwpos.ne'
  rw [hkw] at hh
  have hnE' := energy_nonneg S p posq l
  linarith

end Global

section Operators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E]

noncomputable def operatorTrace : (E →L[ℂ] E) →ₗ[ℂ] ℂ :=
  (LinearMap.trace ℂ E).comp
    { toFun := fun x => x.toLinearMap
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro c x
        rw [RingHom.id_apply]
        ext v
        rfl }

noncomputable def traceForm : (E →L[ℂ] E) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((-Complex.reCLM.toLinearMap).comp ((operatorTrace (E := E)).restrictScalars ℝ))

omit [CompleteSpace E] in
theorem traceForm_cyclic (a b : E →L[ℂ] E) :
    traceForm (a*b) = traceForm (b*a) := by
  change -(LinearMap.trace ℂ E ((a*b).toLinearMap)).re =
    -(LinearMap.trace ℂ E ((b*a).toLinearMap)).re
  rw [ContinuousLinearMap.toLinearMap_mul, ContinuousLinearMap.toLinearMap_mul,
    LinearMap.trace_mul_comm]

theorem traceForm_pos (a : E →L[ℂ] E) (ha : a.adjoint = -a) (hn : a ≠ 0) :
    0 < traceForm (a*a) := by
  change 0 < -(LinearMap.trace ℂ E ((a*a).toLinearMap)).re
  have he : a.adjoint * a = -(a*a) := by rw [ha, neg_mul]
  have htrace : (LinearMap.trace ℂ E ((a.adjoint * a).toLinearMap)).re =
      ∑ i, ‖a ((stdOrthonormalBasis ℂ E) i)‖ ^ 2 := by
    let b := stdOrthonormalBasis ℂ E
    rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    change ((b.toBasis.repr ((a.adjoint * a) (b i))) i).re = _
    rw [show (b.toBasis.repr ((a.adjoint * a) (b i))) i =
      inner ℂ (b i) ((a.adjoint * a) (b i)) from b.repr_apply_apply _ _]
    rw [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]
    rw [inner_self_eq_norm_sq_to_K]
    change (Complex.ofReal ‖a (b i)‖ ^ 2).re = ‖a (b i)‖ ^ 2
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [he, ContinuousLinearMap.toLinearMap_neg, map_neg, Complex.neg_re] at htrace
  rw [htrace]
  let b := stdOrthonormalBasis ℂ E
  have hnot : ¬ ∀ i, a (b i) = 0 := by
    intro h
    apply hn
    have hh : a.toLinearMap = 0 := b.toBasis.ext fun i => h i
    exact ContinuousLinearMap.coe_injective hh
  push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi))
    (Finset.single_le_sum (fun j _ => sq_nonneg ‖a (b j)‖) (Finset.mem_univ i))

end Operators
end BCH351946

theorem OMA.solution : type_of% @OMA.S_mo_351946.main := by
  classical
  intro E _ _ _ _ A B
  let : LieRing (E →L[ℂ] E) := LieRing.ofAssociativeRing
  let : LieAlgebra ℝ (E →L[ℂ] E) := LieAlgebra.ofAssociativeAlgebra
  change ((A.adjoint = -A ∧ B.adjoint = -B) →
    ∃ C ∈ LieSubalgebra.lieSpan ℝ (E →L[ℂ] E) ({A, B} : Set (E →L[ℂ] E)),
      NormedSpace.exp C = NormedSpace.exp A * NormedSpace.exp B)
  rintro ⟨hA, hB⟩
  let L := LieSubalgebra.lieSpan ℝ (E →L[ℂ] E) ({A, B} : Set (E →L[ℂ] E))
  let K : LieSubalgebra ℝ (E →L[ℂ] E) :=
    { carrier := {x | star x = -x}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change star x = -x at hx
        change star y = -y at hy
        change star (x+y) = -(x+y)
        simp only [star_add, hx, hy, neg_add]
      smul_mem' := by
        intro t x hx
        change star x = -x at hx
        change star (t • x) = -(t • x)
        simp only [star_smul, star_trivial, hx, smul_neg]
      lie_mem' := by
        intro x y hx hy
        change star x = -x at hx
        change star y = -y at hy
        change star (x*y-y*x) = -(x*y-y*x)
        simp only [star_sub, star_mul, hx, hy, neg_mul_neg, neg_sub] }
  have hAK : A ∈ K := hA
  have hBK : B ∈ K := hB
  have hLK : L ≤ K := LieSubalgebra.lieSpan_le.mpr (by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hAK
    · exact hBK)
  let S := L.toSubmodule
  have hAS : A ∈ S := LieSubalgebra.subset_lieSpan (by simp)
  have hBS : B ∈ S := LieSubalgebra.subset_lieSpan (by simp)
  exact BCH351946.bch_from_cyclic S BCH351946.traceForm ⟨A, hAS⟩ ⟨B, hBS⟩
    BCH351946.traceForm_cyclic
    (fun x hx hn => BCH351946.traceForm_pos x (hLK hx) hn)
    (fun hx hy => L.lie_mem hx hy)
