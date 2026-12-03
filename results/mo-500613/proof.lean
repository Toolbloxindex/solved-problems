import OMAStatements.S_mo_500613

open OMA.S_mo_500613 Set Filter
open scoped Manifold Topology

namespace AffineCycleCover

universe u

abbrev Surface := ULift.{u} ℂ

noncomputable def coords : ℂ ≃L[ℝ] Plane :=
  Complex.equivRealProdCLM.trans
    ((ContinuousLinearEquiv.piFinTwo ℝ (fun _ => ℝ)).symm.trans
      (EuclideanSpace.equiv (Fin 2) ℝ).symm)

lemma coords_zero (z : ℂ) : coords z 0 = z.re := rfl
lemma coords_one (z : ℂ) : coords z 1 = z.im := rfl

noncomputable def dev (z : Surface) : Plane := coords (Complex.exp z.down)

-- Each chart has the same developing map, so all overlap maps are identities.
noncomputable def planeChart (z : Surface) : OpenPartialHomeomorph Surface Plane :=
  ((Homeomorph.ulift.trans (Homeomorph.subRight z.down)).toOpenPartialHomeomorph.trans
    Complex.expOpenPartialHomeomorph).trans
    (((Homeomorph.mulLeft₀ (Complex.exp z.down) (Complex.exp_ne_zero _)).trans
      coords.toHomeomorph).toOpenPartialHomeomorph)

lemma planeChart_apply (z w : Surface) : planeChart z w = dev w := by
  change coords (Complex.exp z.down * Complex.exp (w.down - z.down)) = _
  rw [← Complex.exp_add, add_sub_cancel]
  rfl

lemma planeChart_mem (z : Surface) : z ∈ (planeChart z).source := by
  simp only [planeChart, OpenPartialHomeomorph.trans_source,
    Homeomorph.toOpenPartialHomeomorph_source, Set.mem_inter_iff, Set.mem_univ,
    Set.preimage_univ, and_true, true_and, Set.mem_preimage]
  change (z.down - z.down).im ∈ Ioo (-Real.pi) Real.pi
  simp [Real.pi_pos]

noncomputable instance : ChartedSpace Plane Surface.{u} where
  atlas := range planeChart
  chartAt := planeChart
  mem_chart_source := planeChart_mem
  chart_mem_atlas := fun z => ⟨z, rfl⟩

lemma atlas_affine : HasAffineTransitions Surface.{u} := by
  rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
  refine ⟨ContinuousAffineEquiv.refl ℝ Plane, ?_⟩
  intro x hx
  have ht : x ∈ (planeChart v).target := by
    rw [OpenPartialHomeomorph.trans_source] at hx
    exact hx.1
  change planeChart w ((planeChart v).symm x) = x
  rw [planeChart_apply, ← planeChart_apply v]
  exact (planeChart v).right_inv ht

lemma ext_apply (x y : Surface) :
    extChartAt 𝓘(ℝ, Plane) x y = dev y := by
  simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp]
  exact planeChart_apply x y

lemma chart_derivative {x y : Surface} (h : y ∈ (planeChart x).source) :
    HasMFDerivAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) (planeChart x) y
      (ContinuousLinearMap.id ℝ Plane) := by
  refine ⟨(planeChart x).continuousAt h, ?_⟩
  change HasFDerivWithinAt (E := Plane) (F := Plane) _
    (ContinuousLinearMap.id ℝ Plane) (range (𝓘(ℝ, Plane) : Plane → Plane)) _
  rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ]
  apply (ContinuousLinearMap.id ℝ Plane).hasFDerivAt.congr_of_eventuallyEq
  filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, Plane)) y] with p hp
  change extChartAt 𝓘(ℝ, Plane) (planeChart x y)
      (planeChart x ((extChartAt 𝓘(ℝ, Plane) y).symm p)) = p
  rw [extChartAt_model_space_eq_id]
  change planeChart x ((extChartAt 𝓘(ℝ, Plane) y).symm p) = p
  rw [planeChart_apply, ← ext_apply y]
  exact (extChartAt 𝓘(ℝ, Plane) y).right_inv hp

noncomputable def radial (z : ℂ) : ℝ := Complex.normSq (z - 2)

noncomputable def field (z : ℂ) : ℂ :=
  ((↑((radial z - 1)^2 : ℝ) : ℂ) + Complex.I) * (z - 2)

noncomputable def sectionField (z : Surface) : TangentSpace 𝓘(ℝ, Plane) z :=
  coords (field (Complex.exp z.down))

noncomputable def fieldPoly (i : Fin 2) : MvPolynomial (Fin 2) ℝ :=
  let a := MvPolynomial.X 0 - 2
  let b := MvPolynomial.X 1
  let q := (a^2 + b^2 - 1)^2
  if i = 0 then q * a - b else q * b + a

lemma field_re (z : ℂ) :
    (field z).re = (radial z - 1)^2 * (z.re - 2) - z.im := by
  simp [field, Complex.mul_re, pow_two]

lemma field_im (z : ℂ) :
    (field z).im = (radial z - 1)^2 * z.im + (z.re - 2) := by
  simp [field, Complex.mul_im, pow_two]

lemma radial_coords (z : ℂ) : radial z = (z.re - 2)^2 + z.im^2 := by
  simp [radial, Complex.normSq_apply, pow_two]

lemma field_poly (z : ℂ) (i : Fin 2) :
    coords (field z) i = MvPolynomial.eval (coords z) (fieldPoly i) := by
  fin_cases i
  · simp [fieldPoly, coords_zero, coords_one, field_re, radial_coords]
  · simp [fieldPoly, coords_zero, coords_one, field_im, radial_coords]

lemma section_polynomial : IsPolynomialVectorField (sectionField.{u}) := by
  intro x
  refine ⟨(planeChart x).source, (planeChart x).open_source, planeChart_mem x,
    Set.Subset.rfl, fieldPoly, ?_⟩
  intro y hy
  refine ⟨ContinuousLinearMap.id ℝ Plane, chart_derivative hy, ?_⟩
  intro i
  change coords (field (Complex.exp y.down)) i =
    MvPolynomial.eval (planeChart x y) (fieldPoly i)
  rw [planeChart_apply]
  exact field_poly _ i

lemma curve_derivative_iff {γ : ℝ → Surface} {t : ℝ} {D : ℝ →L[ℝ] Plane} :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) γ t D ↔
      ContinuousAt γ t ∧ HasFDerivAt (dev ∘ γ) D t := by
  change (ContinuousAt γ t ∧ HasFDerivWithinAt (E := ℝ) (F := Plane)
    (writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) t γ) D
    (range (𝓘(ℝ, ℝ) : ℝ → ℝ)) (extChartAt 𝓘(ℝ, ℝ) t t)) ↔ _
  rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id]
  have h : (extChartAt 𝓘(ℝ, Plane) (γ t) : Surface → Plane) = dev :=
    funext (ext_apply (γ t))
  rw [h]
  rfl


noncomputable def turn (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)
noncomputable def circle (t : ℝ) : ℂ := 2 + turn t

lemma turn_add (s t : ℝ) : turn (s+t) = turn s * turn t := by
  simp only [turn, Complex.ofReal_add, add_mul, Complex.exp_add]

lemma turn_zero : turn 0 = 1 := by simp [turn]

lemma turn_periodic : Function.Periodic turn (2 * Real.pi) := by
  intro t
  change Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) = _
  push_cast
  rw [add_mul]
  exact Complex.exp_periodic _

lemma turn_deriv (t : ℝ) : HasDerivAt turn (turn t * Complex.I) t := by
  have h : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    exact Complex.ofRealCLM.hasDerivAt (x := t)
  have hd := (h.mul_const Complex.I).cexp
  rw [one_mul] at hd
  exact hd

lemma radial_circle (t : ℝ) : radial (circle t) = 1 := by
  simp [radial, circle, turn, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]

lemma circle_deriv (t : ℝ) : HasDerivAt circle (field (circle t)) t := by
  have h : field (circle t) = turn t * Complex.I := by
    rw [field, radial_circle]
    simp [circle, mul_comm]
  rw [h]
  exact (turn_deriv t).const_add (2 : ℂ)

lemma circle_slit (t : ℝ) : circle t ∈ Complex.slitPlane := by
  have h := (abs_le.mp (Complex.abs_re_le_norm (turn t))).1
  have hn : ‖turn t‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  rw [hn] at h
  apply Complex.mem_slitPlane_iff.mpr
  left
  change 0 < (2 + turn t).re
  rw [Complex.add_re]
  norm_num
  linarith

lemma circle_ne_center (t : ℝ) : circle t ≠ 2 := by
  intro h
  have hr := radial_circle t
  rw [h] at hr
  norm_num [radial] at hr

lemma radial_deriv {z : ℝ → ℂ} {t : ℝ} (h : HasDerivAt z (field (z t)) t) :
    HasDerivAt (radial ∘ z) (2 * radial (z t) * (radial (z t) - 1)^2) t := by
  have hr := (Complex.reCLM.hasFDerivAt.comp t h.hasFDerivAt).hasDerivAt
  have hi := (Complex.imCLM.hasFDerivAt.comp t h.hasFDerivAt).hasDerivAt
  have hr' : HasDerivAt (fun s => (z s).re) (field (z t)).re t := by
    change HasDerivAt (fun s => (z s).re) ((Complex.reCLM) ((1 : ℝ) • field (z t))) t at hr
    rw [one_smul] at hr
    exact hr
  have hi' : HasDerivAt (fun s => (z s).im) (field (z t)).im t := by
    change HasDerivAt (fun s => (z s).im) ((Complex.imCLM) ((1 : ℝ) • field (z t))) t at hi
    rw [one_smul] at hi
    exact hi
  have hfun : radial ∘ z = fun s => ((z s).re - 2)^2 + (z s).im^2 :=
    funext fun s => radial_coords (z s)
  have heq : 2 * radial (z t) * (radial (z t) - 1)^2 =
      (2 : ℝ) * ((z t).re - 2) * (field (z t)).re +
        (2 : ℝ) * (z t).im * (field (z t)).im := by
    rw [field_re, field_im]
    nth_rw 1 [radial_coords (z t)]
    ring
  rw [hfun, heq]
  have hd := ((hr'.sub_const 2).pow 2).add (hi'.pow 2)
  norm_num at hd
  exact hd

-- The squared radius is nondecreasing. Periodicity makes each point a local maximum.
lemma radial_one_of_periodic {z : ℝ → ℂ} {T : ℝ} (hT : 0 < T)
    (hp : Function.Periodic z T) (hz : ∀ t, HasDerivAt z (field (z t)) t)
    (hne : ∀ t, z t ≠ 2) (t : ℝ) : radial (z t) = 1 := by
  have hd := fun s => radial_deriv (hz s)
  have hpos (s : ℝ) : 0 < radial (z s) :=
    Complex.normSq_pos.mpr (sub_ne_zero.mpr (hne s))
  have hm : Monotone (radial ∘ z) := by
    apply monotone_of_deriv_nonneg (fun s => (hd s).differentiableAt)
    intro s
    rw [(hd s).deriv]
    exact mul_nonneg (mul_nonneg (by norm_num) (hpos s).le) (sq_nonneg _)
  have hmax : IsLocalMax (radial ∘ z) t := by
    filter_upwards [isOpen_Iio.eventually_mem (show t ∈ Iio (t + T) by
      exact lt_add_of_pos_right t hT)] with s hs
    have hh := hm (le_of_lt hs)
    change radial (z s) ≤ radial (z (t + T)) at hh
    rw [hp t] at hh
    exact hh
  have hz' := hmax.deriv_eq_zero
  rw [(hd t).deriv] at hz'
  rcases mul_eq_zero.mp hz' with h | h
  · linarith [hpos t]
  · nlinarith

lemma turn_of_radial {w : ℂ} (h : Complex.normSq w = 1) : turn w.arg = w := by
  have hn : ‖w‖ = 1 := by
    rw [Complex.normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg w]
  have hw : w ≠ 0 := by
    intro he
    simp [he] at h
  unfold turn
  conv_rhs => rw [← Complex.exp_log hw]
  congr 1
  apply Complex.ext
  · simp [Complex.mul_re, Complex.log_re, hn]
  · simp [Complex.mul_im, Complex.log_im]

lemma range_of_rotation {z : ℝ → ℂ} (hz : ∀ t, HasDerivAt z (field (z t)) t)
    (hr : ∀ t, radial (z t) = 1) : range z = range circle := by
  let w : ℝ → ℂ := fun t => z t - 2
  have hw (t : ℝ) : HasDerivAt w (w t * Complex.I) t := by
    simpa [w, field, hr t, mul_comm] using (hz t).sub_const (2 : ℂ)
  have hback (t : ℝ) : HasDerivAt (fun s => turn (-s)) (-(turn (-t) * Complex.I)) t := by
    have hd := (turn_deriv (-t)).scomp t ((hasDerivAt_id t).neg)
    rw [neg_smul, one_smul] at hd
    exact hd
  have hp (t : ℝ) : HasDerivAt (fun s => w s * turn (-s)) 0 t := by
    have hd := (hw t).mul (hback t)
    have he : w t * Complex.I * turn (-t) + w t * -(turn (-t) * Complex.I) = 0 := by
      ring
    rw [he] at hd
    exact hd
  have hconst (t : ℝ) : w t * turn (-t) = w 0 := by
    simpa only [neg_zero, turn_zero, mul_one] using
      is_const_of_deriv_eq_zero (fun s => (hp s).differentiableAt)
        (fun s => (hp s).deriv) t 0
  have he (t : ℝ) : z t = circle ((w 0).arg + t) := by
    have hn : turn (-t) * turn t = 1 := by
      rw [← turn_add, neg_add_cancel, turn_zero]
    have h := congrArg (fun c => c * turn t) (hconst t)
    change w t * turn (-t) * turn t = w 0 * turn t at h
    have harg : turn (w 0).arg = w 0 := turn_of_radial (hr 0)
    rw [mul_assoc, hn, mul_one, ← harg, ← turn_add] at h
    change z t - 2 = _ at h
    simpa [circle, add_comm] using (sub_eq_iff_eq_add.mp h)
  ext a
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, (he t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t - (w 0).arg, by rw [he]; congr 1; ring⟩

noncomputable def shift (k : ℤ) : ℂ := (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)

-- The logarithm branches give one lift of the circle for each integer.
noncomputable def branch (k : ℤ) : OpenPartialHomeomorph Surface ℂ :=
  (Homeomorph.ulift.trans (Homeomorph.subRight (shift k))).toOpenPartialHomeomorph.trans
    Complex.expOpenPartialHomeomorph

lemma branch_apply (k : ℤ) (w : Surface) : branch k w = Complex.exp w.down := by
  change Complex.exp (w.down - shift k) = _
  have h := (Complex.exp_periodic.int_mul k) (w.down - shift k)
  change Complex.exp (w.down - shift k + shift k) = _ at h
  rw [sub_add_cancel] at h
  exact h.symm

lemma branch_target (k : ℤ) : (branch.{u} k).target = Complex.slitPlane := by
  simp [branch]
  rfl

noncomputable def lifted (k : ℤ) (t : ℝ) : Surface :=
  (branch k).symm (circle t)

lemma lifted_source (k : ℤ) (t : ℝ) : lifted k t ∈ (branch k).source :=
  (branch k).map_target (by rw [branch_target]; exact circle_slit t)

lemma lifted_projects (k : ℤ) (t : ℝ) : Complex.exp (lifted k t).down = circle t := by
  rw [← branch_apply k]
  exact (branch k).right_inv (by rw [branch_target]; exact circle_slit t)

lemma lifted_integral (k : ℤ) : IsMIntegralCurve (lifted.{u} k) sectionField := by
  intro t
  refine curve_derivative_iff.mpr ⟨?_, ?_⟩
  · exact ((branch k).continuousAt_symm (by rw [branch_target]; exact circle_slit t)).comp
      (circle_deriv t).continuousAt
  · have hf : dev ∘ lifted k = coords ∘ circle := by
      funext s
      exact congrArg coords (lifted_projects k s)
    rw [hf]
    have h := coords.hasFDerivAt.comp t (circle_deriv t).hasFDerivAt
    have hmap : (coords : ℂ →L[ℝ] Plane) ∘SL
        ContinuousLinearMap.toSpanSingleton ℝ (field (circle t)) =
        ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (sectionField (lifted k t)) := by
      apply ContinuousLinearMap.ext
      intro s
      change coords (s • field (circle t)) = s • coords
        (field (Complex.exp (lifted k t).down))
      rw [lifted_projects, map_smul]
    rw [hmap] at h
    exact h

lemma integral_projects {γ : ℝ → Surface} (h : IsMIntegralCurve γ sectionField) (t : ℝ) :
    HasDerivAt (fun s => Complex.exp (γ s).down) (field (Complex.exp (γ t).down)) t := by
  have hd := (curve_derivative_iff.mp (h t)).2
  have hc := (coords.symm.hasFDerivAt.comp t hd).hasDerivAt
  have hh : ((coords.symm : Plane →L[ℝ] ℂ) ∘SL
        ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (sectionField (γ t))) (1 : ℝ) =
        field (Complex.exp (γ t).down) := by
    change coords.symm ((1 : ℝ) • coords (field (Complex.exp (γ t).down))) = _
    rw [one_smul, ContinuousLinearEquiv.symm_apply_apply]
  change HasDerivAt (coords.symm ∘ (dev ∘ γ))
    (((coords.symm : Plane →L[ℝ] ℂ) ∘SL
      (ContinuousLinearMap.id ℝ ℝ).smulRight (sectionField (γ t))) (1 : ℝ)) t at hc
  rw [hh] at hc
  have hf : coords.symm ∘ (dev ∘ γ) = fun s => Complex.exp (γ s).down := by
    funext s
    exact coords.symm_apply_apply _
  rw [hf] at hc
  exact hc

lemma lifted_periodic (k : ℤ) : Function.Periodic (lifted.{u} k) (2 * Real.pi) :=
  fun t => congrArg (branch k).symm (congrArg (fun w : ℂ => 2 + w) (turn_periodic t))

lemma lifted_nonconstant (k : ℤ) : ∃ s t : ℝ, lifted.{u} k s ≠ lifted k t := by
  refine ⟨0, Real.pi, ?_⟩
  intro h
  have he := congrArg (fun w : Surface => Complex.exp w.down) h
  change Complex.exp (lifted k 0).down = Complex.exp (lifted k Real.pi).down at he
  rw [lifted_projects, lifted_projects] at he
  have hpi : turn Real.pi = -1 := Complex.exp_pi_mul_I
  have hh := congrArg Complex.re he
  norm_num [circle, turn_zero, hpi, Complex.add_re] at hh

noncomputable def cycle (k : ℤ) : Set Surface.{u} := range (lifted k)

lemma cycle_limit (k : ℤ) : IsLimitCycle sectionField (cycle.{u} k) := by
  refine ⟨⟨lifted k, 2 * Real.pi, by positivity, lifted_periodic k, lifted_integral k,
    lifted_nonconstant k, rfl⟩, ?_⟩
  let f : Surface → ℂ := fun w => Complex.exp w.down
  have hf : Continuous f := Complex.continuous_exp.comp Homeomorph.ulift.continuous
  let U := (branch k).source ∩ f ⁻¹' ({(2 : ℂ)}ᶜ)
  have hc : cycle k ⊆ U := by
    rintro _ ⟨t, rfl⟩
    exact ⟨lifted_source k t, by
      change Complex.exp (lifted k t).down ≠ 2
      rw [lifted_projects]
      exact circle_ne_center t⟩
  refine ⟨U, (branch k).open_source.inter (isOpen_compl_singleton.preimage hf), hc, ?_⟩
  rintro C' ⟨γ, T, hT, hper, hint, _, rfl⟩ hsub
  let z : ℝ → ℂ := f ∘ γ
  have hz : ∀ t, HasDerivAt z (field (z t)) t := integral_projects hint
  have hne (t : ℝ) : z t ≠ 2 := (hsub (mem_range_self t)).2
  have hr := range_of_rotation hz
    (radial_one_of_periodic hT (fun t => congrArg f (hper t)) hz hne)
  have hj : InjOn f (branch k).source := by
    intro x hx y hy he
    apply (branch k).injOn hx hy
    rw [branch_apply, branch_apply]
    exact he
  ext w
  constructor
  · rintro ⟨t, rfl⟩
    have hm : z t ∈ range circle := hr ▸ mem_range_self t
    obtain ⟨s, hs⟩ := hm
    exact ⟨s, hj (lifted_source k s) (hsub (mem_range_self t)).1
      ((lifted_projects k s).trans hs)⟩
  · rintro ⟨t, rfl⟩
    have hm : circle t ∈ range z := hr.symm ▸ mem_range_self t
    obtain ⟨s, hs⟩ := hm
    exact ⟨s, hj (hsub (mem_range_self s)).1 (lifted_source k t)
      (hs.trans (lifted_projects k t).symm)⟩

lemma shift_injective : Function.Injective shift := by
  intro k l h
  have hi := congrArg Complex.im h
  have hkl : (k : ℝ) * (2 * Real.pi) = (l : ℝ) * (2 * Real.pi) := by
    simpa [shift, Complex.mul_im, Complex.mul_re] using hi
  have he := mul_right_cancel₀ (show 2 * Real.pi ≠ 0 by positivity) hkl
  exact_mod_cast he

lemma cycle_injective : Function.Injective (cycle.{u}) := by
  intro k l h
  have hm : lifted k 0 ∈ cycle.{u} l := h ▸ mem_range_self 0
  obtain ⟨t, ht⟩ := hm
  have hc : circle t = circle 0 := by
    rw [← lifted_projects l t, ← lifted_projects k 0, ht]
  have hv : lifted.{u} l t = lifted l 0 := congrArg (branch l).symm hc
  have he := congrArg ULift.down (ht.symm.trans hv)
  change Complex.log (circle 0) + shift k = Complex.log (circle 0) + shift l at he
  exact shift_injective (add_left_cancel he)

end AffineCycleCover

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500613.main) := by
  intro h
  open AffineCycleCover in
  exact (Set.infinite_of_injective_forall_mem cycle_injective cycle_limit).not_finite
    (h Surface atlas_affine sectionField section_polynomial)
