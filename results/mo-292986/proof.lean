import OMAStatements.S_mo_292986

open OMA.S_mo_292986
open scoped RealInnerProductSpace Topology
open Set Filter

noncomputable def mo292986Cross : Ambient →L[ℝ] Ambient →L[ℝ] Ambient :=
  LinearMap.toContinuousLinearMap <|
    (LinearMap.toContinuousLinearMap :
      (Ambient →ₗ[ℝ] Ambient) ≃ₗ[ℝ] (Ambient →L[ℝ] Ambient)).toLinearMap.comp <|
    LinearMap.mk₂ ℝ sphereJ
      (by intros; simp [sphereJ, map_add])
      (by intros; simp [sphereJ, map_smul])
      (by intros; simp [sphereJ, map_add])
      (by intros; simp [sphereJ, map_smul])

lemma mo292986Cross_apply (x v : Ambient) : mo292986Cross x v = sphereJ x v := rfl

lemma mo292986Inner_coords (x v : Ambient) : ⟪x, v⟫ = dotProduct x.ofLp v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm]

lemma mo292986Inner_cross (x v : Ambient) : ⟪x, sphereJ x v⟫ = 0 := by
  rw [mo292986Inner_coords]
  change dotProduct x.ofLp (crossProduct x.ofLp v.ofLp) = 0
  exact dot_self_cross _ _

lemma mo292986Cross_cross (x v w : Ambient) :
    sphereJ x (sphereJ v w) = ⟪x, w⟫ • v - ⟪v, x⟫ • w := by
  rw [mo292986Inner_coords, mo292986Inner_coords]
  apply WithLp.ofLp_injective
  exact cross_cross_eq_smul_sub_smul' x.ofLp v.ofLp w.ofLp

lemma mo292986Cross_cross_left (x v w : Ambient) :
    sphereJ (sphereJ x v) w = ⟪x, w⟫ • v - ⟪v, w⟫ • x := by
  rw [mo292986Inner_coords, mo292986Inner_coords]
  apply WithLp.ofLp_injective
  exact cross_cross_eq_smul_sub_smul x.ofLp v.ofLp w.ofLp

lemma mo292986Cross_self (x : Ambient) : sphereJ x x = 0 := by
  simp [sphereJ, cross_self]

lemma mo292986Unit (x : Ambient) : x ∈ roundSphere ↔ ⟪x, x⟫ = 1 := by
  rw [roundSphere, Metric.mem_sphere, dist_zero_right, real_inner_self_eq_norm_sq]
  constructor
  · intro h
    rw [h]
    norm_num
  · intro h
    nlinarith [norm_nonneg x]

lemma mo292986Radial {X : Ambient → Ambient} {x : Ambient} (hx : x ∈ roundSphere)
    (hd : DifferentiableAt ℝ X x)
    (h : HasRoundCovariantDerivativeAt X x (X x) 0 ∨
      HasRoundCovariantDerivativeAt (fun y => sphereJ y (X y)) x (X x) 0) :
    fderiv ℝ X x (X x) = ⟪x, fderiv ℝ X x (X x)⟫ • x := by
  rcases h with ⟨D, hD, hrad⟩ | ⟨D, hD, hrad⟩
  · rw [hD.fderiv]
    exact sub_eq_zero.mp hrad
  · have hJ := (mo292986Cross.hasFDerivAt (x := x)).clm_apply hd.hasFDerivAt
    simp only [mo292986Cross_apply] at hJ
    have hval := congrArg (fun D : Ambient →L[ℝ] Ambient => D (X x)) (hD.unique hJ)
    change D (X x) = mo292986Cross x (fderiv ℝ X x (X x)) +
      mo292986Cross (X x) (X x) at hval
    rw [mo292986Cross_apply, mo292986Cross_apply, mo292986Cross_self, add_zero] at hval
    rw [hval, mo292986Inner_cross, zero_smul, sub_zero] at hrad
    have hzero := mo292986Cross_cross x x (fderiv ℝ X x (X x))
    rw [hrad, show sphereJ x 0 = 0 by rw [← mo292986Cross_apply, map_zero],
      (mo292986Unit x).mp hx, one_smul] at hzero
    exact (sub_eq_zero.mp hzero.symm).symm

lemma mo292986LocallyConstant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (h : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f 0 t) :
    ∀ᶠ t in 𝓝 (0 : ℝ), f t = f 0 := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.mp h
  have hz : (0 : ℝ) ∈ Metric.ball 0 ε := Metric.mem_ball_self hε
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
  exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℝ) ε).isPreconnected
    (fun s hs => (hb s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hb s hs).deriv) ht hz

lemma mo292986LocalCurve {X : Ambient → Ambient} (hX : IsAnalyticTangentField X)
    {p : Ambient} (hp : p ∈ roundSphere) :
    ∃ γ : ℝ → Ambient, γ 0 = p ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ roundSphere ∧ HasDerivAt γ (X (γ t)) t) := by
  let F : Ambient → Ambient := fun y => X y - (⟪y, X y⟫ / ⟪y, y⟫) • y
  have hd : ContDiffAt ℝ 1 X p := (hX.1 p hp).contDiffAt
  have hi : ContDiffAt ℝ 1 (fun y : Ambient => y) p := contDiffAt_id
  have hpone := (mo292986Unit p).mp hp
  have hF : ContDiffAt ℝ 1 F p := hd.sub
    ((((hi.inner ℝ hd).div (hi.inner ℝ hi) (by change ⟪p, p⟫ ≠ 0; rw [hpone]; exact one_ne_zero))).smul hi)
  obtain ⟨ε, hε, a, r, L, K, hr, hPL⟩ := IsPicardLindelof.of_contDiffAt_one hF
  obtain ⟨γ, h0, hγ⟩ := (hPL 0).exists_eq_forall_mem_Icc_hasDerivWithinAt
    (Metric.mem_closedBall_self (by positivity : 0 ≤ (r : ℝ)))
  change γ 0 = p at h0
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt γ (F (γ t)) t := by
    filter_upwards [isOpen_Ioo.eventually_mem
      (show (0 : ℝ) ∈ Ioo (0 - ε) (0 + ε) by simp [hε])] with t ht
    exact (hγ t (Ioo_subset_Icc_self ht)).hasDerivAt
      (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self)
  have hc : ContinuousAt γ 0 := hnear.self_of_nhds.continuousAt
  have hnonzero : ∀ᶠ t in 𝓝 (0 : ℝ), ⟪γ t, γ t⟫ ≠ 0 := by
    apply (hc.inner hc).eventually_ne
    rw [h0, hpone]
    norm_num
  have hsquare : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s => ⟪γ s, γ s⟫) 0 t := by
    filter_upwards [hnear, hnonzero] with t ht hn
    have hz : ⟪γ t, F (γ t)⟫ = 0 := by
      dsimp [F]
      rw [inner_sub_right, real_inner_smul_right]
      field_simp
      ring
    have hz' : ⟪F (γ t), γ t⟫ = 0 := (real_inner_comm _ _).trans hz
    simpa only [hz, hz', add_zero] using ht.inner ℝ ht
  have hunit := mo292986LocallyConstant hsquare
  refine ⟨γ, h0, ?_⟩
  filter_upwards [hnear, hunit] with t ht hu
  rw [h0, hpone] at hu
  have hs : γ t ∈ roundSphere := (mo292986Unit _).2 hu
  exact ⟨hs, by simpa [F, hX.2 _ hs] using ht⟩

lemma mo292986LocalAccel {X : Ambient → Ambient} (hX : IsAnalyticTangentField X)
    (hrad : ∀ x ∈ roundSphere, fderiv ℝ X x (X x) = ⟪x, fderiv ℝ X x (X x)⟫ • x)
    {p : Ambient} {γ : ℝ → Ambient} (h0 : γ 0 = p)
    (hγ : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ roundSphere ∧ HasDerivAt γ (X (γ t)) t) :
    ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (X ∘ γ) (-(‖X p‖ ^ 2) • γ t) t := by
  have hm : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᶠ s in 𝓝 t, γ s ∈ roundSphere :=
    eventually_eventually_nhds.mpr (hγ.mono fun _ h => h.1)
  have ha : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (X ∘ γ) (-⟪X (γ t), X (γ t)⟫ • γ t) t := by
    filter_upwards [hγ, hm] with t ht hm'
    have hY := (hX.1 _ ht.1).differentiableAt.hasFDerivAt.comp_hasDerivAt t ht.2
    have hz : (fun s => ⟪γ s, (X ∘ γ) s⟫) =ᶠ[𝓝 t] fun _ => 0 :=
      hm'.mono fun s hs => hX.2 _ hs
    have hc := ((ht.2.inner ℝ hY).congr_of_eventuallyEq hz.symm).unique
      (hasDerivAt_const t (0 : ℝ))
    change ⟪γ t, fderiv ℝ X (γ t) (X (γ t))⟫ + ⟪X (γ t), X (γ t)⟫ = 0 at hc
    rwa [hrad _ ht.1, eq_neg_of_add_eq_zero_left hc] at hY
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s => ⟪(X ∘ γ) s, (X ∘ γ) s⟫) 0 t := by
    filter_upwards [hγ, ha] with t ht hat
    have horth := hX.2 _ ht.1
    have horth' : ⟪X (γ t), γ t⟫ = 0 := by rwa [real_inner_comm]
    simpa [Function.comp_def, real_inner_smul_left, real_inner_smul_right, horth, horth'] using
      hat.inner ℝ hat
  filter_upwards [ha, mo292986LocallyConstant he] with t ht ht'
  change ⟪X (γ t), X (γ t)⟫ = ⟪X (γ 0), X (γ 0)⟫ at ht'
  rwa [ht', h0, real_inner_self_eq_norm_sq] at ht

noncomputable def mo292986Circle (p u : Ambient) (t : ℝ) : Ambient :=
  Real.cos t • p + Real.sin t • u

noncomputable def mo292986Velocity (p u : Ambient) (t : ℝ) : Ambient :=
  (-Real.sin t) • p + Real.cos t • u

lemma mo292986Circle_unit {p u : Ambient} (hp : ⟪p, p⟫ = 1) (hu : ⟪u, u⟫ = 1)
    (hpu : ⟪p, u⟫ = 0) (t : ℝ) : mo292986Circle p u t ∈ roundSphere := by
  apply (mo292986Unit _).2
  have hup : ⟪u, p⟫ = 0 := by rwa [real_inner_comm]
  simp only [mo292986Circle, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hp, hu, hpu, hup, mul_one, mul_zero, add_zero, zero_add]
  nlinarith [Real.sin_sq_add_cos_sq t]

lemma mo292986Circle_deriv (p u : Ambient) (t : ℝ) :
    HasDerivAt (mo292986Circle p u) (mo292986Velocity p u t) t :=
  ((Real.hasDerivAt_cos t).smul_const p).add ((Real.hasDerivAt_sin t).smul_const u)

lemma mo292986Velocity_deriv (p u : Ambient) (t : ℝ) :
    HasDerivAt (mo292986Velocity p u) (-mo292986Circle p u t) t := by
  have h := (((Real.hasDerivAt_sin t).neg).smul_const p).add ((Real.hasDerivAt_cos t).smul_const u)
  change HasDerivAt (mo292986Velocity p u) _ t at h
  convert h using 1
  simp [mo292986Circle, neg_smul, add_comm]

lemma mo292986Circle_analytic (p u : Ambient) (t : ℝ) :
    AnalyticAt ℝ (mo292986Circle p u) t :=
  (Real.analyticAt_cos.smul analyticAt_const).add (Real.analyticAt_sin.smul analyticAt_const)

lemma mo292986Velocity_analytic (p u : Ambient) (t : ℝ) :
    AnalyticAt ℝ (mo292986Velocity p u) t :=
  (Real.analyticAt_sin.neg.smul analyticAt_const).add (Real.analyticAt_cos.smul analyticAt_const)

lemma mo292986Compare {g v G V : ℝ → Ambient} {k : ℝ} (hk : 0 < k)
    (hg : g 0 = G 0) (hv : v 0 = V 0)
    (hg' : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (v t) t)
    (hv' : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt v (-(k ^ 2) • g t) t)
    (hG' : ∀ t, HasDerivAt G (V t) t)
    (hV' : ∀ t, HasDerivAt V (-(k ^ 2) • G t) t) :
    ∀ᶠ t in 𝓝 (0 : ℝ), g t = G t ∧ v t = V t := by
  let a : ℝ → Ambient := fun t => g t - G t
  let b : ℝ → Ambient := fun t => v t - V t
  let e : ℝ → ℝ := fun t => k ^ 2 * ⟪a t, a t⟫ + ⟪b t, b t⟫
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt e 0 t := by
    filter_upwards [hg', hv'] with t ht ht'
    have ha : HasDerivAt a (b t) t := ht.sub (hG' t)
    have hb : HasDerivAt b (-(k ^ 2) • a t) t := by
      change HasDerivAt (v - V) (-(k ^ 2) • (g t - G t)) t
      rw [smul_sub]
      exact ht'.sub (hV' t)
    have h := ((ha.inner ℝ ha).const_mul (k ^ 2)).add (hb.inner ℝ hb)
    change HasDerivAt e _ t at h
    convert h using 1
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (b t) (a t)]
    ring
  have h0 : e 0 = 0 := by simp [e, a, b, hg, hv]
  filter_upwards [mo292986LocallyConstant he] with t ht
  rw [h0] at ht
  change k ^ 2 * ⟪a t, a t⟫ + ⟪b t, b t⟫ = 0 at ht
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at ht
  have ha : ‖a t‖ = 0 := by
    have hprod : k ^ 2 * ‖a t‖ ^ 2 = 0 :=
      le_antisymm (by nlinarith [sq_nonneg ‖b t‖]) (by positivity)
    rcases mul_eq_zero.mp hprod with h | h
    · exact (ne_of_gt (pow_pos hk 2) h).elim
    · nlinarith
  have hb : ‖b t‖ = 0 := by rw [ha] at ht; nlinarith
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp ha), sub_eq_zero.mp (norm_eq_zero.mp hb)⟩

lemma mo292986FullCircle {X : Ambient → Ambient} (hX : IsAnalyticTangentField X)
    (hrad : ∀ x ∈ roundSphere, fderiv ℝ X x (X x) = ⟪x, fderiv ℝ X x (X x)⟫ • x)
    {p : Ambient} (hp : p ∈ roundSphere) (hx : X p ≠ 0) :
    ∃ (u : Ambient) (k : ℝ), ⟪u, u⟫ = 1 ∧ ⟪p, u⟫ = 0 ∧ 0 < k ∧
      ∀ t, X (mo292986Circle p u t) = k • mo292986Velocity p u t := by
  let k := ‖X p‖
  let u := k⁻¹ • X p
  have hk : 0 < k := norm_pos_iff.mpr hx
  have hkp : k • u = X p := by simp [u, smul_smul, ne_of_gt hk]
  have hu : ⟪u, u⟫ = 1 := by
    change ⟪k⁻¹ • X p, k⁻¹ • X p⟫ = 1
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    change k⁻¹ * (k⁻¹ * k ^ 2) = 1
    field_simp [ne_of_gt hk]
  have hpu : ⟪p, u⟫ = 0 := by simp [u, real_inner_smul_right, hX.2 p hp]
  let G : ℝ → Ambient := fun t => mo292986Circle p u (k * t)
  let V : ℝ → Ambient := fun t => k • mo292986Velocity p u (k * t)
  have hkder (t : ℝ) : HasDerivAt (fun s : ℝ => k * s) k t := by
    simpa using (hasDerivAt_id t).const_mul k
  have hG (t : ℝ) : HasDerivAt G (V t) t := by
    exact (mo292986Circle_deriv p u (k * t)).scomp t (hkder t)
  have hV (t : ℝ) : HasDerivAt V (-(k ^ 2) • G t) t := by
    have h := ((mo292986Velocity_deriv p u (k * t)).scomp t (hkder t)).const_smul k
    change HasDerivAt V _ t at h
    simpa only [G, smul_neg, smul_smul, ← pow_two, neg_smul] using h
  obtain ⟨γ, h0, hγ⟩ := mo292986LocalCurve hX hp
  have hG0 : γ 0 = G 0 := by simp [h0, G, mo292986Circle]
  have hV0 : (X ∘ γ) 0 = V 0 := by simpa [h0, V, mo292986Velocity] using hkp.symm
  have heq := mo292986Compare hk hG0 hV0 (hγ.mono fun _ h => h.2)
    (mo292986LocalAccel hX hrad h0 hγ) hG hV
  have han (t : ℝ) : AnalyticAt ℝ (fun s : ℝ => k * s) t :=
    analyticAt_const.mul analyticAt_id
  have hGA (t : ℝ) : AnalyticAt ℝ G t := (mo292986Circle_analytic p u (k * t)).comp (han t)
  have hVA : AnalyticOnNhd ℝ V univ := by
    intro t _
    change AnalyticAt ℝ (k • (mo292986Velocity p u ∘ fun s : ℝ => k * s)) t
    exact ((mo292986Velocity_analytic p u (k * t)).comp (han t)).const_smul
  have hXA : AnalyticOnNhd ℝ (X ∘ G) univ := by
    intro t _
    have hm : G t ∈ roundSphere := mo292986Circle_unit ((mo292986Unit p).mp hp) hu hpu (k * t)
    exact (hX.1 (G t) hm).comp (hGA t)
  have hnear : X ∘ G =ᶠ[𝓝 (0 : ℝ)] V := by
    filter_upwards [heq] with t ht
    exact (congrArg X ht.1.symm).trans ht.2
  have hglob := hXA.eqOn_of_preconnected_of_eventuallyEq hVA isPreconnected_univ (mem_univ 0) hnear
  refine ⟨u, k, hu, hpu, hk, fun t => ?_⟩
  have ht := hglob (mem_univ (t / k))
  change X (mo292986Circle p u (k * (t / k))) =
    k • mo292986Velocity p u (k * (t / k)) at ht
  simpa [mul_div_cancel₀ _ (ne_of_gt hk)] using ht

lemma mo292986GlobalConstant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (h : ∀ t, HasDerivAt f 0 t) (s t : ℝ) : f s = f t :=
  isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
    (fun x _ => (h x).differentiableAt.differentiableWithinAt)
    (fun x _ => (h x).deriv) (mem_univ s) (mem_univ t)

lemma mo292986Circle_cross (p u : Ambient) (t : ℝ) :
    sphereJ (mo292986Circle p u t) (mo292986Velocity p u t) = sphereJ p u := by
  let f : ℝ → Ambient := fun s => sphereJ (mo292986Circle p u s) (mo292986Velocity p u s)
  have h (s : ℝ) : HasDerivAt f 0 s := by
    have h₁ := mo292986Cross.hasFDerivAt.comp_hasDerivAt s (mo292986Circle_deriv p u s)
    have h₂ := h₁.clm_apply (mo292986Velocity_deriv p u s)
    change HasDerivAt f (mo292986Cross (mo292986Velocity p u s) (mo292986Velocity p u s) +
      mo292986Cross (mo292986Circle p u s) (-mo292986Circle p u s)) s at h₂
    simpa only [map_neg, mo292986Cross_apply, mo292986Cross_self, neg_zero, add_zero] using h₂
  simpa [f, mo292986Circle, mo292986Velocity] using mo292986GlobalConstant h t 0

lemma mo292986Circle_normal {X : Ambient → Ambient} {p u : Ambient} {k : ℝ}
    (h : ∀ t, X (mo292986Circle p u t) = k • mo292986Velocity p u t) (t : ℝ) :
    sphereJ (mo292986Circle p u t) (X (mo292986Circle p u t)) = k • sphereJ p u := by
  rw [h t, ← mo292986Cross_apply, map_smul, mo292986Cross_apply, mo292986Circle_cross]

lemma mo292986Normal_unit {p u : Ambient} (hp : ⟪p, p⟫ = 1) (hu : ⟪u, u⟫ = 1)
    (hpu : ⟪p, u⟫ = 0) : ⟪sphereJ p u, sphereJ p u⟫ = 1 := by
  let n := sphereJ p u
  change ⟪n, n⟫ = 1
  have hup : ⟪u, p⟫ = 0 := by rwa [real_inner_comm]
  have hnp : sphereJ n p = u := by
    change sphereJ (sphereJ p u) p = u
    rw [mo292986Cross_cross_left, hp, hup, one_smul, zero_smul, sub_zero]
  have hnu : sphereJ n u = -p := by
    change sphereJ (sphereJ p u) u = -p
    rw [mo292986Cross_cross_left, hpu, hu, one_smul, zero_smul, zero_sub]
  have hpn : ⟪p, n⟫ = 0 := mo292986Inner_cross p u
  have h := mo292986Cross_cross n n p
  rw [hnp, hnu, real_inner_comm p n, hpn, zero_smul, zero_sub] at h
  have hh := congrArg (fun y : Ambient => ⟪p, y⟫) h
  change ⟪p, -p⟫ = ⟪p, -(⟪n, n⟫ • p)⟫ at hh
  simpa only [inner_neg_right, real_inner_smul_right, hp, mul_one, neg_inj] using hh.symm

lemma mo292986Circle_range {p u z : Ambient} (hp : ⟪p, p⟫ = 1) (hu : ⟪u, u⟫ = 1)
    (hpu : ⟪p, u⟫ = 0) (hz : z ∈ roundSphere) (hnz : ⟪sphereJ p u, z⟫ = 0) :
    ∃ t, mo292986Circle p u t = z := by
  let n := sphereJ p u
  let a := ⟪p, z⟫
  let b := ⟪u, z⟫
  have hup : ⟪u, p⟫ = 0 := by rwa [real_inner_comm]
  have hnp : sphereJ n p = u := by
    change sphereJ (sphereJ p u) p = u
    rw [mo292986Cross_cross_left, hp, hup, one_smul, zero_smul, sub_zero]
  have hnu : sphereJ n u = -p := by
    change sphereJ (sphereJ p u) u = -p
    rw [mo292986Cross_cross_left, hpu, hu, one_smul, zero_smul, zero_sub]
  have hn := mo292986Normal_unit hp hu hpu
  change ⟪n, n⟫ = 1 at hn
  change ⟪n, z⟫ = 0 at hnz
  have hdecomp : z = a • p + b • u := by
    have hh := mo292986Cross_cross n n z
    rw [hnz, hn, zero_smul, one_smul, zero_sub] at hh
    rw [show sphereJ n z = a • u - b • p from mo292986Cross_cross_left p u z,
      ← mo292986Cross_apply, map_sub, map_smul, map_smul,
      mo292986Cross_apply, mo292986Cross_apply, hnu, hnp, smul_neg, ← neg_add', neg_inj] at hh
    exact hh.symm
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have h := (mo292986Unit z).mp hz
    rw [hdecomp] at h
    simp only [inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hp, hu, hpu, hup, mul_one, mul_zero, add_zero, zero_add] at h
    nlinarith
  have hc : Real.cos (Real.arccos a) = a :=
    Real.cos_arccos (by nlinarith [sq_nonneg b]) (by nlinarith [sq_nonneg b])
  have hs : Real.sin (Real.arccos a) = |b| := by
    rw [Real.sin_arccos, show 1 - a ^ 2 = b ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases hb : 0 ≤ b
  · exact ⟨Real.arccos a, by rw [mo292986Circle, hc, hs, abs_of_nonneg hb, ← hdecomp]⟩
  · exact ⟨-Real.arccos a, by
      rw [mo292986Circle, Real.cos_neg, Real.sin_neg, hc, hs, abs_of_neg (lt_of_not_ge hb),
        neg_neg, ← hdecomp]⟩

lemma mo292986NoNonzero {X : Ambient → Ambient} (hX : IsAnalyticTangentField X)
    (hrad : ∀ x ∈ roundSphere, fderiv ℝ X x (X x) = ⟪x, fderiv ℝ X x (X x)⟫ • x)
    {p : Ambient} (hp : p ∈ roundSphere) : X p = 0 := by
  by_contra hx
  obtain ⟨u, k, hu, hpu, hk, hcircle⟩ := mo292986FullCircle hX hrad hp hx
  have hpone := (mo292986Unit p).mp hp
  let n := sphereJ p u
  have hn : ⟪n, n⟫ = 1 := mo292986Normal_unit hpone hu hpu
  have hpn : ⟪p, n⟫ = 0 := mo292986Inner_cross p u
  have hnp : ⟪n, p⟫ = 0 := by rwa [real_inner_comm]
  have hstart : mo292986Circle p n 0 = p := by simp [mo292986Circle]
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), X (mo292986Circle p n t) ≠ 0 := by
    have hc : ContinuousAt (X ∘ mo292986Circle p n) 0 :=
      ((hX.1 _ (hstart.symm ▸ hp)).continuousAt).comp
        (mo292986Circle_deriv p n 0).continuousAt
    apply hc.eventually_ne
    simpa only [Function.comp_apply, hstart] using hx
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  let θ := min (ε / 2) (Real.pi / 2)
  have hθ : 0 < θ := lt_min (by positivity) (by positivity)
  have hθπ : θ < Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have hθε : θ < ε := (min_le_left _ _).trans_lt (by linarith)
  let q := mo292986Circle p n θ
  have hq : q ∈ roundSphere := mo292986Circle_unit hpone hn hpn θ
  have hqx : X q ≠ 0 := hb θ (by simpa [Real.dist_eq, abs_of_pos hθ] using hθε)
  have hqn : 0 < ⟪n, q⟫ := by
    simpa only [q, mo292986Circle, inner_add_right, real_inner_smul_right, hnp, hn,
      mul_zero, mul_one, zero_add] using Real.sin_pos_of_pos_of_lt_pi hθ hθπ
  obtain ⟨v, l, hv, hqv, hl, hsecond⟩ := mo292986FullCircle hX hrad hq hqx
  let f : ℝ → ℝ := fun t => -⟪n, mo292986Circle q v t⟫
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t =>
    (continuousAt_const.inner (mo292986Circle_deriv q v t).continuousAt).neg
  have hf0 : f 0 ≤ 0 := by simpa [f, mo292986Circle] using hqn.le
  have hfπ : 0 ≤ f Real.pi := by simpa [f, mo292986Circle] using hqn.le
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc Real.pi_pos.le hf.continuousOn ⟨hf0, hfπ⟩
  have hrt : ⟪n, mo292986Circle q v t⟫ = 0 := by simpa only [f, neg_eq_zero] using ht
  have hr := mo292986Circle_unit ((mo292986Unit q).mp hq) hv hqv t
  obtain ⟨s, hs⟩ := mo292986Circle_range hpone hu hpu hr hrt
  have h₁ := mo292986Circle_normal hcircle s
  rw [hs] at h₁
  have h₂ := mo292986Circle_normal hsecond t
  have he : l • sphereJ q v = k • n := h₂.symm.trans h₁
  have hqzero : ⟪q, l • sphereJ q v⟫ = 0 := by
    rw [real_inner_smul_right, mo292986Inner_cross, mul_zero]
  rw [he, real_inner_smul_right, real_inner_comm n q] at hqzero
  exact (ne_of_gt (mul_pos hk hqn)) hqzero

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292986.main) := by
  rintro ⟨X, hX, hcycle, heq⟩
  have hrad (p : Ambient) (hp : p ∈ roundSphere) :
      fderiv ℝ X p (X p) = ⟪p, fderiv ℝ X p (X p)⟫ • p := by
    apply mo292986Radial hp (hX.1 p hp).differentiableAt
    exact heq.elim (fun h => Or.inl (h p hp)) (fun h => Or.inr (h p hp))
  obtain ⟨γ, T, U, ⟨_, _, ⟨s, t, hst⟩, hγ, hode⟩, _⟩ := hcycle
  apply hst
  apply mo292986GlobalConstant _ s t
  intro r
  have hr : γ r ∈ roundSphere := hγ (mem_range_self r)
  have hd := (hode.isIntegralCurveAt r).hasDerivAt
  change HasDerivAt γ (X (γ r)) r at hd
  rwa [mo292986NoNonzero hX hrad hr] at hd
