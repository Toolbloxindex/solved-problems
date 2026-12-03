import OMAStatements.S_mo_423565

open scoped Manifold ContDiff Topology
open Filter Set

namespace AffLine

abbrev Model (n : ℕ) := Fin n → ℝ

theorem action_smooth {n : ℕ} {G : Type} [Group G] [TopologicalSpace G]
    [ChartedSpace (Model n) G] [MulAction G ℝ]
    [ContMDiffSMul 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ G ℝ] (g : G) : ContDiff ℝ ∞ (fun x : ℝ => g • x) :=
  ((contMDiff_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Model n)) (c := g)
    (n := ∞)).smul contMDiff_id).contDiff

section Action

variable {n : ℕ} {G : Type} [Group G] [TopologicalSpace G]
  [ChartedSpace (Model n) G] [LieGroup 𝓘(ℝ, Model n) ∞ G]
  [MulAction G ℝ] [ContMDiffSMul 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ G ℝ]

abbrev coord (g : G) := chartAt (Model n) g

def chartAction (g : G) (z : Model n × ℝ) : ℝ := (coord (n := n) g).symm z.1 • z.2

theorem chartAction_smooth (g : G) :
    ContDiffOn ℝ ∞ (chartAction (n := n) g) ((coord (n := n) g).target ×ˢ (univ : Set ℝ)) := by
  have he : ContMDiffOn 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞
      (coord (n := n) g).symm (coord (n := n) g).target := contMDiffOn_chart_symm
  have hi : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ id (univ : Set ℝ) :=
    contMDiff_id.contMDiffOn
  have h := he.prodMap hi
  have hsm : ContMDiffOn (𝓘(ℝ, Model n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : G × ℝ => p.1 • p.2) univ := contMDiff_smul.contMDiffOn
  have hh := hsm.comp h (fun _ _ => mem_univ _)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hh
  exact contMDiffOn_iff_contDiffOn.mp hh

theorem chartAction_at (g : G) {u : Model n} (hu : u ∈ (coord (n := n) g).target) (x : ℝ) :
    ContDiffAt ℝ ∞ (chartAction g) (u, x) :=
  (chartAction_smooth g).contDiffAt ((coord (n := n) g).open_target.prod isOpen_univ |>.mem_nhds
    ⟨hu, mem_univ x⟩)

noncomputable def velocity : Model n →ₗ[ℝ] (ℝ → ℝ) where
  toFun v x := fderiv ℝ (chartAction (1 : G)) (coord (n := n) (1 : G) 1, x) (v, 0)
  map_add' u v := by
    funext x
    let L := fderiv ℝ (chartAction (1 : G)) (coord (n := n) (1 : G) 1, x)
    change L (u + v, 0) = L (u, 0) + L (v, 0)
    rw [← map_add]
    simp
  map_smul' a v := by
    funext x
    rw [RingHom.id_apply]
    change fderiv ℝ (chartAction (1 : G)) (coord (n := n) (1 : G) 1, x) (a • v, 0) =
      a • fderiv ℝ (chartAction (1 : G)) (coord (n := n) (1 : G) 1, x) (v, 0)
    rw [← map_smul]
    simp

noncomputable abbrev fields := (velocity (G := G) (n := n)).range

theorem velocity_smooth (v : Model n) : Differentiable ℝ (velocity (G := G) v) := by
  intro x
  have hu := (coord (n := n) (1 : G)).map_source (mem_chart_source (Model n) (1 : G))
  have hs : IsOpen ((coord (n := n) (1 : G)).target ×ˢ (univ : Set ℝ)) :=
    (coord (n := n) (1 : G)).open_target.prod isOpen_univ
  have hf := (chartAction_smooth (n := n) (1 : G)).fderiv_of_isOpen hs (m := (1 : ℕ∞ω)) (by decide)
  have hc : ContDiffAt ℝ 1 (fun y : ℝ => (coord (n := n) (1 : G) 1, y)) x :=
    contDiffAt_const.prodMk contDiffAt_id
  have h := (hf.contDiffAt (hs.mem_nhds ⟨hu, mem_univ x⟩)).comp x hc
  exact (h.clm_apply contDiffAt_const).differentiableAt (by simp)

theorem velocity_curve (c : ℝ → G) (t : ℝ)
    (hc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n) ∞ c t)
    (hc0 : c t = 1) (x : ℝ) :
    HasDerivAt (fun s => c s • x)
      (velocity (G := G) (deriv (fun s => coord (n := n) (1 : G) (c s)) t) x) t := by
  let e := coord (n := n) (1 : G)
  have hs : c t ∈ e.source := hc0 ▸ mem_chart_source (Model n) (1 : G)
  have he : ContMDiffAt 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞ e (c t) :=
    contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds hs)
  have hcoord := ((he.comp t hc).contDiffAt.differentiableAt (by simp)).hasDerivAt
  have hp := hcoord.prodMk (hasDerivAt_const t x)
  have hh := (chartAction_at (1 : G) (e.map_source hs) x).differentiableAt
    (by simp : (∞ : ℕ∞ω) ≠ 0)
  have h := hh.hasFDerivAt.comp_hasDerivAt t hp
  have heq : (fun s : ℝ => c s • x) =ᶠ[𝓝 t]
      chartAction (1 : G) ∘ (fun s => (e (c s), x)) := by
    filter_upwards [hc.continuousAt.eventually (e.open_source.mem_nhds hs)] with s hst
    exact congrArg (fun g : G => g • x) (e.left_inv hst).symm
  have hd := h.congr_of_eventuallyEq heq
  change HasDerivAt _ (fderiv ℝ (chartAction (1 : G)) (e (c t), x)
    (deriv (fun s => e (c s)) t, 0)) t at hd
  rw [hc0] at hd
  exact hd

theorem velocity_realized (v : Model n) :
    ∃ c : ℝ → G, c 0 = 1 ∧ ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n) ∞ c 0 ∧
      ∀ x : ℝ, HasDerivAt (fun s => c s • x) (velocity (G := G) v x) 0 := by
  let e := coord (n := n) (1 : G)
  let a : ℝ → Model n := fun s => e 1 + s • v
  have ha0 : a 0 = e 1 := by simp [a]
  have ha : ContDiff ℝ ∞ a := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hat : a 0 ∈ e.target := ha0 ▸ e.map_source (mem_chart_source (Model n) (1 : G))
  let c : ℝ → G := e.symm ∘ a
  have hc0 : c 0 = 1 := by
    change e.symm (a 0) = 1
    rw [ha0, e.left_inv (mem_chart_source (Model n) (1 : G))]
  have he : ContMDiffAt 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞ e.symm (a 0) :=
    contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds hat)
  have hc := he.comp 0 ha.contMDiff.contMDiffAt
  refine ⟨c, hc0, hc, fun x => ?_⟩
  have heq : (fun s : ℝ => e (c s)) =ᶠ[𝓝 0] a := by
    filter_upwards [ha.continuous.continuousAt.eventually (e.open_target.mem_nhds hat)]
      with s hs
    exact e.right_inv hs
  have had : HasDerivAt a v 0 := by
    have hh := (hasDerivAt_id (0 : ℝ)).smul (hasDerivAt_const (0 : ℝ) v)
    simpa [a] using hh.const_add (e 1)
  have hv := (had.congr_of_eventuallyEq heq).deriv
  change deriv (fun s => coord (n := n) (1 : G) (c s)) 0 = v at hv
  rw [← hv]
  exact velocity_curve c 0 hc hc0 x


theorem pushforward_mem (g : G) {f : ℝ → ℝ} (hf : f ∈ fields (G := G) (n := n)) :
    (fun x => deriv (fun y : ℝ => g • y) (g⁻¹ • x) * f (g⁻¹ • x)) ∈
      fields (G := G) (n := n) := by
  obtain ⟨v, rfl⟩ := hf
  obtain ⟨c, hc0, hc, hv⟩ := velocity_realized (G := G) v
  let d : ℝ → G := fun s => g * c s * g⁻¹
  have hd0 : d 0 = 1 := by simp [d, hc0]
  have hd : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n) ∞ d 0 :=
    (contMDiffAt_const.mul hc).mul contMDiffAt_const
  refine ⟨deriv (fun s => coord (n := n) (1 : G) (d s)) 0, funext fun x => ?_⟩
  have h := ((action_smooth (n := n) g).differentiable (by simp) _).hasDerivAt.comp 0 (hv (g⁻¹ • x))
  have h' := velocity_curve d 0 hd hd0 x
  have hh : HasDerivAt (fun s => d s • x)
      (deriv (fun y : ℝ => g • y) (g⁻¹ • x) * velocity (G := G) v (g⁻¹ • x)) 0 := by
    simpa only [hc0, one_smul, Function.comp_def, d, mul_smul] using h
  exact h'.unique hh


theorem curve_hasDerivAt_zero
    (hz : ∀ (v : Model n), velocity (G := G) v = 0)
    (c : ℝ → G) (t : ℝ) (hc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n) ∞ c t)
    (x : ℝ) : HasDerivAt (fun s => c s • x) 0 t := by
  let d : ℝ → G := fun s => c s * (c t)⁻¹
  have hd0 : d t = 1 := mul_inv_cancel _
  have hd : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n) ∞ d t := hc.mul contMDiffAt_const
  have hh := velocity_curve d t hd hd0 (c t • x)
  rw [hz] at hh
  simpa only [d, mul_smul, inv_smul_smul, Pi.zero_apply] using hh

theorem locally_constant_action
    (hz : ∀ (v : Model n), velocity (G := G) v = 0) (g : G) (x : ℝ) :
    ∀ᶠ h in 𝓝 g, h • x = g • x := by
  let e := coord (n := n) g
  let F : Model n → ℝ := fun u => e.symm u • x
  have hgs : g ∈ e.source := mem_chart_source (Model n) g
  have hgt := e.map_source hgs
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e g) hgt
  have hF (u : Model n) (hu : u ∈ Metric.ball (e g) r) : DifferentiableAt ℝ F u := by
    have hh := (chartAction_at g (hball hu) x).differentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
    have he : DifferentiableAt ℝ (fun v : Model n => (v, x)) u :=
      differentiableAt_id.prodMk (differentiableAt_const x)
    exact hh.comp u he
  have hder (u : Model n) (hu : u ∈ Metric.ball (e g) r) : fderiv ℝ F u = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    let a : ℝ → Model n := fun t => u + t • v
    have ha0 : a 0 = u := by simp [a]
    have ha : ContDiff ℝ ∞ a := contDiff_const.add (contDiff_id.smul contDiff_const)
    have had : HasDerivAt a v 0 := by
      simpa [a] using ((hasDerivAt_id (0 : ℝ)).smul
        (hasDerivAt_const (0 : ℝ) v)).const_add u
    have he : ContMDiffAt 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞ e.symm (a 0) :=
      contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds (ha0 ▸ hball hu))
    have hc := he.comp 0 ha.contMDiff.contMDiffAt
    have hh := (hF u hu).hasFDerivAt
    rw [← ha0] at hh
    have hzero := (hh.comp_hasDerivAt 0 had).unique (curve_hasDerivAt_zero hz _ 0 hc x)
    simpa only [ha0, zero_apply] using hzero
  have hconst (u : Model n) (hu : u ∈ Metric.ball (e g) r) : F u = F (e g) := by
    have hcv := convex_ball (e g) r
    apply hcv.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    · exact fun y hy => (hF y hy).differentiableWithinAt
    · intro y hy
      rw [(hF y hy).fderivWithin (Metric.isOpen_ball.uniqueDiffWithinAt hy), hder y hy]
    · exact hu
    · exact Metric.mem_ball_self hr
  have hec := e.continuousAt hgs
  filter_upwards [hec.eventually (Metric.ball_mem_nhds (e g) hr),
    e.open_source.mem_nhds hgs] with y hy hys
  have hh := hconst (e y) hy
  simpa only [F, e.left_inv hys, e.left_inv hgs] using hh

theorem countable_orbit_of_zero [SecondCountableTopology G]
    (hz : ∀ (v : Model n), velocity (G := G) v = 0) (x : ℝ) :
    (range fun g : G => g • x).Countable := by
  obtain ⟨s, hs, hd⟩ := (inferInstance : TopologicalSpace.SeparableSpace G).exists_countable_dense
  refine (hs.image fun g : G => g • x).mono ?_
  rintro _ ⟨g, rfl⟩
  have hh := locally_constant_action hz g x
  obtain ⟨u, hu, huo, hgu⟩ := mem_nhds_iff.mp hh
  obtain ⟨y, hyu, hys⟩ := hd.inter_open_nonempty u huo ⟨g, hgu⟩
  exact ⟨y, hys, hu hyu⟩

end Action
end AffLine

namespace AffLine

open Polynomial

theorem mem_of_pointwise_limit (V : Submodule ℝ (ℝ → ℝ)) [FiniteDimensional ℝ V]
    {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {l : Filter ℝ} [l.NeBot]
    (h : ∀ x, Tendsto (fun t => f t x) l (𝓝 (g x)))
    (hm : ∀ᶠ t in l, f t ∈ V) : g ∈ V := by
  have hh := mem_closure_of_tendsto (tendsto_pi_nhds.mpr h) hm
  rw [V.closed_of_finiteDimensional.closure_eq] at hh
  exact hh

theorem deriv_mem (V : Submodule ℝ (ℝ → ℝ)) [FiniteDimensional ℝ V]
    (htrans : ∀ (f : ℝ → ℝ), f ∈ V → ∀ b : ℝ, (fun x => f (x + b)) ∈ V)
    {f : ℝ → ℝ} (hf : f ∈ V) (hs : Differentiable ℝ f) : deriv f ∈ V := by
  apply mem_of_pointwise_limit V
      (f := fun t x => t⁻¹ • (f (x + t) - f x)) (l := 𝓝[≠] (0 : ℝ))
  · intro x
    exact hasDerivAt_iff_tendsto_slope_zero.mp (hs x).hasDerivAt
  · exact Eventually.of_forall fun t => V.smul_mem t⁻¹ (V.sub_mem (htrans f hf t) hf)

theorem eval_primitive (p : ℝ[X]) : ∃ q : ℝ[X], q.derivative = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    exact ⟨p' + q', by simp [hp', hq']⟩
  | monomial n a =>
    refine ⟨monomial (n + 1) (a / (↑n + 1)), ?_⟩
    rw [Polynomial.derivative_monomial, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
      div_mul_cancel₀ _ (by positivity : (↑n + 1 : ℝ) ≠ 0)]

theorem polynomial_of_iterate_deriv
    (V : Submodule ℝ (ℝ → ℝ)) (hder : ∀ f ∈ V, deriv f ∈ V)
    (hs : ∀ f ∈ V, Differentiable ℝ f)
    (N : ℕ) {f : ℝ → ℝ} (hf : f ∈ V) (hz : deriv^[N] f = 0) :
    ∃ p : ℝ[X], f = fun x => p.eval x := by
  induction N generalizing f with
  | zero =>
    exact ⟨0, funext fun x => by simpa using congrFun hz x⟩
  | succ N ih =>
    rw [Function.iterate_succ_apply] at hz
    obtain ⟨p, hp⟩ := ih (hder _ hf) hz
    obtain ⟨q, hq⟩ := eval_primitive p
    have hc (x : ℝ) :
        HasDerivAt (fun y => f y - q.eval y) 0 x := by
      have hh := (hs f hf x).hasDerivAt.sub (q.hasDerivAt x)
      rw [hq, congrFun hp x, sub_self] at hh
      exact hh
    refine ⟨q + C (f 0 - q.eval 0), funext fun x => ?_⟩
    have he := is_const_of_deriv_eq_zero
      (fun x => (hc x).differentiableAt) (fun x => (hc x).deriv) x 0
    simp only [eval_add, eval_C]
    linarith

theorem affine_invariant_polynomial (V : Submodule ℝ (ℝ → ℝ)) [FiniteDimensional ℝ V]
    (hs : ∀ f ∈ V, Differentiable ℝ f)
    (ht : ∀ f ∈ V, ∀ b : ℝ, (fun x => f (x + b)) ∈ V)
    (hd : ∀ f ∈ V, ∀ a : ℝ, a ≠ 0 → (fun x => f (a * x)) ∈ V)
    {f : ℝ → ℝ} (hf : f ∈ V) : ∃ p : ℝ[X], f = fun x => p.eval x := by
  classical
  have hder (f : ℝ → ℝ) (hf : f ∈ V) := deriv_mem V ht hf (hs f hf)
  let D : V →ₗ[ℝ] V :=
    { toFun := fun f => ⟨deriv f, hder f f.property⟩
      map_add' := by
        intro f g
        apply Subtype.ext
        funext x
        exact ((hs f f.property x).hasDerivAt.add (hs g g.property x).hasDerivAt).deriv
      map_smul' := by
        intro a f
        apply Subtype.ext
        funext x
        exact ((hs f f.property x).hasDerivAt.const_smul a).deriv }
  let m := Module.finrank ℝ (V →ₗ[ℝ] V) + 1
  have hdep : ¬ LinearIndependent ℝ (fun i : Fin m => D ^ (i : ℕ)) := by
    intro hi
    have hh := hi.fintype_card_le_finrank
    simp [m] at hh
  have hdep' : ¬ ∀ (c : Fin m → ℝ), (∑ i, c i • D ^ (i : ℕ)) = 0 →
      ∀ i, c i = 0 := fun hh => hdep ((Fintype.linearIndependent_iff
    (R := ℝ) (v := fun i : Fin m => D ^ (i : ℕ))).2 hh)
  push Not at hdep'
  obtain ⟨c, hc, j, hj⟩ := hdep'
  let S (a : ℝ) (ha : a ≠ 0) (f : V) : V :=
    ⟨fun x => f.val (a * x), hd _ f.property a ha⟩
  have hpow (a : ℝ) (ha : a ≠ 0) (i : ℕ) (g : V) :
      (D ^ i) (S a ha g) = a ^ i • S a ha ((D ^ i) g) := by
    induction i with
    | zero => simp
    | succ i ih =>
      simp only [pow_succ']
      change D ((D ^ i) (S a ha g)) = (a * a ^ i) • S a ha (D ((D ^ i) g))
      rw [ih, map_smul]
      apply Subtype.ext
      funext x
      let u := (D ^ i) g
      have hh := ((hs u u.property (a * x)).hasDerivAt.comp x
        ((hasDerivAt_id x).const_mul a)).deriv
      change a ^ i * deriv (fun y => u.val (a * y)) x =
        a * a ^ i * deriv u.val (a * x)
      change deriv (fun y => u.val (a * y)) x = deriv u.val (a * x) * (a * 1) at hh
      rw [mul_one] at hh
      rw [hh]
      ring
  have hz (g : V) (x : ℝ) : ((D ^ (j : ℕ)) g : V).val x = 0 := by
    let P : ℝ[X] := ∑ i : Fin m, monomial (i : ℕ) (c i * ((D ^ (i : ℕ)) g : V).val x)
    have hP (a : ℝ) (ha : a ≠ 0) : P.eval a = 0 := by
      let ev : V →ₗ[ℝ] ℝ :=
        { toFun := fun f => f.val (x / a)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hh := congrArg (fun L : V →ₗ[ℝ] V => ev (L (S a ha g))) hc
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply,
        map_sum, map_smul, map_zero, smul_eq_mul, hpow] at hh
      simp only [P, eval_finsetSum, eval_monomial]
      convert hh using 1
      apply Finset.sum_congr rfl
      intro i hi
      change c i * ((D ^ (i : ℕ)) g : V).val x * a ^ (i : ℕ) =
        c i * (a ^ (i : ℕ) * ((D ^ (i : ℕ)) g : V).val (a * (x / a)))
      rw [show a * (x / a) = x by field_simp]
      ring
    have hzero : P = 0 := by
      apply P.eq_zero_of_infinite_isRoot
      apply (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℝ))).mono
      intro a ha
      exact hP a (by simpa using ha)
    have hh := congrArg (fun p : ℝ[X] => p.coeff (j : ℕ)) hzero
    have hcoef : P.coeff (j : ℕ) = c j * ((D ^ (j : ℕ)) g : V).val x := by
      simp only [P, finsetSum_coeff, coeff_monomial]
      rw [Finset.sum_eq_single j]
      · rw [if_pos rfl]
      · intro i hi hij
        exact if_neg (fun h => hij (Fin.ext h))
      · intro hn
        exact (hn (Finset.mem_univ j)).elim
    rw [hcoef, coeff_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left hj
  apply polynomial_of_iterate_deriv V hder hs (j : ℕ) hf
  have he (k : ℕ) (g : V) : ((D ^ k) g : V).val = deriv^[k] g.val := by
    induction k generalizing g with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, Function.iterate_succ_apply]
      exact ih (D g)
  funext x
  rw [← he (j : ℕ) ⟨f, hf⟩]
  exact hz ⟨f, hf⟩ x

end AffLine

namespace AffLine

open Polynomial

theorem poly_large_atTop (p : ℝ[X]) (hp : 0 < p.natDegree) :
    ∃ R : ℝ, ∀ x ≥ R, 2 ≤ |p.eval x| := by
  by_cases h : 0 ≤ p.leadingCoeff
  · have hev : ∀ᶠ x in atTop, 2 ≤ p.eval x :=
      Tendsto.eventually_ge_atTop
        (p.tendsto_atTop_of_leadingCoeff_nonneg (natDegree_pos_iff_degree_pos.mp hp) h) 2
    obtain ⟨R, hR⟩ := eventually_atTop.mp hev
    exact ⟨R, fun x hx => (hR x hx).trans (le_abs_self _)⟩
  · have hdeg : 0 < (-p).natDegree := by rwa [natDegree_neg]
    have hcoef : 0 ≤ (-p).leadingCoeff := by rw [leadingCoeff_neg]; linarith
    have hev : ∀ᶠ x in atTop, 2 ≤ (-p).eval x :=
      Tendsto.eventually_ge_atTop
        ((-p).tendsto_atTop_of_leadingCoeff_nonneg (natDegree_pos_iff_degree_pos.mp hdeg) hcoef) 2
    obtain ⟨R, hR⟩ := eventually_atTop.mp hev
    refine ⟨R, fun x hx => ?_⟩
    simpa only [eval_neg, abs_neg] using (hR x hx).trans (le_abs_self _)

theorem poly_large (p : ℝ[X]) (hp : 0 < p.natDegree) :
    ∃ R : ℝ, ∀ x, R ≤ |x| → 2 ≤ |p.eval x| := by
  obtain ⟨A, hA⟩ := poly_large_atTop p hp
  have hd : 0 < (p.comp (-X)).natDegree := by
    rwa [natDegree_comp, natDegree_neg, natDegree_X, mul_one]
  obtain ⟨B, hB⟩ := poly_large_atTop _ hd
  refine ⟨max A B, fun x hx => ?_⟩
  by_cases hh : 0 ≤ x
  · exact hA x ((le_max_left A B).trans (by simpa only [abs_of_nonneg hh] using hx))
  · have hb : B ≤ -x :=
      (le_max_right A B).trans (by simpa only [abs_of_neg (lt_of_not_ge hh)] using hx)
    simpa only [eval_comp, eval_neg, eval_X, neg_neg] using hB (-x) hb

theorem constant_eval {p : ℝ[X]} (hp : p.natDegree = 0) (x : ℝ) :
    p.eval x = p.coeff 0 := by
  rw [eval_eq_sum_range, hp]
  simp

theorem reciprocal_polynomial_constant {f : ℝ → ℝ} (hc : Continuous f)
    (hs : Function.Surjective f) (p q : ℝ[X])
    (h : ∀ x, p.eval (f x) * q.eval x = 1) (y : ℝ) :
    p.eval y = p.eval 0 := by
  by_cases hp : p.natDegree = 0
  · rw [constant_eval hp y, constant_eval hp 0]
  by_cases hq : q.natDegree = 0
  · obtain ⟨x, hx⟩ := hs y
    obtain ⟨z, hz⟩ := hs 0
    have hh := h x
    have hh' := h z
    rw [hx, constant_eval hq] at hh
    rw [hz, constant_eval hq] at hh'
    have hne : q.coeff 0 ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hh
      norm_num at hh
    exact mul_right_cancel₀ hne (hh.trans hh'.symm)
  obtain ⟨A, hA⟩ := poly_large p (Nat.pos_of_ne_zero hp)
  obtain ⟨B, hB⟩ := poly_large q (Nat.pos_of_ne_zero hq)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -B) (b := B)).bddAbove_image hc.continuousOn
  obtain ⟨x, hx⟩ := hs (max A C + 1)
  have hfx : A ≤ |f x| := by
    rw [hx]
    have hh := le_max_left A C
    exact (show A ≤ max A C + 1 by linarith).trans (le_abs_self _)
  have hx' : B ≤ |x| := by
    by_contra! hh
    obtain ⟨hl, hr⟩ := abs_lt.mp hh
    have hup := hC (show f x ∈ f '' Icc (-B) B from ⟨x, ⟨hl.le, hr.le⟩, rfl⟩)
    rw [hx] at hup
    linarith [le_max_right A C]
  have hh := congrArg abs (h x)
  rw [abs_mul, abs_one] at hh
  have hb := mul_le_mul (hA _ hfx) (hB _ hx') (by norm_num) (abs_nonneg _)
  linarith

end AffLine

namespace AffLine

open Polynomial

noncomputable def realAffine (a b : ℝ) (ha : a ≠ 0) : ℝ ≃ᵃ[ℝ] ℝ :=
  (LinearEquiv.smulOfNeZero ℝ ℝ a ha).toAffineEquiv.trans (AffineEquiv.constVAdd ℝ ℝ b)

theorem realAffine_apply (a b : ℝ) (ha : a ≠ 0) (x : ℝ) :
    realAffine a b ha x = a * x + b := by
  change b + a * x = a * x + b
  exact add_comm _ _

theorem action_deriv_mul {n : ℕ} {G : Type} [Group G] [TopologicalSpace G]
    [ChartedSpace (Model n) G] [MulAction G ℝ]
    [ContMDiffSMul 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ G ℝ] (g : G) (x : ℝ) :
    deriv (fun y : ℝ => g • y) x *
      deriv (fun y : ℝ => g⁻¹ • y) (g • x) = 1 := by
  have hh := ((action_smooth (n := n) g⁻¹).differentiable (by simp) (g • x)).hasDerivAt.comp x
    ((action_smooth (n := n) g).differentiable (by simp) x).hasDerivAt
  have hfun : ((fun y : ℝ => g⁻¹ • y) ∘ (fun y : ℝ => g • y)) = id :=
    funext fun y => inv_smul_smul g y
  rw [hfun] at hh
  rw [mul_comm]
  exact hh.unique (hasDerivAt_id x)

section Action

variable {n : ℕ} {G : Type} [Group G] [TopologicalSpace G]
  [ChartedSpace (Model n) G] [MulAction G ℝ]
  [ContMDiffSMul 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ G ℝ]
  [LieGroup 𝓘(ℝ, Model n) ∞ G]

theorem affine_pullback_mem (g : G) (a b : ℝ) (hg : ∀ x : ℝ, g • x = a * x + b)
    {f : ℝ → ℝ} (hf : f ∈ fields (G := G) (n := n)) :
    (fun x => f (a * x + b)) ∈ fields (G := G) (n := n) := by
  have hh := pushforward_mem g⁻¹ hf
  rw [inv_inv] at hh
  have he (x : ℝ) : deriv (fun y : ℝ => g • y) x = a := by
    have h := ((hasDerivAt_id x).const_mul a).add_const b
    simpa only [show (fun y : ℝ => a * id y + b) = (fun y => g • y) from
      funext fun y => (hg y).symm, mul_one] using h.deriv
  have hh' := (fields (G := G) (n := n)).smul_mem a hh
  have hfun :
      a • (fun x : ℝ => deriv (fun y : ℝ => g⁻¹ • y) (g • x) * f (g • x)) =
        (fun x => f (a * x + b)) := by
    funext x
    have hmul := action_deriv_mul (n := n) g x
    rw [he x] at hmul
    change a * (deriv (fun y : ℝ => g⁻¹ • y) (g • x) * f (g • x)) = _
    rw [← mul_assoc, hmul, one_mul, hg x]
  rwa [hfun] at hh'

end Action
end AffLine

open AffLine Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423565.main) := by
  rintro ⟨n, G, groupG, topG, chartG, mulActG, _, hsc, _, hlie, hsm, _, hstrict⟩
  letI : Group G := groupG
  letI : TopologicalSpace G := topG
  letI : ChartedSpace (Model n) G := chartG
  letI : MulAction G ℝ := mulActG
  let _ := hsc
  let _ := hlie
  let _ := hsm
  have hlift (a b : ℝ) (ha : a ≠ 0) : ∃ g : G, ∀ x : ℝ, g • x = a * x + b := by
    obtain ⟨g, hg⟩ := hstrict.1 (mem_range_self (realAffine a b ha))
    refine ⟨g, fun x => ?_⟩
    exact (congrArg (fun e : Equiv.Perm ℝ => e x) hg).trans (realAffine_apply a b ha x)
  let V := fields (G := G) (n := n)
  let _ : FiniteDimensional ℝ V := (velocity (G := G) (n := n)).finiteDimensional_range
  have hVdiff (f : ℝ → ℝ) (hf : f ∈ V) : Differentiable ℝ f := by
    obtain ⟨v, rfl⟩ := hf
    exact velocity_smooth v
  have hVtrans (f : ℝ → ℝ) (hf : f ∈ V) (b : ℝ) : (fun x => f (x + b)) ∈ V := by
    obtain ⟨g, hg⟩ := hlift 1 b one_ne_zero
    simpa only [one_mul] using affine_pullback_mem g 1 b hg hf
  have hVdil (f : ℝ → ℝ) (hf : f ∈ V) (a : ℝ) (ha : a ≠ 0) :
      (fun x => f (a * x)) ∈ V := by
    obtain ⟨g, hg⟩ := hlift a 0 ha
    simpa only [add_zero] using affine_pullback_mem g a 0 hg hf
  have hnonzero : ∃ v : Model n, velocity (G := G) v ≠ 0 := by
    by_contra! hz
    have hc := countable_orbit_of_zero hz (0 : ℝ)
    apply Set.not_countable_univ (α := ℝ)
    apply hc.mono
    intro x _
    obtain ⟨g, hg⟩ := hlift 1 x one_ne_zero
    exact ⟨g, by simpa using hg 0⟩
  have hVone : (fun _ : ℝ => (1 : ℝ)) ∈ V := by
    obtain ⟨v, hv⟩ := hnonzero
    have hex : ∃ b : ℝ, velocity (G := G) v b ≠ 0 := by
      by_contra! hb
      exact hv (funext hb)
    obtain ⟨b, hb⟩ := hex
    let f : ℝ → ℝ := fun x => velocity (G := G) v (x + b)
    have hf : f ∈ V := hVtrans _ ⟨v, rfl⟩ b
    have hlim : (fun _ : ℝ => f 0) ∈ V := by
      apply mem_of_pointwise_limit V (f := fun a x => f (a * x)) (l := 𝓝[≠] (0 : ℝ))
      · intro x
        have hcont : ContinuousAt (fun a : ℝ => f (a * x)) 0 :=
          (hVdiff f hf).continuous.continuousAt.comp (continuous_id.mul continuous_const).continuousAt
        simpa only [zero_mul] using hcont.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with a ha
        exact hVdil f hf a ha
    have hne : f 0 ≠ 0 := by simpa only [f, zero_add] using hb
    have hfun : (f 0)⁻¹ • (fun _ : ℝ => f 0) = (fun _ : ℝ => (1 : ℝ)) := by
      funext x
      exact inv_mul_cancel₀ hne
    rw [← hfun]
    exact V.smul_mem _ hlim
  have hpoly (g : G) : ∃ p : ℝ[X], ∀ x : ℝ, deriv (fun y : ℝ => g • y) x = p.eval (g • x) := by
    obtain ⟨p, hp⟩ := affine_invariant_polynomial V hVdiff hVtrans hVdil (pushforward_mem g hVone)
    refine ⟨p, fun x => ?_⟩
    simpa only [inv_smul_smul, mul_one] using congrFun hp (g • x)
  apply hstrict.2
  rintro _ ⟨g, rfl⟩
  obtain ⟨p, hp⟩ := hpoly g
  obtain ⟨q, hq⟩ := hpoly g⁻¹
  have hprod (x : ℝ) : p.eval (g • x) * q.eval x = 1 := by
    have hh := action_deriv_mul (n := n) g x
    rwa [hp x, hq (g • x), inv_smul_smul] at hh
  have hsurj : Function.Surjective (fun x : ℝ => g • x) :=
    ((MulAction.toPermHom G ℝ) g).surjective
  let a := p.eval 0
  have hd (x : ℝ) : deriv (fun y : ℝ => g • y) x = a :=
    (hp x).trans (reciprocal_polynomial_constant (action_smooth (n := n) g).continuous
      hsurj p q hprod (g • x))
  have hz (x : ℝ) : HasDerivAt (fun y : ℝ => g • y - a * y) 0 x := by
    have hh := ((action_smooth (n := n) g).differentiable (by simp) x).hasDerivAt.sub
      ((hasDerivAt_id x).const_mul a)
    change HasDerivAt (fun y : ℝ => g • y - a * y) _ x at hh
    rwa [hd x, mul_one, sub_self] at hh
  have ha : a ≠ 0 := by
    intro he
    have hh := action_deriv_mul (n := n) g 0
    rw [hd, he, zero_mul] at hh
    exact zero_ne_one hh
  refine ⟨realAffine a (g • (0 : ℝ)) ha, Equiv.ext fun x => ?_⟩
  have he := is_const_of_deriv_eq_zero (fun x => (hz x).differentiableAt)
    (fun x => (hz x).deriv) x 0
  change realAffine a (g • (0 : ℝ)) ha x = g • x
  rw [realAffine_apply]
  linarith
