-- sprint: S139
-- model: gpt-6.2-sol
-- Adjoint and local proportionality lemmas adapted from the earlier
-- Lane B proof attempt by gpt-6.2-sol, job 6bc912015b0d4958a8155538c6baf56e.
import OMAStatements.S_mo_157178

open scoped Manifold ContDiff
open OMA.S_mo_157178

namespace OMA.Mo157178

section Adjoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
variable [LieGroup 𝓘(ℝ, E) ∞ G]

lemma conjugation_smooth (g : G) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun h : G => g * h * g⁻¹) :=
  (contMDiff_const.mul contMDiff_id).mul contMDiff_const

lemma adjoint_one : adjoint (E := E) (1 : G) = ContinuousLinearMap.id ℝ E := by
  have h : (fun x : G => 1 * x * (1 : G)⁻¹) = id := by funext x; simp
  rw [adjoint, h, mfderiv_id]
  ext x
  rfl

lemma adjoint_mul (g k : G) :
    adjoint (E := E) (g * k) = (adjoint (E := E) g).comp (adjoint (E := E) k) := by
  let c (a : G) (x : G) : G := a * x * a⁻¹
  have hc : ∀ a : G, MDiff (c a) := fun a =>
    (conjugation_smooth (E := E) a).mdifferentiable (by simp)
  have he : c k (1 : G) = (1 : G) := by simp [c]
  have hm : c (g * k) = c g ∘ c k := by
    funext x
    simp [c, mul_assoc]
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c (g * k)) 1 = _
  rw [hm, mfderiv_comp _ (hc g _) (hc k _)]
  rw [he]
  rfl

lemma adjoint_inv_apply (g : G) (x : E) :
    adjoint (E := E) g⁻¹ (adjoint (E := E) g x) = x := by
  have h := adjoint_mul (E := E) g⁻¹ g
  rw [inv_mul_cancel, adjoint_one] at h
  exact (DFunLike.congr_fun h x).symm

lemma adjoint_smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞
    (fun g : G => (id (α := E →L[ℝ] E) (adjoint (E := E) g))) := by
  classical
  intro a
  let ca := extChartAt 𝓘(ℝ, E) a
  let ce := extChartAt 𝓘(ℝ, E) (1 : G)
  let C : G × G → G := fun p => p.1 * p.2 * p.1⁻¹
  let F : E → E → E := fun x y => ce (C (ca.symm x, ce.symm y))
  have hs : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ C :=
    (contMDiff_fst.mul contMDiff_snd).mul contMDiff_fst.inv
  have hC : C (a, 1) = 1 := by simp [C]
  have hF : ContDiffAt ℝ ∞ (Function.uncurry F) (ca a, ce 1) := by
    have h := (contMDiffAt_iff.mp (hs (a, (1 : G)))).2
    rw [ModelWithCorners.range_eq_univ, extChartAt_prod, PartialEquiv.prod_symm, hC] at h
    exact h.contDiffAt (by simp)
  have hd : ContDiffAt ℝ ∞ (fun x => fderiv ℝ (F x) (ce 1)) (ca a) :=
    hF.fderiv contDiffAt_const (by simp)
  have hcomp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun g => fderiv ℝ (F (ca g)) (ce 1)) a :=
    hd.contMDiffAt.comp a contMDiffAt_extChartAt
  apply hcomp.congr_of_eventuallyEq
  have hop : IsOpen ca.source := by
    change IsOpen (extChartAt 𝓘(ℝ, E) a).source
    rw [extChartAt_source]
    exact (chartAt E a).open_source
  filter_upwards [hop.mem_nhds (mem_extChartAt_source (I := 𝓘(ℝ, E)) a)] with g hg
  have hge : (fun x : G => g * x * g⁻¹) 1 = 1 := by simp
  have hfg : MDiffAt (fun x : G => g * x * g⁻¹) 1 :=
    ((conjugation_smooth (E := E) g) 1).mdifferentiableAt (by simp)
  change (if MDiffAt (fun x : G => g * x * g⁻¹) 1 then
    fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) (1 : G)
      (fun x : G => g * x * g⁻¹)) (Set.range 𝓘(ℝ, E)) (ce 1)
    else (0 : E →L[ℝ] E)) = _
  rw [if_pos hfg, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  unfold writtenInExtChartAt
  rw [hge]
  congr 1
  funext y
  change ce (g * ce.symm y * g⁻¹) = ce (ca.symm (ca g) * ce.symm y * (ca.symm (ca g))⁻¹)
  rw [ca.left_inv hg]

end Adjoint

section Pairing

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

lemma covector_ne_zero (B : LinearMap.BilinForm ℝ E)
    (hpos : ∀ x : E, x ≠ 0 → 0 < B x x) {w : E} (hw : w ≠ 0) :
    (B w : E →ₗ[ℝ] ℝ) ≠ 0 := by
  intro h
  have h' : B w w = 0 := DFunLike.congr_fun h w
  exact (hpos w hw).ne' h'

lemma distinct_units_not_pos_smul (B : LinearMap.BilinForm ℝ E) {u v : E}
    (huv : u ≠ v) (hu : B u u = 1) (hv : B v v = 1) {r : ℝ} (hr : 0 < r) :
    v ≠ r • u := by
  intro h
  have hs : r * r = 1 := by
    simpa [h, hu, smul_eq_mul] using hv
  have hr' : r = 1 := by nlinarith
  exact huv (by simpa [hr'] using h.symm)

end Pairing

lemma coefficient_nonzero_on_orbit {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : G → V →L[ℝ] V) (f : V →ₗ[ℝ] ℝ) (hf : f ≠ 0) (v : V)
    (hspan : Submodule.span ℝ (Set.range fun g => A g v) = ⊤) :
    ∃ g, f (A g v) ≠ 0 := by
  by_contra h
  push Not at h
  have hle : Submodule.span ℝ (Set.range fun g => A g v) ≤ f.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    exact LinearMap.mem_ker.mpr (h g)
  rw [hspan, top_le_iff, LinearMap.ker_eq_top] at hle
  exact hf hle

section Orbits

variable {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [FiniteDimensional ℝ V]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ConnectedSpace G]
variable (A : G → V →L[ℝ] V)
lemma open_orbit_span (hA₁ : A 1 = ContinuousLinearMap.id ℝ V)
    (hAₘ : ∀ a b, A (a * b) = (A a).comp (A b))
    (v : V) {U : Set G} (hU : IsOpen U) (hne : U.Nonempty) :
    Submodule.span ℝ ((fun g => A g v) '' U) =
      Submodule.span ℝ (Set.range fun g => A g v) := by
  classical
  let S (W : Set G) : Submodule ℝ V := Submodule.span ℝ ((fun g => A g v) '' W)
  let P (n : ℕ) := ∃ W : Set G, IsOpen W ∧ W.Nonempty ∧ W ⊆ U ∧ Module.finrank ℝ (S W) = n
  have hex : ∃ n, P n := ⟨_, U, hU, hne, Set.Subset.rfl, rfl⟩
  obtain ⟨W, hW, ⟨a, ha⟩, hWU, hdim⟩ := Nat.find_spec hex
  have hsub {T : Set G} (hT : IsOpen T) (hTne : T.Nonempty) (hTW : T ⊆ W) :
      S T = S W := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_mono (Set.image_mono hTW)
    · rw [hdim]
      exact Nat.find_min' hex ⟨T, hT, hTne, hTW.trans hWU, rfl⟩
  let D (g : G) : Prop := ∀ x, x ∈ S W → A g x ∈ S W
  have hD₁ : D 1 := by
    intro x hx
    simpa only [hA₁, ContinuousLinearMap.id_apply] using hx
  have hDₘ {g k : G} (hg : D g) (hk : D k) : D (g * k) := by
    intro x hx
    rw [hAₘ, ContinuousLinearMap.comp_apply]
    exact hg _ (hk _ hx)
  have hD {g : G} (hga : g * a ∈ W) : D g := by
    let T := W ∩ (fun x => g * x) ⁻¹' W
    have hTW : S T = S W := hsub (hW.inter (hW.preimage (continuous_const.mul continuous_id)))
      ⟨a, ha, hga⟩ Set.inter_subset_left
    intro x hx
    rw [← hTW] at hx
    refine Submodule.span_induction (p := fun x _ => A g x ∈ S W) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨k, hk, rfl⟩
      change A g (A k v) ∈ S W
      rw [← ContinuousLinearMap.comp_apply, ← hAₘ]
      exact Submodule.subset_span ⟨g * k, hk.2, rfl⟩
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact (S W).add_mem hx hy
    · intro r x _ hx
      rw [map_smul]
      exact (S W).smul_mem r hx
  let K : Subgroup G :=
    { carrier := {g | D g ∧ D g⁻¹}
      one_mem' := ⟨hD₁, by simpa only [inv_one] using hD₁⟩
      mul_mem' := by
        intro g k hg hk
        change D (g * k) ∧ D (g * k)⁻¹
        exact ⟨hDₘ hg.1 hk.1, by rw [mul_inv_rev]; exact hDₘ hk.2 hg.2⟩
      inv_mem' := by
        intro g hg
        change D g⁻¹ ∧ D g⁻¹⁻¹
        exact ⟨hg.2, by rw [inv_inv]; exact hg.1⟩ }
  have hKopen : IsOpen (K : Set G) := by
    apply K.isOpen_of_mem_nhds (g := 1)
    have hevent : ∀ᶠ g : G in nhds 1, g * a ∈ W :=
      (continuous_id.mul continuous_const).continuousAt.preimage_mem_nhds (hW.mem_nhds (by simpa using ha))
    have hevent' : ∀ᶠ g : G in nhds 1, g⁻¹ * a ∈ W :=
      (continuous_inv.mul continuous_const).continuousAt.preimage_mem_nhds (hW.mem_nhds (by simpa using ha))
    filter_upwards [hevent, hevent'] with g hga hga'
    exact ⟨hD hga, hD hga'⟩
  have hK : (K : Set G) = Set.univ :=
    (show IsClopen (K : Set G) from ⟨K.isClosed_of_isOpen hKopen, hKopen⟩).eq_univ
      ⟨1, K.one_mem⟩
  have hv : v ∈ S W := by
    have hk : a⁻¹ ∈ K := show a⁻¹ ∈ (K : Set G) from hK.symm ▸ Set.mem_univ _
    have hh := hk.1 (A a v) (Submodule.subset_span ⟨a, ha, rfl⟩)
    simpa only [← ContinuousLinearMap.comp_apply, ← hAₘ, inv_mul_cancel, hA₁,
      ContinuousLinearMap.id_apply] using hh
  apply le_antisymm
  · exact Submodule.span_mono (by rintro _ ⟨g, _, rfl⟩; exact ⟨g, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    have hk : g ∈ K := show g ∈ (K : Set G) from hK.symm ▸ Set.mem_univ _
    exact Submodule.span_mono (Set.image_mono hWU) (hk.1 v hv)

lemma proportional_of_local_coefficient_eq (hA₁ : A 1 = ContinuousLinearMap.id ℝ V)
    (hAₘ : ∀ a b, A (a * b) = (A a).comp (A b))
    (f : V →ₗ[ℝ] ℝ) (hf : f ≠ 0)
    (hspan : ∀ v : V, v ≠ 0 → Submodule.span ℝ (Set.range fun g => A g v) = ⊤)
    {U : Set G} (hU : IsOpen U) (hne : U.Nonempty) (u v : V) (r : ℝ)
    (h : ∀ g ∈ U, f (A g v) = r * f (A g u)) : v = r • u := by
  by_contra hv
  have hne' : v - r • u ≠ 0 := sub_ne_zero.mpr hv
  have hle : Submodule.span ℝ ((fun g => A g (v - r • u)) '' U) ≤ f.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, hg, rfl⟩
    apply LinearMap.mem_ker.mpr
    change f (A g (v - r • u)) = 0
    rw [map_sub, map_smul, map_sub, map_smul, smul_eq_mul, h g hg, sub_self]
  rw [open_orbit_span A hA₁ hAₘ (v - r • u) hU hne, hspan _ hne',
    top_le_iff, LinearMap.ker_eq_top] at hle
  exact hf hle

end Orbits

section LocalProportionality

open Filter
open scoped Topology

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

lemma local_proportional_of_wronskian (s f : M → ℝ)
    (hs : MDiff s) (hf : MDiff f)
    (h : ∀ (x : M) (z : TangentSpace 𝓘(ℝ, E) x),
      s x * id (α := ℝ) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x z) =
        f x * id (α := ℝ) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) s x z))
    (x₀ : M) (h₀ : s x₀ ≠ 0) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∀ x ∈ U, f x = (f x₀ / s x₀) * s x := by
  let c := extChartAt 𝓘(ℝ, E) x₀
  let S : E → ℝ := s ∘ c.symm
  let F : E → ℝ := f ∘ c.symm
  have hc : c.symm (c x₀) = x₀ := extChartAt_to_inv (I := 𝓘(ℝ, E)) x₀
  have ht : c.target ∈ 𝓝 (c x₀) := extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) x₀
  have hc₀ : c x₀ ∈ c.target := mem_of_mem_nhds ht
  have hcs₀ : ContinuousAt (c.symm : E → M) (c x₀) :=
    ((continuousOn_extChartAt_symm (I := 𝓘(ℝ, E)) x₀) _ hc₀).continuousAt ht
  have hS₀ : S (c x₀) ≠ 0 := by simpa only [S, Function.comp_apply, hc] using h₀
  have hS : ContinuousAt S (c x₀) := hs.continuous.continuousAt.comp hcs₀
  have hn : {y : E | S y ≠ 0} ∈ 𝓝 (c x₀) :=
    hS.preimage_mem_nhds (isOpen_ne.mem_nhds hS₀)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem ht hn)
  let D := Metric.ball (c x₀) r
  let U := c.source ∩ (fun x => c x) ⁻¹' D
  have hsource : IsOpen c.source := isOpen_extChartAt_source (I := 𝓘(ℝ, E)) x₀
  have hU : IsOpen U :=
    (continuousOn_extChartAt (I := 𝓘(ℝ, E)) x₀).isOpen_inter_preimage hsource Metric.isOpen_ball
  have hxD : c x₀ ∈ D := Metric.mem_ball_self hr
  refine ⟨U, hU, ⟨mem_extChartAt_source (I := 𝓘(ℝ, E)) x₀, hxD⟩, ?_⟩
  have aux (y : E) (hy : y ∈ D) : DifferentiableAt ℝ (fun y => F y / S y) y ∧
      fderiv ℝ (fun y => F y / S y) y = 0 := by
    have hy' := hball hy
    have hcy : MDiffAt (c.symm : E → M) y :=
      (((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := 1) x₀) y hy'.1).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x₀).mem_nhds hy'.1)).mdifferentiableAt one_ne_zero
    have hf' : DifferentiableAt ℝ F y := ((hf (c.symm y)).comp y hcy).differentiableAt
    have hs' : DifferentiableAt ℝ S y := ((hs (c.symm y)).comp y hcy).differentiableAt
    have hnum (z : E) : S y * fderiv ℝ F y z = F y * fderiv ℝ S y z := by
      rw [← mfderiv_eq_fderiv, ← mfderiv_eq_fderiv]
      change S y * id (α := ℝ) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (f ∘ c.symm) y z) =
        F y * id (α := ℝ) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (s ∘ c.symm) y z)
      rw [mfderiv_comp _ (hf _) hcy, mfderiv_comp _ (hs _) hcy]
      exact h (c.symm y) _
    have hi := (hasDerivAt_inv hy'.2).comp_hasFDerivAt y hs'.hasFDerivAt
    have hd := hf'.hasFDerivAt.mul hi
    have hd' : HasFDerivAt (fun z => F z / S z)
        (F y • (-(S y ^ 2)⁻¹ • fderiv ℝ S y) + (S y)⁻¹ • fderiv ℝ F y) y := by
      have hfun : (fun z => F z / S z) = F * ((fun z : ℝ => z⁻¹) ∘ S) := by
        funext z
        exact div_eq_mul_inv _ _
      rw [hfun]
      exact hd
    refine ⟨hd'.differentiableAt, ?_⟩
    rw [hd'.fderiv]
    ext z
    simp only [add_apply, smul_apply, zero_apply, smul_eq_mul]
    have hne : S y ≠ 0 := hy'.2
    field_simp
    linarith only [hnum z]
  intro x hx
  have hval := (convex_ball (c x₀) r).is_const_of_fderivWithin_eq_zero
    (fun y hy => (aux y hy).1.differentiableWithinAt)
    (fun y hy => (fderivWithin_eq_fderiv (Metric.isOpen_ball.uniqueDiffWithinAt hy) (aux y hy).1).trans (aux y hy).2)
    hx.2 hxD
  have hh : f x / s x = f x₀ / s x₀ := by
    simpa only [F, S, Function.comp_apply, hc, c.left_inv hx.1] using hval
  apply (div_eq_iff ?_).mp hh
  have hz : S (c x) ≠ 0 := (hball hx.2).2
  simpa only [S, Function.comp_apply, c.left_inv hx.1] using hz

end LocalProportionality

end OMA.Mo157178

open OMA.Mo157178

open MeasureTheory ContinuousLinearMap

namespace OMA.Mo157178.S139

theorem symmetric_real_eigenvector {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] (B : LinearMap.BilinForm ℝ V)
    (hs : B.IsSymm) (hp : ∀ x ≠ 0, 0 < B x x) (T : V →ₗ[ℝ] V)
    (hT : ∀ x y, B (T x) y = B x (T y)) :
    ∃ r : ℝ, ∃ x : V, x ≠ 0 ∧ T x = r • x := by
  let core : InnerProductSpace.Core ℝ V := {
    inner := fun x y => B x y
    conj_inner_symm := fun x y => by simpa using hs.eq y x
    re_inner_nonneg := fun x => by
      by_cases hx : x = 0
      · simp [hx]
      · simpa using (hp x hx).le
    add_left := fun x y z => by simp
    smul_left := fun x y r => by simp
    definite := fun x hx => by
      by_contra hn
      exact (hp x hn).ne' hx
  }
  letI : NormedAddCommGroup V := core.toNormedAddCommGroup
  letI : InnerProductSpace.Core ℝ V := core
  letI : InnerProductSpace ℝ V := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ V)
  have hsym : T.IsSymmetric := hT
  let i : Fin (Module.finrank ℝ V) := ⟨0, Module.finrank_pos⟩
  let x := hsym.eigenvectorBasis rfl i
  exact ⟨hsym.eigenvalues rfl i, x, (hsym.eigenvectorBasis rfl).toBasis.ne_zero i,
    hsym.apply_eigenvectorBasis rfl i⟩

section Haar

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]
  (μ : Measure G) [IsFiniteMeasure μ]

private theorem integrable_cont {W : Type*} [NormedAddCommGroup W]
    {f : G → W} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable (A : G → V →L[ℝ] V) (hc : Continuous A)
  (hm : ∀ g h : G, A (g * h) = A g ∘SL A h)

include hc in
private theorem continuous_translated_pairing (B : LinearMap.BilinForm ℝ V) (x y : V) :
    Continuous fun g => B (A g x) (A g y) := by
  change Continuous fun g => B.toContinuousBilinearMap (A g x) (A g y)
  exact B.toContinuousBilinearMap.continuous₂.comp
    ((hc.clm_apply continuous_const).prodMk (hc.clm_apply continuous_const))

include hc in
noncomputable def invariantForm (B : LinearMap.BilinForm ℝ V) : LinearMap.BilinForm ℝ V :=
  have hb := continuous_translated_pairing A hc B
  LinearMap.mk₂ ℝ (fun x y => ∫ g, B (A g x) (A g y) ∂μ)
    (by
      intro x x' y
      simp only [map_add, LinearMap.add_apply]
      exact integral_add (integrable_cont μ (hb x y)) (integrable_cont μ (hb x' y)))
    (fun r x y => by simp [integral_const_mul])
    (by
      intro x y y'
      simp only [map_add]
      exact integral_add (integrable_cont μ (hb x y)) (integrable_cont μ (hb x y')))
    (fun r x y => by simp [integral_const_mul])

theorem invariantForm_apply (B : LinearMap.BilinForm ℝ V) (x y : V) :
    invariantForm μ A hc B x y = ∫ g, B (A g x) (A g y) ∂μ := rfl

theorem invariantForm_symm (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm) :
    (invariantForm μ A hc B).IsSymm := by
  constructor
  intro x y
  simp only [invariantForm_apply, hB.eq]

theorem invariantForm_pos [μ.IsOpenPosMeasure] (B : LinearMap.BilinForm ℝ V)
    (hp : ∀ x ≠ 0, 0 < B x x) (h1 : A 1 = ContinuousLinearMap.id ℝ V) (x : V)
    (hx : x ≠ 0) : 0 < invariantForm μ A hc B x x := by
  rw [invariantForm_apply]
  have h := continuous_translated_pairing A hc B x x
  apply integral_pos_of_integrable_nonneg_nonzero (x := (1 : G)) h (integrable_cont μ h)
  · intro g
    by_cases hz : A g x = 0
    · simp [hz]
    · exact (hp _ hz).le
  · simpa [h1] using (hp x hx).ne'

include hm in
theorem invariantForm_invariant [μ.IsMulRightInvariant] (B : LinearMap.BilinForm ℝ V)
    (k : G) (x y : V) :
    invariantForm μ A hc B (A k x) (A k y) = invariantForm μ A hc B x y := by
  simp only [invariantForm_apply]
  simpa only [hm, comp_apply] using
    (integral_mul_right_eq_self (μ := μ) (fun g => B (A g x) (A g y)) k)

noncomputable def conjugacyAverage (k : G) : V →L[ℝ] V :=
  ∫ g, (A (g * k * g⁻¹) + A (g * k⁻¹ * g⁻¹)) ∂μ

include hc in
theorem conjugacyAverage_apply (k : G) (x : V) :
    conjugacyAverage μ A k x = ∫ g, (A (g * k * g⁻¹) x + A (g * k⁻¹ * g⁻¹) x) ∂μ := by
  unfold conjugacyAverage
  rw [ContinuousLinearMap.integral_apply (integrable_cont μ (by fun_prop))]
  rfl

include hc hm in
theorem conjugacyAverage_symmetric (k : G) (B : LinearMap.BilinForm ℝ V)
    (hs : B.IsSymm) (h1 : A 1 = ContinuousLinearMap.id ℝ V)
    (hB : ∀ g x y, B (A g x) (A g y) = B x y) (x y : V) :
    B (conjugacyAverage μ A k x) y = B x (conjugacyAverage μ A k y) := by
  have hinv (a : G) (u v : V) : B (A a u) v = B u (A a⁻¹ v) := by
    have hh := hB a u (A a⁻¹ v)
    rwa [← comp_apply, ← hm, mul_inv_cancel, h1, id_apply] at hh
  have hf (z : V) : Integrable (fun g => A (g * k * g⁻¹) z + A (g * k⁻¹ * g⁻¹) z) μ :=
    integrable_cont μ (by fun_prop)
  rw [hs.eq _ y, conjugacyAverage_apply μ A hc, conjugacyAverage_apply μ A hc]
  change (B y).toContinuousLinearMap (∫ g, _ ∂μ) =
    (B x).toContinuousLinearMap (∫ g, _ ∂μ)
  rw [← (B y).toContinuousLinearMap.integral_comp_comm (hf x),
    ← (B x).toContinuousLinearMap.integral_comp_comm (hf y)]
  apply integral_congr_ae
  filter_upwards with g
  simp only [map_add]
  change B y (A (g * k * g⁻¹) x) + B y (A (g * k⁻¹ * g⁻¹) x) =
    B x (A (g * k * g⁻¹) y) + B x (A (g * k⁻¹ * g⁻¹) y)
  rw [hs.eq y, hs.eq y, hinv, hinv]
  simp [mul_inv_rev, mul_assoc, add_comm]

include hc hm in
theorem conjugacyAverage_commute [μ.IsMulLeftInvariant] (k h : G) (x : V) :
    conjugacyAverage μ A k (A h x) = A h (conjugacyAverage μ A k x) := by
  rw [conjugacyAverage_apply μ A hc, conjugacyAverage_apply μ A hc,
    ← (A h).integral_comp_comm (integrable_cont μ (by fun_prop))]
  rw [← integral_mul_left_eq_self (μ := μ) _ h]
  apply integral_congr_ae
  filter_upwards with g
  simp only [Function.comp_apply, map_add, ← comp_apply, ← hm]
  simp [mul_inv_rev, mul_assoc]

include hc hm in
theorem conjugacyAverage_scalar [Nontrivial V] [μ.IsOpenPosMeasure]
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    (k : G) (B : LinearMap.BilinForm ℝ V) (hs : B.IsSymm) (hp : ∀ x ≠ 0, 0 < B x x)
    (h1 : A 1 = ContinuousLinearMap.id ℝ V)
    (hspan : ∀ x : V, x ≠ 0 → Submodule.span ℝ (Set.range fun g => A g x) = ⊤) :
    ∃ r : ℝ, ∀ x : V, conjugacyAverage μ A k x = r • x := by
  let T := conjugacyAverage μ A k
  let C := invariantForm μ A hc B
  have hsym := invariantForm_symm μ A hc B hs
  have hpos := invariantForm_pos μ A hc B hp h1
  have hself := conjugacyAverage_symmetric μ A hc hm k C hsym h1
    (invariantForm_invariant μ A hc hm B)
  obtain ⟨r, x, hx, hr⟩ := symmetric_real_eigenvector C hsym hpos T.toLinearMap hself
  refine ⟨r, ?_⟩
  let D : V →ₗ[ℝ] V := T.toLinearMap - r • LinearMap.id
  have hle : Submodule.span ℝ (Set.range fun g => A g x) ≤ D.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    apply LinearMap.mem_ker.mpr
    change T (A g x) - r • A g x = 0
    change conjugacyAverage μ A k (A g x) - r • A g x = 0
    rw [conjugacyAverage_commute μ A hc hm k g x]
    change A g (T x) - r • A g x = 0
    change T x = r • x at hr
    rw [hr, map_smul, sub_self]
  rw [hspan x hx, top_le_iff, LinearMap.ker_eq_top] at hle
  intro y
  exact sub_eq_zero.mp (DFunLike.congr_fun hle y)

end Haar


section ShiftCancellation

open MeasureTheory Filter
open scoped Topology

private theorem abs_square_div_le {x y : ℝ} (h : |x| ≤ |y|) :
    |x ^ 2 / y| ≤ |y| := by
  by_cases hy : y = 0
  · simp [hy]
  rw [abs_div, abs_pow, div_le_iff₀ (abs_pos.mpr hy)]
  nlinarith [abs_nonneg x, abs_nonneg y]

private theorem continuous_square_div {X : Type*} [TopologicalSpace X] {a s : X → ℝ}
    (ha : Continuous a) (hs : Continuous s) (h : ∀ x, |a x| ≤ |s x|) :
    Continuous fun x => a x ^ 2 / s x := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : s x = 0
  · change Tendsto (fun y => a y ^ 2 / s y) (𝓝 x) (𝓝 (a x ^ 2 / s x))
    rw [hx, div_zero]
    apply squeeze_zero_norm (a := fun y => |s y|)
    · intro y
      rw [Real.norm_eq_abs]
      exact abs_square_div_le (h y)
    · have hcont : ContinuousAt (fun y => |s y|) x := hs.continuousAt.abs
      simpa [ContinuousAt, hx] using hcont
  · exact (ha.continuousAt.pow 2).div hs.continuousAt hx

private theorem square_div_mul_self {a s : ℝ} (h : |a| ≤ |s|) : a ^ 2 / s * s = a ^ 2 := by
  by_cases hs : s = 0
  · have ha : a = 0 := abs_eq_zero.mp (le_antisymm (by simpa [hs] using h) (abs_nonneg _))
    simp [hs, ha]
  · field_simp

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  (μ : Measure G) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]

private def conjugateShift (k h g : G) : G := h * k * h⁻¹ * g

private theorem inv_mul_conjugateShift (k h : G) :
    conjugateShift k⁻¹ h = fun g => (h * k * h⁻¹)⁻¹ * g := by
  funext g
  simp [conjugateShift, mul_inv_rev, mul_assoc]

private theorem integral_shift_swap (k h : G) (p q : G → ℝ) :
    (∫ g, p (conjugateShift k h g) * q g ∂μ) =
      ∫ g, p g * q (conjugateShift k⁻¹ h g) ∂μ := by
  rw [inv_mul_conjugateShift]
  simpa only [conjugateShift, inv_mul_cancel_left] using
    (integral_mul_left_eq_self (μ := μ)
      (fun g => p g * q ((h * k * h⁻¹)⁻¹ * g)) (h * k * h⁻¹))

private theorem shift_integrable₂ (k : G) {p q : G → ℝ} (hp : Continuous p)
    (hq : Continuous q) :
    Integrable (fun x : G × G => p x.2 * q (conjugateShift k x.1 x.2)) (μ.prod μ) := by
  apply integrable_cont (μ.prod μ)
  unfold conjugateShift
  fun_prop

private theorem integrate_shift_of_scalar (k : G) {p q : G → ℝ}
    (hp : Continuous p) (hq : Continuous q) (r : ℝ)
    (hr : ∀ g, (∫ h, q (conjugateShift k h g) + q (conjugateShift k⁻¹ h g) ∂μ) = r * q g) :
    ((∫ h, ∫ g, p g * q (conjugateShift k h g) ∂μ ∂μ) +
     (∫ h, ∫ g, p g * q (conjugateShift k⁻¹ h g) ∂μ ∂μ)) =
      r * (∫ g, p g * q g ∂μ) := by
  let f (k : G) (h g : G) := p g * q (conjugateShift k h g)
  have hfi (k : G) : Integrable (Function.uncurry (f k)) (μ.prod μ) :=
    shift_integrable₂ μ k hp hq
  change (∫ h, ∫ g, f k h g ∂μ ∂μ) + (∫ h, ∫ g, f k⁻¹ h g ∂μ ∂μ) = _
  rw [integral_integral_swap (hfi k), integral_integral_swap (hfi k⁻¹)]
  have hi (j : G) : Integrable (fun g => ∫ h, f j h g ∂μ) μ :=
    (hfi j).swap.integral_prod_left
  rw [← integral_add (hi k) (hi k⁻¹)]
  calc
    _ = ∫ g, p g * (r * q g) ∂μ := by
      apply integral_congr_ae
      filter_upwards with g
      have hqint (j : G) : Integrable (fun h => q (conjugateShift j h g)) μ := by
        apply integrable_cont μ
        unfold conjugateShift
        fun_prop
      rw [← integral_add ((hqint k).const_mul _) ((hqint k⁻¹).const_mul _)]
      simp only [f, ← mul_add, integral_const_mul, hr]
    _ = _ := by
      simp_rw [show ∀ g, p g * (r * q g) = r * (p g * q g) from
        fun g => mul_left_comm (p g) r (q g), integral_const_mul]

private theorem shift_energy_formula (a b s t c : ℝ) (ha : |a| ≤ |s|) (hb : |b| ≤ |t|) :
    (s * (c * (b - a)) - a * (c * (t - s))) ^ 2 / (s * t) =
      c ^ 2 * (a ^ 2 / s * t + b ^ 2 / t * s - 2 * (a * b)) := by
  by_cases hs : s = 0
  · have ha' : a = 0 := abs_eq_zero.mp (le_antisymm (by simpa [hs] using ha) (abs_nonneg _))
    simp [hs, ha']
  · by_cases ht : t = 0
    · have hb' : b = 0 := abs_eq_zero.mp (le_antisymm (by simpa [ht] using hb) (abs_nonneg _))
      simp [ht, hb']
    · field_simp [hs, ht]
      ring

theorem finite_shift_energy_cancels (k : G) (a s : G → ℝ) (ha : Continuous a) (hs : Continuous s)
    (hab : ∀ g, |a g| ≤ |s g|) (c r : ℝ)
    (hra : ∀ g, (∫ h, a (conjugateShift k h g) + a (conjugateShift k⁻¹ h g) ∂μ) = r * a g)
    (hrs : ∀ g, (∫ h, s (conjugateShift k h g) + s (conjugateShift k⁻¹ h g) ∂μ) = r * s g) :
    let Q (j h g : G) :=
      (s g * (c * (a (conjugateShift j h g) - a g)) -
        a g * (c * (s (conjugateShift j h g) - s g))) ^ 2 /
          (s g * s (conjugateShift j h g))
    (∫ h, ∫ g, Q k h g ∂μ ∂μ) + (∫ h, ∫ g, Q k⁻¹ h g ∂μ ∂μ) = 0 := by
  let p (g : G) := a g ^ 2 / s g
  have hp : Continuous p := continuous_square_div ha hs hab
  let F (j h g : G) := p g * s (conjugateShift j h g)
  let R (j h g : G) := p (conjugateShift j h g) * s g
  let P (j h g : G) := a g * a (conjugateShift j h g)
  have hF (j : G) : Integrable (Function.uncurry (F j)) (μ.prod μ) :=
    shift_integrable₂ μ j hp hs
  have hR (j : G) : Integrable (Function.uncurry (R j)) (μ.prod μ) := by
    change Integrable (fun x : G × G => p (conjugateShift j x.1 x.2) * s x.2) (μ.prod μ)
    simpa only [mul_comm] using shift_integrable₂ μ j hs hp
  have hP (j : G) : Integrable (Function.uncurry (P j)) (μ.prod μ) :=
    shift_integrable₂ μ j ha ha
  have qInt (j : G) : (∫ h, ∫ g, c ^ 2 * (F j h g + R j h g - 2 * P j h g) ∂μ ∂μ) =
      c ^ 2 * ((∫ h, ∫ g, F j h g ∂μ ∂μ) +
        (∫ h, ∫ g, R j h g ∂μ ∂μ) - 2 * (∫ h, ∫ g, P j h g ∂μ ∂μ)) := by
    let S (x : G × G) := c ^ 2 * (F j x.1 x.2 + R j x.1 x.2 - 2 * P j x.1 x.2)
    have hS : Integrable S (μ.prod μ) :=
      ((hF j).add (hR j) |>.sub ((hP j).const_mul (2 : ℝ))).const_mul (c ^ 2)
    change (∫ h, ∫ g, S (h,g) ∂μ ∂μ) = _
    rw [← integral_prod _ hS]
    have hF' : (∫ x, Function.uncurry (F j) x ∂μ.prod μ) = ∫ h, ∫ g, F j h g ∂μ ∂μ :=
      integral_prod _ (hF j)
    have hR' : (∫ x, Function.uncurry (R j) x ∂μ.prod μ) = ∫ h, ∫ g, R j h g ∂μ ∂μ :=
      integral_prod _ (hR j)
    have hP' : (∫ x, Function.uncurry (P j) x ∂μ.prod μ) = ∫ h, ∫ g, P j h g ∂μ ∂μ :=
      integral_prod _ (hP j)
    rw [← hF', ← hR', ← hP']
    change (∫ x, c ^ 2 * ((Function.uncurry (F j) x + Function.uncurry (R j) x) -
      2 * Function.uncurry (P j) x) ∂μ.prod μ) = _
    simp only [integral_const_mul]
    congr 1
    have I : (∫ x, (Function.uncurry (F j) + Function.uncurry (R j)) x -
        (2 : ℝ) * Function.uncurry (P j) x ∂μ.prod μ) =
        (∫ x, (Function.uncurry (F j) + Function.uncurry (R j)) x ∂μ.prod μ) -
        (∫ x, (2 : ℝ) * Function.uncurry (P j) x ∂μ.prod μ) :=
      integral_sub ((hF j).add (hR j)) ((hP j).const_mul (2 : ℝ))
    simp only [Pi.add_apply, integral_const_mul] at I
    rw [integral_add (hF j) (hR j)] at I
    exact I
  have hsInt := integrate_shift_of_scalar μ k hp hs r hrs
  have haInt := integrate_shift_of_scalar μ k ha ha r hra
  have hc : ∀ j, (∫ h, ∫ g, R j h g ∂μ ∂μ) = ∫ h, ∫ g, F j⁻¹ h g ∂μ ∂μ :=
    fun j => integral_congr_ae (ae_of_all _ fun h => integral_shift_swap μ j h p s)
  change (∫ h, ∫ g, _ ∂μ ∂μ) + (∫ h, ∫ g, _ ∂μ ∂μ) = 0
  simp_rw [shift_energy_formula _ _ _ _ _ (hab _) (hab _)]
  change (∫ h, ∫ g, c ^ 2 * (F k h g + R k h g - 2 * P k h g) ∂μ ∂μ) +
    (∫ h, ∫ g, c ^ 2 * (F k⁻¹ h g + R k⁻¹ h g - 2 * P k⁻¹ h g) ∂μ ∂μ) = 0
  simp only [qInt, hc, inv_inv]
  change ((∫ h, ∫ g, F k h g ∂μ ∂μ) + (∫ h, ∫ g, F k⁻¹ h g ∂μ ∂μ)) =
    r * (∫ g, p g * s g ∂μ) at hsInt
  change ((∫ h, ∫ g, P k h g ∂μ ∂μ) + (∫ h, ∫ g, P k⁻¹ h g ∂μ ∂μ)) =
    r * (∫ g, a g * a g ∂μ) at haInt
  have heq : (∫ g, p g * s g ∂μ) = ∫ g, a g * a g ∂μ :=
    integral_congr_ae (ae_of_all _ fun g => by simpa [p, pow_two] using square_div_mul_self (hab g))
  rw [heq] at hsInt
  linear_combination 2 * c ^ 2 * hsInt - 2 * c ^ 2 * haInt

end ShiftCancellation

section InvariantCurves

open Filter Set ContinuousLinearMap
open scoped Topology Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

local instance : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
  LieGroup.of_le (minSmoothness_of_isRCLikeNormedField.trans_le
    (WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤)))

private theorem invariant_field_one (v : E) :
    mulInvariantVectorField (I := 𝓘(ℝ, E)) v (1 : G) = v := by
  have hh : (fun x : G => 1 * x) = id := funext one_mul
  have he : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x : G => 1 * x) 1 : E →L[ℝ] E) =
      ContinuousLinearMap.id ℝ E := by rw [hh, mfderiv_id]; rfl
  exact congrArg (fun L : E →L[ℝ] E => L v) he

private theorem left_translation_field (v : E) (g h : G) :
    mfderiv% (fun x : G => g * x) h (mulInvariantVectorField (I := 𝓘(ℝ, E)) v h) =
      mulInvariantVectorField (I := 𝓘(ℝ, E)) v (g * h) := by
  have hL (a b : G) : MDiffAt (fun x : G => a * x) b :=
    (contMDiff_const.mul contMDiff_id : CMDiff ∞ (fun x : G => a * x)).mdifferentiable
      (by simp) b
  let L (a : G) (x : G) := a * x
  have hcomp : L (g * h) = L g ∘ L h := by ext x; exact mul_assoc g h x
  have hh : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (L (g * h)) 1 : E →L[ℝ] E) =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (L g) (L h 1) : E →L[ℝ] E) ∘SL
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (L h) 1 : E →L[ℝ] E) := by
    rw [hcomp]
    exact mfderiv_comp _ (hL g (L h 1)) (hL h 1)
  rw [show L h 1 = h from mul_one h] at hh
  exact (congrArg (fun T : E →L[ℝ] E => T v) hh).symm

private theorem hasMFDerivAt_left_translation {γ : ℝ → G} {t : ℝ} (g : G) (v : E)
    (h : HasMFDerivAt% γ t ((1 : ℝ →L[ℝ] ℝ).smulRight
      (mulInvariantVectorField (I := 𝓘(ℝ, E)) v (γ t)))) :
    HasMFDerivAt% (fun s => g * γ s) t ((1 : ℝ →L[ℝ] ℝ).smulRight
      (mulInvariantVectorField (I := 𝓘(ℝ, E)) v (g * γ t))) := by
  have hL : MDiffAt (fun x : G => g * x) (γ t) :=
    (contMDiff_const.mul contMDiff_id : CMDiff ∞ (fun x : G => g * x)).mdifferentiable
      (by simp) (γ t)
  apply (hL.hasMFDerivAt.comp t h).congr_mfderiv
  change ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x : G => g * x) (γ t) : E →L[ℝ] E) ∘SL
    (1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField (I := 𝓘(ℝ, E)) v (γ t) : E)) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField (I := 𝓘(ℝ, E)) v (g * γ t) : E)
  ext s
  simp only [comp_apply, smulRight_apply, one_apply_eq_self, map_smul]
  congr 1
  exact left_translation_field v g (γ t)

private theorem invariant_field_smooth (v : E) :
    CMDiff 1 (fun g : G => (⟨g, mulInvariantVectorField (I := 𝓘(ℝ, E)) v g⟩ :
      TangentBundle 𝓘(ℝ, E) G)) :=
  (contMDiff_mulInvariantVectorField v).of_le (by rw [minSmoothness_of_isRCLikeNormedField]; norm_num)

private theorem exists_global_one_parameter (v : E) :
    ∃ γ : ℝ → G, γ 0 = 1 ∧
      IsMIntegralCurve γ (mulInvariantVectorField (I := 𝓘(ℝ, E)) v) ∧
      ∀ s t, γ (s + t) = γ s * γ t := by
  have hv := invariant_field_smooth (G := G) v
  obtain ⟨γ₀, hγ₀, hlocal⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless
    (0 : ℝ) (x₀ := (1 : G)) (v := mulInvariantVectorField (I := 𝓘(ℝ, E)) v) hv.contMDiffAt
  obtain ⟨ε, hε, hball⟩ := isMIntegralCurveAt_iff'.mp hlocal
  have hall (g : G) : ∃ γ : ℝ → G, γ 0 = g ∧
      IsMIntegralCurveOn γ (mulInvariantVectorField (I := 𝓘(ℝ, E)) v) (Ioo (-ε) ε) := by
    refine ⟨fun t => g * γ₀ t, by simp [hγ₀], ?_⟩
    rw [isMIntegralCurveOn_iff_isMIntegralCurveAt isOpen_Ioo]
    intro t ht
    have ht' : t ∈ Metric.ball (0 : ℝ) ε := by rwa [Real.ball_eq_Ioo, zero_sub, zero_add]
    have h := hball.isMIntegralCurveAt (Metric.isOpen_ball.mem_nhds ht')
    exact h.mono (fun _ ht => hasMFDerivAt_left_translation g v ht)
  obtain ⟨γ, hz, hγ⟩ := exists_isMIntegralCurve_of_isMIntegralCurveOn hv hε hall (1 : G)
  refine ⟨γ, hz, hγ, ?_⟩
  intro s t
  have hleft : IsMIntegralCurve (fun u => γ s * γ u)
      (mulInvariantVectorField (I := 𝓘(ℝ, E)) v) :=
    fun u => hasMFDerivAt_left_translation (γ s) v (hγ u)
  have heq : (fun u => γ (u + s)) = (fun u => γ s * γ u) :=
    isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hv (hγ.comp_add s) hleft
      (by simp [hz])
  simpa only [add_comm t s] using congrFun heq t

private theorem mapped_invariant_field (F : G →* G) (hF : MDiff F) (v : E) (g : G) :
    mfderiv% F g (mulInvariantVectorField (I := 𝓘(ℝ, E)) v g) =
      mulInvariantVectorField (I := 𝓘(ℝ, E)) (mfderiv% F (1 : G) v) (F g) := by
  have hL (a b : G) : MDiffAt (fun x : G => a * x) b :=
    (contMDiff_const.mul contMDiff_id : CMDiff ∞ (fun x : G => a * x)).mdifferentiable (by simp) b
  have hfg : F ∘ (fun x : G => g * x) = (fun x : G => F g * x) ∘ F := by
    ext x
    exact map_mul F g x
  let d (f : G → G) (x : G) : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x
  have hh := congrArg (fun f : G → G => d f 1) hfg
  have hleft : d (F ∘ fun x : G => g * x) 1 =
      d F (g * 1) ∘SL d (fun x : G => g * x) 1 :=
    mfderiv_comp _ (hF _) (hL _ _)
  have hright : d ((fun x : G => F g * x) ∘ F) 1 =
      d (fun x : G => F g * x) (F 1) ∘SL d F 1 :=
    mfderiv_comp _ (hL _ _) (hF _)
  rw [hleft, hright, mul_one, map_one] at hh
  exact congrArg (fun T : E →L[ℝ] E => T v) hh

private theorem map_invariant_curve (F : G →* G) (hF : MDiff F) (v : E)
    {γ : ℝ → G} (hγ : IsMIntegralCurve γ (mulInvariantVectorField (I := 𝓘(ℝ, E)) v)) :
    IsMIntegralCurve (F ∘ γ) (mulInvariantVectorField (I := 𝓘(ℝ, E)) (mfderiv% F (1 : G) v)) := by
  intro t
  apply ((hF (γ t)).hasMFDerivAt.comp t (hγ t)).congr_mfderiv
  change ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F (γ t) : E →L[ℝ] E) ∘SL
    (1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField (I := 𝓘(ℝ, E)) v (γ t) : E)) =
    (1 : ℝ →L[ℝ] ℝ).smulRight _
  ext s
  simp only [comp_apply, smulRight_apply, one_apply_eq_self, map_smul]
  congr 1
  exact mapped_invariant_field F hF v (γ t)

private theorem invariant_curve_velocity (v : E) {γ : ℝ → G} (h0 : γ 0 = 1)
    (hγ : IsMIntegralCurve γ (mulInvariantVectorField (I := 𝓘(ℝ, E)) v)) :
    mfderiv% γ (0 : ℝ) 1 = v := by
  have hd : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (0 : ℝ) : ℝ →L[ℝ] E) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField (I := 𝓘(ℝ, E)) v (γ 0) : E) :=
    (hγ 0).mfderiv
  have hv : (mulInvariantVectorField (I := 𝓘(ℝ, E)) v (γ 0) : E) = v := by
    rw [h0]
    exact invariant_field_one (G := G) v
  have hh := congrArg (fun L : ℝ →L[ℝ] E => L 1) hd
  change _ = (1 : ℝ) • (mulInvariantVectorField (I := 𝓘(ℝ, E)) v (γ 0) : E) at hh
  exact hh.trans ((one_smul ℝ _).trans hv)

private theorem adjoint_fixes_curve_direction (v : E) {γ : ℝ → G} (h0 : γ 0 = 1)
    (hγ : IsMIntegralCurve γ (mulInvariantVectorField (I := 𝓘(ℝ, E)) v))
    (hm : ∀ s t, γ (s + t) = γ s * γ t) (s : ℝ) :
    OMA.S_mo_157178.adjoint (E := E) (γ s) v = v := by
  let F : G → G := fun g => γ s * g * (γ s)⁻¹
  have hF : MDiff F := ((contMDiff_const.mul contMDiff_id).mul contMDiff_const :
    CMDiff ∞ F).mdifferentiable (by simp)
  have heq : F ∘ γ = γ := by
    ext t
    change γ s * γ t * (γ s)⁻¹ = γ t
    rw [← hm, add_comm s t, hm, mul_inv_cancel_right]
  have h : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (F ∘ γ) 0 : ℝ →L[ℝ] E) =
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F (γ 0) : E →L[ℝ] E) ∘SL
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0 : ℝ →L[ℝ] E) :=
    mfderiv_comp (0 : ℝ) (hF (γ 0)) (hγ 0).mdifferentiableAt
  rw [heq, h0] at h
  have hh := congrArg (fun L : ℝ →L[ℝ] E => L 1) h
  have hv : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0 : ℝ →L[ℝ] E) 1 = v :=
    invariant_curve_velocity v h0 hγ
  change _ = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F 1 : E →L[ℝ] E)
    ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0 : ℝ →L[ℝ] E) 1) at hh
  rw [hv] at hh
  exact hh.symm.trans hv

end InvariantCurves

section Irreducibility

open Filter Set ContinuousLinearMap MeasureTheory
open scoped Topology Manifold ContDiff
open OMA.S_mo_157178

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

private theorem discrete_curve_velocity_zero (N : Subgroup G) [DiscreteTopology N] (v : E)
    {γ : ℝ → G} (h0 : γ 0 = 1)
    (hγ : IsMIntegralCurve γ (mulInvariantVectorField (I := 𝓘(ℝ, E)) v))
    (hmem : ∀ t, γ t ∈ N) : v = 0 := by
  let f (t : ℝ) : N := ⟨γ t, hmem t⟩
  have hc : Continuous f := ((continuous_iff_continuousAt.mpr fun t =>
    (hγ t).continuousAt) : Continuous γ).subtype_mk hmem
  have hl := (IsLocallyConstant.of_discrete (id : N → N)).comp_continuous hc
  have heq : γ = fun _ => γ 0 := by
    funext t
    exact congrArg Subtype.val (hl.apply_eq_of_preconnectedSpace t 0)
  rw [← invariant_curve_velocity v h0 hγ, heq, mfderiv_const]
  rfl

private theorem adjoint_nontrivial {v : E} (hv : v ≠ 0) (hs : IsSimpleLieGroup G)
    (hc : ∀ (g : G) (z : E), OMA.S_mo_157178.adjoint (E := E) g z = z) : False := by
  letI : IsTopologicalGroup G :=
    { continuous_mul := (contMDiff_mul 𝓘(ℝ, E) ∞ (G := G)).continuous
      continuous_inv := (LieGroup.contMDiff_inv : CMDiff ∞ (fun g : G => g⁻¹)).continuous }
  have hclosed : IsClosed (Subgroup.center G : Set G) := by
    have heq : (Subgroup.center G : Set G) = ⋂ g : G, {x | g * x = x * g} := by
      ext x
      change x ∈ Subgroup.center G ↔ _
      simp only [Subgroup.mem_center_iff, mem_iInter, mem_ofPred_eq]
    rw [heq]
    exact isClosed_iInter (fun g => isClosed_eq (continuous_const.mul continuous_id)
      (continuous_id.mul continuous_const))
  have hproper : Subgroup.center G ≠ ⊤ := by
    obtain ⟨a, b, hab⟩ := hs.2.1
    intro ht
    have hb : b ∈ Subgroup.center G := by rw [ht]; trivial
    exact hab (Subgroup.mem_center_iff.mp hb a)
  haveI : DiscreteTopology (Subgroup.center G) :=
    (hs.2.2 _ ⟨inferInstance, hclosed⟩).resolve_right hproper
  obtain ⟨γ, hz, hγ, _⟩ := exists_global_one_parameter (G := G) v
  apply hv (discrete_curve_velocity_zero (Subgroup.center G) v hz hγ ?_)
  intro t
  apply Subgroup.mem_center_iff.mpr
  intro g
  let F : G →* G := (MulAut.conj g).toMonoidHom
  have hF : MDiff F := ((contMDiff_const.mul contMDiff_id).mul contMDiff_const :
    CMDiff ∞ (F : G → G)).mdifferentiable (by simp)
  have hfix : mfderiv% F (1 : G) v = v := hc g v
  have hmap := map_invariant_curve F hF v hγ
  rw [hfix] at hmap
  have heq : (F : G → G) ∘ γ = γ :=
    isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
      (invariant_field_smooth v) hmap hγ (by simp [hz])
  have ht : g * γ t * g⁻¹ = γ t := congrFun heq t
  exact (mul_inv_eq_iff_eq_mul.mp ht)

variable (A : G → E →L[ℝ] E)
  (h1 : A 1 = ContinuousLinearMap.id ℝ E)
  (hm : ∀ g h : G, A (g * h) = A g ∘SL A h)
  (hA : MDiff A)

private noncomputable def operatorDerivative (g : G) : E →L[ℝ] (E →L[ℝ] E) :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) A g

private noncomputable def actionDerivative (z u : E) : E := operatorDerivative A 1 z u

include hA in
private theorem operator_path_deriv {γ : ℝ → G} {t : ℝ} {D : ℝ →L[ℝ] E}
    (hγ : HasMFDerivAt% γ t D) :
    HasDerivAt (fun s => A (γ s)) (operatorDerivative A (γ t) (D 1)) t := by
  have hh : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E →L[ℝ] E) (fun s => A (γ s)) t
      (operatorDerivative A (γ t) ∘SL D) :=
    (hA (γ t)).hasMFDerivAt.comp t hγ
  have hh' : HasFDerivAt (fun s : ℝ => A (γ s)) (operatorDerivative A (γ t) ∘SL D) t :=
    (hasMFDerivAt_iff_hasFDerivAt (E := ℝ) (E' := E →L[ℝ] E)).mp hh
  exact hh'.hasDerivAt

include hA in
private theorem coefficient_path_deriv (u : E) {γ : ℝ → G} {t : ℝ} {D : ℝ →L[ℝ] E}
    (hγ : HasMFDerivAt% γ t D) :
    HasDerivAt (fun s => A (γ s) u) (operatorDerivative A (γ t) (D 1) u) t :=
  (ContinuousLinearMap.apply ℝ E u).hasFDerivAt.comp_hasDerivAt t (operator_path_deriv A hA hγ)

include hA in
private theorem curve_deriv_zero_time (z u : E) {γ : ℝ → G}
    (h0 : γ 0 = 1)
    (hγ : IsMIntegralCurve γ (mulInvariantVectorField (I := 𝓘(ℝ, E)) z)) :
    HasDerivAt (fun t => A (γ t) u) (actionDerivative A z u) 0 := by
  have h := coefficient_path_deriv A hA u (D :=
    (1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField (I := 𝓘(ℝ, E)) z (γ 0) : E)) (hγ 0)
  have hv : (mulInvariantVectorField (I := 𝓘(ℝ, E)) z (γ 0) : E) = z := by
    rw [h0]
    exact invariant_field_one (G := G) z
  simpa only [smulRight_apply, one_apply_eq_self, one_smul, hv, h0, actionDerivative] using h

include hA in
private theorem action_derivative_skew (hAdj : A = fun g => OMA.S_mo_157178.adjoint (E := E) g) (u v : E) :
    actionDerivative A u v = -actionDerivative A v u := by
  have hdiag (z : E) : actionDerivative A z z = 0 := by
    obtain ⟨γ, h0, hγ, hγmul⟩ := exists_global_one_parameter (G := G) z
    have h := curve_deriv_zero_time A hA z z h0 hγ
    have heq : (fun t => A (γ t) z) = fun _ => z := by
      funext t
      rw [hAdj]
      exact adjoint_fixes_curve_direction z h0 hγ hγmul t
    rw [heq] at h
    simpa using h.deriv.symm
  have h := hdiag (u + v)
  simp only [actionDerivative, map_add, add_apply] at h ⊢
  have hu := hdiag u
  have hv := hdiag v
  unfold actionDerivative at hu hv
  rw [hu, hv, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using h)

include hA in
private theorem action_derivative_stable (U : Submodule ℝ E) (hu : ∀ g x, x ∈ U → A g x ∈ U)
    (z u : E) (hmem : u ∈ U) : actionDerivative A z u ∈ U := by
  obtain ⟨γ, h0, hγ, _⟩ := exists_global_one_parameter (G := G) z
  have h := curve_deriv_zero_time A hA z u h0 hγ
  exact U.closed_of_finiteDimensional.mem_of_tendsto h.tendsto_slope (Eventually.of_forall fun t => by
    rw [slope_def_module]
    exact U.smul_mem _ (U.sub_mem (hu _ _ hmem) (hu _ _ hmem)))

include h1 hm hA in
private theorem fixed_subspace_normal (U : Submodule ℝ E) (hU : ∀ g u, u ∈ U → A g u ∈ U)
    (z : E) (hz : z ≠ 0) (hder : ∀ u ∈ U, actionDerivative A z u = 0)
    (hs : IsSimpleLieGroup G) : ∀ g u, u ∈ U → A g u = u := by
  have hinv (g : G) (u : E) : A g (A g⁻¹ u) = u := by
    rw [← comp_apply, ← hm, mul_inv_cancel, h1, id_apply]
  let N : Subgroup G :=
    { carrier := {g | ∀ u ∈ U, A g u = u}
      one_mem' := fun u _ => by rw [h1, id_apply]
      mul_mem' := fun {a b} ha hb u hu => by rw [hm, comp_apply, hb u hu, ha u hu]
      inv_mem' := fun {a} ha u hu => by
        have h := ha (A a⁻¹ u) (hU a⁻¹ u hu)
        rwa [hinv, eq_comm] at h }
  have hnormal : N.Normal := by
    constructor
    intro a ha g u hu
    rw [hm, hm, comp_apply, comp_apply, ha _ (hU _ u hu), hinv]
  have hclosed : IsClosed (N : Set G) := by
    change IsClosed {g | ∀ u ∈ U, A g u = u}
    have heq : {g | ∀ u ∈ U, A g u = u} = ⋂ u : U, {g | A g u = u} := by
      ext g
      simp only [mem_setOf_eq, mem_iInter, Subtype.forall]
    rw [heq]
    exact isClosed_iInter (fun u => isClosed_eq (hA.continuous.clm_apply continuous_const)
      continuous_const)
  have htop : N = ⊤ := by
    rcases hs.2.2 N ⟨hnormal, hclosed⟩ with hn | ht
    · letI := hn
      obtain ⟨γ, h0, hγ, hmul⟩ := exists_global_one_parameter (G := G) z
      exfalso
      refine hz (discrete_curve_velocity_zero N z h0 hγ ?_)
      intro t u hu
      have hd := curve_deriv_zero_time A hA z u h0 hγ
      rw [hder _ hu] at hd
      have hdiffe (s : ℝ) : HasDerivAt (fun t => A (γ t) u) 0 s := by
        have hh := (A (γ s)).hasFDerivAt.comp_hasDerivAt 0 hd
        have hEq : (fun t => A (γ s) (A (γ t) u)) = fun t => A (γ (s + t)) u := by
          funext t
          rw [hmul, hm, comp_apply]
        change HasDerivAt (fun t => A (γ s) (A (γ t) u)) (A (γ s) 0) 0 at hh
        rw [map_zero, hEq] at hh
        have hh' : HasDerivAt (fun t => A (γ (s + t)) u) 0 (s - s) := by simpa using hh
        have hshift (t : ℝ) : s + (t - s) = t := by ring
        simpa only [hshift] using HasDerivAt.comp_sub_const s s hh'
      have heq : (fun t => A (γ t) u) = fun _ => u :=
        eq_of_fderiv_eq (fun s => (hdiffe s).differentiableAt) (differentiable_const u)
          (fun s => by
            rw [(hdiffe s).hasFDerivAt.fderiv]
            exact (hasDerivAt_const s u).hasFDerivAt.fderiv.symm)
          0 (by simp [h0, h1])
      exact congrFun heq t
    · exact ht
  intro g u hu
  have hg : g ∈ N := by rw [htop]; trivial
  exact hg u hu

end Irreducibility

section OrbitSpan

open MeasureTheory ContinuousLinearMap
open scoped Manifold ContDiff
open OMA.S_mo_157178

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ]
  [μ.IsOpenPosMeasure] [μ.IsMulRightInvariant]

include μ in
theorem adjoint_orbit_spans (A : G → E →L[ℝ] E)
    (hAdj : A = fun g => OMA.S_mo_157178.adjoint (E := E) g)
    (h1 : A 1 = ContinuousLinearMap.id ℝ E)
    (hm : ∀ g h : G, A (g * h) = A g ∘SL A h) (hA : MDiff A)
    (hs : IsSimpleLieGroup G) (B : LinearMap.BilinForm ℝ E)
    (hB : B.IsSymm) (hp : ∀ x ≠ 0, 0 < B x x)
    (z : E) (hz : z ≠ 0) :
    Submodule.span ℝ (Set.range fun g => A g z) = ⊤ := by
  let U := Submodule.span ℝ (Set.range fun g => A g z)
  have hzU : z ∈ U := by
    apply Submodule.subset_span
    exact ⟨1, by simp [h1]⟩
  have hU (g : G) (x : E) (hx : x ∈ U) : A g x ∈ U := by
    refine Submodule.span_induction (fun y hy => ?_) (by simpa only [map_zero] using U.zero_mem)
      (fun a b _ _ ha hb => by rw [map_add]; exact U.add_mem ha hb)
      (fun r a _ ha => by rw [map_smul]; exact U.smul_mem r ha) hx
    obtain ⟨k, rfl⟩ := hy
    apply Submodule.subset_span
    exact ⟨g * k, by change A (g * k) z = A g (A k z); rw [hm, comp_apply]⟩
  let C := invariantForm μ A hA.continuous B
  let W := C.orthogonal U
  have hC := invariantForm_symm μ A hA.continuous B hB
  have hpos := invariantForm_pos μ A hA.continuous B hp h1
  have hinv := invariantForm_invariant μ A hA.continuous hm B
  have hcomp : IsCompl U W := by
    apply (C.isCompl_orthogonal_iff_disjoint hC.isRefl).mpr
    rw [disjoint_iff_inf_le]
    intro x hx
    have hh := (LinearMap.BilinForm.mem_orthogonal_iff.mp hx.2) x hx.1
    exact (Submodule.mem_bot ℝ).mpr (by by_contra hn; exact (hpos x hn).ne' hh)
  have hW (g : G) (x : E) (hx : x ∈ W) : A g x ∈ W := by
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro u hu
    have he : A g (A g⁻¹ u) = u := by rw [← comp_apply, ← hm, mul_inv_cancel, h1, id_apply]
    have hn := hinv g (A g⁻¹ u) x
    rw [he] at hn
    rw [hn]
    exact LinearMap.BilinForm.mem_orthogonal_iff.mp hx _ (hU g⁻¹ _ hu)
  have hcross (u w : E) (hu : u ∈ U) (hw : w ∈ W) : actionDerivative A w u = 0 := by
    have ha := action_derivative_stable A hA U hU w u hu
    have hb := W.neg_mem (action_derivative_stable A hA W hW u w hw)
    rw [← action_derivative_skew A hA hAdj w u] at hb
    exact (Submodule.mem_bot ℝ).mp (hcomp.disjoint.le_bot ⟨ha,hb⟩)
  by_contra hneq
  have hWne : W ≠ ⊥ := by
    intro he
    apply hneq
    simpa [he] using hcomp.sup_eq_top
  obtain ⟨w, hw, hwne⟩ := W.ne_bot_iff.mp hWne
  have hfixU := fixed_subspace_normal A h1 hm hA U hU w hwne
    (fun u hu => hcross u w hu hw) hs
  have hfixW := fixed_subspace_normal A h1 hm hA W hW z hz
    (fun w hw => by rw [action_derivative_skew A hA hAdj z w, hcross z w hzU hw, neg_zero]) hs
  apply adjoint_nontrivial hz hs
  intro g x
  have hx : x ∈ U ⊔ W := hcomp.sup_eq_top.symm ▸ Submodule.mem_top
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
  have hh : A g (u + w) = u + w := by rw [map_add, hfixU g u hu, hfixW g w hw]
  exact (congrArg (fun T : E →L[ℝ] E => T (u + w)) (congrFun hAdj g)).symm.trans hh

end OrbitSpan

section TwoSidedLimit

open MeasureTheory Filter
open scoped Topology

private theorem abs_wronskian_energy_bound {s t a b d e M N : ℝ}
    (ha : |a| ≤ |s|) (hb : |b| ≤ |t|)
    (he : |e| ≤ M) (hd : |d| ≤ N) (hm : 0 ≤ M) (hn : 0 ≤ N)
    (hj : s * e - a * d = t * e - b * d) :
    |(s * e - a * d) ^ 2 / (s * t)| ≤ (M + N) ^ 2 := by
  have hbound {x y : ℝ} (hy : |y| ≤ |x|) : |x * e - y * d| ≤ |x| * (M + N) := calc
    |x * e - y * d| ≤ |x * e| + |y * d| := abs_sub _ _
    _ = |x| * |e| + |y| * |d| := by rw [abs_mul, abs_mul]
    _ ≤ |x| * M + |x| * N := add_le_add
      (mul_le_mul_of_nonneg_left he (abs_nonneg _))
      (mul_le_mul hy hd (abs_nonneg _) (abs_nonneg _))
    _ = _ := by ring
  have h1 := hbound ha
  have h2 := hbound hb
  rw [← hj] at h2
  rw [abs_div, abs_pow, abs_mul]
  by_cases hst : |s| * |t| = 0
  · simp [hst, sq_nonneg]
  · apply (div_le_iff₀ (lt_of_le_of_ne (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (Ne.symm hst))).mpr
    calc
      |s * e - a * d| ^ 2 ≤ (|s| * (M + N)) * (|t| * (M + N)) := by
        rw [pow_two]
        exact mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (abs_nonneg _) (add_nonneg hm hn))
      _ = _ := by ring

/-- Two sequences of shifts yield the same limiting energy because the infinitesimal
    forward and backward changes have opposite signs. -/
private theorem two_sided_energy_limit {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (a s e d : X → ℝ) (hcont : Continuous fun x => s x * e x - a x * d x)
    (hab : ∀ x, |a x| ≤ |s x|)
    (a' s' e' d' : Bool → ℕ → X → ℝ)
    (hab' : ∀ b n x, |a' b n x| ≤ |s' b n x|)
    (hrel : ∀ b n x, s x * e' b n x - a x * d' b n x =
      s' b n x * e' b n x - a' b n x * d' b n x)
    (hs : ∀ b x, Tendsto (fun n => s' b n x) atTop (𝓝 (s x)))
    (he : ∀ b x, Tendsto (fun n => e' b n x) atTop (𝓝 (if b then e x else -e x)))
    (hd : ∀ b x, Tendsto (fun n => d' b n x) atTop (𝓝 (if b then d x else -d x)))
    (M N : ℝ) (hm : 0 ≤ M) (hn : 0 ≤ N)
    (hbound : ∀ b n x, |e' b n x| ≤ M ∧ |d' b n x| ≤ N) :
    let Q (b : Bool) (n : ℕ) (x : X) :=
      (s x * e' b n x - a x * d' b n x) ^ 2 / (s x * s' b n x)
    (∀ b n, AEStronglyMeasurable (Q b n) μ) →
    (∀ n, (∫ x, Q true n x ∂μ) + (∫ x, Q false n x ∂μ) = 0) →
    ∀ x, s x * e x - a x * d x = 0 := by
  dsimp only
  intro hMeas hInt
  let Q (b : Bool) (n : ℕ) (x : X) :=
    (s x * e' b n x - a x * d' b n x) ^ 2 / (s x * s' b n x)
  let L (x : X) := (s x * e x - a x * d x) ^ 2 / (s x * s x)
  have hq (b : Bool) (x : X) : Tendsto (fun n => Q b n x) atTop (𝓝 (L x)) := by
    by_cases hz : s x = 0
    · simp [Q, L, hz]
    have hsc : Tendsto (fun _ : ℕ => s x) atTop (𝓝 (s x)) := tendsto_const_nhds
    have hac : Tendsto (fun _ : ℕ => a x) atTop (𝓝 (a x)) := tendsto_const_nhds
    have hlim := (((hsc.mul (he b x)).sub (hac.mul (hd b x))).pow 2).div
      (hsc.mul (hs b x)) (mul_ne_zero hz hz)
    cases b
    · have hneg : s x * (-e x) - a x * (-d x) = -(s x * e x - a x * d x) := by ring
      have ht : Tendsto (fun n => Q false n x) atTop
        (𝓝 ((s x * (-e x) - a x * (-d x)) ^ 2 / (s x * s x))) := hlim
      simpa only [L, hneg, neg_sq] using ht
    · exact hlim
  have hb (b : Bool) (n : ℕ) (x : X) : ‖Q b n x‖ ≤ (M + N)^2 := by
    rw [Real.norm_eq_abs]
    exact abs_wronskian_energy_bound (hab x) (hab' b n x) (hbound b n x).1
      (hbound b n x).2 hm hn (hrel b n x)
  have hT (b : Bool) : Tendsto (fun n => ∫ x, Q b n x ∂μ) atTop (𝓝 (∫ x, L x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => (M + N)^2) (hMeas b)
      (integrable_const _) (fun n => ae_of_all _ (hb b n)) (ae_of_all _ (hq b))
  have hL : (∫ x, L x ∂μ) = 0 := by
    have ht := (hT true).add (hT false)
    have hzero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop
        (𝓝 ((∫ x, L x ∂μ) + (∫ x, L x ∂μ))) := by simpa only [Q, hInt] using ht
    have heq := tendsto_nhds_unique hzero tendsto_const_nhds
    linarith
  have hNonneg : 0 ≤ L := fun x => div_nonneg (sq_nonneg _) (mul_self_nonneg _)
  have hIntL : Integrable L μ := by
    have hMeasL : AEStronglyMeasurable L μ :=
      aestronglyMeasurable_of_tendsto_ae atTop (hMeas true) (ae_of_all _ (hq true))
    exact Integrable.of_bound hMeasL ((M + N)^2) (ae_of_all _ fun x =>
      le_of_tendsto ((hq true x).norm) (Eventually.of_forall fun n => hb true n x))
  have hsupport : Function.support L = Function.support (fun x => s x * e x - a x * d x) := by
    ext x
    constructor
    · intro hx hzero
      exact hx (by simp [L, hzero])
    · intro hx
      have hsz : s x ≠ 0 := by
        intro hzero
        have haz : a x = 0 := abs_eq_zero.mp
          (le_antisymm (by simpa [hzero] using hab x) (abs_nonneg _))
        exact hx (by simp [hzero, haz])
      exact div_ne_zero (pow_ne_zero _ hx) (mul_ne_zero hsz hsz)
  intro x
  by_contra hx
  have hspos := (hsupport.symm ▸ hcont.isOpen_support : IsOpen (Function.support L)).measure_pos μ
    ⟨x, hsupport.symm ▸ hx⟩
  exact ((integral_pos_iff_support_of_nonneg hNonneg hIntL).mpr hspos).ne' hL

end TwoSidedLimit

section CoefficientLimit

open MeasureTheory ContinuousLinearMap Filter
open scoped Topology Manifold ContDiff

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
variable (μ : Measure G) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
variable (A : G → E →L[ℝ] E) (hA : Continuous A) (h1 : A 1 = ContinuousLinearMap.id ℝ E)
  (hm : ∀ g h : G, A (g * h) = A g ∘SL A h)

include h1 hm in
private theorem shift_difference (l : E →L[ℝ] ℝ) (x : E) (c : ℝ) (k h g : G) :
    c * (l (A (conjugateShift k h g) x) - l (A g x)) =
      l (A h ((c • (A k - ContinuousLinearMap.id ℝ E)) (A (h⁻¹ * g) x))) := by
  have hc : conjugateShift k h g = h * (k * (h⁻¹ * g)) := by simp [conjugateShift, mul_assoc]
  have hno : A h (A (h⁻¹ * g) x) = A g x := by rw [← comp_apply, ← hm, mul_inv_cancel_left]
  rw [hc, hm, hm, comp_apply, comp_apply, smul_apply, sub_apply, id_apply, map_smul,
    map_sub, map_smul, map_sub, hno, smul_eq_mul]

include hA hm in
private theorem shift_scalar_identity (k : G) (l : E →L[ℝ] ℝ) (r : ℝ)
    (hscalar : ∀ x : E, conjugacyAverage μ A k x = r • x) (x : E) (g : G) :
    (∫ h, l (A (conjugateShift k h g) x) + l (A (conjugateShift k⁻¹ h g) x) ∂μ) =
      r * l (A g x) := by
  have hi : Integrable (fun h => A (h * k * h⁻¹) (A g x) + A (h * k⁻¹ * h⁻¹) (A g x)) μ :=
    integrable_cont μ (by fun_prop)
  have he := l.integral_comp_comm hi
  rw [← conjugacyAverage_apply μ A hA k (A g x), hscalar, map_smul, smul_eq_mul] at he
  simpa only [conjugateShift, hm, comp_apply, map_add] using he

include hA h1 hm μ in
theorem coefficient_limit_wronskian (B : LinearMap.BilinForm ℝ E)
    (hB : B.IsSymm) (hp : ∀ x ≠ 0, 0 < B x x)
    (hspan : ∀ x : E, x ≠ 0 → Submodule.span ℝ (Set.range fun g => A g x) = ⊤)
    (l : E →L[ℝ] ℝ) (u v : E)
    (hsign : ∀ g, |l (A g v)| ≤ |l (A g u)|)
    (k : ℕ → G) (c : ℕ → ℝ) (D : E →L[ℝ] E)
    (hk : ∀ b : Bool, Tendsto (fun n => if b then k n else (k n)⁻¹) atTop (𝓝 1))
    (hD : ∀ b : Bool, Tendsto (fun n => c n • (A (if b then k n else (k n)⁻¹) -
        ContinuousLinearMap.id ℝ E)) atTop (𝓝 (if b then D else -D))) :
    ∀ g, l (A g u) * l (D (A g v)) - l (A g v) * l (D (A g u)) = 0 := by
  let j (b : Bool) (n : ℕ) := if b then k n else (k n)⁻¹
  let T (b : Bool) (n : ℕ) := c n • (A (j b n) - ContinuousLinearMap.id ℝ E)
  let f (z : E) (g : G) := l (A g z)
  let f' (z : E) (x : G × G) := f z x.2
  let df (z : E) (L : E →L[ℝ] E) (x : G × G) := l (A x.1 (L (A (x.1⁻¹ * x.2) z)))
  let fshift (z : E) (b : Bool) (n : ℕ) (x : G × G) := f z (conjugateShift (j b n) x.1 x.2)
  let dq (z : E) (b : Bool) (n : ℕ) (x : G × G) := c n * (fshift z b n x - f' z x)
  have hc (z : E) : Continuous (f z) := l.continuous.comp (hA.clm_apply continuous_const)
  have hc' (z : E) : Continuous (f' z) := (hc z).comp continuous_snd
  have hcd (z : E) : Continuous (df z D) := by unfold df; fun_prop
  have hcshift (z : E) (b : Bool) (n : ℕ) : Continuous (fshift z b n) := by
    apply (hc z).comp
    unfold conjugateShift
    fun_prop
  have hdq (z : E) (b : Bool) (n : ℕ) : dq z b n = df z (T b n) := by
    funext x
    exact shift_difference A h1 hm l z (c n) (j b n) x.1 x.2
  obtain ⟨M, hM⟩ := (isCompact_range hA).isBounded.exists_norm_le
  have hM' (g : G) : ‖A g‖ ≤ M := hM _ ⟨g, rfl⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM' 1)
  have hbound (b : Bool) : ∃ K : ℝ, ∀ n, ‖T b n‖ ≤ K := by
    obtain ⟨K, hK⟩ := (Metric.isBounded_range_of_tendsto (T b) (hD b)).exists_norm_le
    exact ⟨K, fun n => hK _ ⟨n, rfl⟩⟩
  obtain ⟨K₁, hK₁⟩ := hbound true
  obtain ⟨K₂, hK₂⟩ := hbound false
  let K := max K₁ K₂
  have hK (b : Bool) (n : ℕ) : ‖T b n‖ ≤ K := by
    cases b
    · exact (hK₂ n).trans (le_max_right _ _)
    · exact (hK₁ n).trans (le_max_left _ _)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK true 0)
  let C (z : E) := ‖l‖ * (M * (K * (M * ‖z‖)))
  have hbound' (z : E) (b : Bool) (n : ℕ) (x : G × G) :
      |dq z b n x| ≤ C z := by
    rw [hdq, ← Real.norm_eq_abs]
    let y := A (x.1⁻¹ * x.2) z
    have hy : ‖y‖ ≤ M * ‖z‖ := (le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hM' _) (norm_nonneg _))
    have ht : ‖T b n y‖ ≤ K * (M * ‖z‖) :=
      (le_opNorm _ _).trans (mul_le_mul (hK _ _) hy (norm_nonneg _) hK0)
    have hx : ‖A x.1 (T b n y)‖ ≤ M * (K * (M * ‖z‖)) :=
      (le_opNorm _ _).trans (mul_le_mul (hM' _) ht (norm_nonneg _) hM0)
    exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  have hslim (z : E) (b : Bool) (x : G × G) :
      Tendsto (fun n => fshift z b n x) atTop (𝓝 (f' z x)) := by
    have hcont : Continuous fun k => f z (conjugateShift k x.1 x.2) := by
      apply (hc z).comp
      unfold conjugateShift
      fun_prop
    have he : conjugateShift (1 : G) x.1 x.2 = x.2 := by simp [conjugateShift]
    have hh : Tendsto (fun n => fshift z b n x) atTop
      (𝓝 (f z (conjugateShift 1 x.1 x.2))) := (hcont.tendsto 1).comp (hk b)
    simpa only [he] using hh
  have hdlim (z : E) (b : Bool) (x : G × G) :
      Tendsto (fun n => dq z b n x) atTop (𝓝 (if b then df z D x else -df z D x)) := by
    have hcont : Continuous fun L => df z L x := by unfold df; fun_prop
    have ht : Tendsto (fun n => df z (T b n) x) atTop (𝓝 (df z (if b then D else -D) x)) :=
      (hcont.tendsto (if b then D else -D)).comp (hD b)
    have hn : df z (-D) x = -df z D x := by simp [df]
    simp only [hdq]
    cases b
    · simpa only [Bool.false_eq_true, if_false, hn, Function.comp_apply] using ht
    · exact ht
  have heq (b : Bool) (n : ℕ) (x : G × G) :
      f' u x * dq v b n x - f' v x * dq u b n x =
        fshift u b n x * dq v b n x - fshift v b n x * dq u b n x := by
    dsimp only [dq]
    ring
  let Q (b : Bool) (n : ℕ) (x : G × G) :=
    (f' u x * dq v b n x - f' v x * dq u b n x)^2 / (f' u x * fshift u b n x)
  have hQ (b : Bool) (n : ℕ) : Continuous (Q b n) := by
    have he : Q b n = fun x =>
        c n ^ 2 * ((f' v x ^ 2 / f' u x) * fshift u b n x +
          (fshift v b n x ^ 2 / fshift u b n x) * f' u x -
            2 * (f' v x * fshift v b n x)) := by
      funext x
      exact shift_energy_formula _ _ _ _ _ (hsign _) (hsign _)
    rw [he]
    have h₁ := continuous_square_div (hc' v) (hc' u) (fun x => hsign x.2)
    have h₂ := continuous_square_div (hcshift v b n) (hcshift u b n)
      (fun x => hsign (conjugateShift (j b n) x.1 x.2))
    exact continuous_const.mul (((h₁.mul (hcshift u b n)).add (h₂.mul (hc' u))).sub
      (continuous_const.mul ((hc' v).mul (hcshift v b n))))
  have hQint (n : ℕ) : (∫ x, Q true n x ∂μ.prod μ) + (∫ x, Q false n x ∂μ.prod μ) = 0 := by
    obtain ⟨r, hr⟩ := conjugacyAverage_scalar μ A hA hm (k n) B hB hp h1 hspan
    rw [integral_prod _ (integrable_cont _ (hQ true n)),
      integral_prod _ (integrable_cont _ (hQ false n))]
    exact finite_shift_energy_cancels μ (k n) (f v) (f u) (hc v) (hc u) hsign (c n) r
      (shift_scalar_identity μ A hA hm (k n) l r hr v)
      (shift_scalar_identity μ A hA hm (k n) l r hr u)
  have hw := two_sided_energy_limit (μ.prod μ) (f' v) (f' u) (df v D) (df u D)
    (((hc' u).mul (hcd v)).sub ((hc' v).mul (hcd u))) (fun x => hsign x.2)
    (fshift v) (fshift u) (dq v) (dq u) (fun b n x => hsign (conjugateShift (j b n) x.1 x.2))
    heq (hslim u) (hdlim v) (hdlim u) (C v) (C u)
    (by dsimp [C]; positivity) (by dsimp [C]; positivity)
    (fun b n x => ⟨hbound' v b n x, hbound' u b n x⟩)
    (fun b n => (hQ b n).aestronglyMeasurable) hQint
  intro g
  simpa only [f', f, df, inv_one, one_mul, h1, id_apply] using hw (1,g)

end CoefficientLimit

section DifferentialBridge

open MeasureTheory ContinuousLinearMap Filter
open scoped Topology Manifold ContDiff

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G] [CompactSpace G]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
variable (μ : Measure G) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
variable (A : G → E →L[ℝ] E) (hA : MDiff A) (h1 : A 1 = ContinuousLinearMap.id ℝ E)
  (hm : ∀ g h : G, A (g * h) = A g ∘SL A h)

include hA h1 hm μ in
private theorem directional_wronskian (B : LinearMap.BilinForm ℝ E)
    (hB : B.IsSymm) (hp : ∀ x ≠ 0, 0 < B x x)
    (hspan : ∀ x : E, x ≠ 0 → Submodule.span ℝ (Set.range fun g => A g x) = ⊤)
    (l : E →L[ℝ] ℝ) (u v : E)
    (hsign : ∀ g, |l (A g v)| ≤ |l (A g u)|) (z : E) :
    ∀ g, l (A g u) * l (operatorDerivative A 1 z (A g v)) -
      l (A g v) * l (operatorDerivative A 1 z (A g u)) = 0 := by
  obtain ⟨γ, h0, hγ, hγmul⟩ := exists_global_one_parameter (G := G) z
  let step (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hstep : Tendsto step atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hstep' : Tendsto step atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hstep, Eventually.of_forall fun n => ?_⟩
    change step n ≠ 0
    exact (by dsimp [step]; positivity : 0 < step n).ne'
  let k (n : ℕ) := γ (step n)
  have hkinv (n : ℕ) : (k n)⁻¹ = γ (-step n) := by
    have hh := hγmul (step n) (-step n)
    rw [add_neg_cancel, h0] at hh
    exact inv_eq_of_mul_eq_one_right hh.symm
  have hγc : ContinuousAt γ 0 := (hγ 0).continuousAt
  have hk (b : Bool) : Tendsto (fun n => if b then k n else (k n)⁻¹) atTop (𝓝 1) := by
    have ht : Tendsto k atTop (𝓝 1) := by simpa [k, h0, Function.comp_def] using hγc.tendsto.comp hstep
    cases b
    · simpa only [Bool.false_eq_true, if_false, inv_one] using ht.inv
    · exact ht
  let D := operatorDerivative A 1 z
  have hder : HasDerivAt (fun t => A (γ t)) D 0 := by
    have ht := operator_path_deriv A hA (D := (1 : ℝ →L[ℝ] ℝ).smulRight
      (mulInvariantVectorField (I := 𝓘(ℝ, E)) z (γ 0) : E)) (hγ 0)
    have hv : (mulInvariantVectorField (I := 𝓘(ℝ, E)) z (γ 0) : E) = z := by
      rw [h0]
      exact invariant_field_one (G := G) z
    simpa only [smulRight_apply, one_apply_eq_self, one_smul, hv, h0, D] using ht
  have hn : HasDerivAt (fun t => A (γ (-t))) (-D) 0 := by
    have ht : HasDerivAt (fun t => A (γ t)) D (-(0 : ℝ)) := by simpa only [neg_zero] using hder
    have hh := ht.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    change HasDerivAt (fun t => A (γ (-t))) ((-1 : ℝ) • D) 0 at hh
    simpa only [neg_one_smul] using hh
  have hD (b : Bool) : Tendsto (fun n => (step n)⁻¹ • (A (if b then k n else (k n)⁻¹) -
        ContinuousLinearMap.id ℝ E)) atTop (𝓝 (if b then D else -D)) := by
    cases b
    · have ht : Tendsto (fun n => (step n)⁻¹ • (A (γ (0 + -step n)) - A (γ (-0)))) atTop
          (𝓝 (-D)) := by
        have hh := hn.tendsto_slope_zero.comp hstep'
        change Tendsto (fun n => (step n)⁻¹ • (A (γ (-(0 + step n))) - A (γ (-0)))) atTop
          (𝓝 (-D)) at hh
        simpa only [zero_add] using hh
      simpa only [zero_add, neg_zero, h0, h1, Bool.false_eq_true, if_false, hkinv] using ht
    · have ht : Tendsto (fun n => (step n)⁻¹ • (A (γ (0 + step n)) - A (γ 0))) atTop
          (𝓝 D) := hder.tendsto_slope_zero.comp hstep'
      simpa only [zero_add, h0, h1, Bool.true_eq, if_true, k] using ht
  exact coefficient_limit_wronskian μ A hA.continuous h1 hm B hB hp hspan l u v hsign
    k (fun n => (step n)⁻¹) D hk hD

private theorem right_translation_derivative_surjective (g : G) :
    Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun h : G => h * g) (1 : G) : E →L[ℝ] E) := by
  let R (a h : G) := h * a
  let d (f : G → G) (x : G) : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x
  have hR (a : G) : MDiff (R a) :=
    (contMDiff_id.mul contMDiff_const : CMDiff ∞ (R a)).mdifferentiable (by simp)
  have heq : R g ∘ R g⁻¹ = id := by funext h; simp [R]
  have hleft : d (R g ∘ R g⁻¹) g = d (R g) (R g⁻¹ g) ∘SL d (R g⁻¹) g :=
    mfderiv_comp _ (hR _ _) (hR _ _)
  have hrg : R g⁻¹ g = 1 := mul_inv_cancel g
  have hid : d id g = ContinuousLinearMap.id ℝ E := mfderiv_id
  rw [heq, hrg, hid] at hleft
  intro x
  exact ⟨d (R g⁻¹) g x, (congrArg (fun T : E →L[ℝ] E => T x) hleft).symm⟩

include hA hm in
private theorem right_translation_coefficient (l : E →L[ℝ] ℝ) (u : E) (g : G) (z : E) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun h => l (A h u)) g : E →L[ℝ] ℝ)
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun h : G => h * g) 1 : E →L[ℝ] E) z) =
      l (operatorDerivative A 1 z (A g u)) := by
  let R (h : G) := h * g
  let f (h : G) := l (A h u)
  let d (w : G → ℝ) (h : G) : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) w h
  have hR : MDiff R :=
    (contMDiff_id.mul contMDiff_const : CMDiff ∞ R).mdifferentiable (by simp)
  have hL : MDiff (l : E → ℝ) :=
    (l.contMDiff : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ l).mdifferentiable (by simp)
  have hf : MDiff f := hL.comp (hA.clm_apply mdifferentiable_const)
  have hleft : d (f ∘ R) 1 = d f (R 1) ∘SL
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) R 1 : E →L[ℝ] E) :=
    mfderiv_comp _ (hf _) (hR _)
  rw [show R 1 = g from one_mul g] at hleft
  let J := l.comp (ContinuousLinearMap.apply ℝ E (A g u))
  have heq : f ∘ R = J ∘ A := by
    funext h
    change l (A (h * g) u) = l (A h (A g u))
    rw [hm, comp_apply]
  have hright : d (J ∘ A) 1 = J ∘SL operatorDerivative A 1 := by
    have hJ : HasMFDerivAt 𝓘(ℝ, E →L[ℝ] E) 𝓘(ℝ, ℝ) J (A 1) J :=
      (hasMFDerivAt_iff_hasFDerivAt (E := E →L[ℝ] E) (E' := ℝ)).mpr J.hasFDerivAt
    exact (hJ.comp (1 : G) ((hA 1).hasMFDerivAt)).mfderiv
  rw [heq, hright] at hleft
  exact (congrArg (fun T : E →L[ℝ] ℝ => T z) hleft).symm

noncomputable def realDifferential (f : G → ℝ) (g : G) : E →L[ℝ] ℝ :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f g

include hA h1 hm μ in
theorem coefficient_wronskian (B : LinearMap.BilinForm ℝ E)
    (hB : B.IsSymm) (hp : ∀ x ≠ 0, 0 < B x x)
    (hspan : ∀ x : E, x ≠ 0 → Submodule.span ℝ (Set.range fun g => A g x) = ⊤)
    (l : E →L[ℝ] ℝ) (u v : E) (hsign : ∀ g, |l (A g v)| ≤ |l (A g u)|) (g : G) (x : E) :
    l (A g u) * realDifferential (fun h => l (A h v)) g x =
      l (A g v) * realDifferential (fun h => l (A h u)) g x := by
  obtain ⟨z, rfl⟩ := right_translation_derivative_surjective g x
  have hv := right_translation_coefficient A hA hm l v g z
  have hu := right_translation_coefficient A hA hm l u g z
  let R : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun h : G => h * g) 1
  change realDifferential (fun h => l (A h v)) g (R z) = l (operatorDerivative A 1 z (A g v)) at hv
  change realDifferential (fun h => l (A h u)) g (R z) = l (operatorDerivative A 1 z (A g u)) at hu
  change l (A g u) * realDifferential (fun h => l (A h v)) g (R z) =
    l (A g v) * realDifferential (fun h => l (A h u)) g (R z)
  rw [hv, hu]
  exact sub_eq_zero.mp (directional_wronskian μ A hA h1 hm B hB hp hspan l u v hsign z g)

end DifferentialBridge

section HaarRight

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

private theorem finite_haar_right {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] : μ.IsMulRightInvariant := by
  constructor
  intro g
  let ν := Measure.map (fun x : G => x * g) μ
  have he := isMulInvariant_eq_smul_of_compactSpace ν μ
  have hν : ν Set.univ = μ Set.univ := by
    have hg : Measurable (fun x : G => x * g) := measurable_id.mul_const g
    calc
      ν Set.univ = μ ((fun x : G => x * g) ⁻¹' Set.univ) :=
        Measure.map_apply hg MeasurableSet.univ
      _ = _ := by rw [Set.preimage_univ]
  have hv := congrArg (fun m : Measure G => m Set.univ) he
  rw [hν, Measure.smul_apply] at hv
  change μ Set.univ = haarScalarFactor ν μ * μ Set.univ at hv
  have hm := isOpen_univ.measure_pos μ Set.univ_nonempty
  have hh : (haarScalarFactor ν μ : ℝ≥0∞) * μ Set.univ = 1 * μ Set.univ := by
    rw [one_mul]
    exact hv.symm
  have hs' := (ENNReal.mul_left_inj hm.ne' (measure_ne_top μ _)).mp hh
  have hs : haarScalarFactor ν μ = 1 := by exact_mod_cast hs'
  simpa only [hs, one_smul] using he

end HaarRight

end OMA.Mo157178.S139

open OMA.Mo157178.S139

theorem OMA.solution : type_of% @OMA.S_mo_157178.main := by
  intro E _ _ _ G _ _ _ _ _ _ hs
  dsimp only
  intro B hB u v huv H w hw
  change LinearMap.BilinForm ℝ E at B
  change E at u v w
  letI : ConnectedSpace G := hs.1
  letI : IsTopologicalGroup G :=
    { continuous_mul := (ContMDiffMul.contMDiff_mul (I := 𝓘(ℝ, E)) (n := ∞) (G := G)).continuous
      continuous_inv := (LieGroup.contMDiff_inv (I := 𝓘(ℝ, E)) (n := ∞) (G := G)).continuous }
  let A : G → E →L[ℝ] E := fun g => adjoint (E := E) g
  let l : E →ₗ[ℝ] ℝ := B w
  have hcov : l ≠ 0 := covector_ne_zero B hB.2 hw.1
  have hu : (u : E) ≠ 0 := by
    intro h
    have he : B u u = 1 := huv.2.1
    rw [h, map_zero] at he
    norm_num at he
  have hv : (v : E) ≠ 0 := by
    intro h
    have he : B v v = 1 := huv.2.2
    rw [h, map_zero] at he
    norm_num at he
  have hA₁ : A 1 = ContinuousLinearMap.id ℝ E := adjoint_one
  have hAₘ (g h : G) : A (g * h) = (A g).comp (A h) := adjoint_mul g h
  have hAs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞ A := adjoint_smooth
  by_contra hn
  push Not at hn
  have hsign : ∀ g : G, 0 ≤ l (A g u) * l (A g v) := by
    intro g
    change 0 ≤ B w (A g u) * B w (A g v)
    have hb : B.IsSymm := hB.1
    have he : 0 ≤ B (A g u) w * B (A g v) w := hn g
    rw [hb.eq w (A g u), hb.eq w (A g v)]
    exact he
  let s : G → ℝ := fun g => l (A g u)
  let f : G → ℝ := fun g => l (A g v)
  have hsmooth (x : E) : MDiff (fun g : G => l (A g x)) := by
    have h₁ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun g : G => A g x) :=
      hAs.clm_apply contMDiff_const
    exact (l.toContinuousLinearMap.contMDiff.comp h₁).mdifferentiable (by simp)
  letI : Nontrivial E := ⟨⟨u, 0, hu⟩⟩
  letI : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact E G
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  let μ : MeasureTheory.Measure G := MeasureTheory.Measure.haar
  haveI : μ.IsHaarMeasure := inferInstanceAs ((MeasureTheory.Measure.haar : MeasureTheory.Measure G).IsHaarMeasure)
  haveI : μ.IsMulRightInvariant := finite_haar_right μ
  have hAd : MDiff A := hAs.mdifferentiable (by simp)
  have hspan := adjoint_orbit_spans μ A rfl hA₁ hAₘ hAd hs B hB.1 hB.2
  have habs : ∀ k : G, |l (A k v)| ≤ |l (A k (u + v))| := by
    intro k
    rw [map_add, map_add]
    rcases le_or_gt 0 (l (A k v)) with h | h
    · rcases h.eq_or_lt with he | hp
      · simp [← he]
      · have hs' : 0 ≤ l (A k u) := nonneg_of_mul_nonneg_left (hsign k) hp
        rw [abs_of_nonneg h, abs_of_nonneg (add_nonneg hs' h)]
        linarith
    · have hs' : l (A k u) ≤ 0 := nonpos_of_mul_nonneg_left (hsign k) h
      rw [abs_of_neg h, abs_of_nonpos (add_nonpos hs' h.le)]
      linarith
  have hwronskian (g : G) (z : TangentSpace 𝓘(ℝ, E) g) :
      s g * id (α := ℝ) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f g z) =
        f g * id (α := ℝ) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) s g z) := by
    let zE : E := z
    have hh := coefficient_wronskian μ A hAd hA₁ hAₘ B hB.1 hB.2 hspan
      l.toContinuousLinearMap (u + v) v habs g zE
    have hsum : (fun k : G => l.toContinuousLinearMap (A k (u + v))) = s + f := by
      funext k
      change l (A k (u + v)) = l (A k u) + l (A k v)
      rw [map_add, map_add]
    rw [hsum] at hh
    change l (A g (u + v)) * realDifferential (E := E) f g zE =
      f g * realDifferential (E := E) (s + f) g zE at hh
    rw [map_add, map_add] at hh
    change (s g + f g) * realDifferential (E := E) f g zE =
      f g * realDifferential (E := E) (s + f) g zE at hh
    have hda : realDifferential (E := E) (s + f) g = realDifferential (E := E) s g + realDifferential (E := E) f g :=
      mfderiv_add (hsmooth u g) (hsmooth v g)
    rw [hda] at hh
    have hh' : (s g + f g) * realDifferential (E := E) f g zE =
      f g * (realDifferential (E := E) s g zE + realDifferential (E := E) f g zE) := hh
    change s g * realDifferential (E := E) f g zE = f g * realDifferential (E := E) s g zE
    linear_combination hh'
  obtain ⟨g₀, hg₀⟩ := coefficient_nonzero_on_orbit A l hcov u (hspan u hu)
  obtain ⟨U, hU, hmem, hlocal⟩ := local_proportional_of_wronskian s f
    (hsmooth u) (hsmooth v) hwronskian g₀ hg₀
  let r := f g₀ / s g₀
  have heq : (v : E) = r • u :=
    proportional_of_local_coefficient_eq A hA₁ hAₘ l hcov hspan hU ⟨g₀, hmem⟩ u v r hlocal
  have hr₀ : 0 ≤ r := by
    have hs₀ : s g₀ ≠ 0 := hg₀
    have he : r = (s g₀ * f g₀) / (s g₀)^2 := by
      dsimp only [r]
      field_simp [hs₀] <;> ring
    rw [he]
    exact div_nonneg (hsign g₀) (sq_nonneg _)
  have hr : 0 < r := by
    rcases hr₀.eq_or_lt with he | hp
    · exact (hv (by simpa [← he] using heq)).elim
    · exact hp
  exact distinct_units_not_pos_smul B huv.1 huv.2.1 huv.2.2 hr heq
