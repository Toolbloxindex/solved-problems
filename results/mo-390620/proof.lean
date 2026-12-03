-- sprint: S70
-- model: gpt-6.2-astra
import OMAStatements.S_mo_390620
open OMA.S_mo_390620
open scoped Classical ComplexConjugate Topology
open Metric Set Filter
namespace OrbitGeometry
variable {k : ℕ} (α : ℝ) (c r : Fin k → ℝ)
noncomputable def vel (z : ℂ) : ℂ := (α : ℂ)*Complex.I*z +
  ∑ x ∈ poleLocations c r, (Complex.ofReal (totalResidue c r x))/(z-(x:ℂ))
noncomputable def slope (z : ℂ) : ℂ := (α : ℂ)*Complex.I +
  ∑ x ∈ poleLocations c r, -(Complex.ofReal (totalResidue c r x))/(z-(x:ℂ))^2

lemma dvel {z : ℂ} (hz : z ∈ regularPoints c r) :
    HasDerivAt (vel α c r) (slope α c r z) z := by
  have hh (x : ℝ) (hx : x ∈ poleLocations c r) : z-(x:ℂ) ≠ 0 := by
    intro he; exact hz ⟨x,hx,(sub_eq_zero.mp he).symm⟩
  apply HasDerivAt.add
  · simpa using (hasDerivAt_id z).const_mul ((α:ℂ)*Complex.I)
  · apply HasDerivAt.fun_sum
    intro x hx
    simpa using (hasDerivAt_const z (Complex.ofReal (totalResidue c r x))).fun_div ((hasDerivAt_id z).sub_const (x:ℂ)) (hh _ hx)

lemma acceleration {γ : ℝ → ℂ} (hg : IsEnclosingOrbit α c r γ) (t : ℝ) :
    deriv (deriv γ) t = slope α c r (γ t) * deriv γ t ∧ deriv γ t ≠ 0 := by
  have hv (s : ℝ) : HasDerivAt γ (vel α c r (γ s)) s := (hg.2.1 s).choose_spec
  have hfun : deriv γ = (vel α c r) ∘ γ := funext (fun s => (hv s).deriv)
  constructor
  · conv_lhs => rw [hfun]
    rw [(HasDerivAt.scomp t (dvel α c r (hg.2.1 t).choose) (hv t)).deriv]
    rw [(hv t).deriv]; simp [smul_eq_mul, mul_comm]
  · intro he
    have hz : vectorField α c r ⟨γ t,(hg.2.1 t).choose⟩ = 0 := (hv t).deriv.symm.trans he
    exact (hg.2.2.2 _ hz).1 ⟨t,rfl⟩

lemma turn_rate {γ : ℝ → ℂ} (hg : IsEnclosingOrbit α c r γ) (t : ℝ) :
    ((deriv (deriv γ) t)/(deriv γ t)).im = (slope α c r (γ t)).im := by
  obtain ⟨he,hne⟩ := acceleration α c r hg t
  rw [he,mul_div_cancel_right₀ _ hne]

noncomputable def invertedSlope (p u : ℂ) : ℂ := (α : ℂ)*Complex.I +
  ∑ x ∈ poleLocations c r, -(Complex.ofReal (totalResidue c r x))*u^2/(1+(p-(x:ℂ))*u)^2

lemma inverted_eq (p : ℂ) {u : ℂ} (hu : u ≠ 0) :
    invertedSlope α c r p u = slope α c r (p+u⁻¹) := by
  unfold invertedSlope slope
  congr 1; apply Finset.sum_congr rfl
  intro x hx
  have he : 1 + (p-(x:ℂ))*u = (p+u⁻¹-(x:ℂ))*u := by field_simp; ring
  rw [he,mul_pow]
  by_cases hd : p+u⁻¹-(x:ℂ) = 0
  · simp [hd]
  · field_simp

lemma inverted_holo (p u : ℂ) (h : u = 0 ∨ p+u⁻¹ ∈ regularPoints c r) :
    DifferentiableAt ℂ (invertedSlope α c r p) u := by
  apply DifferentiableAt.add (differentiableAt_const _)
  apply DifferentiableAt.fun_sum
  intro x hx
  have hn : 1+(p-(x:ℂ))*u ≠ 0 := by
    rcases h with rfl|hr
    · simp
    · intro he
      by_cases hu : u = 0
      · simp [hu] at he
      apply hr; refine ⟨x,hx,?_⟩
      field_simp; linear_combination -he
  apply DifferentiableAt.div
  · fun_prop
  · fun_prop
  · exact pow_ne_zero _ hn

lemma im_minimum {U : Set ℂ} (hU : Bornology.IsBounded U) {f : ℂ → ℂ}
    (hd : ∀ z ∈ closure U, DifferentiableAt ℂ f z)
    (hs : ∀ z ∈ frontier U, 0 ≤ (f z).im) {z : ℂ} (hz : z ∈ closure U) : 0 ≤ (f z).im := by
  let g (w : ℂ) := Complex.exp (f w * Complex.I)
  have he (w : ℂ) : ‖g w‖ ≤ 1 ↔ 0 ≤ (f w).im := by
    simp [g, Complex.norm_exp, Complex.mul_I_re]
  apply (he z).mp
  apply Complex.norm_le_of_forall_mem_frontier_norm_le hU _ (fun w hw => (he w).mpr (hs w hw)) hz
  apply DifferentiableOn.diffContOnCl
  intro w hw
  exact ((hd w hw).mul_const Complex.I).cexp.differentiableWithinAt
end OrbitGeometry
namespace OrbitGeometry
variable {k : ℕ} (α : ℝ) (c r : Fin k → ℝ)
/-- The imaginary part of the signed derivative on the exterior is bounded below by
its boundary values. Inverting around an interior point includes infinity in the domain. -/
lemma exterior_sign {K : Set ℂ} (hK : IsOpen K) (hb : Bornology.IsBounded K) {p : ℂ} (hp : p ∈ K)
    (hpoles : ∀ x ∈ poleLocations c r, (x:ℂ) ∈ K) (σ : ℝ)
    (hf : ∀ z ∈ frontier K, 0 ≤ σ * (slope α c r z).im)
    {z : ℂ} (hz : z ∉ K) : 0 ≤ σ * (slope α c r z).im := by
  classical
  let invp (u : ℂ) := p+u⁻¹
  let U := {u : ℂ | u=0 ∨ invp u ∉ K}
  have hi {u : ℂ} (hu : u ≠ 0) : ContinuousAt invp u := continuousAt_const.add (continuousAt_id.inv₀ hu)
  have hc : IsClosed U := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro u hu
    change ¬(u=0 ∨ invp u ∉ K) at hu
    push_neg at hu
    filter_upwards [isOpen_ne.mem_nhds hu.1, (hi hu.1) (hK.mem_nhds hu.2)] with w hw hw'
    exact fun h => h.elim hw (fun h => h hw')
  have dd (u : ℂ) : dist (invp u) p = ‖u‖⁻¹ := by simp [invp,dist_eq_norm]
  obtain ⟨r₀,hr₀,hball⟩ := Metric.isOpen_iff.mp hK p hp
  have hbounded : Bornology.IsBounded U := by
    apply (isBounded_closedBall (x := (0:ℂ)) (r := r₀⁻¹)).subset
    rintro u (rfl|hu)
    · simp [hr₀.le]
    · have hnot : invp u ∉ ball p r₀ := fun h => hu (hball h)
      rw [mem_ball] at hnot
      have h := le_of_not_gt hnot
      change r₀ ≤ dist (invp u) p at h
      rw [dd] at h
      rw [mem_closedBall, dist_zero_right]
      by_cases h0 : u = 0
      · simp [h0,hr₀.le]
      · exact (le_inv_comm₀ (norm_pos_iff.mpr h0) hr₀).mpr h
  obtain ⟨M,hM,hbig⟩ := hb.subset_ball_lt 0 p
  have h0 : (0 : ℂ) ∈ interior U := by
    apply mem_interior.mpr
    refine ⟨ball 0 M⁻¹,?_,isOpen_ball,mem_ball_self (inv_pos.mpr hM)⟩
    intro u hu
    by_cases h0 : u = 0
    · exact Or.inl h0
    refine Or.inr (fun h => ?_)
    have hd := hbig h
    rw [mem_ball,dd] at hd
    rw [mem_ball,dist_zero_right] at hu
    have := (lt_inv_comm₀ (norm_pos_iff.mpr h0) hM).mp hu
    linarith
  have hzU {u : ℂ} (hu : u ∈ frontier U) : u ≠ 0 ∧ invp u ∈ frontier K := by
    have hmem : u ∈ U := by simpa [hc.closure_eq] using hu.1
    have hn : u ≠ 0 := by rintro rfl; exact hu.2 h0
    have hnk := hmem.resolve_left hn
    refine ⟨hn, ?_, fun h => hnk (interior_subset h)⟩
    by_contra h
    apply hu.2
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [(hi hn) (isClosed_closure.isOpen_compl.mem_nhds h)] with t ht
    exact Or.inr fun ht' => ht (subset_closure ht')
  let f (u : ℂ) := (σ:ℂ) * invertedSlope α c r p u
  have hhol (u : ℂ) (hu : u ∈ closure U) : DifferentiableAt ℂ f u := by
    rw [hc.closure_eq] at hu
    apply DifferentiableAt.const_mul
    apply inverted_holo
    rcases hu with h|h
    · exact Or.inl h
    · right; rintro ⟨x,hx,he⟩; apply h; change p+u⁻¹ ∈ K; rw [← he]; exact hpoles x hx
  have hbnd (u : ℂ) (hu : u ∈ frontier U) : 0 ≤ (f u).im := by
    obtain ⟨hu',hz'⟩ := hzU hu
    simpa [f,inverted_eq α c r p hu',Complex.mul_im,invp] using hf (invp u) hz'
  have hzp : z-p ≠ 0 := by intro h; exact hz ((sub_eq_zero.mp h).symm ▸ hp)
  have he : invp (z-p)⁻¹ = z := by simp [invp]
  have hmem : (z-p)⁻¹ ∈ U := Or.inr (by rwa [he])
  have hresult := im_minimum hbounded hhol hbnd (subset_closure hmem)
  simpa [f,inverted_eq α c r p (inv_ne_zero hzp),inv_inv,Complex.mul_im,add_sub_cancel] using hresult
end OrbitGeometry
namespace OrbitGeometry
lemma region_open {γ : ℝ → ℂ} (hc : IsClosed (range γ)) : IsOpen (enclosedRegion γ) := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  refine ⟨connectedComponentIn (range γ)ᶜ x, ?_, hc.isOpen_compl.connectedComponentIn,
    mem_connectedComponentIn hx.1⟩
  intro y hy
  exact ⟨connectedComponentIn_subset _ _ hy, (connectedComponentIn_eq hy) ▸ hx.2⟩

lemma region_frontier {γ : ℝ → ℂ} (hc : IsClosed (range γ)) :
    frontier (enclosedRegion γ) ⊆ range γ := by
  intro z hz
  by_contra hn
  have ho : IsOpen (connectedComponentIn (range γ)ᶜ z) := hc.isOpen_compl.connectedComponentIn
  obtain ⟨w,hwc,hwr⟩ := mem_closure_iff.mp hz.1 _ ho (mem_connectedComponentIn hn)
  have he := connectedComponentIn_eq hwc
  have hzr : z ∈ enclosedRegion γ := ⟨hn, he.symm ▸ hwr.2⟩
  exact hz.2 ((region_open hc).interior_eq.symm ▸ hzr)

lemma region_radius {γ : ℝ → ℂ} {R : ℝ} (hR : 0 < R) (hb : ∀ t, ‖γ t‖ ≤ R) :
    ∀ z ∈ enclosedRegion γ, ‖z‖ < R := by
  intro z hz
  by_contra! h
  have zp : 0 < ‖z‖ := hR.trans_le h
  let ray := (fun t : ℝ => t • z) '' Ici 1
  have hsub : ray ⊆ (range γ)ᶜ := by
    rintro y ⟨t,ht,rfl⟩ ⟨s,hs⟩
    rcases (show 1 ≤ t from ht).eq_or_lt with he|hlt
    · subst t; apply hz.1; exact ⟨s,by simpa using hs⟩
    have hh := hb s
    rw [hs, norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith)] at hh
    nlinarith
  have hray : IsPreconnected ray := isPreconnected_Ici.image _ (continuous_id.smul continuous_const).continuousOn
  have h0 : z ∈ ray := ⟨1,(show (1:ℝ) ≤ 1 from le_rfl),one_smul _ _⟩
  have hconn := hray.subset_connectedComponentIn h0 hsub
  obtain ⟨B,hB⟩ := (hz.2.subset hconn).subset_ball (0:ℂ)
  let t := max 1 (B/‖z‖+1)
  have ht := le_max_left 1 (B/‖z‖+1)
  have he := hB (show t • z ∈ ray from ⟨t,ht,rfl⟩)
  rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by dsimp [t]; linarith)] at he
  have htl : B/‖z‖ < t := by dsimp [t]; linarith [le_max_right 1 (B/‖z‖+1)]
  exact (not_lt_of_ge ((div_lt_iff₀ zp).mp htl).le) he

lemma orbit_compact {k : ℕ} {α : ℝ} {c r : Fin k → ℝ} {γ : ℝ → ℂ} (h : IsEnclosingOrbit α c r γ) :
    IsCompact (range γ) := by
  obtain ⟨T,hT,hp,_⟩ := h.1
  exact hp.compact_of_continuous hT.ne' (continuous_iff_continuousAt.mpr fun t => (h.2.1 t).choose_spec.continuousAt)

lemma outer_outside {k : ℕ} {α : ℝ} {c r : Fin k → ℝ} {γ η : ℝ → ℂ}
    (hg : IsEnclosingOrbit α c r γ) (hn : range η ⊆ enclosedRegion γ) :
    range γ ⊆ (enclosedRegion η)ᶜ := by
  obtain ⟨p,hp,hmax⟩ := (orbit_compact hg).exists_isMaxOn (range_nonempty γ) continuous_norm.continuousOn
  have hR : 0 < ‖p‖ := by
    by_contra! he
    have hz : γ = (fun _ => 0) := funext (fun t => norm_le_zero_iff.mp ((hmax (mem_range_self t)).trans he))
    have hne := (acceleration α c r hg 0).2
    simpa [hz] using hne
  have hout := region_radius hR (fun t => hmax (mem_range_self t))
  have hin := region_radius (γ := η) hR (fun t => (hout _ (hn (mem_range_self t))).le)
  have hpn : p ∉ enclosedRegion η := fun hh => lt_irrefl _ (hin _ hh)
  have hdis : range γ ⊆ (range η)ᶜ := fun x hx hx' => (hn hx').1 hx
  have hcon : IsPreconnected (range γ) :=
    isPreconnected_range (continuous_iff_continuousAt.mpr fun t => (hg.2.1 t).choose_spec.continuousAt)
  intro x hx hx'
  have he := connectedComponentIn_eq (hcon.subset_connectedComponentIn hx hdis hp)
  exact hpn ⟨hdis hp,he ▸ hx'.2⟩
end OrbitGeometry
namespace OrbitGeometry
noncomputable def turn (γ : ℝ → ℂ) (t : ℝ) : ℝ :=
  (deriv (deriv γ) t / deriv γ t).im

lemma no_reversal {k : ℕ} {α : ℝ} {c r : Fin k → ℝ} {γ η : ℝ → ℂ}
    (hg : IsEnclosingOrbit α c r γ) (hi : IsEnclosingOrbit α c r η)
    (hn : range η ⊆ enclosedRegion γ)
    (hinner : ∃ p ∈ enclosedRegion η, ∃ σ : ℝ, σ ≠ 0 ∧ ∀ t, 0 ≤ σ * turn η t)
    (houter : (∃ σ : ℝ, σ ≠ 0 ∧ ∀ t, 0 ≤ σ * turn γ t) → Convex ℝ (enclosedRegion γ)) :
    Convex ℝ (enclosedRegion γ) := by
  obtain ⟨p,hp,σ,hs,hh⟩ := hinner
  have hc := (orbit_compact hi).isClosed
  have hb : Bornology.IsBounded (enclosedRegion η) := by
    obtain ⟨R,hR,hr⟩ := (orbit_compact hi).isBounded.subset_ball_lt 0 0
    apply (Metric.isBounded_ball (x := (0:ℂ)) (r := R)).subset
    intro z hz
    rw [mem_ball,dist_zero_right]
    apply region_radius hR _ _ hz
    exact fun t => (show ‖η t‖ < R by simpa [mem_ball] using hr (mem_range_self t)).le
  have hpoles (x : ℝ) (hx : x ∈ poleLocations c r) : (x:ℂ) ∈ enclosedRegion η :=
    hi.2.2.1 _ (fun h => h ⟨x,hx,rfl⟩)
  have hf : ∀ z ∈ frontier (enclosedRegion η), 0 ≤ σ * (slope α c r z).im := by
    intro z hz
    obtain ⟨t,rfl⟩ := region_frontier hc hz
    simpa [turn,turn_rate α c r hi] using hh t
  apply houter
  refine ⟨σ,hs,fun t => ?_⟩
  rw [turn,turn_rate α c r hg]
  exact exterior_sign α c r (region_open hc) hb hp hpoles σ hf (outer_outside hg hn (mem_range_self t))
end OrbitGeometry

namespace OrbitGeometry
lemma no_circle_real (f : Circle → ℝ) (hc : Continuous f) (hi : Function.Injective f) : False := by
  let g (x : Circle) := f x - f (-x)
  have hg : Continuous g := hc.sub (hc.comp continuous_neg)
  have hne (x : Circle) : g x ≠ 0 := fun h => (Circle.neg_ne_self x) ((hi (sub_eq_zero.mp h)).symm)
  have he (x : Circle) : g (-x) = -g x := by simp [g]
  have hassist (x : Circle) (hx : g x ≤ 0) : False := by
    obtain ⟨y,hy⟩ := (isPreconnected_range hg).Icc_subset (mem_range_self x) (mem_range_self (-x))
      (show (0:ℝ) ∈ Icc (g x) (g (-x)) from ⟨hx,by rw [he]; linarith⟩)
    exact hne _ hy
  by_cases h : g 1 ≤ 0
  · exact hassist _ h
  · apply hassist (-1); rw [he]; linarith

lemma circle_onto (f : Circle → Circle) (hc : Continuous f) (hi : Function.Injective f) :
    Function.Surjective f := by
  intro w
  by_contra miss
  let g (z : Circle) := f z * (-w)⁻¹
  have hg : Continuous g := hc.mul continuous_const
  have hi' : Function.Injective g := fun a b e => hi (mul_right_cancel e)
  have hne (z : Circle) : g z ≠ -1 := by
    intro he
    apply miss
    refine ⟨z, ?_⟩
    change f z * (-w)⁻¹ = -1 at he
    have e := congrArg (· * (-w)) he
    simpa [mul_assoc] using e
  apply no_circle_real (fun z => (g z : ℂ).arg) _ (Circle.injective_arg.comp hi')
  apply continuous_iff_continuousAt.mpr
  intro z
  apply Complex.continuousAt_arg _ |>.comp ((continuous_subtype_val.comp hg).continuousAt)
  apply Complex.mem_slitPlane_iff_arg.mpr
  refine ⟨fun h => hne z (Circle.injective_arg ?_), (g z).coe_ne_zero⟩
  change (g z : ℂ).arg = Real.pi at h
  simpa using h

lemma trace_circle {γ : ℝ → ℂ} {T : ℝ} (hT : 0 < T) (hp : Function.Periodic γ T)
    (hi : InjOn γ (Ico 0 T)) (hc : Continuous γ) : Nonempty (Circle ≃ₜ range γ) := by
  letI : Fact (0 < T) := ⟨hT⟩
  let q := AddCircle.liftIco T 0 γ
  have hq : Continuous q := AddCircle.liftIco_zero_continuous (by simpa using (hp 0).symm)
    hc.continuousOn
  have hqi : Function.Injective q := by
    intro a b hab
    apply (AddCircle.equivIco T 0).injective
    apply Subtype.ext
    apply hi (by simpa using ((AddCircle.equivIco T 0) a).property)
      (by simpa using ((AddCircle.equivIco T 0) b).property) hab
  have eq : range q = range γ := by
    apply Subset.antisymm
    · rintro _ ⟨a,rfl⟩
      exact mem_range_self ((AddCircle.equivIco T 0 a).val)
    · rintro _ ⟨a,rfl⟩
      obtain ⟨x,hx,hγ⟩ : ∃ x ∈ Ico 0 T, γ x = γ a := by
        obtain ⟨x,hx,h⟩ := hp.exists_mem_Ico hT a 0
        exact ⟨x,by simpa using hx,h.symm⟩
      exact ⟨(x : AddCircle T),(AddCircle.liftIco_zero_coe_apply hx).trans hγ⟩
  exact ⟨((AddCircle.homeomorphCircle hT.ne').symm.trans
    ((hq.isClosedEmbedding hqi).isEmbedding.toHomeomorph)).trans (Homeomorph.setCongr eq)⟩

lemma region_inhabited {k : ℕ} {α : ℝ} {c r : Fin k → ℝ} {γ : ℝ → ℂ}
    (h : IsEnclosingOrbit α c r γ) : (enclosedRegion γ).Nonempty := by
  rcases (poleLocations c r).eq_empty_or_nonempty with he|⟨x,hx⟩
  · have hreg : (0 : ℂ) ∈ regularPoints c r := by simp [regularPoints,he]
    exact ⟨0,h.2.2.2 ⟨0,hreg⟩ (by simp [vectorField,he])⟩
  · exact ⟨(x:ℂ), h.2.2.1 _ (fun h => h ⟨x,hx,rfl⟩)⟩

lemma region_bounded {k : ℕ} {α : ℝ} {c r : Fin k → ℝ} {γ : ℝ → ℂ}
    (h : IsEnclosingOrbit α c r γ) : Bornology.IsBounded (enclosedRegion γ) := by
  obtain ⟨R,hR,hr⟩ := (orbit_compact h).isBounded.subset_ball_lt 0 0
  apply (Metric.isBounded_ball (x := (0:ℂ)) (r := R)).subset
  intro z hz
  rw [mem_ball,dist_zero_right]
  apply region_radius hR _ _ hz
  exact fun t => (show ‖γ t‖ < R by simpa [mem_ball] using hr (mem_range_self t)).le

lemma convex_trace {k : ℕ} {α : ℝ} {c r : Fin k → ℝ} {γ : ℝ → ℂ}
    (h : IsEnclosingOrbit α c r γ) (hconv : Convex ℝ (enclosedRegion γ)) :
    range γ = frontier (enclosedRegion γ) := by
  let U := enclosedRegion γ
  have hu := region_open (orbit_compact h).isClosed
  have hne : (interior U).Nonempty := hu.interior_eq.symm ▸ region_inhabited h
  obtain ⟨e,_,_,hef⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hne (region_bounded h)
  let a : frontier U ≃ₜ Circle := (e.image _).trans (Homeomorph.setCongr hef)
  obtain ⟨T,hT,hp,hi⟩ := h.1
  obtain ⟨b⟩ := trace_circle hT hp hi (continuous_iff_continuousAt.mpr fun t => (h.2.1 t).choose_spec.continuousAt)
  let j : frontier U → range γ := Set.inclusion (region_frontier (orbit_compact h).isClosed)
  have hs := circle_onto (b.symm ∘ j ∘ a.symm)
    (b.symm.continuous.comp ((continuous_inclusion _).comp a.symm.continuous))
    (b.symm.injective.comp ((Set.inclusion_injective _).comp a.symm.injective))
  apply Subset.antisymm _ (region_frontier (orbit_compact h).isClosed)
  intro x hx
  obtain ⟨y,hy⟩ := hs (b.symm ⟨x,hx⟩)
  have eq := congrArg Subtype.val (b.symm.injective hy)
  change ↑(a.symm y) = x at eq
  rw [← eq]
  exact (a.symm y).property
end OrbitGeometry
namespace OrbitGeometry
lemma second_nonpos {f : ℝ → ℝ} {a : ℝ} (hc : ContinuousAt f a)
    (h : IsLocalMax f a) : deriv (deriv f) a ≤ 0 := by
  by_contra! hpos
  have hm := isLocalMin_of_deriv_deriv_pos hpos h.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 a] (fun _ => f a) := by
    filter_upwards [h,hm] with x hx hx'
    exact le_antisymm hx hx'
  have := he.deriv.deriv_eq
  simp at this
  linarith

lemma normal_eval (F : ℂ →L[ℝ] ℝ) {v : ℂ} (hv : v ≠ 0) (hF : F v = 0) (w : ℂ) :
    F w = (w / v).im * F (Complex.I * v) := by
  have he : (w / v).re • v + (w / v).im • (Complex.I * v) = w := by
    simp only [Complex.real_smul]
    calc
      _ = ((w/v).re + (w/v).im * Complex.I : ℂ) * v := by ring
      _ = w := by rw [Complex.re_add_im, div_mul_cancel₀ _ hv]
  conv_lhs => rw [← he]
  rw [map_add, F.map_smul, F.map_smul, hF]; simp

lemma convex_turn {k : ℕ} {α : ℝ} {c r : Fin k → ℝ} {γ : ℝ → ℂ}
    (h : IsEnclosingOrbit α c r γ) (hconv : Convex ℝ (enclosedRegion γ)) :
    ∃ p ∈ enclosedRegion γ, ∃ σ : ℝ, σ ≠ 0 ∧ ∀ t, 0 ≤ σ * turn γ t := by
  let U := enclosedRegion γ
  have hfr := convex_trace h hconv
  obtain ⟨p,hp⟩ := region_inhabited h
  have hv (t : ℝ) : HasDerivAt γ (vel α c r (γ t)) t := (h.2.1 t).choose_spec
  have hvg : deriv γ = (vel α c r) ∘ γ := funext (fun t => (hv t).deriv)
  have hv₂ (t : ℝ) : DifferentiableAt ℝ (deriv γ) t := by
    rw [hvg]
    exact ((dvel α c r (h.2.1 t).choose).scomp t (hv t)).differentiableAt
  have vne (t : ℝ) := (acceleration α c r h t).2
  let g (t : ℝ) := ((p - γ t) / deriv γ t).im
  have hg : Continuous g := Complex.continuous_im.comp
    ((continuous_const.sub (continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt)).div
      (continuous_iff_continuousAt.mpr fun t => (hv₂ t).continuousAt) vne)
  have eqpoint (t : ℝ) : g t ≠ 0 ∧ 0 ≤ g t * turn γ t := by
    have ht : γ t ∉ U := fun ht => ht.1 (mem_range_self t)
    obtain ⟨F,hF⟩ := geometric_hahn_banach_open_point hconv (region_open (orbit_compact h).isClosed) ht
    have hle : closure U ⊆ {x | F x ≤ F (γ t)} := closure_minimal
      (fun x hx => (hF x hx).le) (isClosed_le F.continuous continuous_const)
    let f := F ∘ γ
    have hm : IsLocalMax f t := Eventually.of_forall (fun s =>
      hle ((hfr ▸ mem_range_self (f := γ) s : γ s ∈ frontier U).1))
    have h₁ (s : ℝ) : HasDerivAt f (F (deriv γ s)) s :=
      F.hasFDerivAt.comp_hasDerivAt s (hv s).differentiableAt.hasDerivAt
    have h₂ : deriv (deriv f) t = F (deriv (deriv γ) t) := by
      have eq : deriv f = F ∘ deriv γ := funext (fun s => (h₁ s).deriv)
      rw [eq]
      exact (F.hasFDerivAt.comp_hasDerivAt t (hv₂ t).hasDerivAt).deriv
    have htan : F (deriv γ t) = 0 := (h₁ t).deriv.symm.trans hm.deriv_eq_zero
    have hrad : g t * F (Complex.I * deriv γ t) < 0 := by
      rw [← normal_eval F (vne t) htan (p - γ t), map_sub]
      exact sub_neg.mpr (hF p hp)
    have hacc : turn γ t * F (Complex.I * deriv γ t) ≤ 0 := by
      rw [turn, ← normal_eval F (vne t) htan _, ← h₂]
      exact second_nonpos (h₁ t).continuousAt hm
    rcases mul_neg_iff.mp hrad with ⟨ga,fa⟩|⟨ga,fa⟩
    · exact ⟨ga.ne',mul_nonneg ga.le (nonneg_of_mul_nonpos_left hacc fa)⟩
    · exact ⟨ga.ne,mul_nonneg_of_nonpos_of_nonpos ga.le (nonpos_of_mul_nonpos_left hacc fa)⟩
  have same (a b : ℝ) (ha : g a ≤ 0) (hb : 0 ≤ g b) : False := by
    obtain ⟨x,hx⟩ := (isPreconnected_range hg).Icc_subset (mem_range_self a) (mem_range_self b)
      (show (0:ℝ) ∈ Icc (g a) (g b) from ⟨ha,hb⟩)
    exact (eqpoint x).1 hx
  rcases lt_or_gt_of_ne (eqpoint 0).1 with hn|hp'
  · refine ⟨p,hp,-1,by norm_num,fun t => ?_⟩
    have ht : g t < 0 := lt_of_not_ge (same 0 t hn.le)
    have ht' := nonpos_of_mul_nonneg_right (eqpoint t).2 ht
    linarith
  · refine ⟨p,hp,1,one_ne_zero,fun t => ?_⟩
    have ht : 0 < g t := lt_of_not_ge (fun hh => same t 0 hh hp'.le)
    simpa using nonneg_of_mul_nonneg_right (eqpoint t).2 ht
end OrbitGeometry
namespace OrbitGeometry
open scoped unitInterval
open MeasureTheory
noncomputable def avgV (γ : ℝ → ℂ) (t h : ℝ) : ℂ := ∫ x in (0:ℝ)..1, deriv γ (t + x*h)
lemma avgV_cont {γ : ℝ → ℂ} (hd : Continuous (deriv γ)) :
    Continuous (fun p : ℝ × ℝ => avgV γ p.1 p.2) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact hd.comp (by fun_prop : Continuous (fun p : (ℝ × ℝ) × ℝ => p.1.1 + p.2*p.1.2))

lemma avgV_ftc {γ : ℝ → ℂ} (hd : Continuous (deriv γ)) (hf : Differentiable ℝ γ) (t h : ℝ) :
    h • avgV γ t h = γ (t+h) - γ t := by
  have H (x : ℝ) : HasDerivAt (fun x => γ (t+x*h)) (h • deriv γ (t+x*h)) x := by
    simpa [Function.comp_def] using! ((hf _).hasDerivAt.scomp x (((hasDerivAt_id x).mul_const h).const_add t))
  have hc : Continuous (fun x => h • deriv γ (t+x*h)) :=
    (continuous_const_smul h : Continuous (fun v : ℂ => h • v)).comp (hd.comp (by fun_prop))
  simpa [avgV,intervalIntegral.integral_smul] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun x _ => H x) (hc.intervalIntegrable _ _))

noncomputable def chord (γ : ℝ → ℂ) (T t : ℝ) (s : I) : ℂ :=
  (1-(s:ℝ)) • avgV γ t (T*s) - (s:ℝ) • avgV γ t (T*(s-1))

@[simp] lemma chord_zero (γ : ℝ → ℂ) (T t : ℝ) : chord γ T t 0 = deriv γ t := by simp [chord,avgV]
@[simp] lemma chord_one (γ : ℝ → ℂ) (T t : ℝ) : chord γ T t 1 = -deriv γ t := by simp [chord,avgV]

lemma chord_cont {γ : ℝ → ℂ} (hd : Continuous (deriv γ)) (T : ℝ) :
    Continuous (fun p : ℝ × I => chord γ T p.1 p.2) := by
  have hs : Continuous (fun p : ℝ × I => (p.2:ℝ)) := continuous_subtype_val.comp continuous_snd
  exact ((continuous_const.sub hs).smul ((avgV_cont hd).comp
    (continuous_fst.prodMk (continuous_const.mul hs)))).sub
    (hs.smul ((avgV_cont hd).comp (continuous_fst.prodMk (continuous_const.mul (hs.sub continuous_const)))))

lemma chord_dir {γ : ℝ → ℂ} (hd : Continuous (deriv γ)) (hf : Differentiable ℝ γ)
    {T : ℝ} (hT : 0 < T) (hp : Function.Periodic γ T) (t : ℝ) {s : I}
    (hs : 0 < (s:ℝ)) (hs' : (s:ℝ) < 1) :
    ∃ a : ℝ, 0 < a ∧ chord γ T t s = a • (γ (t+T*s) - γ t) := by
  let a := T*(s:ℝ)
  let b := T*((s:ℝ)-1)
  have ha : 0 < a := mul_pos hT hs
  have hb : b < 0 := mul_neg_of_pos_of_neg hT (sub_neg.mpr hs')
  have hp' : γ (t+b) = γ (t+a) := by
    rw [← hp (t+b)]
    congr 1; dsimp [a,b]; ring
  have he (h : ℝ) (hh : h ≠ 0) : avgV γ t h = h⁻¹ • (γ (t+h) - γ t) := by
    rw [← avgV_ftc hd hf,smul_smul,inv_mul_cancel₀ hh,one_smul]
  refine ⟨(1-(s:ℝ))*a⁻¹-(s:ℝ)*b⁻¹, sub_pos.mpr ((mul_neg_of_pos_of_neg hs (inv_lt_zero.mpr hb)).trans (mul_pos (sub_pos.mpr hs') (inv_pos.mpr ha))), ?_⟩
  change (1-(s:ℝ)) • avgV γ t a - (s:ℝ) • avgV γ t b = _
  rw [he a ha.ne',he b hb.ne,hp',smul_smul,smul_smul,sub_smul]

lemma no_repetition {γ : ℝ → ℂ} {T : ℝ} (hT : 0 < T) (hp : Function.Periodic γ T)
    (hi : InjOn γ (Ico 0 T)) (t : ℝ) {u : ℝ} (hu : 0 < u) (hu' : u < T) :
    γ (t+u) ≠ γ t := by
  let a := toIcoMod hT 0 t
  have ha : a ∈ Ico 0 T := by simpa [a] using toIcoMod_mem_Ico hT 0 t
  have ht : γ t = γ a := by
    change γ t = γ (t - _ • T)
    exact (hp.sub_zsmul_eq _).symm
  have htu : γ (t+u) = γ (a+u) := by
    change γ (t+u) = γ ((t - _ • T)+u)
    rw [show t - toIcoDiv hT 0 t • T + u = (t+u) - toIcoDiv hT 0 t • T by ring, hp.sub_zsmul_eq]
  rw [ht,htu]
  intro eq
  by_cases h : a+u < T
  · have := hi (show a+u ∈ Ico 0 T from ⟨by linarith [ha.1],h⟩) ha eq
    linarith
  · have eq' : γ (a+u-T) = γ a := (hp.sub_eq _).trans eq
    have := hi (show a+u-T ∈ Ico 0 T from ⟨by linarith,by linarith [ha.2]⟩) ha eq'
    linarith

noncomputable def dir (v : ℂ) (hv : v ≠ 0) : Circle :=
  ⟨‖v‖⁻¹ • v,mem_sphere_zero_iff_norm.mpr (by rw [norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)])⟩

lemma dir_smul {v : ℂ} {a : ℝ} (ha : 0 < a) (hv : v ≠ 0) :
    dir (a • v) (smul_ne_zero ha.ne' hv) = dir v hv := by
  apply Subtype.ext
  change ‖a • v‖⁻¹ • a • v = _
  rw [norm_smul,Real.norm_of_nonneg ha.le,mul_inv_rev,smul_smul,mul_assoc,inv_mul_cancel₀ ha.ne',mul_one]
  rfl

lemma dir_neg {v : ℂ} (hv : v ≠ 0) : dir (-v) (neg_ne_zero.mpr hv) = -dir v hv := by
  apply Subtype.ext
  rw [Circle.coe_neg]
  change ‖-v‖⁻¹ • (-v) = -(‖v‖⁻¹ • v)
  rw [norm_neg,smul_neg]

lemma dir_cont {X : Type*} [TopologicalSpace X] {f : X → ℂ} (hc : Continuous f)
    (hn : ∀ x, f x ≠ 0) : Continuous (fun x => dir (f x) (hn x)) :=
  ((hc.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hn x))).smul hc).subtype_mk _

end OrbitGeometry
namespace OrbitGeometry
open scoped unitInterval
lemma const_exp_difference {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) (p : X)
    (he : ∀ x, Circle.exp (f x - g x) = Circle.exp (f p - g p)) (x : X) :
    f x - g x = f p - g p := by
  exact congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq (hf.sub hg)
    (continuous_const (y := f p - g p)) (funext he) p rfl) x

lemma turning_bound {γ : ℝ → ℂ} {T : ℝ} (hT : 0 < T) (hp : Function.Periodic γ T)
    (hi : InjOn γ (Ico 0 T)) (hd : Continuous (deriv γ)) (hf : Differentiable ℝ γ)
    (hn : ∀ t, deriv γ t ≠ 0) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ (∀ t, Circle.exp (θ t) = dir _ (hn t)) ∧
      ∀ t, |θ (t+T) - θ t| ≤ 2*Real.pi := by
  have hc := chord_cont hd T
  have hper (t : ℝ) : deriv γ (t+T) = deriv γ t := by
    have H := (hf (t+T)).hasDerivAt.scomp t ((hasDerivAt_id t).add_const T)
    have ee : γ ∘ (fun x => x+T) = γ := funext hp
    simpa [Function.comp_def] using (show deriv (γ ∘ (fun x => x+T)) t = deriv γ (t+T) from by simpa using H.deriv).symm.trans (congrArg (fun f => deriv f t) ee)
  have he (t : ℝ) (s : I) (hs : 0 < (s:ℝ)) (hs' : (s:ℝ) < 1) : γ (t+T*s) - γ t ≠ 0 :=
    sub_ne_zero.mpr (no_repetition hT hp hi t (mul_pos hT hs) (by nlinarith))
  have hcn (t : ℝ) (s : I) : chord γ T t s ≠ 0 := by
    rcases eq_or_lt_of_le s.property.1 with h|hs
    · have eq : s = 0 := Subtype.ext h.symm; simpa [eq] using hn t
    rcases eq_or_lt_of_le s.property.2 with h|hs'
    · have eq : s = 1 := Subtype.ext h; simpa [eq] using hn t
    obtain ⟨a,ha,eq⟩ := chord_dir hd hf hT hp t hs hs'
    rw [eq]; exact smul_ne_zero ha.ne' (he _ _ hs hs')
  let Q : C(ℝ × I,Circle) := ⟨fun p => dir _ (hcn p.1 p.2),dir_cont hc _⟩
  have qi (t : ℝ) (s : I) (hs : 0 < (s:ℝ)) (hs' : (s:ℝ) < 1) :
      Q (t,s) = dir _ (he t s hs hs') := by
    obtain ⟨a,ha,eq⟩ := chord_dir hd hf hT hp t hs hs'
    change dir _ (hcn t s) = _
    simp only [eq]; exact dir_smul ha (he t s hs hs')
  have qz (t : ℝ) : Q (t,0) = dir _ (hn t) := by change dir _ (hcn t 0) = _; simp only [chord_zero]
  have qo (t : ℝ) : Q (t,1) = -dir _ (hn t) := by change dir _ (hcn t 1) = _; simp only [chord_one]; exact dir_neg (hn t)
  let flip (p : ℝ × I) : ℝ × I := (p.1+T*(p.2:ℝ),unitInterval.symm p.2)
  have hflip : Continuous flip := (continuous_fst.add (continuous_const.mul
    (continuous_subtype_val.comp continuous_snd))).prodMk (unitInterval.continuous_symm.comp continuous_snd)
  have hsflip (x : ℝ × I) : Q (flip x) = -Q x := by
    obtain ⟨t,s⟩ := x
    rcases eq_or_lt_of_le s.property.1 with h|hs
    · have eq : s = 0 := Subtype.ext h.symm
      simp [flip,eq,qz,qo]
    rcases eq_or_lt_of_le s.property.2 with h|hs'
    · have eq : s = 1 := Subtype.ext h
      simp [flip,eq,qz,qo,hper]
    have h₁ : 0 < (unitInterval.symm s : ℝ) := sub_pos.mpr hs'
    have h₂ : (unitInterval.symm s : ℝ) < 1 := by rw [unitInterval.coe_symm_eq]; linarith
    change Q (t+T*s,unitInterval.symm s) = -Q (t,s)
    rw [qi _ _ h₁ h₂, qi _ _ hs hs', ← dir_neg]
    congr 1
    rw [unitInterval.coe_symm_eq,show t+T*(s:ℝ)+T*(1-s) = t+T by ring,hp,neg_sub]
  let : ContractibleSpace I := (convex_Icc (0:ℝ) 1).contractibleSpace (nonempty_Icc.mpr zero_le_one)
  let : LocallyPathConnectedSpace I := (convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  obtain ⟨L,⟨_,hL⟩,_⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts Q (0,0)
    ((Q (0,0):ℂ).arg) (Circle.exp_arg _)
  have lift (x : ℝ × I) : Circle.exp (L x) = Q x := congrFun hL x
  let d := L (flip (0,0)) - L (0,0)
  have hd' (x : ℝ × I) : L (flip x) - L x = d := by
    apply const_exp_difference (L.continuous.comp hflip) L.continuous (0,0) _ x
    intro y
    simp only [Function.comp_apply,Circle.exp_sub,lift,hsflip]
    apply Subtype.ext
    simp [Circle.coe_div,Circle.coe_neg]
  have shift (t : ℝ) : L (t+T,0) - L (t,0) = 2*d := by
    have e₁ := hd' (t,0); have e₂ := hd' (t,1)
    simp [flip] at e₁ e₂
    linarith
  obtain ⟨w,⟨t,ht⟩,hm⟩ := (hp.compact_of_continuous hT.ne' hf.continuous).exists_isMaxOn
    (range_nonempty γ) Complex.continuous_re.continuousOn
  have maxRe (u : ℝ) : (γ u).re ≤ (γ t).re := ht ▸ hm (mem_range_self u)
  have left (s : I) : (Q (t,s):ℂ).re ≤ 0 := by
    have cl : IsClosed {s : I | (Q (t,s):ℂ).re ≤ 0} := isClosed_le
      (Complex.continuous_re.comp (continuous_subtype_val.comp (Q.continuous.comp
        (continuous_const.prodMk continuous_id)))) continuous_const
    apply cl.closure_subset_iff.mpr _ (show s ∈ closure (Ioo (0:I) 1) by
      rw [closure_Ioo zero_ne_one]; exact ⟨bot_le,le_top⟩)
    intro u hu
    change (Q (t,u):ℂ).re ≤ 0
    rw [qi _ _ hu.1 hu.2]
    change (‖γ (t+T*u)-γ t‖⁻¹ • (γ (t+T*u)-γ t)).re ≤ 0
    simp only [Complex.real_smul,Complex.re_ofReal_mul,Complex.sub_re]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) (sub_nonpos.mpr (maxRe _))
  let Z (s : I) := -Q (t,s)
  have right (s : I) : 0 ≤ (Z s : ℂ).re := by simpa [Z] using left s
  have hs (s : I) : (Z s : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_contra! h
    exact (Z s).coe_ne_zero (Complex.ext (le_antisymm h.1 (right s)) h.2)
  let arg (s : I) := (Z s : ℂ).arg
  have hZ : Continuous Z := (Q.continuous.comp (continuous_const.prodMk continuous_id)).neg
  have hZc : Continuous (fun x => (Z x : ℂ)) := continuous_subtype_val.comp hZ
  have ha : Continuous arg := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact ContinuousAt.comp_of_eq (Complex.continuousAt_arg (hs x)) hZc.continuousAt rfl
  have e := const_exp_difference (L.continuous.comp (continuous_const.prodMk continuous_id :
    Continuous (fun s : I => (t,s)))) ha 0 (fun s => by
      change Circle.exp (L (t,s) - arg s) = Circle.exp (L (t,0) - arg 0)
      rw [Circle.exp_sub,Circle.exp_sub,lift,lift,show Circle.exp (arg s) = Z s from Circle.exp_arg _,
        show Circle.exp (arg 0) = Z 0 from Circle.exp_arg _]
      apply Subtype.ext
      simp [Z,Circle.coe_div,Circle.coe_neg]) 1
  have e' := hd' (t,0)
  simp [flip] at e'
  change L (t,1) - arg 1 = L (t,0) - arg 0 at e
  have harg (s : I) : |arg s| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr (right s)
  have bound : |d| ≤ Real.pi := by
    rw [show d = arg 1 - arg 0 by linarith]
    exact (abs_sub _ _).trans (by linarith [harg 1,harg 0])
  refine ⟨fun t => L (t,0),L.continuous.comp (continuous_id.prodMk continuous_const),
    fun t => (lift _).trans (qz t),fun t => ?_⟩
  rw [shift,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  linarith
end OrbitGeometry
namespace OrbitGeometry
lemma dir_div_coe {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ((dir a ha / dir b hb : Circle) : ℂ) = (‖a‖⁻¹ / ‖b‖⁻¹ : ℝ) * (a / b) := by
  rw [Circle.coe_div]
  change ((‖a‖⁻¹ : ℝ) • a) / ((‖b‖⁻¹ : ℝ) • b) = _
  rw [Complex.real_smul,Complex.real_smul, Complex.ofReal_div, mul_div_mul_comm]

lemma angle_deriv {v : ℝ → ℂ} (hd : Differentiable ℝ v) (hn : ∀ t, v t ≠ 0)
    {θ : ℝ → ℝ} (hc : Continuous θ) (he : ∀ t, Circle.exp (θ t) = dir _ (hn t))
    (t : ℝ) : HasDerivAt θ (deriv v t / v t).im t := by
  have hh (s : ℝ) : ((Circle.exp (θ s - θ t) : Circle):ℂ) =
      (‖v s‖⁻¹/‖v t‖⁻¹ : ℝ) * (v s / v t) := by
    rw [Circle.exp_sub,he,he,dir_div_coe]
  have hev : ∀ᶠ s in 𝓝 t, θ s - θ t ∈ Ioc (-Real.pi) Real.pi := by
    apply (hc.continuousAt.sub continuousAt_const).tendsto
    change Ioc (-Real.pi) Real.pi ∈ 𝓝 (θ t - θ t)
    rw [sub_self]
    exact Ioc_mem_nhds (neg_neg_of_pos Real.pi_pos) Real.pi_pos
  have hag : θ =ᶠ[𝓝 t] (fun s => (v s / v t).arg + θ t) := by
    filter_upwards [hev] with s hs
    have H := Circle.arg_exp hs.1 hs.2
    rw [hh, Complex.arg_real_mul _ (div_pos (inv_pos.mpr (norm_pos_iff.mpr (hn s)))
      (inv_pos.mpr (norm_pos_iff.mpr (hn t))))] at H
    linarith
  have hlog := ((hd t).hasDerivAt.div_const (v t)).clog_real
    (by simpa only [div_self (hn t)] using Complex.one_mem_slitPlane)
  have harg := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hlog
  apply HasDerivAt.congr_of_eventuallyEq _ hag
  simpa [Complex.log_im,Function.comp_def,hn t] using harg.add_const (θ t)

lemma sin_angle_diff {v : ℝ → ℂ} (hn : ∀ t, v t ≠ 0) {θ : ℝ → ℝ}
    (he : ∀ t, Circle.exp (θ t) = dir _ (hn t)) (s t : ℝ) :
    Real.sin (θ s - θ t) = (‖v s‖⁻¹ / ‖v t‖⁻¹) * (v s / v t).im := by
  rw [← Complex.exp_ofReal_mul_I_im, ← Circle.coe_exp, Circle.exp_sub,he,he,dir_div_coe,
    Complex.im_ofReal_mul]

lemma projection_min {f β : ℝ → ℝ} {T t s : ℝ} (hts : t ≤ s) (hse : s ≤ t+T)
    (hp : f (t+T) = f t) (hd : Differentiable ℝ f) (hm : Monotone β)
    (hwidth : β (t+T) - β t ≤ 2*Real.pi)
    (hpos : ∀ u, 0 ≤ Real.sin (β u - β t) → 0 ≤ deriv f u)
    (hneg : ∀ u, Real.sin (β u - β t) ≤ 0 → deriv f u ≤ 0) : f t ≤ f s := by
  by_cases h : β s - β t ≤ Real.pi
  · have H := monotoneOn_of_deriv_nonneg (D := Icc t s) (convex_Icc t s) hd.continuous.continuousOn
      hd.differentiableOn (fun u hu => hpos u (by
        have hmem := interior_subset hu
        exact Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr (hm hmem.1)) (by linarith [hm hmem.2])))
    exact H (left_mem_Icc.mpr hts) (right_mem_Icc.mpr hts) hts
  · have H := antitoneOn_of_deriv_nonpos (D := Icc s (t+T)) (convex_Icc _ _) hd.continuous.continuousOn
      hd.differentiableOn (fun u hu => hneg u (by
        have hmem := interior_subset hu
        rw [← Real.sin_sub_two_pi]
        apply Real.sin_nonpos_of_nonpos_of_neg_pi_le <;> linarith [hm hmem.1,hm hmem.2]))
    rw [← hp]
    exact H (left_mem_Icc.mpr hse) (right_mem_Icc.mpr hse) hse

lemma supports_of_angle {γ : ℝ → ℂ} {T : ℝ} (hT : 0 < T) (hp : Function.Periodic γ T)
    (hf : Differentiable ℝ γ) (hn : ∀ t, deriv γ t ≠ 0) {θ : ℝ → ℝ}
    (he : ∀ t, Circle.exp (θ t) = dir _ (hn t))
    (hwidth : ∀ t, |θ (t+T)-θ t| ≤ 2*Real.pi)
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (hm : Monotone (fun s => ε*θ s))
    (t : ℝ) : ∃ F : ℂ →L[ℝ] ℝ, F ≠ 0 ∧ ∀ s, F (γ t) ≤ F (γ s) := by
  let v := deriv γ t
  let F : ℂ →L[ℝ] ℝ := ε • Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ) v⁻¹)
  have eval (z : ℂ) : F z = ε * (z/v).im := by simp [F,div_eq_inv_mul]
  have nonzero : F ≠ 0 := by
    intro eq
    have H := eval (Complex.I*v)
    rw [mul_div_cancel_right₀ _ (hn t),Complex.I_im,mul_one,eq] at H
    rcases hε with rfl|rfl <;> norm_num at H
  refine ⟨F,nonzero,fun s => ?_⟩
  let f := F ∘ γ
  have hf' (u : ℝ) : HasDerivAt f (F (deriv γ u)) u :=
    F.hasFDerivAt.comp_hasDerivAt u (hf u).hasDerivAt
  have hDer (u : ℝ) : Real.sin (ε * θ u - ε * θ t) =
      (‖deriv γ u‖⁻¹ / ‖deriv γ t‖⁻¹) * deriv f u := by
    rw [(hf' u).deriv,eval]
    have H := sin_angle_diff hn he u t
    rcases hε with rfl|rfl
    · simpa using H
    · simp only [neg_one_mul]
      rw [show -θ u - -θ t = -(θ u-θ t) by ring,Real.sin_neg,H]
      dsimp [v]; ring
  obtain ⟨u,hu,hu'⟩ := hp.exists_mem_Ico hT s t
  rw [hu']
  apply projection_min (f := f) (β := fun w => ε * θ w) hu.1 hu.2.le
    (congrArg F (hp t)) (fun w => (hf' w).differentiableAt) hm
  · have H := hwidth t
    rcases hε with rfl|rfl <;> simp only [one_mul,neg_one_mul] <;> rw [abs_le] at H <;> linarith
  · intro w hw
    rw [hDer] at hw
    exact nonneg_of_mul_nonneg_right hw (div_pos (inv_pos.mpr (norm_pos_iff.mpr (hn w))) (inv_pos.mpr (norm_pos_iff.mpr (hn t))))
  · intro w hw
    rw [hDer] at hw
    exact nonpos_of_mul_nonpos_right hw (div_pos (inv_pos.mpr (norm_pos_iff.mpr (hn w))) (inv_pos.mpr (norm_pos_iff.mpr (hn t))))
end OrbitGeometry
namespace OrbitGeometry
lemma support_convex {k : ℕ} {α : ℝ} {c r : Fin k → ℝ} {γ : ℝ → ℂ}
    (h : IsEnclosingOrbit α c r γ)
    (hs : ∀ t, ∃ F : ℂ →L[ℝ] ℝ, F ≠ 0 ∧ ∀ s, F (γ t) ≤ F (γ s)) :
    Convex ℝ (enclosedRegion γ) := by
  let U := enclosedRegion γ
  choose F hne hF using hs
  have hc := (region_bounded h).isCompact_closure
  have hu := region_open (orbit_compact h).isClosed
  have hstrict (t : ℝ) (x : ℂ) (hx : x ∈ U) : F t (γ t) < F t x := by
    obtain ⟨z,hz,hm⟩ := hc.exists_isMinOn ⟨x,subset_closure hx⟩ (F t).continuous.continuousOn
    have nonmin (w : ℂ) (hw : w ∈ U) (minw : ∀ y ∈ closure U, F t w ≤ F t y) : False := by
      have hh : IsLocalMin (F t) w := Filter.mem_of_superset (hu.mem_nhds hw)
        (fun y hy => minw y (subset_closure hy))
      apply hne t
      simpa only [ContinuousLinearMap.fderiv] using hh.fderiv_eq_zero
    have hnz : z ∉ U := fun hz => nonmin z hz (fun _ hy => hm hy)
    have hfr : z ∈ frontier U := ⟨hz,fun hi => hnz (interior_subset hi)⟩
    obtain ⟨s,hs⟩ := region_frontier (orbit_compact h).isClosed hfr
    have hle : F t (γ t) ≤ F t z := hs ▸ hF t s
    apply lt_of_le_of_lt hle
    exact lt_of_le_of_ne (hm (subset_closure hx)) (fun he =>
      nonmin x hx (fun y hy => he ▸ hm hy))
  intro x hx y hy a b ha hb hab
  let S := segment ℝ x y
  have hdis : S ⊆ (range γ)ᶜ := by
    rintro z ⟨a,b,ha,hb,hab,rfl⟩ ⟨t,ht⟩
    have h1 := hstrict t x hx
    have h2 := hstrict t y hy
    have he := congrArg (F t) ht
    rw [map_add, (F t).map_smul, (F t).map_smul] at he
    change F t (γ t) = a * F t x + b * F t y at he
    have : F t (γ t) < a * F t x + b * F t y := by
      calc
        _ = a * F t (γ t) + b * F t (γ t) := by rw [← add_mul,hab,one_mul]
        _ < _ := by rcases lt_or_eq_of_le ha with h|h
                    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 h) (mul_le_mul_of_nonneg_left h2.le hb)
                    · have hb' : b = 1 := by linarith
                      simpa [← h,hb'] using h2
    exact this.ne he
  have hc' := (convex_segment x y).isPreconnected.subset_connectedComponentIn
    (left_mem_segment ℝ x y) hdis
  have hw : a • x + b • y ∈ S := ⟨a,b,ha,hb,hab,rfl⟩
  exact ⟨hdis hw,(connectedComponentIn_eq (hc' hw)) ▸ hx.2⟩
end OrbitGeometry
namespace OrbitGeometry
lemma turn_convex {k : ℕ} {α : ℝ} {c r : Fin k → ℝ} {γ : ℝ → ℂ}
    (h : IsEnclosingOrbit α c r γ) (hs : ∃ σ : ℝ, σ ≠ 0 ∧ ∀ t, 0 ≤ σ * turn γ t) :
    Convex ℝ (enclosedRegion γ) := by
  obtain ⟨T,hT,hp,hi⟩ := h.1
  obtain ⟨σ,hsig,hcur⟩ := hs
  have hf (t : ℝ) : HasDerivAt γ (vel α c r (γ t)) t := (h.2.1 t).choose_spec
  have eq : deriv γ = (vel α c r) ∘ γ := funext (fun t => (hf t).deriv)
  have hd : Differentiable ℝ (deriv γ) := by
    intro t; rw [eq]
    exact ((dvel α c r (h.2.1 t).choose).scomp t (hf t)).differentiableAt
  have hn (t : ℝ) := (acceleration α c r h t).2
  obtain ⟨θ,hθ,he,hw⟩ := turning_bound hT hp hi hd.continuous (fun t => (hf t).differentiableAt) hn
  have harg (t : ℝ) : HasDerivAt θ (turn γ t) t := angle_deriv hd hn hθ he t
  obtain ⟨ε,hε,hpos⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t, 0 ≤ ε * turn γ t := by
    rcases lt_or_gt_of_ne hsig with hl|hr
    · exact ⟨-1,Or.inr rfl,fun t => by simpa using nonpos_of_mul_nonneg_right (hcur t) hl⟩
    · exact ⟨1,Or.inl rfl,fun t => by simpa using nonneg_of_mul_nonneg_right (hcur t) hr⟩
  have hg (t : ℝ) := (harg t).const_mul ε
  have hm := monotone_of_deriv_nonneg (fun t => (hg t).differentiableAt) (fun t => (hg t).deriv.symm ▸ hpos t)
  exact support_convex h (supports_of_angle hT hp (fun t => (hf t).differentiableAt) hn he hw ε hε hm)
end OrbitGeometry

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390620.main) := by
  rintro ⟨k,α,c,r,γ,hγ,hnon,η,hη,hn,hconv⟩
  exact hnon (OrbitGeometry.no_reversal hγ hη hn (OrbitGeometry.convex_turn hη hconv)
    (OrbitGeometry.turn_convex hγ))
