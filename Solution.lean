module

public import OriginalClaim

@[expose] public section

-- sprint: S70
-- model: gpt-6.2-astra
open Topology Set Filter
namespace ActionAverage
/-- Pointwise limits of continuous approximations have a continuity point on a Baire space. -/
lemma baire_continuity_point {X Y : Type*} [TopologicalSpace X] [BaireSpace X] [Nonempty X]
    [PseudoMetricSpace Y] {g : X → Y} (f : ℕ → X → Y) (hc : ∀ n, Continuous (f n))
    (hf : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) : ∃ x, ContinuousAt g x := by
  let d (k : ℕ) := 1/(k+1:ℝ)
  let S (k n : ℕ) := ⋂ m : ℕ, ⋂ (_ : n ≤ m), {x : X | dist (f m x) (f n x) ≤ d k}
  have cl (k n : ℕ) : IsClosed (S k n) := isClosed_iInter (fun m => isClosed_iInter
    (fun _ => isClosed_le ((hc m).dist (hc n)) continuous_const))
  have cov (k : ℕ) : ⋃ n, S k n = univ := by
    apply eq_univ_of_forall
    intro x
    have dpos : 0 < d k / 2 := by dsimp [d]; positivity
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (hf x) _ dpos
    refine mem_iUnion.mpr ⟨N,mem_iInter.mpr (fun m => mem_iInter.mpr (fun hm => ?_))⟩
    change dist (f m x) (f N x) ≤ d k
    have he := dist_triangle_right (f m x) (f N x) (g x)
    linarith [hN m hm,hN N le_rfl]
  let U (k : ℕ) := ⋃ n, interior (S k n)
  obtain ⟨x,hx⟩ := (dense_iInter_of_isOpen_nat (f := U)
    (fun _ => isOpen_iUnion (fun _ => isOpen_interior))
    (fun k => dense_iUnion_interior_of_closed (cl k) (cov k))).nonempty
  refine ⟨x,Metric.tendsto_nhds.mpr (fun ε hε => ?_)⟩
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (show 0 < ε/4 by linarith)
  obtain ⟨n,hn⟩ := mem_iUnion.mp (mem_iInter.mp hx k)
  have bd (y : X) (hy : y ∈ S k n) : dist (g y) (f n y) ≤ d k := by
    apply le_of_tendsto ((hf y).dist tendsto_const_nhds)
    exact eventually_atTop.mpr ⟨n,fun m hm => mem_iInter.mp (mem_iInter.mp hy m) hm⟩
  filter_upwards [isOpen_interior.mem_nhds hn,
    (Metric.tendsto_nhds.mp (hc n).continuousAt.tendsto (ε/4) (by linarith))] with y hy hxy
  have h1 := bd y (interior_subset hy)
  have h2 := bd x (interior_subset hn)
  have h3 := dist_triangle (g y) (f n y) (g x)
  have h4 := dist_triangle_right (f n y) (g x) (f n x)
  change d k < ε/4 at hk
  linarith

end ActionAverage
namespace ActionAverage
open Topology Set Filter
lemma joint_of_separate {Y : Type*} [PseudoMetricSpace Y] (A : ℝ → Y → Y)
    (ht : ∀ x, Continuous (fun t => A t x)) (hx : ∀ t, Continuous (A t))
    (ha : ∀ s t x, A s (A t x) = A (s+t) x) :
    Continuous (fun p : ℝ × Y => A p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨u,x⟩
  let d (k : ℕ) := 1/(k+1:ℝ)
  let S (k n : ℕ) := ⋂ y : Y, ⋂ (_ : dist y x < d n), {t : ℝ | dist (A t y) (A t x) ≤ d k}
  have cl (k n : ℕ) : IsClosed (S k n) := isClosed_iInter (fun y => isClosed_iInter
    (fun _ => isClosed_le ((ht y).dist (ht x)) continuous_const))
  have cov (k : ℕ) : ⋃ n, S k n = univ := by
    apply eq_univ_of_forall; intro t
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp ((hx t).continuousAt (x := x)) (d k) (by dsimp [d]; positivity)
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
    exact mem_iUnion.mpr ⟨n,mem_iInter.mpr (fun y => mem_iInter.mpr (fun hy => (hd (hy.trans hn)).le))⟩
  let U (k : ℕ) := ⋃ n, interior (S k n)
  obtain ⟨t,htt⟩ := (dense_iInter_of_isOpen_nat (f := U)
    (fun _ => isOpen_iUnion (fun _ => isOpen_interior))
    (fun k => dense_iUnion_interior_of_closed (cl k) (cov k))).nonempty
  have H : ContinuousAt (fun p : ℝ × Y => A p.1 p.2) (t,x) := by
    apply Metric.tendsto_nhds.mpr; intro ε hε
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (show 0 < ε/2 by linarith)
    obtain ⟨n,hn⟩ := mem_iUnion.mp (mem_iInter.mp htt k)
    have h₁ : ∀ᶠ p : ℝ × Y in 𝓝 (t,x), p.1 ∈ interior (S k n) :=
      continuous_fst.continuousAt (isOpen_interior.mem_nhds hn)
    have h₂ : ∀ᶠ p : ℝ × Y in 𝓝 (t,x), p.2 ∈ Metric.ball x (d n) :=
      continuous_snd.continuousAt (Metric.ball_mem_nhds _ (by dsimp [d]; positivity))
    have h₃ : ∀ᶠ p : ℝ × Y in 𝓝 (t,x), dist (A p.1 x) (A t x) < ε/2 :=
      Metric.tendsto_nhds.mp ((ht x).comp continuous_fst).continuousAt.tendsto _ (by linarith)
    filter_upwards [h₁,h₂,h₃] with p hp hp' hpx
    have H := mem_iInter.mp (mem_iInter.mp (interior_subset hp) p.2) hp'
    change dist (A p.1 p.2) (A p.1 x) ≤ d k at H
    change d k < ε/2 at hk
    exact (dist_triangle _ (A p.1 x) _).trans_lt (by linarith)
  have shift : Continuous (fun p : ℝ × Y => (p.1-(u-t),p.2)) :=
    (continuous_fst.sub continuous_const).prodMk continuous_snd
  have HH := (hx (u-t)).continuousAt.comp (H.comp_of_eq (shift.continuousAt (x := (u,x)))
    (Prod.ext (by dsimp; ring) rfl))
  simpa only [Function.comp_def,ha,add_sub_cancel] using HH

end ActionAverage

namespace ActionAverage
open Topology Set Filter
open scoped Manifold
variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) 1 M]
/-- Spatial directional derivatives of time-continuous observables are Baire class one. -/
lemma observable_limit (f : ℝ → M → F) (ht : ∀ x, Continuous (fun t => f t x))
    (hf : ∀ t, MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,F) (f t)) (x : M) (v : E) :
    ∃ G : ℕ → ℝ → F, (∀ k, Continuous (G k)) ∧ ∀ t, Tendsto (fun k => G k t) atTop
      (𝓝 (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) (f t) x v)) := by
  let c := extChartAt 𝓘(ℝ,E) x
  let d (k : ℕ) := 1/((k:ℝ)+1)
  have hc : c.symm (c x) = x := c.left_inv (mem_extChartAt_source x)
  let G (k : ℕ) (t : ℝ) := (d k)⁻¹ • (f t (c.symm (c x + d k • v)) - f t (c.symm (c x)))
  refine ⟨G,fun k => ((ht _).sub (ht _)).const_smul _,?_⟩
  intro t
  have hd : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) c.symm (c x) := by
    simpa [c] using (mdifferentiableAt_atlas_symm (I := 𝓘(ℝ,E)) (chart_mem_atlas E x)
      ((chartAt E x).map_source (mem_chart_source E x)))
  have hid : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c.symm (c x) = ContinuousLinearMap.id ℝ E := by
    simpa [c,modelWithCornersSelf_coe] using! (mfderivWithin_range_extChartAt_symm (I := 𝓘(ℝ,E)) (x := x))
  have D := ((hf t (c.symm (c x))).hasMFDerivAt.comp (c x) hd.hasMFDerivAt).hasFDerivAt
  have H := D.hasLineDerivAt v |>.tendsto_slope_zero_right
  have hr : Tendsto d atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall (fun n => show 0 < 1 / ((n:ℝ)+1) by positivity)⟩
  have lim := H.comp hr
  change Tendsto (fun n => G n t) atTop (𝓝 ((mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) (f t) (c.symm (c x)))
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c.symm (c x) v))) at lim
  rw [hid] at lim
  exact (show (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) (f t) (c.symm (c x)) : E →L[ℝ] F) v =
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) (f t) x) v from
      congrArg (fun y : M => (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) (f t) y : E →L[ℝ] F) v) hc) ▸ lim
end ActionAverage

namespace ActionAverage
open Topology Set Filter
open scoped Manifold ContDiff
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
lemma tangent_orbit (A : ℝ → M → M) (ht : ∀ x, Continuous (fun t => A t x))
    (hs : ∀ t, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (A t)) (ha : ∀ s t x, A s (A t x) = A (s+t) x)
    (p : TangentBundle 𝓘(ℝ,E) M) :
    Continuous (fun t => tangentMap 𝓘(ℝ,E) 𝓘(ℝ,E) (A t) p) := by
  let B (t : ℝ) := tangentMap 𝓘(ℝ,E) 𝓘(ℝ,E) (A t)
  let q := B 0 p
  let c := chartAt E q.1
  let C := chartAt (ModelProd E E) q
  let b : SmoothBumpFunction 𝓘(ℝ,E) q.1 := Classical.choice inferInstance
  let F (z : M) := b z • c z
  have hF : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ F := b.contMDiff_smul contMDiffOn_chart
  let V := interior {z : M | F z = c z} ∩ c.source
  have hV : IsOpen V := isOpen_interior.inter c.open_source
  have hq : q.1 ∈ V := by
    refine ⟨mem_interior_iff_mem_nhds.mpr ?_,mem_chart_source _ _⟩
    filter_upwards [b.eventuallyEq_one] with z hz
    exact show b z • c z = c z from by rw [show b z = 1 from hz,one_smul]
  let J := (fun t => A t p.1) ⁻¹' V
  have hJ : IsOpen J := hV.preimage (ht p.1)
  have : Nonempty J := ⟨⟨0,hq⟩⟩
  let : BaireSpace J := hJ.baireSpace
  obtain ⟨G,hG,Glim⟩ := observable_limit (fun t => F ∘ A t) (fun x => hF.continuous.comp (ht x))
    (fun t => (hF.comp (hs t)).mdifferentiable (by simp)) p.1 p.2
  obtain ⟨τ,hτ⟩ := baire_continuity_point (fun k (t : J) => G k t)
    (fun k => (hG k).comp continuous_subtype_val) (fun t => Glim t.val)
  have hsrc (t : J) : (B t p).1 ∈ c.source := t.property.2
  have hC (t : J) : B t p ∈ C.source := by
    exact (TangentBundle.mem_chart_source_iff (B t p) q).mpr (hsrc t)
  have coord (t : J) : C (B t p) = (c (A t p.1),mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (F ∘ A t) p.1 p.2) := by
    have e := tangentMap_chart (I := 𝓘(ℝ,E)) (p := q) (q := B t p) (hsrc t)
    apply Prod.ext
    · rfl
    · have eq : F =ᶠ[𝓝 (A t p.1)] c :=
        mem_of_superset (isOpen_interior.mem_nhds t.property.1) interior_subset
      have hd := mfderiv_comp p.1 (hF.mdifferentiable (by simp) _) ((hs t).mdifferentiable (by simp) _)
      rw [hd,eq.mfderiv_eq]
      exact (congrArg (fun z : TangentBundle 𝓘(ℝ,E) E => (z.2 : E)) e).symm
  have τcoord : ContinuousAt (fun t : J => C (B t p)) τ := by
    simp_rw [coord]
    exact ((c.continuousAt (hsrc τ)).comp (f := fun t : J => A t p.1) ((ht p.1).comp continuous_subtype_val).continuousAt).prodMk hτ
  have τlift : ContinuousAt (fun t : J => B t p) τ := by
    have H := (C.continuousAt_symm (C.map_source (hC τ))).comp (f := fun t : J => C (B t p)) τcoord
    simpa only [Function.comp_def, C.left_inv (hC _)] using H
  have τreal : ContinuousAt (fun t : ℝ => B t p) τ.val :=
    hJ.isOpenEmbedding_subtypeVal.continuousAt_iff.mp τlift
  have law (s t : ℝ) : B s (B t p) = B (s+t) p := by
    have hh := tangentMap_comp_at p ((hs s).mdifferentiable (by simp) _) ((hs t).mdifferentiable (by simp) _)
    rw [show A s ∘ A t = A (s+t) from funext (ha s t)] at hh
    exact hh.symm
  apply continuous_iff_continuousAt.mpr
  intro u
  have hshift : ContinuousAt (fun x : ℝ => x - (u-τ.val)) u := continuousAt_id.sub continuousAt_const
  have h := ((hs (u-τ.val)).contMDiff_tangentMap (m := ∞) (by simp)).continuous.continuousAt.comp
    (τreal.comp_of_eq hshift (by ring))
  change ContinuousAt (fun z : ℝ => B (u-τ.val) (B (z-(u-τ.val)) p)) u at h
  simpa only [law,add_sub_cancel] using h
end ActionAverage
namespace ActionAverage
open Topology Set Filter
open scoped Manifold ContDiff
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
lemma tangent_geometry : T2Space (TangentBundle 𝓘(ℝ,E) M) ∧ SecondCountableTopology (TangentBundle 𝓘(ℝ,E) M) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  let : SecondCountableTopology (ModelProd E E) := inferInstanceAs (SecondCountableTopology (E × E))
  let : LocallyCompactSpace (ModelProd E E) := inferInstanceAs (LocallyCompactSpace (E × E))
  let : T2Space (ModelProd E E) := inferInstanceAs (T2Space (E × E))
  let : T2Space (TangentBundle 𝓘(ℝ,E) M) := by
    apply t2Space_iff_disjoint_nhds.mpr; intro p q hpq
    by_cases he : p.1 = q.1
    · let c := chartAt (ModelProd E E) p
      have hp : p ∈ c.source := mem_chart_source _ _
      have hq : q ∈ c.source := (TangentBundle.mem_chart_source_iff q p).mpr (he ▸ mem_chart_source E _)
      exact (c.continuousAt hp).tendsto.disjoint (disjoint_nhds_nhds.mpr
        (fun h => hpq (c.injOn hp hq h))) (c.continuousAt hq)
    · have h := FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ,E) : M → Type _)
      exact (h.continuousAt (x := p)).tendsto.disjoint (disjoint_nhds_nhds.mpr he) (h.continuousAt (x := q))
  let z (x : M) : TangentBundle 𝓘(ℝ,E) M := ⟨x,0⟩
  obtain ⟨S,hS,hcov⟩ := countable_cover_nhds_of_sigmaCompact
    (fun x : M => chart_source_mem_nhds E x)
  let : SecondCountableTopology (TangentBundle 𝓘(ℝ,E) M) := by
    refine ChartedSpace.secondCountable_of_countable_cover (ModelProd E E) (s := z '' S) ?_ (hS.image z)
    apply eq_univ_of_forall; intro p
    have H : p.1 ∈ ⋃ x ∈ S, (chartAt E x).source := hcov.symm ▸ mem_univ p.1
    obtain ⟨x,hx⟩ := mem_iUnion.mp H
    obtain ⟨hSx,hm⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨z x,mem_iUnion.mpr ⟨mem_image_of_mem z hSx,
      (TangentBundle.mem_chart_source_iff p (z x)).mpr hm⟩⟩
  exact ⟨inferInstance,inferInstance⟩
lemma tangent_joint (A : ℝ → M → M) (ht : ∀ x, Continuous (fun t => A t x))
    (hs : ∀ t, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (A t)) (ha : ∀ s t x, A s (A t x) = A (s+t) x) :
    Continuous (fun z : ℝ × TangentBundle 𝓘(ℝ,E) M => tangentMap 𝓘(ℝ,E) 𝓘(ℝ,E) (A z.1) z.2) := by
  have geom := tangent_geometry (E := E) (M := M)
  let : T2Space (TangentBundle 𝓘(ℝ,E) M) := geom.1
  let : SecondCountableTopology (TangentBundle 𝓘(ℝ,E) M) := geom.2
  let : LocallyCompactSpace (ModelProd E E) := inferInstanceAs (LocallyCompactSpace (E × E))
  let : LocallyCompactSpace (TangentBundle 𝓘(ℝ,E) M) :=
    ChartedSpace.locallyCompactSpace (ModelProd E E) _
  let : MetricSpace (TangentBundle 𝓘(ℝ,E) M) := TopologicalSpace.metrizableSpaceMetric _
  apply joint_of_separate (fun t => tangentMap 𝓘(ℝ,E) 𝓘(ℝ,E) (A t)) (tangent_orbit A ht hs ha)
    (fun t => ((hs t).contMDiff_tangentMap (m := ∞) (by simp)).continuous)
  intro s t p
  have hh := tangentMap_comp_at p ((hs s).mdifferentiable (by simp) _) ((hs t).mdifferentiable (by simp) _)
  rw [show A s ∘ A t = A (s+t) from funext (ha s t)] at hh
  exact hh.symm
end ActionAverage

namespace ActionAverage
open Topology Set Filter
open MeasureTheory
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
/-- Spatial derivative of an interval average in a chart with jointly continuous derivative. -/
lemma average_chart {U : Set E} (Uo : IsOpen U) {x : E} (hx : x ∈ U) (a b : ℝ)
    (F₀ : ℝ → E → F) (D : ℝ → E → E →L[ℝ] F)
    (ht : ∀ x ∈ U, Continuous (fun t => F₀ t x))
    (hD : ContinuousOn (fun p : ℝ × E => D p.1 p.2) (univ ×ˢ U))
    (hdf : ∀ t y, y ∈ U → HasFDerivAt (F₀ t) (D t y) y) :
    HasFDerivAt (fun y => ∫ t in a..b, F₀ t y) (∫ t in a..b, D t x) x := by
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (Uo.mem_nhds hx)
  let K := Metric.closedBall x (r/2)
  have hK : K ⊆ U := (Metric.closedBall_subset_ball (by linarith : r/2 < r)).trans hB
  have cmp : IsCompact (uIcc a b ×ˢ K) := isCompact_uIcc.prod (isCompact_closedBall _ _)
  obtain ⟨C,hC⟩ := cmp.exists_bound_of_continuousOn (hD.mono (prod_mono (subset_univ _) hK))
  have dt : Continuous (fun t => D t x) :=
    hD.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => ⟨trivial,hx⟩)
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (s := K) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds x (half_pos hr))
  · filter_upwards [Uo.mem_nhds hx] with y hy; exact (ht y hy).aestronglyMeasurable
  · exact (ht x hx).intervalIntegrable _ _
  · exact dt.aestronglyMeasurable
  · exact Eventually.of_forall (fun t ht y hy => hC (t,y) ⟨uIoc_subset_uIcc ht,hy⟩)
  · exact intervalIntegrable_const
  · exact Eventually.of_forall (fun t _ y hy => hdf t y (hK hy))
/-- Dividing the derivative of a short spatial average by its length recovers the original
derivative in operator norm. -/
lemma short_average {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {f : ℝ → V} (hf : Continuous f) :
    Tendsto (fun u : ℝ => u⁻¹ • ∫ s in (0:ℝ)..u, f s) (𝓝[>] 0) (𝓝 (f 0)) := by
  have h := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := 0)
     (hf.intervalIntegrable _ _) hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  simpa using h.tendsto_slope_zero_right
lemma orbit_average_deriv {M : Type*} (A : ℝ → M → M) (f : M → F)
    (ht : ∀ x, Continuous (fun t => f (A t x))) (ha : ∀ s t x, A s (A t x) = A (s+t) x)
    (x : M) (ε t : ℝ) :
    HasDerivAt (fun u => ∫ s in (0:ℝ)..ε, f (A s (A u x))) (f (A (ε+t) x) - f (A t x)) t := by
  let g (s : ℝ) := f (A s x)
  let P (u : ℝ) := ∫ s in (0:ℝ)..u, g s
  have hp (u : ℝ) : HasDerivAt P (g u) u := intervalIntegral.integral_hasDerivAt_right
    ((ht x).intervalIntegrable _ _) (ht x).aestronglyMeasurable.stronglyMeasurableAtFilter (ht x).continuousAt
  have h := ((hp (ε+t)).scomp (h := fun y : ℝ => ε+y) t ((hasDerivAt_id t).const_add ε)).sub (hp t)
  have e (u : ℝ) : (∫ s in (0:ℝ)..ε, f (A s (A u x))) = P (ε+u) - P u := by
    simp_rw [ha]
    change (∫ s in (0:ℝ)..ε, g (s+u)) = _
    rw [intervalIntegral.integral_comp_add_right,zero_add]
    exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
      ((ht x).intervalIntegrable 0 u) ((ht x).intervalIntegrable u (ε+u)))
  simp_rw [e]
  simpa [Function.comp_def,Pi.sub_apply,g] using! h
end ActionAverage

namespace ActionAverage
open Topology Set Filter
open MeasureTheory
open scoped Manifold ContDiff
noncomputable section
universe u v
/-- Derivatives of spatial averages can be computed recursively on the tangent bundle.
The parameterization lets the inductive statement apply to each constant tangent direction. -/
lemma smooth_average_order (k : ℕ) {D E : Type} {M : Type u} {F : Type v}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : ℝ → M → M) (hj : Continuous (fun p : ℝ × M => A p.1 p.2))
    (hs : ∀ t, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (A t)) (ha : ∀ s t x, A s (A t x) = A (s+t) x)
    (f : M → F) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
    {U : Set D} (hU : IsOpen U) (g : D → M) (hg : ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ g U)
    (a b : ℝ) : ContDiffOn ℝ k (fun y => ∫ t in a..b, f (A t (g y))) U := by
  induction k generalizing M E with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero,continuousOn_iff_continuous_domRestrict]
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact hf.continuous.comp (hj.comp (continuous_snd.prodMk
      ((continuousOn_iff_continuous_domRestrict.mp hg.continuousOn).comp continuous_fst)))
  | succ k ih =>
    let T := TangentBundle 𝓘(ℝ,E) M
    let B (t : ℝ) := tangentMap 𝓘(ℝ,E) 𝓘(ℝ,E) (A t)
    let f₁ (p : T) : F := (tangentMap 𝓘(ℝ,E) 𝓘(ℝ,F) f p).2
    let g₁ (v : D) (y : D) : T := tangentMap 𝓘(ℝ,D) 𝓘(ℝ,E) g ⟨y,v⟩
    have hg₁ (v : D) : ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,E).tangent ∞ (g₁ v) U := by
      have hh := hg.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn
      have hsec : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,D).tangent ∞ (fun y : D => (⟨y,v⟩ : TangentBundle 𝓘(ℝ,D) D)) :=
        contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
      refine (hh.comp hsec.contMDiffOn (fun y hy => hy)).congr ?_
      intro y hy
      exact (tangentMapWithin_eq_tangentMap (p := (⟨y,v⟩ : TangentBundle 𝓘(ℝ,D) D)) (hU.uniqueMDiffOn y hy)
        ((hg.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))).symm
    have hf₁ : ContMDiff 𝓘(ℝ,E).tangent 𝓘(ℝ,F) ∞ f₁ :=
      (contMDiff_snd_tangentBundle_modelSpace F 𝓘(ℝ,F)).comp (hf.contMDiff_tangentMap (m := ∞) (by simp))
    have hB := tangent_joint A (fun x => hj.comp (continuous_id.prodMk continuous_const)) hs ha
    have hsB (t : ℝ) : ContMDiff 𝓘(ℝ,E).tangent 𝓘(ℝ,E).tangent ∞ (B t) :=
      (hs t).contMDiff_tangentMap (by simp)
    have hBa (s t : ℝ) (p : T) : B s (B t p) = B (s+t) p := by
      have hh := tangentMap_comp_at p ((hs s).mdifferentiable (by simp) _) ((hs t).mdifferentiable (by simp) _)
      rw [show A s ∘ A t = A (s+t) from funext (ha s t)] at hh
      exact hh.symm
    let L (t : ℝ) (y : D) := fderiv ℝ (f ∘ A t ∘ g) y
    have hd (t : ℝ) (y : D) (hy : y ∈ U) : DifferentiableAt ℝ (f ∘ A t ∘ g) y :=
      ((hf.comp (hs t)).contMDiffAt.comp y (hg.contMDiffAt (hU.mem_nhds hy))).mdifferentiableAt
        (by simp) |>.differentiableAt
    have hL (t : ℝ) (y v : D) (hy : y ∈ U) : L t y v = f₁ (B t (g₁ v y)) := by
      unfold L
      have hder : (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,F) (f ∘ A t ∘ g) y) v =
          (fderiv ℝ (f ∘ A t ∘ g) y) v := by
        rw [mfderiv_eq_fderiv] <;> rfl
      rw [← hder]
      change (tangentMap 𝓘(ℝ,D) 𝓘(ℝ,F) (f ∘ A t ∘ g) ⟨y,v⟩).2 = _
      rw [tangentMap_comp_at _ (hf.mdifferentiable (by simp) _) (((hs t).contMDiffAt.comp y
        (hg.contMDiffAt (hU.mem_nhds hy))).mdifferentiableAt (by simp)),
        tangentMap_comp_at _ ((hs t).mdifferentiable (by simp) _)
          ((hg.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))]
    have hDc : ContinuousOn (fun p : ℝ × D => L p.1 p.2) (univ ×ˢ U) := by
      apply continuousOn_clm_apply.mpr; intro v
      refine (hf₁.continuous.comp_continuousOn (hB.comp_continuousOn
        (continuous_fst.continuousOn.prodMk ((hg₁ v).continuousOn.comp continuous_snd.continuousOn (fun x hx => hx.2))))).congr ?_
      intro p hp; exact hL _ _ _ hp.2
    have der (y : D) (hy : y ∈ U) := average_chart hU hy a b (fun t y => f (A t (g y))) L
      (fun z _ => hf.continuous.comp (hj.comp (continuous_id.prodMk continuous_const))) hDc
      (fun t z hz => (hd t z hz).hasFDerivAt)
    rw [Nat.cast_succ]; apply contDiffOn_succ_of_fderiv_apply
    · exact fun y hy => (der y hy).differentiableAt.differentiableWithinAt
    · simp
    · intro v
      have geom := tangent_geometry (E := E) (M := M)
      let : T2Space T := geom.1
      let : SecondCountableTopology T := geom.2
      let : ChartedSpace (E × E) T := inferInstanceAs (ChartedSpace (ModelProd E E) (TangentBundle 𝓘(ℝ,E) M))
      have em : 𝓘(ℝ,E × E) = 𝓘(ℝ,E).tangent := modelWithCornersSelf_prod ..
      let : IsManifold 𝓘(ℝ,E × E) ∞ T := em ▸ (inferInstance : IsManifold 𝓘(ℝ,E).tangent ∞ T)
      have hind :=  ih (E := E × E) B hB (fun t => em ▸ hsB t) hBa f₁ (em ▸ hf₁) (g₁ v) (em ▸ hg₁ v)
      refine hind.congr ?_
      intro y hy
      rw [(der y hy).hasFDerivWithinAt.fderivWithin (hU.uniqueDiffOn y hy)]
      rw [ContinuousLinearMap.intervalIntegral_apply]
      · apply intervalIntegral.integral_congr; intro t ht; exact hL t y v hy
      · exact (hDc.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => ⟨trivial, hy⟩)).intervalIntegrable _ _
end
end ActionAverage

namespace ActionAverage
open Topology Set Filter
open MeasureTheory
open scoped Manifold ContDiff
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
lemma local_generator (A : ℝ → M → M) (h0 : ∀ x, A 0 x = x) (ht : ∀ x, Continuous (fun t => A t x))
    (hs : ∀ t, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (A t)) (ha : ∀ s t x, A s (A t x) = A (s+t) x)
    (x : M) (f : M → E) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f) (ε : ℝ)
    (P : M → E) (hP : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ P) (hAv : ∀ y, P y = ∫ s in (0:ℝ)..ε, f (A s y))
    (j : E → M) (W : Set E) (hW : IsOpen W) (hPx : P x ∈ W) (hj : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ j W)
    (hi : ∀ᶠ y in 𝓝 x, j (P y) = y) :
    MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun u => A u x) 0 ∧
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E).tangent ∞ (fun y =>
      (⟨y,mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun u => A u y) 0 1⟩ : TangentBundle 𝓘(ℝ,E) M)) x := by
  let d (y : M) := f (A ε y) - f y
  let S (y : M) : TangentBundle 𝓘(ℝ,E) E := ⟨P y,d y⟩
  have hd : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ d := (hf.comp (hs ε)).sub hf
  have hS : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E).tangent ∞ S := by
    intro w
    apply Bundle.contMDiffAt_totalSpace.mpr
    refine ⟨hP.contMDiffAt,?_⟩
    convert! hd.contMDiffAt with z
    simp [S]
  have he (y : M) (hy : P y ∈ W) (hy' : ∀ᶠ z in 𝓝 y, j (P z) = z) :
      MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun u => A u y) 0 ∧
        tangentMap 𝓘(ℝ,E) 𝓘(ℝ,E) j (S y) =
          (⟨y,mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun u => A u y) 0 1⟩ : TangentBundle 𝓘(ℝ,E) M) := by
    have H := orbit_average_deriv A f (fun w => hf.continuous.comp (ht w)) ha y ε 0
    have H' : HasDerivAt (fun u => P (A u y)) (d y) 0 := by
      simpa only [hAv,add_zero,h0,d] using H
    have hi0 : A 0 y = y := h0 y
    have jd := (hj.contMDiffAt (hW.mem_nhds hy)).mdifferentiableAt (by simp)
    have jd' : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) j (P (A 0 y)) := by rwa [hi0]
    have hcomp := jd'.hasMFDerivAt.comp (f := fun u => P (A u y)) 0 H'.hasFDerivAt.hasMFDerivAt
    have heq : (fun u => A u y) =ᶠ[𝓝 0] j ∘ (fun u => P (A u y)) := by
      have hh := (ht y).continuousAt (x := 0)
      rw [ContinuousAt,hi0] at hh
      filter_upwards [hh hy'] with u hu; exact hu.symm
    have dA := hcomp.congr_of_eventuallyEq heq
    refine ⟨dA.mdifferentiableAt,?_⟩
    have e₁ : j (P y) = y := hy'.self_of_nhds
    have e₂ : (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun u => A u y) 0 1 : E) =
        mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) j (P y) (d y) := by
      have h := congrArg (fun L : ℝ →L[ℝ] E => L 1) dA.mfderiv
      change _ = (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) j (P (A 0 y)) : E →L[ℝ] E) ((1:ℝ) • d y) at h
      have h₂ := congrArg (fun w : M => (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) j (P w) : E →L[ℝ] E) (d y)) hi0
      exact h.trans ((congrArg (fun z : E => (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) j (P (A 0 y)) : E →L[ℝ] E) z) (one_smul ℝ _)).trans h₂)
    apply Bundle.TotalSpace.ext e₁
    exact heq_of_eq e₂.symm
  have lift := (hj.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hW.uniqueMDiffOn).contMDiffAt
    (show (fun p : TangentBundle 𝓘(ℝ,E) E => p.1) ⁻¹' W ∈ 𝓝 (S x) from
      (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ,E))).continuousAt (hW.mem_nhds hPx))
  refine ⟨(he x hPx hi).1,(lift.comp x hS.contMDiffAt).congr_of_eventuallyEq ?_⟩
  filter_upwards [hP.continuous.continuousAt (hW.mem_nhds hPx),eventually_eventually_nhds.mpr hi] with y hy hy'
  have eq := tangentMapWithin_eq_tangentMap (p := S y) (hW.uniqueMDiffOn _ hy)
    ((hj.contMDiffAt (hW.mem_nhds hy)).mdifferentiableAt (by simp))
  exact ((he y hy hy').2.symm.trans eq.symm)
end ActionAverage

namespace ActionAverage
open Topology Set Filter
open MeasureTheory
open scoped Manifold ContDiff
noncomputable section
universe u v
lemma spatial_deriv_data {D E : Type} {M : Type u} {F : Type v}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : ℝ → M → M) (hj : Continuous (fun p : ℝ × M => A p.1 p.2))
    (hs : ∀ t, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (A t)) (ha : ∀ s t x, A s (A t x) = A (s+t) x)
    (f : M → F) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
    {U : Set D} (hU : IsOpen U) (g : D → M) (hg : ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ g U)
    : ContinuousOn (fun p : ℝ × D => fderiv ℝ (f ∘ A p.1 ∘ g) p.2) (univ ×ˢ U) ∧
        ∀ t y, y ∈ U → DifferentiableAt ℝ (f ∘ A t ∘ g) y := by
  let T := TangentBundle 𝓘(ℝ,E) M
  let B (t : ℝ) := tangentMap 𝓘(ℝ,E) 𝓘(ℝ,E) (A t)
  let f₁ (p : T) : F := (tangentMap 𝓘(ℝ,E) 𝓘(ℝ,F) f p).2
  let g₁ (v : D) (y : D) : T := tangentMap 𝓘(ℝ,D) 𝓘(ℝ,E) g ⟨y,v⟩
  have hg₁ (v : D) : ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,E).tangent ∞ (g₁ v) U := by
    have hh := hg.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn
    have hsec : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,D).tangent ∞ (fun y : D => (⟨y,v⟩ : TangentBundle 𝓘(ℝ,D) D)) :=
      contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
    refine (hh.comp hsec.contMDiffOn (fun y hy => hy)).congr ?_
    intro y hy
    exact (tangentMapWithin_eq_tangentMap (p := (⟨y,v⟩ : TangentBundle 𝓘(ℝ,D) D)) (hU.uniqueMDiffOn y hy)
      ((hg.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))).symm
  have hf₁ : ContMDiff 𝓘(ℝ,E).tangent 𝓘(ℝ,F) ∞ f₁ :=
    (contMDiff_snd_tangentBundle_modelSpace F 𝓘(ℝ,F)).comp (hf.contMDiff_tangentMap (m := ∞) (by simp))
  have hB := tangent_joint A (fun x => hj.comp (continuous_id.prodMk continuous_const)) hs ha
  let L (t : ℝ) (y : D) := fderiv ℝ (f ∘ A t ∘ g) y
  have hd (t : ℝ) (y : D) (hy : y ∈ U) : DifferentiableAt ℝ (f ∘ A t ∘ g) y :=
    ((hf.comp (hs t)).contMDiffAt.comp y (hg.contMDiffAt (hU.mem_nhds hy))).mdifferentiableAt
      (by simp) |>.differentiableAt
  have hL (t : ℝ) (y v : D) (hy : y ∈ U) : L t y v = f₁ (B t (g₁ v y)) := by
    unfold L
    have hder : (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,F) (f ∘ A t ∘ g) y) v =
        (fderiv ℝ (f ∘ A t ∘ g) y) v := by
      rw [mfderiv_eq_fderiv] <;> rfl
    rw [← hder]
    change (tangentMap 𝓘(ℝ,D) 𝓘(ℝ,F) (f ∘ A t ∘ g) ⟨y,v⟩).2 = _
    rw [tangentMap_comp_at _ (hf.mdifferentiable (by simp) _) (((hs t).contMDiffAt.comp y
      (hg.contMDiffAt (hU.mem_nhds hy))).mdifferentiableAt (by simp)),
      tangentMap_comp_at _ ((hs t).mdifferentiable (by simp) _)
        ((hg.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))]
  have hDc : ContinuousOn (fun p : ℝ × D => L p.1 p.2) (univ ×ˢ U) := by
    apply continuousOn_clm_apply.mpr; intro v
    refine (hf₁.continuous.comp_continuousOn (hB.comp_continuousOn
      (continuous_fst.continuousOn.prodMk ((hg₁ v).continuousOn.comp continuous_snd.continuousOn (fun x hx => hx.2))))).congr ?_
    intro p hp; exact hL _ _ _ hp.2
  exact ⟨hDc,hd⟩
end
end ActionAverage

namespace ActionAverage
open Topology Set Filter
open MeasureTheory
open scoped Manifold ContDiff
noncomputable section
universe u
variable {E : Type} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
lemma smooth_av (A : ℝ → M → M) (hj : Continuous (fun p : ℝ × M => A p.1 p.2))
    (hs : ∀ t, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (A t)) (ha : ∀ s t x, A s (A t x) = A (s+t) x)
    (f : M → E) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f) (ε : ℝ) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun y => ∫ t in (0:ℝ)..ε, f (A t y)) := by
  intro x
  let c := chartAt E x
  have H : ContDiffOn ℝ ∞ (fun y => ∫ t in (0:ℝ)..ε, f (A t (c.symm y))) c.target :=
    contDiffOn_infty.mpr (fun k => smooth_average_order k A hj hs ha f hf c.open_target c.symm contMDiffOn_chart_symm _ _)
  have hc := H.contDiffAt (c.open_target.mem_nhds (c.map_source (mem_chart_source E x)))
  apply contMDiffAt_iff_source.mpr
  simpa [modelWithCornersSelf_coe,c,Function.comp_def] using! hc.contMDiffAt.contMDiffWithinAt (s := (univ : Set E))
lemma inverse_patch {g : E → E} {u : E} {T : Set E} (hT : IsOpen T) (hu : u ∈ T)
    (hg : ContDiffOn ℝ ∞ g T) (L : E ≃L[ℝ] E) (hd : HasFDerivAt g (L : E →L[ℝ] E) u) :
    ∃ (j : E → E) (W : Set E), IsOpen W ∧ g u ∈ W ∧ MapsTo j W T ∧ ContDiffOn ℝ ∞ j W ∧
      ∀ᶠ z in 𝓝 u, j (g z) = z := by
  have hgu := hg.contDiffAt (hT.mem_nhds hu)
  let c := hgu.toOpenPartialHomeomorph g hd (by simp)
  have hu' : u ∈ c.source := hgu.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hgu' : g u ∈ c.target := c.map_source hu'
  let R := range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E)
  have hr : R ∈ 𝓝 (fderiv ℝ g u) := hd.fderiv.symm ▸ ContinuousLinearEquiv.nhds L
  have hdcont := hgu.continuousAt_fderiv (by simp)
  obtain ⟨O,hO,hOo,huO⟩ := mem_nhds_iff.mp (inter_mem (hT.mem_nhds hu) (hdcont hr))
  let W := c.target ∩ c.symm ⁻¹' O
  have hW : IsOpen W := c.symm.isOpen_inter_preimage hOo
  have h := c.left_inv hu'
  have huW : g u ∈ W := ⟨hgu',show c.symm (c u) ∈ O from h.symm ▸ huO⟩
  refine ⟨c.symm,W,hW,huW,(fun z hz => (hO hz.2).1),?_,?_⟩
  · intro y hy
    obtain ⟨L',hL'⟩ := (hO hy.2).2
    have H := hg.contDiffAt (hT.mem_nhds (hO hy.2).1)
    have D : HasFDerivAt g (L' : E →L[ℝ] E) (c.symm y) := hL' ▸ (H.differentiableAt (by simp)).hasFDerivAt
    exact (c.contDiffAt_symm hy.1 D H).contDiffWithinAt
  · filter_upwards [c.open_source.mem_nhds hu'] with z hz; exact c.left_inv hz

lemma generator_at (A : ℝ → M → M) (h0 : ∀ x, A 0 x = x) (hj : Continuous (fun p : ℝ × M => A p.1 p.2))
    (hs : ∀ t, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (A t)) (ha : ∀ s t x, A s (A t x) = A (s+t) x)
    (x : M) : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun u => A u x) 0 ∧
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E).tangent ∞ (fun y =>
      (⟨y,mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun u => A u y) 0 1⟩ : TangentBundle 𝓘(ℝ,E) M)) x := by
  let c := chartAt E x
  let u := c x
  have hx : x ∈ c.source := mem_chart_source _ _
  have hu : u ∈ c.target := c.map_source hx
  let b : SmoothBumpFunction 𝓘(ℝ,E) x := Classical.choice inferInstance
  let f (z : M) := b z • c z
  have hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f := b.contMDiff_smul contMDiffOn_chart
  let D (t : ℝ) (z : E) := fderiv ℝ (f ∘ A t ∘ c.symm) z
  obtain ⟨hDc,hd⟩ := spatial_deriv_data A hj hs ha f hf c.open_target c.symm contMDiffOn_chart_symm
  have dt : Continuous (fun t => D t u) :=
    hDc.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => ⟨trivial,hu⟩)
  have h0f : f ∘ A 0 ∘ c.symm =ᶠ[𝓝 u] id := by
    have hbu := (c.continuousAt_symm hu).tendsto
    have hb : ∀ᶠ z in 𝓝 (c.symm u), b z = 1 := by rw [show c.symm u = x from c.left_inv hx]; exact b.eventuallyEq_one
    filter_upwards [hbu hb,c.open_target.mem_nhds hu] with z hz hzt
    change b (A 0 (c.symm z)) • c (A 0 (c.symm z)) = z
    rw [h0,hz,one_smul,c.right_inv hzt]
  have hid : D 0 u = ContinuousLinearMap.id ℝ E := h0f.fderiv_eq.trans (fderiv_id)
  have hlim := short_average dt
  rw [hid] at hlim
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε⁻¹ • (∫ t in (0:ℝ)..ε, D t u) ∈
      range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E) :=
    hlim (ContinuousLinearEquiv.nhds (ContinuousLinearEquiv.refl ℝ E))
  obtain ⟨ε,L,hL⟩ := Filter.Eventually.exists hev
  let F (z : M) := ε⁻¹ • f z
  have hF : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ F :=
    (show ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun _ : M => ε⁻¹) from contMDiff_const).smul hf
  let P (y : M) := ∫ t in (0:ℝ)..ε, F (A t y)
  have hP := smooth_av A hj hs ha F hF ε
  let G := P ∘ c.symm
  have hG : ContDiffOn ℝ ∞ G c.target := (hP.comp_contMDiffOn (contMDiffOn_chart_symm (x := x))).contDiffOn
  have hd' := average_chart c.open_target hu 0 ε (fun t z => f (A t (c.symm z))) D
    (fun z _ => hf.continuous.comp (hj.comp (continuous_id.prodMk continuous_const))) hDc
    (fun t z hz => (hd t z hz).hasFDerivAt)
  have hGd : HasFDerivAt G (L : E →L[ℝ] E) u := by
    rw [hL]
    convert! hd'.const_smul ε⁻¹ using 1
    funext y
    exact intervalIntegral.integral_smul ..
  obtain ⟨j,W,hW,hWg,hjW,hjs,hji⟩ := inverse_patch c.open_target hu hG L hGd
  have hPx : P x ∈ W := by convert! hWg using 1; simp [G,u,c.left_inv hx]
  apply local_generator A h0 (fun y => hj.comp (continuous_id.prodMk continuous_const)) hs ha x F hF ε P hP
    (fun _ => rfl) (c.symm ∘ j) W hW hPx
  · exact contMDiffOn_chart_symm.comp hjs.contMDiffOn hjW
  · filter_upwards [(c.continuousAt hx).tendsto hji,c.open_source.mem_nhds hx] with y hy hy'
    change c.symm (j (P y)) = y
    have eq : G (c y) = P y := congrArg P (c.left_inv hy')
    rw [← eq,hy,c.left_inv hy']
end
end ActionAverage

open scoped Manifold ContDiff
namespace Sprint
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
variable (φ : ℝ → Diffeomorph (𝓡 n) (𝓡 n) M M ∞)
theorem integral_of_zero (hadd : ∀ s t : ℝ, φ (s+t) = (φ t).trans (φ s))
    (V : (x : M) → TangentSpace (𝓡 n) x)
    (h : ∀ x : M, HasMFDerivAt 𝓘(ℝ,ℝ) (𝓡 n) (fun u : ℝ => φ u x) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V x))) (x : M) :
    IsMIntegralCurve (fun u : ℝ => φ u x) V := by
  intro t
  have eqf : (fun s : ℝ => φ (s-t) (φ t x)) = (fun s : ℝ => φ s x) := by
    funext s
    have e := congrArg (fun f : Diffeomorph (𝓡 n) (𝓡 n) M M ∞ => f x) (hadd (s-t) t)
    simpa using e.symm
  have hd : HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun s : ℝ => s-t) t
      (1 : ℝ →L[ℝ] ℝ) :=
    ((hasFDerivAt_id t).sub_const t).hasMFDerivAt
  have hh := h (φ t x)
  have shift (a : ℝ) (ha : a = 0) : HasMFDerivAt 𝓘(ℝ,ℝ) (𝓡 n) (fun u : ℝ => φ u (φ t x)) a
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V (φ t x))) := by subst a; exact hh
  have hc := (shift (t-t) (sub_self t)).comp (f := fun s : ℝ => s-t) t hd
  change HasMFDerivAt _ _ (fun s : ℝ => φ (s-t) (φ t x)) t _ at hc
  rw [eqf] at hc
  exact hc.congr_mfderiv (ContinuousLinearMap.ext fun _ => rfl)
end Sprint

open scoped Manifold ContDiff
theorem OMA.solution : @OMA.S_mo_512153.claim := by
  intro n M _ _ _ _ _ _ φ h
  obtain ⟨hz,ha,hc⟩ := h
  have heval : Continuous (fun p : ℝ × M => φ p.1 p.2) := by
    let ψ : ℝ → ContinuousMap M M := fun t => ⟨φ t, (φ t).continuous⟩
    change Continuous (fun p : ℝ × M => ψ p.1 p.2)
    fun_prop (disch := exact hc)
  let A (t : ℝ) (x : M) := φ t x
  have h0 (x : M) : A 0 x = x := congrArg (fun f : Diffeomorph (𝓡 n) (𝓡 n) M M ∞ => f x) hz
  have law (s t : ℝ) (x : M) : A s (A t x) = A (s+t) x :=
    (congrArg (fun f : Diffeomorph (𝓡 n) (𝓡 n) M M ∞ => f x) (ha s t)).symm
  have gen := ActionAverage.generator_at (E := EuclideanSpace ℝ (Fin n)) A h0 heval (fun t => (φ t).contMDiff) law
  let V (y : M) : TangentSpace (𝓡 n) y := mfderiv 𝓘(ℝ,ℝ) (𝓡 n) (fun u => A u y) 0 1
  refine ⟨V,fun y => (gen y).2,Sprint.integral_of_zero φ ha V ?_⟩
  intro y
  apply (gen y).1.hasMFDerivAt.congr_mfderiv
  apply ContinuousLinearMap.ext_ring
  change _ = (1:ℝ) • V y
  exact (one_smul ℝ (V y)).symm
