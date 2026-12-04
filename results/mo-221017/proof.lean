import OMAStatements.S_mo_221017
import Mathlib

open MeasureTheory Set
open scoped BigOperators

namespace OMA.Mo221017

theorem pad_weights {X E ι : Type*} [Nonempty X] [AddCommMonoid E] [Module ℝ E]
    [Fintype ι] {n : ℕ} (hn : Fintype.card ι ≤ n)
    (v : X → E) (x : ι → X) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ (y : Fin n → X) (a : Fin n → ℝ), (∀ j, 0 ≤ a j) ∧
      (∑ j, a j) = (∑ i, w i) ∧ (∑ j, a j • v (y j)) = ∑ i, w i • v (x i) := by
  classical
  let e : ι ↪ Fin n := ⟨(Fin.castLEEmb hn) ∘ (Fintype.equivFin ι),
    (Fin.castLEEmb hn).injective.comp (Fintype.equivFin ι).injective⟩
  let a := Function.extend e w (fun _ => 0)
  let y := Function.extend e x (fun _ => Classical.choice ‹Nonempty X›)
  have ha (i : ι) : a (e i) = w i := e.injective.extend_apply _ _ _
  have hy (i : ι) : y (e i) = x i := e.injective.extend_apply _ _ _
  have ha0 (j : Fin n) (hj : j ∉ range e) : a j = 0 := Function.extend_apply' _ _ _ hj
  have hoff (j : Fin n) (hj : j ∉ Finset.univ.map e) : a j = 0 := by
    apply ha0
    rintro ⟨i, rfl⟩
    exact hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  refine ⟨y, a, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j ∈ range e
    · obtain ⟨i, rfl⟩ := hj
      simpa [ha] using hw i
    · simp [ha0 j hj]
  · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) (fun j _ hj => hoff j hj),
      Finset.sum_map]
    simp only [ha]
  · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))
      (fun j _ hj => show a j • v (y j) = 0 by rw [hoff j hj, zero_smul]), Finset.sum_map]
    simp only [ha, hy]

theorem boundary_representation {X : Type} [Nonempty X]
    (k : ℕ) (v : X → (Fin k → ℝ) × ℝ)
    {p : (Fin k → ℝ) × ℝ} (hp : p ∈ convexHull ℝ (range v))
    (hboundary : p ∉ interior (convexHull ℝ (range v))) :
    ∃ (x : Fin (k+1) → X) (w : Fin (k+1) → ℝ), (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
      (∑ j, w j • v (x j)) = p := by
  classical
  obtain ⟨ι, _, z, w, hz, hind, hw, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hp
  have hcard : Fintype.card ι ≤ k+1 := by
    by_contra! hcard
    have hdim : Module.finrank ℝ ((Fin k → ℝ) × ℝ) = k+1 := by simp
    have hb := hind.card_le_finrank_succ
    have hspan : vectorSpan ℝ (range z) = ⊤ := by
      by_contra h
      have hlt := Submodule.finrank_lt h
      omega
    have : Nonempty ι := by
      by_contra h
      have : IsEmpty ι := not_nonempty_iff.mp h
      simp at hw1
    have htop : affineSpan ℝ (range z) = ⊤ :=
      (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ (range_nonempty z)).2 hspan
    -- Positive coordinates in a full affine basis give an open neighborhood in the hull.
    let b : AffineBasis ι ℝ ((Fin k → ℝ) × ℝ) := ⟨z, hind, htop⟩
    let U : Set ((Fin k → ℝ) × ℝ) := ⋂ i, {q | 0 < b.coord i q}
    have hU : IsOpen U :=
      isOpen_iInter_of_finite fun i =>
        isOpen_lt continuous_const (b.coord i).continuous_of_finiteDimensional
    have hpU : p ∈ U := by
      refine mem_iInter.mpr fun i => ?_
      have hc := b.coord_apply_combination_of_mem (Finset.mem_univ i) hw1
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1] at hc
      change b.coord i (∑ j, w j • z j) = w i at hc
      rw [hsum] at hc
      change 0 < b.coord i p
      rw [hc]
      exact hw i
    have hsub : U ⊆ convexHull ℝ (range v) := by
      intro q hq
      apply convexHull_mono hz
      change q ∈ convexHull ℝ (range b)
      rw [b.convexHull_eq_nonneg_coord]
      exact fun i => (show 0 < b.coord i q from mem_iInter.mp hq i).le
    exact hboundary (interior_maximal hsub hU hpU)
  have hxrange (i : ι) : ∃ x, v x = z i := hz (mem_range_self i)
  choose x hx using hxrange
  obtain ⟨y, a, ha, ha1, has⟩ := pad_weights hcard v x w (fun i => (hw i).le)
  exact ⟨y, a, ha, ha1.trans hw1, by simpa [hx, hsum] using has⟩

theorem isCompact_momentHull {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (k : ℕ) (v : X → (Fin k → ℝ) × ℝ) (hv : Continuous v) :
    IsCompact (convexHull ℝ (range v)) := by
  classical
  -- Carathéodory realizes the hull as an image of the compact parameter space.
  let T := stdSimplex ℝ (Fin (k+2)) ×ˢ (univ : Set (Fin (k+2) → X))
  let F : ((Fin (k+2) → ℝ) × (Fin (k+2) → X)) → (Fin k → ℝ) × ℝ :=
    fun t => ∑ j, t.1 j • v (t.2 j)
  have hc : IsCompact T := (isCompact_stdSimplex ℝ (Fin (k+2))).prod isCompact_univ
  have hF : Continuous F := by
    exact continuous_finsetSum _ (fun j _ =>
      ((continuous_apply j).comp continuous_fst).smul (hv.comp ((continuous_apply j).comp continuous_snd)))
  have heq : F '' T = convexHull ℝ (range v) := by
    ext p
    constructor
    · rintro ⟨⟨w, x⟩, ht, rfl⟩
      change w ∈ stdSimplex ℝ (Fin (k+2)) ∧ x ∈ (univ : Set (Fin (k+2) → X)) at ht
      exact (convex_convexHull ℝ (range v)).sum_mem (fun j _ => ht.1.1 j) ht.1.2
        (fun j _ => subset_convexHull ℝ (range v) (mem_range_self (x j)))
    · intro hp
      obtain ⟨ι, _, z, w, hz, hind, hw, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hp
      have hdim : Module.finrank ℝ ((Fin k → ℝ) × ℝ) = k+1 := by simp
      have hb := hind.card_le_finrank_succ
      have hb' : Module.finrank ℝ (vectorSpan ℝ (range z)) ≤ Module.finrank ℝ ((Fin k → ℝ) × ℝ) :=
        Submodule.finrank_le _
      have hcard : Fintype.card ι ≤ k+2 := by omega
      have hxrange (i : ι) : ∃ x, v x = z i := hz (mem_range_self i)
      choose x hx using hxrange
      obtain ⟨y, a, ha, ha1, has⟩ := pad_weights hcard v x w (fun i => (hw i).le)
      refine ⟨(a, y), ⟨⟨ha, ha1.trans hw1⟩, mem_univ _⟩, ?_⟩
      simpa [F, hx, hsum] using has
  exact heq ▸ hc.image hF

theorem minimizer_notMem_interior (k : ℕ) {C : Set ((Fin k → ℝ) × ℝ)}
    {p : (Fin k → ℝ) × ℝ} (hp : p ∈ C ∩ {y | ∀ i, y.1 i ≤ 0})
    (hmin : IsMinOn Prod.snd (C ∩ {y | ∀ i, y.1 i ≤ 0}) p) :
    p ∉ interior C := by
  intro hi
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp isOpen_interior p hi
  -- Moving only the objective coordinate preserves all the inequalities.
  let q : (Fin k → ℝ) × ℝ := (p.1, p.2 - ε / 2)
  have hq : dist q p < ε := by
    rw [Prod.dist_eq]
    change max (dist p.1 p.1) (dist (p.2 - ε / 2) p.2) < ε
    rw [max_lt_iff, dist_self, Real.dist_eq]
    constructor
    · exact hε
    · rw [show p.2 - ε / 2 - p.2 = -(ε / 2) by ring, abs_neg, abs_of_pos (by positivity)]
      linarith
  have h := hmin (show q ∈ C ∩ {y | ∀ i, y.1 i ≤ 0} from ⟨interior_subset (hb hq), hp.2⟩)
  change p.2 ≤ p.2 - ε / 2 at h
  linarith

end OMA.Mo221017

open OMA.S_mo_221017 OMA.Mo221017

theorem OMA.solution : type_of% @OMA.S_mo_221017.main := by
  classical
  intro X _ _ _ _ k f g hf hg hfeas
  have : Nonempty X := by
    obtain ⟨μ, hm⟩ := hfeas
    let _ : IsProbabilityMeasure μ := hm.1
    exact nonempty_of_isProbabilityMeasure μ
  let v : X → (Fin k → ℝ) × ℝ := fun x => (fun i => g i x, f x)
  have hv : Continuous v := (continuous_pi fun i => hg i).prodMk hf
  let C := convexHull ℝ (range v)
  have hC : IsCompact C := isCompact_momentHull k v hv
  let S := C ∩ {y : (Fin k → ℝ) × ℝ | ∀ i, y.1 i ≤ 0}
  have hineq : IsClosed (⋂ i : Fin k, {y : (Fin k → ℝ) × ℝ | y.1 i ≤ 0}) :=
    isClosed_iInter fun i => isClosed_le ((continuous_apply i).comp continuous_fst) continuous_const
  have hS : IsCompact S := hC.inter_right (by simpa only [ofPred_forall] using hineq)
  have hmoment (μ : Measure X) (hm : feasible X k g μ) :
      ∃ y ∈ S, (∀ i, y.1 i = integral μ (g i)) ∧ y.2 = integral μ f := by
    let _ : IsProbabilityMeasure μ := hm.1
    have hi : Integrable v μ := hv.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace v)
    have hCmem : integral μ v ∈ C :=
      (convex_convexHull ℝ (range v)).integral_mem hC.isClosed
        (Filter.Eventually.of_forall fun x => subset_convexHull ℝ (range v) (mem_range_self x)) hi
    let F : ((Fin k → ℝ) × ℝ) →L[ℝ] (Fin k → ℝ) := ContinuousLinearMap.fst ℝ _ _
    let G : ((Fin k → ℝ) × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ _ _
    have hcoord (i : Fin k) : (integral μ v).1 i = integral μ (g i) := by
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i).comp F).integral_comp_comm hi |>.symm
    have hvalue : (integral μ v).2 = integral μ f := (G.integral_comp_comm hi).symm
    exact ⟨integral μ v, ⟨hCmem, fun i => (hcoord i).trans_le (hm.2 i)⟩, hcoord, hvalue⟩
  have hSn : S.Nonempty := by
    obtain ⟨μ, hm⟩ := hfeas
    obtain ⟨y, hy, _⟩ := hmoment μ hm
    exact ⟨y, hy⟩
  obtain ⟨p, hp, hmin⟩ := hS.exists_isMinOn hSn continuous_snd.continuousOn
  have hpb : p ∉ interior C := minimizer_notMem_interior k hp hmin
  obtain ⟨x, w, hw, hw1, hsum⟩ := boundary_representation k v hp.1 hpb
  have hcoord (i : Fin k) : (∑ j, w j * g i (x j)) = p.1 i := by
    have hh := congrArg (fun y : (Fin k → ℝ) × ℝ => y.1 i) hsum
    simpa [Prod.fst_sum, Finset.sum_apply, v, smul_eq_mul] using hh
  have hvalue : (∑ j, w j * f (x j)) = p.2 := by
    have hh := congrArg (fun y : (Fin k → ℝ) × ℝ => y.2) hsum
    simpa [Prod.snd_sum, v, smul_eq_mul] using hh
  refine ⟨x, w, hw, hw1, fun i => (hcoord i).trans_le (hp.2 i), ?_⟩
  intro μ hm
  obtain ⟨y, hy, _, hyv⟩ := hmoment μ hm
  rw [hvalue, ← hyv]
  exact hmin hy
