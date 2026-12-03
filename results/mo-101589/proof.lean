import OMAStatements.S_mo_101589

namespace MO101589Proof

open Set Metric TopologicalSpace Topology Filter MeasureTheory
open OMA.S_mo_101589

abbrev Plane := ℝ × ℝ

-- A separating functional cannot separate the center from a convex set
-- that approximates the whole ball.
lemma ball_center_mem_of_approx {A B : Set Plane} {x : Plane} {r : ℝ}
    (hr : 0 < r) (hA : ball x r ⊆ A) (hB : Convex ℝ B) (hBc : IsClosed B)
    (hnear : ∀ z ∈ A, ∃ y ∈ B, dist z y < r / 4) : x ∈ B := by
  by_contra hx
  obtain ⟨L, u, hu, hxu⟩ := geometric_hahn_banach_closed_point hB hBc hx
  have hupper (w : Plane) (hw : ‖w‖ < r) : L w < ‖L‖ * (r / 4) := by
    have hz : x + w ∈ A := hA (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hw)
    obtain ⟨y, hy, hdy⟩ := hnear (x + w) hz
    have hb := L.le_opNorm (x + w - y)
    rw [L.map_sub, L.map_add, Real.norm_eq_abs] at hb
    have hc := (le_abs_self (L x + L w - L y)).trans hb
    rw [← dist_eq_norm] at hc
    have hd := mul_le_mul_of_nonneg_left hdy.le (norm_nonneg L)
    linarith [hu y hy, hc.trans hd]
  have hsmall : ‖L‖ ≤ ‖L‖ / 2 := by
    apply L.opNorm_le_bound (by positivity)
    intro w
    by_cases hw : w = 0
    · simp [hw]
    have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let a : ℝ := r / (2 * ‖w‖)
    have ha : 0 < a := by dsimp [a]; positivity
    have hae : a * ‖w‖ = r / 2 := by dsimp [a]; field_simp
    have hscaled : ‖a • w‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg ha.le, hae]
      linarith
    have h1 := (hupper (a • w) hscaled).le
    have h2 := (hupper (-(a • w)) (by simpa only [norm_neg] using hscaled)).le
    rw [L.map_smul, smul_eq_mul] at h1
    rw [L.map_neg, L.map_smul, smul_eq_mul] at h2
    have habs : |a * L w| ≤ ‖L‖ * (r / 4) := abs_le.mpr ⟨by linarith, h1⟩
    rw [abs_mul, abs_of_pos ha] at habs
    rw [Real.norm_eq_abs, ← mul_le_mul_iff_right₀ ha]
    calc
      _ ≤ ‖L‖ * (r / 4) := habs
      _ = (‖L‖ / 2) * (r / 2) := by ring
      _ = _ := by rw [← hae]; ring
  have hL : L = 0 := norm_eq_zero.mp (by linarith [norm_nonneg L])
  obtain ⟨y, hy, _⟩ := hnear x (hA (mem_ball_self hr))
  rw [hL] at hu hxu
  exact lt_asymm (hu y hy) hxu

lemma exists_near_of_dist_lt {A B : NonemptyCompacts Plane} {x : Plane} {r : ℝ}
    (hx : x ∈ (A : Set Plane)) (hr : dist A B < r) :
    ∃ y ∈ (B : Set Plane), dist x y < r :=
  Metric.exists_dist_lt_of_hausdorffDist_lt hx
    (by simpa only [Metric.NonemptyCompacts.dist_eq] using hr)
    (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded A.nonempty B.nonempty
      A.isCompact.isBounded B.isCompact.isBounded)

lemma isClosed_convex_compacts :
    IsClosed {A : NonemptyCompacts Plane | Convex ℝ (A : Set Plane)} := by
  rw [← closure_eq_iff_isClosed]
  apply Subset.antisymm _ subset_closure
  intro A hA x hx y hy a b ha hb hab
  rw [← A.isCompact.isClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨B, hB, hAB⟩ := Metric.mem_closure_iff.mp hA (ε / 2) (by positivity)
  obtain ⟨x', hx', hxx'⟩ := exists_near_of_dist_lt hx hAB
  obtain ⟨y', hy', hyy'⟩ := exists_near_of_dist_lt hy hAB
  have hz' : a • x' + b • y' ∈ (B : Set Plane) := hB hx' hy' ha hb hab
  obtain ⟨z, hz, hzdist⟩ := exists_near_of_dist_lt hz' (by rwa [dist_comm B A])
  refine ⟨z, hz, ?_⟩
  have hcomb : dist (a • x + b • y) (a • x' + b • y') ≤ ε / 2 := by
    calc
      _ ≤ a * dist x x' + b * dist y y' := by
        simp only [dist_eq_norm]
        rw [add_sub_add_comm, ← smul_sub, ← smul_sub]
        simpa [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
          using norm_add_le (a • (x - x')) (b • (y - y'))
      _ ≤ a * (ε / 2) + b * (ε / 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hxx'.le ha) (mul_le_mul_of_nonneg_left hyy'.le hb)
      _ = ε / 2 := by rw [← add_mul, hab, one_mul]
  linarith [dist_triangle (a • x + b • y) (a • x' + b • y') z]

lemma eventually_mem_iff {K : NonemptyCompacts Plane} {ι : Type*} {l : Filter ι}
    {Ks : ι → NonemptyCompacts Plane}
    (hKs : ∀ᶠ n in l, Convex ℝ (Ks n : Set Plane)) (hlim : Tendsto Ks l (𝓝 K))
    {x : Plane} (hx : x ∉ frontier (K : Set Plane)) :
    ∀ᶠ n in l, (x ∈ (Ks n : Set Plane)) ↔ x ∈ (K : Set Plane) := by
  by_cases h : x ∈ (K : Set Plane)
  · have hi : x ∈ interior (K : Set Plane) := by
      by_contra hn
      exact hx ⟨subset_closure h, hn⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
    filter_upwards [Metric.tendsto_nhds.mp hlim (r / 4) (by positivity), hKs] with n hn hconv
    refine iff_of_true ?_ h
    exact ball_center_mem_of_approx hr hball hconv (Ks n).isCompact.isClosed
      (fun z hz => exists_near_of_dist_lt hz (by rw [dist_comm]; exact hn))
  · have hopen : IsOpen ((K : Set Plane)ᶜ) := K.isCompact.isClosed.isOpen_compl
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds h)
    filter_upwards [Metric.tendsto_nhds.mp hlim r hr] with n hn
    refine iff_of_false ?_ h
    intro hn'
    obtain ⟨y, hy, hxy⟩ := exists_near_of_dist_lt hn' hn
    exact (hball (show y ∈ ball x r by rw [mem_ball, dist_comm]; exact hxy)) hy

lemma isCompact_compact_subsets (C : Set Plane) (hC : IsCompact C) :
    IsCompact {K : NonemptyCompacts Plane | (K : Set Plane) ⊆ C} := by
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let embed : NonemptyCompacts C → NonemptyCompacts Plane :=
    NonemptyCompacts.map Subtype.val continuous_subtype_val
  have he : Isometry embed := Isometry.of_dist_eq (fun A B => by
    simp only [embed, Metric.NonemptyCompacts.dist_eq, NonemptyCompacts.coe_map, Metric.hausdorffDist]
    rw [Metric.hausdorffEDist_image isometry_subtype_coe])
  have hRange : Set.range embed = {K : NonemptyCompacts Plane | (K : Set Plane) ⊆ C} := by
    ext K
    constructor
    · rintro ⟨A, rfl⟩ x hx
      change x ∈ (embed A : Set Plane) at hx
      simp only [embed, NonemptyCompacts.coe_map] at hx
      obtain ⟨y, _, rfl⟩ := hx
      exact y.property
    · intro hK
      obtain ⟨x, hx⟩ := K.nonempty
      let S : Set C := Subtype.val ⁻¹' (K : Set Plane)
      have hS : IsCompact S :=
        (K.isCompact.isClosed.preimage continuous_subtype_val).isCompact
      let A : NonemptyCompacts C := ⟨⟨S, hS⟩, ⟨⟨x, hK hx⟩, hx⟩⟩
      refine ⟨A, NonemptyCompacts.ext ?_⟩
      simp only [embed, NonemptyCompacts.coe_map]
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro hy
        exact ⟨⟨y, hK hy⟩, hy, rfl⟩
  rw [← hRange]
  exact isCompact_range he.continuous

noncomputable def binary (A : Set Plane) : Plane → ℝ :=
  A.indicator (fun _ => 1)

lemma binary_convex {A : Set Plane} (hA : Convex ℝ A) : IsConvexBinary (binary A) := by
  refine ⟨fun x => ?_, ?_⟩
  · by_cases hx : x ∈ A
    · exact Or.inr (indicator_of_mem hx _)
    · exact Or.inl (indicator_of_notMem hx _)
  · have hs : Function.support (binary A) = A := by
      ext x
      by_cases hx : x ∈ A <;>
        simp [binary, Function.mem_support, hx]
    rwa [hs]

lemma ae_off_frontier {A : Set Plane} (hA : Convex ℝ A) :
    ∀ᵐ x ∂(volume : Measure Plane), x ∉ frontier A := by
  rw [ae_iff]
  simpa only [not_not, Set.ofPred_mem_eq] using hA.addHaar_frontier (volume : Measure Plane)

lemma continuous_cost (D : Set Plane) [IsFiniteMeasure ((volume : Measure Plane).restrict D)]
    {f : Plane → ℝ} (hf : Integrable f) (hfb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    ContinuousOn (fun K : NonemptyCompacts Plane =>
      ∫ x in D, |f x - binary (K : Set Plane) x|)
      {K : NonemptyCompacts Plane | Convex ℝ (K : Set Plane)} := by
  intro K hK
  apply continuousWithinAt_of_dominated (bound := fun _ => (1 : ℝ))
  · apply Eventually.of_forall
    intro B
    have hfm : AEStronglyMeasurable f ((volume : Measure Plane).restrict D) :=
      hf.restrict.aestronglyMeasurable
    have hBm : AEStronglyMeasurable (binary (B : Set Plane))
        ((volume : Measure Plane).restrict D) :=
      aestronglyMeasurable_const.indicator B.isCompact.isClosed.measurableSet
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hfm.sub hBm).norm
  · apply Eventually.of_forall
    intro B
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    have ⟨h0, h1⟩ := hfb x
    by_cases hx : x ∈ (B : Set Plane)
    · rw [binary, indicator_of_mem hx]
      exact ⟨by linarith, by linarith⟩
    · rw [binary, indicator_of_notMem hx]
      exact ⟨by linarith, by linarith⟩
  · exact integrable_const 1
  · filter_upwards [ae_restrict_of_ae (ae_off_frontier hK)] with x hx
    apply tendsto_nhds_of_eventually_eq
    have hm := eventually_mem_iff (K := K) (Ks := id)
      (l := 𝓝[{B : NonemptyCompacts Plane | Convex ℝ (B : Set Plane)}] K)
      self_mem_nhdsWithin nhdsWithin_le_nhds hx
    filter_upwards [hm] with B hB
    change (x ∈ (B : Set Plane)) ↔ x ∈ (K : Set Plane) at hB
    by_cases h : x ∈ (K : Set Plane)
    · simp only [binary, indicator_of_mem (hB.mpr h), indicator_of_mem h]
    · simp only [binary, indicator_of_notMem (mt hB.mp h), indicator_of_notMem h]

lemma continuous_minimum (R : ℝ) (f : Plane → ℝ) (hf : Integrable f)
    (hfb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    ∃ c : Plane → ℝ, IsConvexBinary c ∧
      ∀ t : Plane → ℝ, IsConvexBinary t → objective R f c ≤ objective R f t := by
  let D : Set Plane := {x : Plane | x.1 ^ 2 + x.2 ^ 2 < R}
  let C : Set Plane := closedBall 0 (|R| + 1)
  have hC : IsCompact C := isCompact_closedBall _ _
  have hCc : Convex ℝ C := convex_closedBall _ _
  have h0C : (0 : Plane) ∈ C := mem_closedBall_self (by positivity)
  have hDC : D ⊆ C := by
    intro x hx
    change x.1 ^ 2 + x.2 ^ 2 < R at hx
    change x ∈ closedBall (0 : Plane) (|R| + 1)
    rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    simp only [Real.norm_eq_abs, abs_le]
    constructor <;> constructor <;>
      nlinarith [le_abs_self R, sq_nonneg x.1, sq_nonneg x.2,
        sq_nonneg (x.1 - 1), sq_nonneg (x.1 + 1),
        sq_nonneg (x.2 - 1), sq_nonneg (x.2 + 1)]
  have hDm : MeasurableSet D := by
    apply IsOpen.measurableSet
    exact isOpen_lt (by fun_prop) continuous_const
  let : IsFiniteMeasure ((volume : Measure Plane).restrict D) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hDC).trans_lt hC.measure_lt_top⟩
  let F : Set (NonemptyCompacts Plane) :=
    {K | (K : Set Plane) ⊆ C ∧ Convex ℝ (K : Set Plane)}
  have hF : IsCompact F := (isCompact_compact_subsets C hC).inter_right
    isClosed_convex_compacts
  let K0 : NonemptyCompacts Plane := {(0 : Plane)}
  have hK0 : K0 ∈ F := by
    change ({(0 : Plane)} : Set Plane) ⊆ C ∧ Convex ℝ ({(0 : Plane)} : Set Plane)
    exact ⟨singleton_subset_iff.mpr h0C, convex_singleton _⟩
  have hcost : ContinuousOn (fun K : NonemptyCompacts Plane =>
      objective R f (binary (K : Set Plane))) F :=
    (continuous_cost D hf hfb).mono (fun _ h => h.2)
  obtain ⟨K, hK, hmin⟩ := hF.exists_isMinOn ⟨K0, hK0⟩ hcost
  refine ⟨binary (K : Set Plane), binary_convex hK.2, ?_⟩
  intro t ht
  let A : Set Plane := Function.support t ∩ C
  have hA : Convex ℝ A := ht.2.inter hCc
  have hAC : closure A ⊆ C := hC.isClosed.closure_subset_iff.mpr inter_subset_right
  have hclose : objective R f (binary (closure A)) = objective R f t := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hDm, ae_restrict_of_ae (ae_off_frontier hA)] with x hx hb
    change |f x - binary (closure A) x| = |f x - t x|
    by_cases h : x ∈ closure A
    · have hi : x ∈ interior A := by
        by_contra hn
        exact hb ⟨h, hn⟩
      have hne : t x ≠ 0 := (interior_subset hi : x ∈ A).1
      rw [binary, indicator_of_mem h, (ht.1 x).resolve_left hne]
    · have hz : t x = 0 := by
        by_contra hn
        exact h (subset_closure ⟨hn, hDC hx⟩)
      rw [binary, indicator_of_notMem h, hz]
  rw [← hclose]
  by_cases hn : (closure A).Nonempty
  · let T : NonemptyCompacts Plane :=
      ⟨⟨closure A, hC.of_isClosed_subset isClosed_closure hAC⟩, hn⟩
    exact hmin (show T ∈ F from ⟨hAC, hA.closure⟩)
  · -- The singleton is a nonempty competitor with the same cost as the empty set.
    have hEmpty : closure A = ∅ := not_nonempty_iff_eq_empty.mp hn
    have hz : objective R f (binary (K0 : Set Plane)) = objective R f (binary ∅) := by
      have hae : ∀ᵐ x ∂(volume : Measure Plane), x ∉ ({(0 : Plane)} : Set Plane) := by
        rw [ae_iff]
        simpa only [not_not, Set.ofPred_mem_eq] using
          (measure_singleton (μ := (volume : Measure Plane)) (0 : Plane))
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (s := D) hae] with x hx
      change |f x - binary {(0 : Plane)} x| = |f x - binary ∅ x|
      rw [binary, indicator_of_notMem hx, binary, indicator_of_notMem (notMem_empty x)]
    rw [hEmpty, ← hz]
    exact hmin hK0

lemma discrete_minimum (N : ℕ) (p : Fin N → Plane) (v : Fin N → ℝ) :
    ∃ S : Finset Plane, ∀ T : Finset Plane,
      discreteCost p v (convexHull ℝ (S : Set Plane)) ≤
        discreteCost p v (convexHull ℝ (T : Set Plane)) := by
  classical
  let trace (P : Set Plane) : Finset (Fin N) := Finset.univ.filter (fun i => p i ∈ P)
  let cost (s : Finset (Fin N)) : ℝ := (∑ i ∈ s, (1 - v i)) + ∑ i ∈ sᶜ, v i
  have hcost (P : Set Plane) : cost (trace P) = discreteCost p v P := by
    have hc : (trace P)ᶜ = Finset.univ.filter (fun i => p i ∉ P) := by
      ext i
      simp [trace]
    simp only [cost, hc, discreteCost, trace]
  let shapes : Finset (Finset (Fin N)) :=
    Finset.univ.filter (fun s => ∃ T : Finset Plane, trace (convexHull ℝ (T : Set Plane)) = s)
  have hm (T : Finset Plane) : trace (convexHull ℝ (T : Set Plane)) ∈ shapes :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨T, rfl⟩⟩
  obtain ⟨s, hs, hmin⟩ := shapes.exists_min_image cost ⟨_, hm ∅⟩
  obtain ⟨S, hS⟩ := (Finset.mem_filter.mp hs).2
  refine ⟨S, fun T => ?_⟩
  rw [← hcost, ← hcost, hS]
  exact hmin _ (hm T)

end MO101589Proof

theorem OMA.solution : type_of% @OMA.S_mo_101589.main := by
  constructor
  · intro R f hf hfb _
    exact MO101589Proof.continuous_minimum R f hf hfb
  · intro N p v _ _
    exact MO101589Proof.discrete_minimum N p v
