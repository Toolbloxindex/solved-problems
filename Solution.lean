module

public import Mathlib

/-!
# A size bound for farthest-point cliques on convex surfaces

There is a cardinality beyond which a compact convex body with nonempty interior in three dimensions cannot have that many points that are pairwise farthest from one another in the intrinsic boundary distance.

Mathematical source: https://mathoverflow.net/questions/511494
-/

@[expose] public section

namespace OMA.S_mo_511494

/-- Intrinsic boundary distance, computed by taking the infimum of the Euclidean lengths
of continuous boundary paths between the two points. -/
noncomputable def surfaceEDist {C : Set (EuclideanSpace ℝ (Fin 3))}
    (p q : frontier C) : ENNReal :=
  sInf (Set.range fun γ : Path p q => eVariationOn (fun t : unitInterval => γ t) Set.univ)

/-- The proposition from the audited LeftToSolve statement. -/
abbrev claim : Prop :=
    ∀ k : ℕ, (4 ≤ k →
    ∃ C : Set (EuclideanSpace ℝ (Fin 3)),
      IsCompact C ∧ Convex ℝ C ∧ (interior C).Nonempty ∧
      ∃ clique : Finset (frontier C), clique.card = k ∧
        ∀ p : frontier C, (p ∈ clique →
          ∀ q : frontier C, ((q ∈ clique ∧ q ≠ p) →
            ∀ r : frontier C, surfaceEDist p r ≤ surfaceEDist p q)))

end OMA.S_mo_511494

-- sprint: S69
-- model: gpt-6.2-astra

open Set
open scoped InnerProductSpace
abbrev E := EuclideanSpace ℝ (Fin 3)

theorem projection_contraction {x y p q : E}
    (hp : ⟪x-p, q-p⟫_ℝ ≤ 0) (hq : ⟪y-q, p-q⟫_ℝ ≤ 0) :
    dist p q ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  have h : ⟪x-y, p-q⟫_ℝ ≥ ‖p-q‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    have hn : q-p = -(p-q) := by abel
    rw [hn, inner_neg_right] at hp
    have he : x-y = (x-p) + (p-q) - (y-q) := by abel
    rw [he, inner_sub_left, inner_add_left]
    linarith
  by_contra! hlt
  nlinarith [real_inner_le_norm (x-y) (p-q), norm_nonneg (x-y),
    mul_pos (sub_pos.mpr hlt) (lt_of_le_of_lt (norm_nonneg _) hlt)]

theorem ambient_lower {C : Set E} (p q : frontier C) :
    edist p q ≤ sInf (Set.range fun γ : Path p q =>
      eVariationOn (fun t : unitInterval => γ t) Set.univ) := by
  apply le_sInf
  rintro _ ⟨γ, rfl⟩
  simpa using eVariationOn.edist_le (fun t : unitInterval => γ t)
    (Set.mem_univ (0 : unitInterval)) (Set.mem_univ (1 : unitInterval))

open Metric InnerProductSpace AffineMap
theorem normal_at {C : Set E} (hc : Convex ℝ C) (hi : (interior C).Nonempty)
    (p : frontier C) :
    ∃ n : E, ‖n‖ = 1 ∧ ∀ z ∈ C, ⟪n, z-p.val⟫_ℝ ≤ 0 := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hc.interior isOpen_interior p.prop.2
  have hC (z : E) (hz : z ∈ C) : f z ≤ f p := by
    have hz' : z ∈ closure (interior C) := by
      rw [hc.closure_interior_eq_closure_of_nonempty_interior hi]
      exact subset_closure hz
    exact closure_minimal (t := {w : E | f w ≤ f p}) (fun w hw => (hf w hw).le)
      (isClosed_le f.continuous continuous_const) hz'
  let v := (toDual ℝ E).symm f
  have hv : v ≠ 0 := by
    intro he
    obtain ⟨a, ha⟩ := hi
    have hz (x : E) : f x = 0 := by
      rw [← toDual_symm_apply, show (toDual ℝ E).symm f = 0 from he, inner_zero_left]
    simpa [hz] using hf a ha
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · simp [norm_smul, hv]
  · intro z hz
    rw [real_inner_smul_left, inner_sub_right]
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    simpa [v, toDual_symm_apply] using sub_nonpos.mpr (hC z hz)

theorem projection_exists {C : Set E} (hc : Convex ℝ C) (hk : IsCompact C)
    (hne : C.Nonempty) :
    ∃ P : (Cᶜ : Set E) → frontier C, LipschitzWith 1 P ∧
      ∀ x : (Cᶜ : Set E), ∀ z ∈ C, ⟪x.val - (P x).val, z - (P x).val⟫_ℝ ≤ 0 := by
  classical
  have hex (x : (Cᶜ : Set E)) : ∃ p : frontier C, infDist x.val C = dist x.val p.val := by
    obtain ⟨p,hp,he⟩ := exists_mem_frontier_infDist_compl_eq_dist x.prop
      (show Cᶜ ≠ univ by simpa using hne.ne_empty)
    exact ⟨⟨p, by simpa using hp⟩, by simpa using he⟩
  choose P hP using hex
  have memC (p : frontier C) : p.val ∈ C := by simpa only [hk.isClosed.closure_eq] using p.prop.1
  have hv (x : (Cᶜ : Set E)) := (norm_eq_iInf_iff_real_inner_le_zero hc (memC (P x))).mp
    (by simpa only [Metric.infDist_eq_iInf, dist_eq_norm] using (hP x).symm)
  refine ⟨P, LipschitzWith.of_dist_le_mul (fun x y => ?_), hv⟩
  rw [NNReal.coe_one, one_mul]
  change dist (P x).val (P y).val ≤ dist x.val y.val
  exact projection_contraction (hv x _ (memC (P y))) (hv y _ (memC (P x)))

theorem path_bound {C : Set E} {P : (Cᶜ : Set E) → frontier C} (hP : LipschitzWith 1 P)
    {x y : (Cᶜ : Set E)} (seg : ∀ t : unitInterval, lineMap x.val y.val (t:ℝ) ∉ C) :
    sInf (Set.range fun γ : Path (P x) (P y) =>
      eVariationOn (fun t : unitInterval => γ t) Set.univ) ≤ edist x y := by
  let f (t : unitInterval) : (Cᶜ : Set E) := ⟨lineMap x.val y.val (t:ℝ), seg t⟩
  have hl : LipschitzWith (nndist x y) f := LipschitzWith.of_dist_le_mul fun a b => by
    change dist (lineMap x.val y.val (a:ℝ)) (lineMap x.val y.val (b:ℝ)) ≤ _
    rw [dist_lineMap_lineMap, mul_comm]; exact le_rfl
  let g : Path (P x) (P y) := {
    toFun := fun t => P (f t)
    continuous_toFun := hP.continuous.comp hl.continuous
    source' := by congr 1; apply Subtype.ext; simp [f]
    target' := by congr 1; apply Subtype.ext; simp [f] }
  refine (sInf_le (mem_range_self g)).trans ?_
  have hlg : LipschitzWith (nndist x y) g := by
    change LipschitzWith _ (P ∘ f)
    simpa using hP.comp hl
  have hvar : eVariationOn (id : unitInterval → unitInterval) univ ≤ 1 := by
    have he := eVariationOn.comp_le_of_monotoneOn (id : ℝ → ℝ)
      ((↑) : unitInterval → ℝ) (s := Set.Icc 0 1) (t := univ)
      (fun _ _ _ _ hab => hab) (fun t _ => t.prop)
    rw [eVariationOn_id_Icc] at he
    simp only [sub_zero, ENNReal.ofReal_one] at he
    exact he
  calc eVariationOn (fun t : unitInterval => g t) univ
      ≤ (nndist x y : ENNReal) * eVariationOn (id : unitInterval → unitInterval) univ :=
        hlg.lipschitzOnWith.comp_eVariationOn_le (Set.mapsTo_univ _ _)
    _ ≤ _ := by simpa using mul_le_mul_right hvar (nndist x y : ENNReal)

theorem lift_point {C : Set E} (hc : Convex ℝ C) (hk : IsCompact C)
    (hi : (interior C).Nonempty) (p : frontier C) {R : ℝ} (hR : 0 < R) :
    ∃ x : (Cᶜ : Set E), dist x.val p.val = R ∧
        ∀ z ∈ C, ⟪x.val - p.val, z - p.val⟫_ℝ ≤ 0 := by
  obtain ⟨n, hn, hsupport⟩ := normal_at hc hi p
  let x := R • n + p.val
  have hx : x - p.val = R • n := by simp [x]
  have hvar (z) (hz : z ∈ C) : ⟪x - p.val, z - p.val⟫_ℝ ≤ 0 := by
    rw [hx, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hR.le (hsupport _ hz)
  have he : dist x p.val = R := by simp [dist_eq_norm, hx, norm_smul, hn, abs_of_pos hR]
  refine ⟨⟨x, fun hin => ?_⟩, he, hvar⟩
  have hnz := hvar x hin
  rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, he] at hnz
  nlinarith

theorem small_chord {C : Set E} (hc : Convex ℝ C) (hk : IsCompact C)
    (P : (Cᶜ : Set E) → frontier C) (hP : LipschitzWith 1 P)
    (hv : ∀ x : (Cᶜ : Set E), ∀ z ∈ C, ⟪x.val - (P x).val, z - (P x).val⟫_ℝ ≤ 0)
    {p q : frontier C} {x y : (Cᶜ : Set E)}
    (hx : ∀ z ∈ C, ⟪x.val-p.val, z-p.val⟫_ℝ ≤ 0)
    (hy : ∀ z ∈ C, ⟪y.val-q.val, z-q.val⟫_ℝ ≤ 0)
    (hxy : dist x.val y.val < dist x.val p.val) :
    sInf (Set.range fun γ : Path p q =>
      eVariationOn (fun t : unitInterval => γ t) Set.univ) ≤ edist x y := by
  have memC (p : frontier C) : p.val ∈ C := by simpa only [hk.isClosed.closure_eq] using p.prop.1
  have eqP {u : (Cᶜ : Set E)} {w : frontier C} (hw : ∀ z ∈ C, ⟪u.val-w.val,z-w.val⟫_ℝ ≤ 0) : P u = w := by
    apply Subtype.ext
    apply dist_le_zero.mp
    simpa using projection_contraction (hv u _ (memC w)) (hw _ (memC (P u)))
  have he := (norm_eq_iInf_iff_real_inner_le_zero hc (memC p)).mpr hx
  have hmin : dist x.val p.val = infDist x.val C := by
    simpa [infDist_eq_iInf, dist_eq_norm] using he
  have hseg (t : unitInterval) : lineMap x.val y.val (t:ℝ) ∉ C := by
    intro ht
    have hh := infDist_le_dist_of_mem ht (x := x.val)
    rw [← hmin, dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg t.prop.1] at hh
    nlinarith [mul_le_mul_of_nonneg_right t.prop.2 (dist_nonneg (x := x.val) (y := y.val))]
  rw [← eqP (u := x) (w := p) hx, ← eqP (u := y) (w := q) hy]
  exact path_bound hP hseg

open OMA.S_mo_511494
theorem OMA.disproof : ¬ (@OMA.S_mo_511494.claim) := by
  classical
  intro H
  obtain ⟨T, ht, hcover⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (0:E) 2).totallyBounded (1/8) (by norm_num)
  let N := ht.toFinset.card
  obtain ⟨C,hk,hc,hi,S,hcard,hfar⟩ := H (N+4) (by omega)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨b,hb,hbmax⟩ := S.exists_max_image (fun w : frontier C => dist w a)
    (show S.Nonempty from ⟨a,ha⟩)
  let R := dist b a
  have hR : 0 < R := by
    obtain ⟨u,hu,hu'⟩ := S.exists_mem_ne (a := a) (by omega)
    exact (dist_pos.mpr hu').trans_le (hbmax u hu)
  obtain ⟨P,hP,hv⟩ := projection_exists hc hk (hi.mono interior_subset)
  choose x he hs using (fun p : frontier C => lift_point hc hk hi p hR)
  let f (p : frontier C) : E := R⁻¹ • ((x p).val - a.val)
  have hnorm (p) (hp : p ∈ S) : f p ∈ closedBall 0 2 := by
    have hdist := dist_triangle (x p).val p.val a.val
    have hl := hbmax p hp
    change dist p.val a.val ≤ R at hl
    rw [he] at hdist
    rw [mem_closedBall, dist_zero_right]
    change ‖R⁻¹ • ((x p).val-a.val)‖ ≤ 2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), ← dist_eq_norm]
    rw [inv_mul_eq_div, div_le_iff₀ hR]
    linarith
  have hcenter (p) (hp : p ∈ S) : ∃ t ∈ T, dist (f p) t < 1/8 := by
    simpa using hcover (hnorm p hp)
  let label (p : frontier C) := if hp : p ∈ S then (hcenter p hp).choose else 0
  have spec (p) (hp : p ∈ S) : label p ∈ T ∧ dist (f p) (label p) < 1/8 := by
    simpa [label,hp] using (hcenter p hp).choose_spec
  obtain ⟨p,hp,q,hq,hne,hlabel⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := S) (t := ht.toFinset) (f := label) (by change N < S.card; omega)
    (fun p hp => ht.mem_toFinset.mpr (spec p hp).1)
  have hsmall : dist (f p) (f q) < 1/4 := by
    have h := dist_triangle_right (f p) (f q) (label q)
    linarith [(hlabel ▸ (spec p hp).2 : dist (f p) (label q) < 1/8), (spec q hq).2]
  have hscale : dist (f p) (f q) = dist (x p).val (x q).val / R := by
    simp [f, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, abs_of_pos hR, inv_mul_eq_div]
  rw [hscale, div_lt_iff₀ hR] at hsmall
  have hu := small_chord hc hk P hP hv (hs p) (hs q)
    (by rw [he]; linarith : dist (x p).val (x q).val < dist (x p).val p.val)
  have bound (z : frontier C) : dist p z ≤ dist (x p) (x q) := by
    have hh := (ambient_lower p z).trans ((hfar p hp q ⟨hq,hne.symm⟩ z).trans hu)
    simpa only [edist_dist, ENNReal.ofReal_le_ofReal_iff (dist_nonneg)] using hh
  have Htri := dist_triangle_right b a p
  have Hb := bound b
  have Ha := bound a
  rw [dist_comm p b] at Hb
  rw [dist_comm p a] at Ha
  change dist (x p).val (x q).val < _ at hsmall
  change dist b p ≤ dist (x p).val (x q).val at Hb
  change dist a p ≤ dist (x p).val (x q).val at Ha
  change R ≤ _ at Htri
  linarith
