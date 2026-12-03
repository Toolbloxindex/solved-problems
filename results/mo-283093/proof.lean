-- sprint: S67
import OMAStatements.S_mo_283093

open Set OMA.S_mo_283093
open scoped RealInnerProductSpace

private def NoThree (S : Set Plane) : Prop :=
  ∀ v : Fin 3 → Plane, Function.Injective v → range v ⊆ S → AffineIndependent ℝ v

private theorem range_three {α : Type*} (a b c : α) : range ![a, b, c] = {a, b, c} := by
  ext x; simp [or_comm, or_left_comm]

private theorem triple_injective {a b c : Plane} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective (![a, b, c] : Fin 3 → Plane) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

private theorem affine_three {S : Set Plane} (h : NoThree S) {a b c : Plane}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    AffineIndependent ℝ ![a, b, c] := by
  apply h _ (triple_injective hab hac hbc)
  rw [range_three]
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl <;> assumption

private theorem noThree_collinear {S : Set Plane} (h : NoThree S) {a b c : Plane}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ Collinear ℝ ({a, b, c} : Set Plane) :=
  affineIndependent_iff_not_collinear_set.mp (affine_three h ha hb hc hab hac hbc)

private theorem plane_span (T : Affine.Simplex ℝ Plane 2) :
    affineSpan ℝ (range T.points) = ⊤ := T.span_eq_top (by simp)

private theorem circle_center (T : Affine.Simplex ℝ Plane 2) {o : Plane} {r : ℝ}
    (hr : ∀ i, dist (T.points i) o = r) :
    o = T.circumcenter ∧ r = T.circumradius := by
  have hm : o ∈ affineSpan ℝ (range T.points) := by rw [plane_span]; trivial
  exact ⟨T.eq_circumcenter_of_dist_eq hm hr, T.eq_circumradius_of_dist_eq hm hr⟩

private theorem insert_circle {S : Set Plane} (T : Affine.Simplex ℝ Plane 2)
    (hT : range T.points ⊆ S) {o : Plane} {r : ℝ}
    (hr : ∀ i, dist (T.points i) o = r) (hempty : ∀ z ∈ S, r ≤ dist z o) :
    o ∈ delaunayStep S ∧ o ∉ S := by
  obtain ⟨ho, hrad⟩ := circle_center T hr
  have hdis : Disjoint S (Metric.ball T.circumcenter T.circumradius) :=
    Set.disjoint_left.mpr fun z hz hb => (not_lt_of_ge (hrad ▸ ho ▸ hempty z hz)) hb
  refine ⟨Or.inr ⟨T, hT, hdis, ho⟩, fun h => ?_⟩
  have hle := hempty o h
  rw [dist_self, hrad] at hle
  exact (not_le_of_gt T.circumradius_pos) hle

private theorem dist_sq_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 2 ≤ b ^ 2 ↔ a ≤ b := by
  constructor
  · intro h
    by_contra! hlt
    nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < a + b by linarith)]
  · intro h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg ha hb)]

private theorem dist_sq_eq_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 2 = b ^ 2 ↔ a = b := by
  rw [le_antisymm_iff, dist_sq_iff ha hb, dist_sq_iff hb ha, le_antisymm_iff]

private theorem bisector_collinear {p q : Plane} (hpq : p ≠ q) :
    Collinear ℝ {o : Plane | dist p o = dist q o} := by
  let L : Plane →ₗ[ℝ] ℝ := (innerSL ℝ (q - p)).toLinearMap
  have hL (z : Plane) : L z = ⟪q - p, z⟫ := rfl
  have hsurj : Function.Surjective L := by
    intro x
    have H : ‖q - p‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpq.symm))
    refine ⟨(x / ‖q - p‖ ^ 2) • (q - p), ?_⟩
    rw [hL, real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ H]
  have hdim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    finrank_euclideanSpace, Fintype.card_fin] at hdim
  obtain ⟨w, hw⟩ := (finrank_le_one_iff (K := ℝ) (V := LinearMap.ker L)).mp (by omega)
  let S : Set Plane := {o | dist p o = dist q o}
  change Collinear ℝ S
  by_cases hS : S.Nonempty
  · obtain ⟨o, ho⟩ := hS
    refine (collinear_iff_of_mem ho).mpr ⟨w, fun z hz => ?_⟩
    have hvalue (v : Plane) (hv : v ∈ S) : 2 * L v = ‖q‖ ^ 2 - ‖p‖ ^ 2 := by
      change dist p v = dist q v at hv
      have hh := congrArg (fun x : ℝ => x ^ 2) hv
      rw [dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real] at hh
      rw [hL, inner_sub_left]
      linarith
    have hmem : z - o ∈ LinearMap.ker L := by
      rw [LinearMap.mem_ker, map_sub]
      linarith [hvalue z hz, hvalue o ho]
    obtain ⟨k, hk⟩ := hw ⟨z - o, hmem⟩
    have hh := congrArg Subtype.val hk
    change k • (w : Plane) = z - o at hh
    exact ⟨k, by change z = k • (w : Plane) + o; rw [hh, sub_add_cancel]⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hS]
    exact collinear_empty ℝ Plane

private theorem slide_gap (p c u z : Plane) (t : ℝ) :
    dist z (c + t • u) ^ 2 - dist p (c + t • u) ^ 2 =
      dist z c ^ 2 - dist p c ^ 2 - t * (2 * ⟪u, z - p⟫) := by
  simp only [dist_eq_norm, norm_sub_sq_real, inner_add_right, real_inner_smul_right,
    inner_sub_right, ← real_inner_comm p u, ← real_inner_comm z u]
  ring

private theorem next_on_bisector {S : Set Plane} (hfin : S.Finite) (hflat : NoThree S)
    {p q : Plane} (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q)
    (c u : Plane) (hc : dist p c = dist q c) (hu : ⟪u, q - p⟫ = 0)
    (hpos : ∃ z ∈ S, 0 < ⟪u, z - p⟫)
    (hzero : ∀ z ∈ S, ⟪u, z - p⟫ = 0 → dist p c ≤ dist z c)
    (hside : (∀ z ∈ S, 0 ≤ ⟪u, z - p⟫) ∨ ∀ z ∈ S, dist p c ≤ dist z c) :
    ∃ o ∈ delaunayStep S, o ∉ S ∧ dist p o = dist q o := by
  let K := S ∩ {z | 0 < ⟪u, z - p⟫}
  let threshold (z : Plane) := (dist z c ^ 2 - dist p c ^ 2) / (2 * ⟪u, z - p⟫)
  obtain ⟨z, hz, hzmin⟩ := K.exists_min_image threshold (hfin.subset inter_subset_left)
    (by obtain ⟨z, hs, hpos⟩ := hpos; exact ⟨z, hs, hpos⟩)
  have hzpos : 0 < ⟪u, z - p⟫ := hz.2
  let t := threshold z
  let o := c + t • u
  have heq : dist p o = dist q o := by
    apply (dist_sq_eq_iff dist_nonneg dist_nonneg).mp
    have H := slide_gap p c u q t
    rw [hu, ← hc] at H
    change dist q o ^ 2 - dist p o ^ 2 = _ at H
    linarith
  have heqz : dist z o = dist p o := by
    apply (dist_sq_eq_iff dist_nonneg dist_nonneg).mp
    have H := slide_gap p c u z t
    change dist z o ^ 2 - dist p o ^ 2 = _ at H
    have ht : t * (2 * ⟪u, z - p⟫) = dist z c ^ 2 - dist p c ^ 2 :=
      div_mul_cancel₀ _ (by positivity)
    linarith
  have hle (x : Plane) (hx : x ∈ S) : dist p o ≤ dist x o := by
    apply (dist_sq_iff dist_nonneg dist_nonneg).mp
    have H := slide_gap p c u x t
    change dist x o ^ 2 - dist p o ^ 2 = _ at H
    rcases lt_trichotomy 0 ⟪u, x - p⟫ with hxpos | hxzero | hxneg
    · have h := hzmin x ⟨hx, hxpos⟩
      change t ≤ (dist x c ^ 2 - dist p c ^ 2) / (2 * ⟪u, x - p⟫) at h
      have hh := (le_div_iff₀ (by positivity : 0 < 2 * ⟪u, x - p⟫)).mp h
      linarith
    · have hh := (dist_sq_iff dist_nonneg dist_nonneg).mpr (hzero x hx hxzero.symm)
      rw [← hxzero] at H
      linarith
    · have hbase := hside.resolve_left (fun h => hxneg.not_ge (h x hx))
      have ht : 0 ≤ t := div_nonneg
        (sub_nonneg.mpr ((dist_sq_iff dist_nonneg dist_nonneg).mpr (hbase z hz.1))) (by positivity)
      have hh := (dist_sq_iff dist_nonneg dist_nonneg).mpr (hbase x hx)
      have hnon := mul_nonpos_of_nonneg_of_nonpos ht (show 2 * ⟪u, x - p⟫ ≤ 0 by linarith)
      linarith
  have hpz : p ≠ z := by
    intro hh
    subst z
    simp at hzpos
  have hqz : q ≠ z := by
    intro hh
    subst z
    linarith
  let T : Affine.Simplex ℝ Plane 2 :=
    ⟨![p, q, z], affine_three hflat hp hq hz.1 hpq hpz hqz⟩
  have hT : range T.points ⊆ S := by
    rw [show range T.points = {p, q, z} from range_three _ _ _]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hp
    · exact hq
    · exact hz.1
  have hdist (i : Fin 3) : dist (T.points i) o = dist p o := by
    fin_cases i <;> first | rfl | exact heq.symm | exact heqz
  obtain ⟨hout, hnot⟩ := insert_circle T hT hdist hle
  exact ⟨o, hout, hnot, heq⟩

private theorem lesser_stage {S : Set Plane} (n : ℕ) :
    sitesAfter S n ⊆ sitesAfter S (n + 1) := Set.subset_union_left

private theorem eqvec_of_triple_range_subset {α : Type*} (v : Fin 3 → α) (hv : Function.Injective v)
    {a b c d : α} (h : range v ⊆ ({a, b, c, d} : Set α)) :
    range v ⊆ ({a, b, c} : Set α) ∨ range v ⊆ {a, b, d} ∨
      range v ⊆ {a, c, d} ∨ range v ⊆ {b, c, d} := by
  have H (s : Set α) : range v ⊆ s ↔ v 0 ∈ s ∧ v 1 ∈ s ∧ v 2 ∈ s := by
    rw [Set.range_subset_iff]
    exact ⟨fun h => ⟨h 0, h 1, h 2⟩, fun h i => by
      fin_cases i <;> first | exact h.1 | exact h.2.1 | exact h.2.2⟩
  have h01 : v 0 ≠ v 1 := hv.ne (by decide)
  have h02 : v 0 ≠ v 2 := hv.ne (by decide)
  have h12 : v 1 ≠ v 2 := hv.ne (by decide)
  simp only [H, Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
  grind

private theorem unit_ne_zero {x : Plane} (hx : ‖x‖ = 1) : x ≠ 0 := by
  intro h
  simp [h] at hx

private theorem inner_unit_bounds {x y : Plane} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : x ≠ y) (hn : x + y ≠ 0) : -1 < ⟪x, y⟫ ∧ ⟪x, y⟫ < 1 := by
  have hp := sq_pos_of_pos (norm_pos_iff.mpr hn)
  have hm := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
  rw [norm_add_sq_real, hx, hy] at hp
  rw [norm_sub_sq_real, hx, hy] at hm
  constructor <;> nlinarith

private theorem no_antipodes {S : Set Plane} (hflat : NoThree S) (h0 : (0 : Plane) ∈ S)
    {x y : Plane} (hxS : x ∈ S) (hyS : y ∈ S) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    x + y ≠ 0 := by
  intro hn
  have he : y = -x := eq_neg_of_add_eq_zero_right hn
  apply noThree_collinear hflat h0 hxS hyS hx.symm hy.symm hxy
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨0, x, fun z hz => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨-1, by simpa using he⟩

private noncomputable def pairCenter (x y : Plane) : Plane :=
  (1 / (2 * (1 + ⟪x, y⟫))) • (x + y)

private theorem pairCenter_comm (x y : Plane) : pairCenter x y = pairCenter y x := by
  rw [pairCenter, pairCenter, real_inner_comm x y, add_comm x y]

private theorem pairCenter_dot {x y : Plane} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h : -1 < ⟪x, y⟫) :
    ⟪x, pairCenter x y⟫ = 1 / 2 ∧ ⟪y, pairCenter x y⟫ = 1 / 2 := by
  have hp : (1 + ⟪x, y⟫) ≠ 0 := by linarith
  constructor
  · simp only [pairCenter, real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, hx]
    field_simp
  · simp only [pairCenter, real_inner_smul_right, inner_add_right, real_inner_comm x y,
      real_inner_self_eq_norm_sq, hy]
    field_simp
    ring

private theorem pairCenter_dist {x y : Plane} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h : -1 < ⟪x, y⟫) :
    dist x (pairCenter x y) = ‖pairCenter x y‖ ∧
    dist y (pairCenter x y) = ‖pairCenter x y‖ := by
  obtain ⟨h₁, h₂⟩ := pairCenter_dot hx hy h
  constructor
  · apply (dist_sq_eq_iff dist_nonneg (norm_nonneg _)).mp
    rw [dist_eq_norm, norm_sub_sq_real, h₁, hx]
    ring
  · apply (dist_sq_eq_iff dist_nonneg (norm_nonneg _)).mp
    rw [dist_eq_norm, norm_sub_sq_real, h₂, hy]
    ring

private def Good (x y z : Plane) : Prop := ⟪x + y, z⟫ ≤ 1 + ⟪x, y⟫

private theorem good_swap (x y z : Plane) : Good x y z ↔ Good y x z := by
  rw [Good, Good, real_inner_comm x y, add_comm x y]

private theorem pairCenter_empty {x y z : Plane} (hz : ‖z‖ = 1) (h : -1 < ⟪x, y⟫) :
    ‖pairCenter x y‖ ≤ dist z (pairCenter x y) ↔ Good x y z := by
  have hp : 0 < 2 * (1 + ⟪x, y⟫) := by linarith
  have hd : ⟪z, pairCenter x y⟫ = ⟪x + y, z⟫ / (2 * (1 + ⟪x, y⟫)) := by
    rw [pairCenter, real_inner_smul_right, real_inner_comm (x + y) z, one_div, inv_mul_eq_div]
  rw [← dist_sq_iff (norm_nonneg _) dist_nonneg, dist_eq_norm, norm_sub_sq_real, hz, hd, Good]
  constructor
  · intro H
    have H' : ⟪x + y, z⟫ / (2 * (1 + ⟪x, y⟫)) ≤ 1 / 2 := by linarith only [H]
    rw [div_le_iff₀ hp] at H'
    linarith only [H']
  · intro H
    have H' : ⟪x + y, z⟫ / (2 * (1 + ⟪x, y⟫)) ≤ 1 / 2 := by
      rw [div_le_iff₀ hp]
      linarith only [H]
    linarith only [H']

private theorem stage_one {a b c : Plane} (hind : AffineIndependent ℝ ![a, b, c])
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    sitesAfter ({a, b, c} : Set Plane) 1 = {0, a, b, c} := by
  let S : Set Plane := {a, b, c}
  change delaunayStep S = _
  have hn (z : Plane) (hz : z ∈ S) : dist z 0 = 1 := by
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl <;> simpa
  let T : Affine.Simplex ℝ Plane 2 := ⟨![a,b,c], hind⟩
  have ht : range T.points ⊆ S := by rw [show range T.points = S from range_three _ _ _]
  have h0 := (insert_circle T ht (fun i => hn _ (ht (mem_range_self i)))
    (fun z hz => (hn z hz).ge)).1
  apply Set.Subset.antisymm
  · intro z hz
    rcases hz with hz | ⟨U, hU, _, rfl⟩
    · exact Or.inr hz
    · have h := (circle_center U (fun i => hn _ (hU (mem_range_self i)))).1
      exact Or.inl h.symm
  · rintro z (rfl | hz)
    · exact h0
    · exact Or.inl hz

private theorem insert_pairCenter {a b c : Plane} (hflat : NoThree ({0,a,b,c} : Set Plane))
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hab : a ≠ b)
    (hpos : -1 < ⟪a,b⟫) (hgood : Good a b c) :
    pairCenter a b ∈ delaunayStep ({0,a,b,c} : Set Plane) ∧
      pairCenter a b ∉ ({0,a,b,c} : Set Plane) := by
  let S : Set Plane := {0,a,b,c}
  have Tind : AffineIndependent ℝ ![0,a,b] :=
    affine_three hflat (by simp) (by simp) (by simp)
      (unit_ne_zero ha).symm (unit_ne_zero hb).symm hab
  let T : Affine.Simplex ℝ Plane 2 := ⟨![0,a,b], Tind⟩
  have hT : range T.points ⊆ S := by
    rw [show range T.points = {0,a,b} from range_three _ _ _]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> simp [S]
  obtain ⟨h₁, h₂⟩ := pairCenter_dist ha hb hpos
  have hdist (i : Fin 3) : dist (T.points i) (pairCenter a b) = ‖pairCenter a b‖ := by
    fin_cases i
    · simp [T, dist_comm]
    · exact h₁
    · exact h₂
  apply insert_circle T hT hdist
  intro z hz
  simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · simp [dist_comm]
  · exact h₁.ge
  · exact h₂.ge
  · exact (pairCenter_empty hc hpos).2 hgood

private theorem classify_second_stage {a b c z : Plane}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab : -1 < ⟪a,b⟫) (hac : -1 < ⟪a,c⟫) (hbc : -1 < ⟪b,c⟫)
    (hz : z ∈ delaunayStep ({0,a,b,c} : Set Plane)) :
    z ∈ ({0,a,b,c} : Set Plane) ∨ (z = pairCenter a b ∧ Good a b c) ∨
      (z = pairCenter a c ∧ Good a c b) ∨ (z = pairCenter b c ∧ Good b c a) := by
  rcases hz with hz | ⟨T, hT, hdist, rfl⟩
  · exact Or.inl hz
  have H (x y w : Plane) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hw : ‖w‖ = 1)
      (hp : -1 < ⟪x,y⟫) (hsub : range T.points ⊆ {0,x,y})
      (hwS : w ∈ ({0,a,b,c} : Set Plane)) :
      T.circumcenter = pairCenter x y ∧ Good x y w := by
    obtain ⟨h₁, h₂⟩ := pairCenter_dist hx hy hp
    have ht (i : Fin 3) : dist (T.points i) (pairCenter x y) = ‖pairCenter x y‖ := by
      have hh := hsub (mem_range_self i)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hh
      rcases hh with hh | hh | hh <;> rw [hh]
      · simp [dist_comm]
      · exact h₁
      · exact h₂
    obtain ⟨ho, hr⟩ := circle_center T ht
    refine ⟨ho.symm, (pairCenter_empty hw hp).1 ?_⟩
    rw [hr, ho]
    exact not_lt.mp (fun h => Set.disjoint_left.mp hdist hwS h)
  rcases eqvec_of_triple_range_subset T.points T.independent.injective hT with hab' | hac' | hbc' | hlast
  · exact Or.inr (Or.inl (H a b c ha hb hc hab hab' (by simp)))
  · exact Or.inr (Or.inr (Or.inl (H a c b ha hc hb hac hac' (by simp))))
  · exact Or.inr (Or.inr (Or.inr (H b c a hb hc ha hbc hbc' (by simp))))
  · have hnorm (i : Fin 3) : dist (T.points i) 0 = 1 := by
      have hi := hlast (mem_range_self i)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
      rcases hi with hi | hi | hi <;> simp [hi, ha, hb, hc]
    exact Or.inl (Or.inl (circle_center T hnorm).1.symm)

private theorem finite_second_stage {a b c : Plane} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (hab : -1 < ⟪a,b⟫) (hac : -1 < ⟪a,c⟫) (hbc : -1 < ⟪b,c⟫) :
    (delaunayStep ({0,a,b,c} : Set Plane)).Finite := by
  have hfin : ({0,a,b,c,pairCenter a b,pairCenter a c,pairCenter b c} : Set Plane).Finite :=
    by simp
  refine hfin.subset fun z hz => ?_
  have h := classify_second_stage ha hb hc hab hac hbc hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
  tauto

private theorem bisector_contradiction {S : Set Plane} (hflat : NoThree (delaunayStep S))
    {p q u v w : Plane} (hpq : p ≠ q) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v)
    (hw : w ∈ delaunayStep S) (hwn : w ∉ S)
    (h₁ : dist p u = dist q u) (h₂ : dist p v = dist q v) (h₃ : dist p w = dist q w) :
    False := by
  have hcol : Collinear ℝ ({u,v,w} : Set Plane) := (bisector_collinear hpq).subset (by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption)
  exact noThree_collinear hflat (Or.inl hu) (Or.inl hv) hw huv
    (fun h => hwn (h ▸ hu)) (fun h => hwn (h ▸ hv)) hcol

private theorem normal_toward_site {S : Set Plane} (hflat : NoThree S) {p q z : Plane}
    (hp : p ∈ S) (hq : q ∈ S) (hz : z ∈ S) (hpq : p ≠ q) (hpz : p ≠ z) (hqz : q ≠ z) :
    ∃ u : Plane, ⟪u,q-p⟫ = 0 ∧ 0 < ⟪u,z-p⟫ := by
  let v := q - p
  let w := z - p
  let t := ⟪w,v⟫ / ‖v‖ ^ 2
  let u := w - t • v
  have hv : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpq.symm))
  have hu : ⟪u,v⟫ = 0 := by
    simp only [u, t, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hv, sub_self]
  have une : u ≠ 0 := by
    intro h
    have H : z - p = t • (q - p) := sub_eq_zero.mp h
    apply noThree_collinear hflat hp hq hz hpq hpz hqz
    apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
    refine ⟨p, q - p, fun x hx => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h | h | h <;> rw [h]
    · exact ⟨0, by simp⟩
    · exact ⟨1, by change q = (1 : ℝ) • (q - p) + p; simp⟩
    · exact ⟨t, by change z = t • (q - p) + p; rw [← H, sub_add_cancel]⟩
  have he : w = u + t • v := by simp only [u, sub_add_cancel]
  refine ⟨u, hu, ?_⟩
  change 0 < ⟪u,w⟫
  rw [he, inner_add_right, real_inner_smul_right, hu, mul_zero, add_zero, real_inner_self_eq_norm_sq]
  exact pow_pos (norm_pos_iff.mpr une) 2

private theorem pairCenter_norm_sq {a b : Plane} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (h : -1 < ⟪a,b⟫) : ‖pairCenter a b‖ ^ 2 = 1 / (2 * (1 + ⟪a,b⟫)) := by
  obtain ⟨h₁,h₂⟩ := pairCenter_dot ha hb h
  calc
    ‖pairCenter a b‖ ^ 2 =
        ⟪(1 / (2 * (1 + ⟪a,b⟫))) • (a+b),pairCenter a b⟫ :=
      (real_inner_self_eq_norm_sq _).symm
    _ = _ := by
      rw [real_inner_smul_left, inner_add_left, h₁, h₂]
      ring

private theorem midpoint_gap (a z : Plane) :
    dist z ((1/2 : ℝ) • a) ^ 2 - dist 0 ((1/2 : ℝ) • a) ^ 2 =
      ‖z‖ ^ 2 - ⟪a,z⟫ := by
  simp only [dist_eq_norm, norm_sub_sq_real, norm_zero, inner_zero_left, real_inner_smul_right,
    ← real_inner_comm z a]
  ring

private theorem acute_vertex_contradiction {a b c : Plane}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hind : AffineIndependent ℝ ![a,b,c])
    (hab : -1 < ⟪a,b⟫) (hac : -1 < ⟪a,c⟫) (hbc : -1 < ⟪b,c⟫)
    (hAB : Good a b c) (hAC : Good a c b)
    (hba : ⟪a,b⟫ ≤ 0) (hca : ⟪a,c⟫ ≤ 0)
    (hflat₁ : NoThree ({0,a,b,c} : Set Plane))
    (hflat₂ : NoThree (delaunayStep ({0,a,b,c} : Set Plane)))
    (hflat₃ : NoThree (delaunayStep (delaunayStep ({0,a,b,c} : Set Plane)))) : False := by
  let S := delaunayStep ({0,a,b,c} : Set Plane)
  have aNeB : a ≠ b := hind.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
  have aNeC : a ≠ c := hind.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
  have h0S : (0 : Plane) ∈ S := Or.inl (by simp)
  have haS : a ∈ S := Or.inl (by simp)
  have hbS : b ∈ S := Or.inl (by simp)
  have h1 : pairCenter a b ∈ S := (insert_pairCenter hflat₁ ha hb hc aNeB hab hAB).1
  have hflat₁' : NoThree ({0,a,c,b} : Set Plane) := by
    simpa only [Set.pair_comm b c] using hflat₁
  have h2 : pairCenter a c ∈ S := by
    simpa only [S, Set.pair_comm c b] using
      (insert_pairCenter hflat₁' ha hc hb aNeC hac hAC).1
  have hcne : pairCenter a b ≠ pairCenter a c := by
    intro H
    let T : Affine.Simplex ℝ Plane 2 := ⟨![a,b,c], hind⟩
    obtain ⟨distA, distB⟩ := pairCenter_dist ha hb hab
    obtain ⟨_, distC⟩ := pairCenter_dist ha hc hac
    have d0 (i : Fin 3) : dist (T.points i) 0 = 1 := by
      rw [dist_zero_right]
      fin_cases i <;> first | exact ha | exact hb | exact hc
    have d1 (i : Fin 3) : dist (T.points i) (pairCenter a b) = ‖pairCenter a b‖ := by
      fin_cases i
      · exact distA
      · exact distB
      · rw [H]
        exact distC
    have he := (circle_center T d1).1.trans (circle_center T d0).1.symm
    have h := (pairCenter_dot ha hb hab).1
    rw [he, inner_zero_right] at h
    norm_num at h
  let mid := (1 / 2 : ℝ) • a
  have hm : dist 0 mid = dist a mid := by
    apply (dist_sq_eq_iff dist_nonneg dist_nonneg).mp
    have H := midpoint_gap a a
    change dist a mid ^ 2 - dist 0 mid ^ 2 = _ at H
    rw [real_inner_self_eq_norm_sq] at H
    linarith
  have hEmpty (z : Plane) (hz : z ∈ S) : dist 0 mid ≤ dist z mid := by
    apply (dist_sq_iff dist_nonneg dist_nonneg).mp
    suffices h : ⟪a,z⟫ ≤ ‖z‖ ^ 2 by
      have H := midpoint_gap a z
      change dist z mid ^ 2 - dist 0 mid ^ 2 = _ at H
      linarith
    have hunit (x : Plane) (hx : ‖x‖ = 1) : ⟪a,x⟫ ≤ ‖x‖ ^ 2 := by
      simpa [ha,hx] using real_inner_le_norm a x
    have hpair (x : Plane) (hx : ‖x‖ = 1) (hp : -1 < ⟪a,x⟫) (hn : ⟪a,x⟫ ≤ 0) :
        ⟪a,pairCenter a x⟫ ≤ ‖pairCenter a x‖ ^ 2 := by
      rw [(pairCenter_dot ha hx hp).1, pairCenter_norm_sq ha hx hp,
        le_div_iff₀ (by linarith : 0 < 2 * (1 + ⟪a,x⟫))]
      linarith
    rcases classify_second_stage ha hb hc hab hac hbc hz with he | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with h | h | h | h <;> rw [h]
      · simp
      · exact hunit a ha
      · exact hunit b hb
      · exact hunit c hc
    · exact hpair b hb hab hba
    · exact hpair c hc hac hca
    · have hdot : ⟪a,pairCenter b c⟫ ≤ 0 := by
        simp only [pairCenter, real_inner_smul_right, inner_add_right]
        have hd : 0 ≤ 2 * (1 + ⟪b,c⟫) := by linarith
        exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one hd) (add_nonpos hba hca)
      exact hdot.trans (sq_nonneg _)
  obtain ⟨u, hu, hup⟩ := normal_toward_site hflat₂ h0S haS hbS
    (unit_ne_zero ha).symm (unit_ne_zero hb).symm aNeB
  obtain ⟨w, hw, hnot, hwEq⟩ := next_on_bisector (finite_second_stage ha hb hc hab hac hbc)
    hflat₂ h0S haS (unit_ne_zero ha).symm mid u hm hu ⟨b,hbS,hup⟩
    (fun z hz _ => hEmpty z hz) (Or.inr hEmpty)
  exact bisector_contradiction hflat₃ (unit_ne_zero ha).symm h1 h2 hcne hw hnot
    (by rw [dist_zero_left]; exact (pairCenter_dist ha hb hab).1.symm)
    (by rw [dist_zero_left]; exact (pairCenter_dist ha hc hac).1.symm) hwEq

private theorem obtuse_vertex_contradiction {a b c : Plane}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hacNe : a ≠ c)
    (hab : -1 < ⟪a,b⟫) (hac : -1 < ⟪a,c⟫) (hac' : ⟪a,c⟫ < 1)
    (hbc : -1 < ⟪b,c⟫) (hbc' : ⟪b,c⟫ < 1)
    (hbad : ¬ Good a b c) (hX : 0 < ⟪a,c⟫)
    (hflat₁ : NoThree ({0,a,b,c} : Set Plane))
    (hflat₂ : NoThree (delaunayStep ({0,a,b,c} : Set Plane)))
    (hflat₃ : NoThree (delaunayStep (delaunayStep ({0,a,b,c} : Set Plane)))) : False := by
  let S := delaunayStep ({0,a,b,c} : Set Plane)
  let u := -(a+c)
  have hbad' : 1 + ⟪a,b⟫ < ⟪a,c⟫ + ⟪b,c⟫ := by
    simpa only [Good, not_le, inner_add_left] using hbad
  have hbcut : ⟪a+c,b⟫ < 1 + ⟪a,c⟫ := by
    rw [inner_add_left, real_inner_comm b c]
    linarith only [hbad',hbc']
  have haedge : ⟪a+c,a⟫ = 1 + ⟪a,c⟫ := by
    simp only [inner_add_left, real_inner_self_eq_norm_sq, ha, real_inner_comm a c]
    ring
  have hcedge : ⟪a+c,c⟫ = 1 + ⟪a,c⟫ := by
    simp only [inner_add_left, real_inner_self_eq_norm_sq, hc]
    ring
  have hcut (z : Plane) (hz : z ∈ S) :
      ⟪a+c,z⟫ ≤ 1 + ⟪a,c⟫ ∧ (⟪a+c,z⟫ = 1 + ⟪a,c⟫ → z = a ∨ z = c) := by
    suffices H : z = a ∨ z = c ∨ ⟪a+c,z⟫ < 1 + ⟪a,c⟫ by
      rcases H with h | h | H
      · rw [h]
        exact ⟨haedge.le, fun _ => Or.inl rfl⟩
      · rw [h]
        exact ⟨hcedge.le, fun _ => Or.inr rfl⟩
      · exact ⟨H.le, fun he => False.elim (H.ne he)⟩
    rcases classify_second_stage ha hb hc hab hac hbc hz with h | ⟨_,hf⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with h | h | h | h <;> rw [h]
      · exact Or.inr (Or.inr (by rw [inner_zero_right]; linarith))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hbcut)
      · exact Or.inr (Or.inl rfl)
    · exact False.elim (hbad hf)
    · right; right
      rw [inner_add_left, (pairCenter_dot ha hc hac).1, (pairCenter_dot ha hc hac).2]
      linarith
    · right; right
      simp only [pairCenter, real_inner_smul_right, inner_add_right, inner_add_left,
        real_inner_self_eq_norm_sq, hc]
      rw [real_inner_comm b c, ← mul_add, one_div, inv_mul_eq_div,
        div_lt_iff₀ (show 0 < 2 * (1 + ⟪b,c⟫) by linarith)]
      have hp := mul_lt_mul_of_pos_left hbc hX
      nlinarith only [hbad', hp, hac']
  have hopp (z : Plane) : ⟪u,z-a⟫ = 1 + ⟪a,c⟫ - ⟪a+c,z⟫ := by
    change ⟪-(a+c),z-a⟫ = _
    rw [inner_neg_left, inner_sub_right, haedge]
    ring
  have h0S : (0 : Plane) ∈ S := Or.inl (by simp)
  have haS : a ∈ S := Or.inl (by simp)
  have hcS : c ∈ S := Or.inl (by simp)
  have hu : ⟪u,c-a⟫ = 0 := by rw [hopp, hcedge, sub_self]
  have hpos : 0 < ⟪u,(0 : Plane)-a⟫ := by rw [hopp, inner_zero_right]; linarith
  let mid := midpoint ℝ a c
  have hmid : dist a mid = dist c mid := dist_left_midpoint_eq_dist_right_midpoint _ _
  have hzero (z : Plane) (hz : z ∈ S) (hz' : ⟪u,z-a⟫ = 0) : dist a mid ≤ dist z mid := by
    rw [hopp] at hz'
    rcases (hcut z hz).2 (by linarith) with rfl | rfl
    · exact le_rfl
    · exact hmid.le
  obtain ⟨w, hw, hnot, heq⟩ := next_on_bisector (finite_second_stage ha hb hc hab hac hbc)
    hflat₂ haS hcS hacNe mid u hmid hu ⟨0,h0S,hpos⟩ hzero
    (Or.inl fun z hz => by rw [hopp]; exact sub_nonneg.mpr (hcut z hz).1)
  have hflat₁' : NoThree ({0,a,c,b} : Set Plane) := by
    simpa only [Set.pair_comm b c] using hflat₁
  obtain ⟨hpair, hpairne⟩ := insert_pairCenter hflat₁' ha hc hb hacNe hac hbcut.le
  have hpairS : pairCenter a c ∈ S := by simpa only [S, Set.pair_comm c b] using hpair
  exact bisector_contradiction hflat₃ hacNe h0S hpairS (fun h => hpairne (h ▸ by simp))
    hw hnot (by simp [ha,hc]) ((pairCenter_dist ha hc hac).1.trans (pairCenter_dist ha hc hac).2.symm) heq

open scoped EuclideanGeometry

private theorem angle_le_half_pi {a b c : Plane} (hc : ‖c‖ = 1) (hg : Good a b c) :
    ∠ a c b ≤ Real.pi / 2 := by
  have hn : 0 ≤ ⟪a-c,b-c⟫ := by
    have H := hg
    unfold Good at H
    rw [inner_add_left] at H
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm b c,
      real_inner_self_eq_norm_sq, hc]
    nlinarith
  by_contra! h
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi
    (by linarith [Real.pi_pos] : 0 ≤ Real.pi / 2) (EuclideanGeometry.angle_le_pi a c b) h
  rw [Real.cos_pi_div_two] at hcos
  change Real.cos (InnerProductGeometry.angle (a - c) (b - c)) < 0 at hcos
  rw [InnerProductGeometry.cos_angle] at hcos
  exact hcos.not_ge (div_nonneg hn (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

private theorem angle_lt_quarter_pi (T : Affine.Simplex ℝ Plane 2)
    (hR : T.circumradius = 1) (hunit : ∀ i, ‖T.points i‖ = 1)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hangle : ∠ (T.points i) (T.points j) (T.points k) ≤ Real.pi / 2)
    (hdot : 0 < ⟪T.points i, T.points k⟫) :
    ∠ (T.points i) (T.points j) (T.points k) < Real.pi / 4 := by
  let θ := ∠ (T.points i) (T.points j) (T.points k)
  have H := Affine.Triangle.dist_div_sin_angle_eq_two_mul_circumradius T hij hik hjk
  rw [hR, mul_one] at H
  change dist (T.points i) (T.points k) / Real.sin θ = 2 at H
  have hsin : Real.sin θ ≠ 0 := by
    intro h
    rw [h, div_zero] at H
    norm_num at H
  have hd := (div_eq_iff hsin).mp H
  have hsq : dist (T.points i) (T.points k) ^ 2 < 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, hunit i, hunit k]
    linarith
  by_contra! hh
  have hlow := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 4) hangle hh
  rw [Real.sin_pi_div_four] at hlow
  have hdist : Real.sqrt 2 ≤ dist (T.points i) (T.points k) := by linarith
  have hnon := (dist_sq_iff (Real.sqrt_nonneg 2) dist_nonneg).mpr hdist
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hnon
  linarith

private theorem normalized_cannot_avoid {a b c : Plane}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hind : AffineIndependent ℝ ![a,b,c])
    (hflat₁ : NoThree ({0,a,b,c} : Set Plane))
    (hflat₂ : NoThree (delaunayStep ({0,a,b,c} : Set Plane)))
    (hflat₃ : NoThree (delaunayStep (delaunayStep ({0,a,b,c} : Set Plane)))) : False := by
  let S : Set Plane := {0,a,b,c}
  have ab : a ≠ b := hind.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
  have ac : a ≠ c := hind.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
  have bc : b ≠ c := hind.injective.ne (show (1 : Fin 3) ≠ 2 by decide)
  have h0S : (0 : Plane) ∈ S := by simp [S]
  have bounds (x y : Plane) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : x ≠ y)
      (hxS : x ∈ S) (hyS : y ∈ S) : -1 < ⟪x,y⟫ ∧ ⟪x,y⟫ < 1 :=
    inner_unit_bounds hx hy hxy
      (no_antipodes hflat₁ h0S hxS hyS (unit_ne_zero hx) (unit_ne_zero hy) hxy)
  have obtuse (x y z : Plane) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
      (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hSet : ({0,x,y,z} : Set Plane) = S)
      (hbad : ¬ Good x y z) : False := by
    have hxS : x ∈ S := by rw [← hSet]; simp
    have hyS : y ∈ S := by rw [← hSet]; simp
    have hzS : z ∈ S := by rw [← hSet]; simp
    have hAB := bounds x y hx hy hxy hxS hyS
    have hAC := bounds x z hx hz hxz hxS hzS
    have hBC := bounds y z hy hz hyz hyS hzS
    have H : 1 + ⟪x,y⟫ < ⟪x,z⟫ + ⟪y,z⟫ := by
      simpa only [Good, not_le, inner_add_left] using hbad
    by_cases hpos : 0 < ⟪x,z⟫
    · exact obtuse_vertex_contradiction hx hy hz hxz hAB.1 hAC.1 hAC.2 hBC.1 hBC.2 hbad hpos
        (by rwa [hSet]) (by rwa [hSet]) (by rwa [hSet])
    · have hpos' : 0 < ⟪y,z⟫ := by linarith [hAB.1, le_of_not_gt hpos]
      have hSet' : ({0,y,x,z} : Set Plane) = S := by
        rw [← hSet]
        ext w
        simp [or_comm, or_left_comm]
      have hAB' : -1 < ⟪y,x⟫ := by rw [real_inner_comm x y]; exact hAB.1
      exact obtuse_vertex_contradiction hy hx hz hyz hAB' hBC.1 hBC.2 hAC.1 hAC.2
        (fun h => hbad ((good_swap x y z).mpr h)) hpos'
        (by rwa [hSet']) (by rwa [hSet']) (by rwa [hSet'])
  by_cases hab : Good a b c
  swap
  · exact obtuse a b c ha hb hc ab ac bc rfl hab
  by_cases hac : Good a c b
  swap
  · exact obtuse a c b ha hc hb ac ab bc.symm (by
      ext w; simp [S, or_comm, or_left_comm]) hac
  by_cases hbc : Good b c a
  swap
  · exact obtuse b c a hb hc ha bc ab.symm ac.symm (by
      ext w; simp [S, or_comm, or_left_comm]) hbc
  let T : Affine.Simplex ℝ Plane 2 := ⟨![a,b,c], hind⟩
  have hT (i : Fin 3) : ‖T.points i‖ = 1 := by
    fin_cases i <;> first | exact ha | exact hb | exact hc
  have hRadius := (circle_center T (o := 0) (r := 1) (fun i => by simpa using hT i)).2.symm
  have alp : ∠ c a b ≤ Real.pi / 2 := angle_le_half_pi ha ((good_swap b c a).mp hbc)
  have bet : ∠ a b c ≤ Real.pi / 2 := angle_le_half_pi hb hac
  have gam : ∠ b c a ≤ Real.pi / 2 := angle_le_half_pi hc ((good_swap a b c).mp hab)
  have hsum : ∠ a b c + ∠ b c a + ∠ c a b = Real.pi :=
    EuclideanGeometry.angle_add_angle_add_angle_eq_pi c ab.symm
  have smallAB (h : 0 < ⟪a,b⟫) : ∠ b c a < Real.pi / 4 :=
    angle_lt_quarter_pi T hRadius hT (i := 1) (j := 2) (k := 0)
      (by decide) (by decide) (by decide) gam (by
        change 0 < ⟪b,a⟫
        rwa [real_inner_comm a b])
  have smallAC (h : 0 < ⟪a,c⟫) : ∠ a b c < Real.pi / 4 :=
    angle_lt_quarter_pi T hRadius hT (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide) bet h
  have smallBC (h : 0 < ⟪b,c⟫) : ∠ c a b < Real.pi / 4 :=
    angle_lt_quarter_pi T hRadius hT (i := 2) (j := 0) (k := 1)
      (by decide) (by decide) (by decide) alp (by
        change 0 < ⟪c,b⟫
        rwa [real_inner_comm b c])
  have acute (x y z : Plane) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
      (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hSet : ({0,x,y,z} : Set Plane) = S)
      (hXY : Good x y z) (hXZ : Good x z y) (dx : ⟪x,y⟫ ≤ 0) (dy : ⟪x,z⟫ ≤ 0) :
      False := by
    have hxS : x ∈ S := by rw [← hSet]; simp
    have hyS : y ∈ S := by rw [← hSet]; simp
    have hzS : z ∈ S := by rw [← hSet]; simp
    have hflat' : NoThree ({0,x,y,z} : Set Plane) := by rwa [hSet]
    have hi := affine_three hflat' (by simp : x ∈ ({0,x,y,z} : Set Plane))
      (by simp : y ∈ ({0,x,y,z} : Set Plane)) (by simp : z ∈ ({0,x,y,z} : Set Plane)) hxy hxz hyz
    exact acute_vertex_contradiction hx hy hz hi
      (bounds x y hx hy hxy hxS hyS).1 (bounds x z hx hz hxz hxS hzS).1
      (bounds y z hy hz hyz hyS hzS).1 hXY hXZ dx dy hflat'
        (by rwa [hSet]) (by rwa [hSet])
  by_cases dx : 0 < ⟪a,b⟫
  · have d₁ : ⟪c,a⟫ ≤ 0 := by
      rw [real_inner_comm a c]
      by_contra! H
      linarith only [hsum, alp, smallAB dx, smallAC H]
    have d₂ : ⟪c,b⟫ ≤ 0 := by
      rw [real_inner_comm b c]
      by_contra! H
      linarith only [hsum, bet, smallAB dx, smallBC H]
    exact acute c a b hc ha hb ac.symm bc.symm ab (by
      ext w; simp [S, or_comm, or_left_comm])
      ((good_swap a c b).mp hac) ((good_swap b c a).mp hbc) d₁ d₂
  by_cases dy : 0 < ⟪a,c⟫
  · have d₁ : ⟪b,a⟫ ≤ 0 := by
      rw [real_inner_comm a b]
      exact le_of_not_gt dx
    have d₂ : ⟪b,c⟫ ≤ 0 := by
      by_contra! H
      linarith only [hsum, gam, smallAC dy, smallBC H]
    exact acute b a c hb ha hc ab.symm bc ac (by
      ext w; simp [S, or_comm, or_left_comm])
      ((good_swap a b c).mp hab) hbc d₁ d₂
  exact acute a b c ha hb hc ab ac bc rfl hab hac (le_of_not_gt dx) (le_of_not_gt dy)

private theorem step_image_subset (F : Plane ≃ᵃ[ℝ] Plane) {k : ℝ} (hk : 0 < k)
    (hF : ∀ x y, dist (F x) (F y) = k * dist x y) (S : Set Plane) :
    F '' delaunayStep S ⊆ delaunayStep (F '' S) := by
  rintro _ ⟨x, hx, rfl⟩
  rcases hx with hx | ⟨T, hT, hD, rfl⟩
  · exact Or.inl ⟨x, hx, rfl⟩
  · let U := T.map F.toAffineMap F.injective
    have hU : range U.points ⊆ F '' S := by
      rintro _ ⟨i, rfl⟩
      exact ⟨T.points i, hT (mem_range_self i), rfl⟩
    have eq (i : Fin 3) : dist (U.points i) (F T.circumcenter) = k * T.circumradius := by
      change dist (F (T.points i)) (F T.circumcenter) = _
      rw [hF, T.dist_circumcenter_eq_circumradius]
    exact (insert_circle U hU eq (by
      rintro _ ⟨z, hz, rfl⟩
      rw [hF]
      exact mul_le_mul_of_nonneg_left (not_lt.mp (fun h => Set.disjoint_left.mp hD hz h)) hk.le)).1

private theorem step_image (F : Plane ≃ᵃ[ℝ] Plane) {k : ℝ} (hk : 0 < k)
    (hF : ∀ x y, dist (F x) (F y) = k * dist x y) (S : Set Plane) :
    F '' delaunayStep S = delaunayStep (F '' S) := by
  apply Subset.antisymm (step_image_subset F hk hF S)
  intro x hx
  have hInv (x y : Plane) : dist (F.symm x) (F.symm y) = k⁻¹ * dist x y := by
    have h := hF (F.symm x) (F.symm y)
    rw [F.apply_symm_apply, F.apply_symm_apply] at h
    rw [h, ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]
  have H := step_image_subset F.symm (inv_pos.mpr hk) hInv (F '' S)
    (a := F.symm x) ⟨x, hx, rfl⟩
  have hpre : F.symm x ∈ delaunayStep S := by
    simpa [Set.image_image, Function.comp_def] using H
  exact ⟨F.symm x, hpre, F.apply_symm_apply x⟩

private theorem stages_image (F : Plane ≃ᵃ[ℝ] Plane) {k : ℝ} (hk : 0 < k)
    (hF : ∀ x y, dist (F x) (F y) = k * dist x y) (S : Set Plane) (n : ℕ) :
    F '' sitesAfter S n = sitesAfter (F '' S) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change F '' delaunayStep (sitesAfter S n) = delaunayStep (sitesAfter (F '' S) n)
    rw [step_image F hk hF, ih]

private theorem noThree_image (F : Plane ≃ᵃ[ℝ] Plane) {S : Set Plane} (h : NoThree S) :
    NoThree (F '' S) := by
  intro v hv hsub
  let w : Fin 3 → Plane := F.symm ∘ v
  have hw : range w ⊆ S := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨x, hx, he⟩ := hsub (mem_range_self i)
    change F.symm (v i) ∈ S
    rw [← he, F.symm_apply_apply]
    exact hx
  have H := (h w (F.symm.injective.comp hv) hw).map' F.toAffineMap F.injective
  simpa [w, Function.comp_def] using H

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_283093.main) := by
  rintro ⟨initial, hind, havoid⟩
  let T : Affine.Simplex ℝ Plane 2 := ⟨initial, hind⟩
  let o := T.circumcenter
  let r := T.circumradius
  have hr : 0 < r := T.circumradius_pos
  let F : Plane ≃ᵃ[ℝ] Plane :=
    (AffineEquiv.vaddConst ℝ o).symm.trans
      (AffineEquiv.homothetyUnitsMulHom (0 : Plane) (Units.mk0 r⁻¹ (inv_ne_zero hr.ne')))
  have hF (p : Plane) : F p = r⁻¹ • (p - o) := by
    simp [F, AffineMap.homothety_apply]
  have hd (p q : Plane) : dist (F p) (F q) = r⁻¹ * dist p q := by
    rw [hF, hF, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      dist_eq_norm]
    congr 2
    abel
  have hflat (n : ℕ) : NoThree (sitesAfter (range initial) n) := by
    intro v hv hsub
    exact affineIndependent_iff_not_collinear.mpr (fun hc => havoid (Or.inl ⟨n, v, hv, hsub, hc⟩))
  let a := F (initial 0)
  let b := F (initial 1)
  let c := F (initial 2)
  have hunit (i : Fin 3) : ‖F (initial i)‖ = 1 := by
    rw [hF, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    have h := T.dist_circumcenter_eq_circumradius i
    change dist (initial i) o = r at h
    rw [dist_eq_norm] at h
    rw [h, inv_mul_cancel₀ hr.ne']
  have htuple : F ∘ initial = (![a,b,c] : Fin 3 → Plane) := by
    funext i
    fin_cases i <;> rfl
  have hi : AffineIndependent ℝ ![a,b,c] := by
    rw [← htuple]
    exact hind.map' F.toAffineMap F.injective
  have heq : F '' range initial = ({a,b,c} : Set Plane) := by
    rw [← Set.range_comp, htuple, range_three]
  have hnew (n : ℕ) : NoThree (sitesAfter ({a,b,c} : Set Plane) n) := by
    rw [← heq, ← stages_image F (inv_pos.mpr hr) hd]
    exact noThree_image F (hflat n)
  have hs₁ := stage_one hi (hunit 0) (hunit 1) (hunit 2)
  have hs₂ : sitesAfter ({a,b,c} : Set Plane) 2 = delaunayStep ({0,a,b,c} : Set Plane) := by
    change delaunayStep (sitesAfter ({a,b,c} : Set Plane) 1) = _
    rw [hs₁]
  have hs₃ : sitesAfter ({a,b,c} : Set Plane) 3 =
      delaunayStep (delaunayStep ({0,a,b,c} : Set Plane)) := by
    change delaunayStep (sitesAfter ({a,b,c} : Set Plane) 2) = _
    rw [hs₂]
  exact normalized_cannot_avoid (hunit 0) (hunit 1) (hunit 2) hi
    (hs₁ ▸ hnew 1) (hs₂ ▸ hnew 2) (hs₃ ▸ hnew 3)
