import OMAStatements.S_mo_322045

open OMA.S_mo_322045

namespace Mo322045

abbrev I := Fin 8
abbrev Code := Finset I
abbrev V := EuclideanSpace ℝ I

def base : Code := {0, 1, 2, 4}
def near : Code := {0, 1, 2, 5}

-- Point labels are the binary coordinate triples of the affine cube.
-- Four distinct points are an affine basis exactly when their XOR is nonzero.
def nonzeroSum (s : Code) : Prop :=
  ((List.finRange 8).filter (· ∈ s)).foldl (fun x i => x ^^^ i.val) 0 ≠ 0

instance (s : Code) : Decidable (nonzeroSum s) :=
  inferInstanceAs (Decidable (_ ≠ (0 : ℕ)))

def bases : Finset Code :=
  ((Finset.univ : Finset I).powersetCard 4).filter nonzeroSum

lemma mem_bases (s : Code) : s ∈ bases ↔ s.card = 4 ∧ nonzeroSum s := by
  simp [bases, Finset.mem_powersetCard]

def mkPerm (f g : I → I) (h : Function.LeftInverse g f) (h' : Function.RightInverse g f) :
    Equiv.Perm I := ⟨f, g, h, h'⟩

-- Translations by the three coordinate directions.
def t1 : Equiv.Perm I := mkPerm ![1, 0, 3, 2, 5, 4, 7, 6] ![1, 0, 3, 2, 5, 4, 7, 6] (by decide) (by decide)
def t2 : Equiv.Perm I := mkPerm ![2, 3, 0, 1, 6, 7, 4, 5] ![2, 3, 0, 1, 6, 7, 4, 5] (by decide) (by decide)
def t4 : Equiv.Perm I := mkPerm ![4, 5, 6, 7, 0, 1, 2, 3] ![4, 5, 6, 7, 0, 1, 2, 3] (by decide) (by decide)
-- The linear seven-cycle moves between translation classes of bases.
def singer : Equiv.Perm I := mkPerm ![0, 2, 4, 6, 3, 1, 7, 5] ![0, 5, 1, 4, 2, 7, 3, 6] (by decide) (by decide)
-- These two permutations fix the standard basis as a set.
def sig : Equiv.Perm I := mkPerm ![1, 2, 4, 7, 0, 3, 5, 6] ![4, 0, 1, 5, 2, 6, 7, 3] (by decide) (by decide)
def tau : Equiv.Perm I := mkPerm ![1, 2, 0, 3, 4, 7, 5, 6] ![2, 0, 1, 3, 4, 6, 7, 5] (by decide) (by decide)

def move (p : Equiv.Perm I) (s : Code) : Code := s.map p.toEmbedding

@[simp] lemma mem_move (p : Equiv.Perm I) (s : Code) (i : I) :
    i ∈ move p s ↔ p.symm i ∈ s := by
  simp [move]

@[simp] lemma move_mul (p q : Equiv.Perm I) (s : Code) :
    move (p * q) s = move p (move q s) := by
  ext i
  simp only [mem_move]
  rfl

@[simp] lemma move_one (s : Code) : move 1 s = s := by
  ext i
  simp only [mem_move]
  rfl

@[simp] lemma move_symm_move (p : Equiv.Perm I) (s : Code) : move p.symm (move p s) = s := by
  ext i; simp

def liftPerm (p : Equiv.Perm I) : Equiv.Perm Code where
  toFun := move p
  invFun := move p.symm
  left_inv s := by ext i; simp
  right_inv s := by ext i; simp

def Good (p : Equiv.Perm I) : Prop := move p '' (bases : Set Code) = bases

lemma good_of_maps {p : Equiv.Perm I} (h : ∀ s ∈ bases, move p s ∈ bases) : Good p := by
  have hsub : bases.map (liftPerm p).toEmbedding ⊆ bases := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    exact h y hy
  have heq : bases.map (liftPerm p).toEmbedding = bases :=
    Finset.eq_of_subset_of_card_le hsub (by simp)
  have hc := congrArg (fun s : Finset Code => (s : Set Code)) heq
  rw [Finset.coe_map] at hc
  exact hc

lemma good_one : Good 1 := by simp [Good]
lemma good_mul {p q : Equiv.Perm I} (hp : Good p) (hq : Good q) : Good (p * q) := by
  unfold Good at *
  calc
    move (p * q) '' (bases : Set Code) = move p '' (move q '' (bases : Set Code)) := by
      rw [Set.image_image]
      simp only [move_mul]
    _ = _ := by rw [hq, hp]
lemma good_symm {p : Equiv.Perm I} (hp : Good p) : Good p.symm := by
  unfold Good at *
  calc
    move p.symm '' (bases : Set Code) = move p.symm '' (move p '' (bases : Set Code)) := by rw [hp]
    _ = _ := by simp [Set.image_image]
lemma good_pow {p : Equiv.Perm I} (hp : Good p) (n : ℕ) : Good (p ^ n) := by
  induction n with
  | zero => simpa using good_one
  | succ n ih => rw [pow_succ]; exact good_mul ih hp

lemma good_of_valid {p : Equiv.Perm I}
    (h : ∀ s ∈ bases, (move p s).card = 4 ∧ nonzeroSum (move p s)) : Good p :=
  good_of_maps fun s hs => (mem_bases _).mpr (h s hs)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
lemma good_generators :
    Good t1 ∧ Good t2 ∧ Good t4 ∧ Good singer ∧ Good sig ∧ Good tau := by
  refine ⟨good_of_valid ?_, good_of_valid ?_, good_of_valid ?_,
    good_of_valid ?_, good_of_valid ?_, good_of_valid ?_⟩ <;> decide +kernel

def translate (i : I) : Equiv.Perm I :=
  t4 ^ (i.val / 4) * t2 ^ (i.val / 2 % 2) * t1 ^ (i.val % 2)

lemma good_translate (i : I) : Good (translate i) :=
  good_mul (good_mul (good_pow good_generators.2.2.1 _) (good_pow good_generators.2.1 _))
    (good_pow good_generators.1 _)

def vertexTurn (i : I) (k : Fin 7) : Equiv.Perm I := translate i * singer ^ k.val
def edgeTurn (i : Fin 4) (j : Fin 3) : Equiv.Perm I := sig ^ i.val * tau ^ j.val
def Close (s t : Code) : Prop := (s ∩ t).card = 3

instance (s t : Code) : Decidable (Close s t) := inferInstanceAs (Decidable ((s ∩ t).card = 3))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
lemma vertex_orbit : ∀ s ∈ bases, ∃ i : I, ∃ k : Fin 7, move (vertexTurn i k) base = s := by
  decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
lemma edge_orbit : ∀ s ∈ bases, Close base s →
    ∃ i : Fin 4, ∃ j : Fin 3, move (edgeTurn i j) base = base ∧ move (edgeTurn i j) near = s := by
  decide +kernel

lemma close_move (p : Equiv.Perm I) (s t : Code) : Close (move p s) (move p t) ↔ Close s t := by
  have h : move p s ∩ move p t = move p (s ∩ t) := by ext i; simp
  unfold Close
  rw [h, move, Finset.card_map]

-- A symmetric exchange gives another pair with the same sum of indicators.
def exchange (s : Code) (a b : I) : Code := insert b (s.erase a)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
lemma exchange_base : ∀ y ∈ bases, y ≠ base → ¬Close base y →
    ∃ a : I, ∃ b : I, a ∈ base \ y ∧ b ∈ y \ base ∧
      exchange base a b ∈ bases ∧ exchange y b a ∈ bases ∧ exchange base a b ≠ y := by
  decide +kernel


noncomputable def coord (i : I) : V →ₗ[ℝ] ℝ :=
  (LinearMap.proj i).comp (EuclideanSpace.equiv I ℝ).toLinearMap

lemma coord_apply (i : I) (x : V) : coord i x = x.ofLp i := rfl

lemma coord_ext {x y : V} (h : ∀ i, coord i x = coord i y) : x = y := by
  apply (WithLp.equiv 2 (I → ℝ)).injective
  exact funext h

def point (s : Code) : V := WithLp.toLp 2 fun i => if i ∈ s then 1 else 0

@[simp] lemma coord_point (s : Code) (i : I) :
    coord i (point s) = if i ∈ s then 1 else 0 := rfl

lemma coord_point_cases (s : Code) (i : I) : coord i (point s) = 0 ∨ coord i (point s) = 1 := by
  by_cases h : i ∈ s <;> simp [h]

lemma point_injective : Function.Injective point := by
  intro s t h
  ext i
  have he : coord i (point s) = coord i (point t) := congrArg (coord i) h
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs, ht] at he ⊢

noncomputable def points : Finset V := bases.map ⟨point, point_injective⟩
def site : Set V := point '' (bases : Set Code)
def P : Set V := convexHull ℝ site

lemma coe_points : (points : Set V) = site := by
  exact Finset.coe_map _ _

lemma point_in_P {s : Code} (hs : s ∈ bases) : point s ∈ P :=
  subset_convexHull ℝ site ⟨s, hs, rfl⟩

lemma coord_bounds (i : I) {x : V} (hx : x ∈ P) : coord i x ∈ Set.Icc (0 : ℝ) 1 := by
  apply convexHull_min (t := (coord i) ⁻¹' Set.Icc (0 : ℝ) 1) _ _ hx
  · rintro _ ⟨s, hs, rfl⟩
    change coord i (point s) ∈ Set.Icc (0 : ℝ) 1
    rcases coord_point_cases s i with h | h <;> norm_num [h]
  · exact (convex_Icc 0 1).linear_preimage (coord i)

lemma coord_boundary {x y z : V} (hx : x ∈ P) (hy : y ∈ P)
    (hz : z ∈ openSegment ℝ x y) (i : I)
    (hi : coord i z = 0 ∨ coord i z = 1) : coord i x = coord i z := by
  rw [openSegment_eq_image] at hz
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz
  simp only [map_add, map_smul, smul_eq_mul] at hi ⊢
  have hx' := coord_bounds i hx
  have hy' := coord_bounds i hy
  have ht : 0 < 1 - t := sub_pos.mpr ht1
  rcases hi with h | h <;> rw [h]
  · by_contra hn
    have := mul_pos ht (lt_of_le_of_ne hx'.1 (Ne.symm hn))
    have := mul_nonneg ht0.le hy'.1
    linarith
  · by_contra hn
    have := mul_pos ht (sub_pos.mpr (lt_of_le_of_ne hx'.2 hn))
    have := mul_nonneg ht0.le (sub_nonneg.mpr hy'.2)
    linarith

lemma extreme_P : Set.extremePoints ℝ P = site := by
  refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨s, hs, rfl⟩
  refine ⟨point_in_P hs, ?_⟩
  intro x hx y hy hz
  exact coord_ext fun i => coord_boundary hx hy hz i (coord_point_cases s i)

lemma face_hull {S F : Set V} (hc : Convex ℝ F) (hF : IsExtreme ℝ (convexHull ℝ S) F) :
    F = convexHull ℝ (S ∩ F) := by
  refine Set.Subset.antisymm ?_ (convexHull_min Set.inter_subset_right hc)
  let H := convexHull ℝ (S ∩ F)
  have h : convexHull ℝ S ⊆ {x | x ∈ convexHull ℝ S ∧ (x ∈ F → x ∈ H)} := by
    apply convexHull_min
    · intro x hx
      exact ⟨subset_convexHull ℝ S hx, fun hf => subset_convexHull ℝ (S ∩ F) ⟨hx, hf⟩⟩
    · intro x hx y hy a b ha hb hab
      refine ⟨(convex_convexHull ℝ S) hx.1 hy.1 ha hb hab, ?_⟩
      intro hz
      rcases ha.eq_or_lt with rfl | ha
      · have hb' : b = 1 := by linarith
        subst b
        simp only [zero_smul, one_smul, zero_add] at hz ⊢
        exact hy.2 hz
      rcases hb.eq_or_lt with rfl | hb
      · have ha' : a = 1 := by linarith
        subst a
        simp only [zero_smul, one_smul, add_zero] at hz ⊢
        exact hx.2 hz
      have hh : a • x + b • y ∈ openSegment ℝ x y := ⟨a, b, ha, hb, hab, rfl⟩
      have hhs : a • x + b • y ∈ openSegment ℝ y x := by rwa [openSegment_symm]
      exact (convex_convexHull ℝ (S ∩ F))
        (hx.2 (hF.left_mem_of_mem_openSegment hx.1 hy.1 hz hh))
        (hy.2 (hF.left_mem_of_mem_openSegment hy.1 hx.1 hz hhs)) ha.le hb.le hab
  exact fun x hx => (h (hF.subset hx)).2 hx

noncomputable def iso (p : Equiv.Perm I) : V ≃ₗᵢ[ℝ] V :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ p

@[simp] lemma iso_point (p : Equiv.Perm I) (s : Code) : iso p (point s) = point (move p s) := by
  apply coord_ext
  intro i
  rw [coord_apply, iso, LinearIsometryEquiv.piLpCongrLeft_apply]
  change coord (p.symm i) (point s) = coord i (point (move p s))
  simp

lemma iso_image_hull (p : Equiv.Perm I) (S : Set V) :
    iso p '' (convexHull ℝ S) = convexHull ℝ (iso p '' S) :=
  (iso p).toLinearEquiv.toLinearMap.image_convexHull S

lemma iso_preserves_P {p : Equiv.Perm I} (hp : Good p) : iso p '' P = P := by
  rw [P, iso_image_hull]
  congr 1
  calc
    iso p '' site = point '' (move p '' (bases : Set Code)) := by
      simp only [site, Set.image_image, iso_point]
    _ = site := by rw [hp]; rfl

lemma good_vertexTurn (i : I) (k : Fin 7) : Good (vertexTurn i k) :=
  good_mul (good_translate i) (good_pow good_generators.2.2.2.1 _)

lemma good_edgeTurn (i : Fin 4) (j : Fin 3) : Good (edgeTurn i j) :=
  good_mul (good_pow good_generators.2.2.2.2.1 _) (good_pow good_generators.2.2.2.2.2 _)

lemma vertex_transitive : VertexTransitive P := by
  rw [VertexTransitive, extreme_P]
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  obtain ⟨i, k, hk⟩ := vertex_orbit s hs
  obtain ⟨j, l, hl⟩ := vertex_orbit t ht
  let p := vertexTurn j l * (vertexTurn i k).symm
  have hp : Good p := good_mul (good_vertexTurn j l) (good_symm (good_vertexTurn i k))
  refine ⟨(iso p).toIsometryEquiv, iso_preserves_P hp, ?_⟩
  change iso p (point s) = point t
  rw [iso_point, ← hk]
  simp [p, hl]

lemma ordered_pair_orbit {s t : Code} (hs : s ∈ bases) (ht : t ∈ bases) (hst : Close s t) :
    ∃ p : Equiv.Perm I, Good p ∧ move p base = s ∧ move p near = t := by
  obtain ⟨i, k, hk⟩ := vertex_orbit s hs
  let p := vertexTurn i k
  have hp : Good p := good_vertexTurn i k
  obtain ⟨u, hu, hut⟩ : t ∈ move p '' (bases : Set Code) := by rw [hp]; exact ht
  have hbu : Close base u := (close_move p base u).mp (by rwa [hk, hut])
  obtain ⟨j, l, hj, hl⟩ := edge_orbit u hu hbu
  exact ⟨p * edgeTurn j l, good_mul hp (good_edgeTurn j l), by simpa only [move_mul, hj] using hk,
    by simpa [hl] using hut⟩

lemma coord_sub (i : I) (x y : V) :
    coord i (x - y) = coord i x - coord i y := map_sub _ _ _

-- A line through two distinct binary points contains no third binary point.
lemma edge_code_eq {E : Set V} (hE : IsEdge P E)
    {s t u : Code} (hst : s ≠ t)
    (hs : point s ∈ E) (ht : point t ∈ E) (hu : point u ∈ E) :
    u = s ∨ u = t := by
  let A := affineSpan ℝ E
  have hsA : point s ∈ A := subset_affineSpan ℝ E hs
  have htA : point t ∈ A := subset_affineSpan ℝ E ht
  have huA : point u ∈ A := subset_affineSpan ℝ E hu
  have hne : point t - point s ≠ 0 := sub_ne_zero.mpr (point_injective.ne hst.symm)
  have hspan : ℝ ∙ (point t - point s) = A.direction := by
    refine Submodule.eq_of_le_of_finrank_le
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (AffineSubspace.vsub_mem_direction htA hsA))) ?_
    change Module.finrank ℝ (affineSpan ℝ E).direction ≤ _
    rw [hE.2, finrank_span_singleton hne]
  have hmem : point u - point s ∈ ℝ ∙ (point t - point s) :=
    by rw [hspan]; exact AffineSubspace.vsub_mem_direction huA hsA
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
  obtain ⟨i, hi⟩ : ∃ i, coord i (point t) ≠ coord i (point s) := by
    by_contra! h
    exact hst (point_injective (coord_ext h).symm)
  have he := congrArg (coord i) hr
  simp only [map_smul, smul_eq_mul, coord_sub] at he
  have hr' : r = 0 ∨ r = 1 := by
    rcases coord_point_cases t i with ht' | ht' <;>
      rcases coord_point_cases s i with hs' | hs' <;>
      rcases coord_point_cases u i with hu' | hu'
    all_goals rw [ht', hs'] at hi
    all_goals try contradiction
    all_goals rw [ht', hs', hu'] at he
    all_goals norm_num at he
    all_goals first | exact Or.inl (by linarith) | exact Or.inr (by linarith)
  rcases hr' with rfl | rfl
  · left
    apply point_injective
    simpa [sub_eq_zero, eq_comm] using hr
  · right
    apply point_injective
    simpa using hr.symm

lemma edge_codes {E : Set V} (hE : IsEdge P E) :
    ∃ s ∈ bases, ∃ t ∈ bases, s ≠ t ∧ point s ∈ E ∧ point t ∈ E := by
  let S := site ∩ E
  have heq : E = convexHull ℝ S := face_hull hE.1.1 hE.1.2
  obtain ⟨x, hx⟩ : S.Nonempty := by
    by_contra h
    have hz : S = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have hdim := hE.2
    rw [heq, hz] at hdim
    rw [convexHull_eq_empty.mpr rfl, AffineSubspace.span_empty, AffineSubspace.direction_bot, finrank_bot] at hdim
    omega
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ S, y ≠ x := by
    by_contra! h
    have hz : S = {x} := Set.eq_singleton_iff_unique_mem.mpr ⟨hx, h⟩
    have hdim := hE.2
    rw [heq, hz] at hdim
    rw [convexHull_singleton, direction_affineSpan, vectorSpan_singleton, finrank_bot] at hdim
    omega
  obtain ⟨⟨s, hs, rfl⟩, hsE⟩ := hx
  obtain ⟨⟨t, ht, rfl⟩, htE⟩ := hy
  exact ⟨s, hs, t, ht, fun h => hxy (congrArg point h.symm), hsE, htE⟩

lemma swap_conserves {s t : Code} {a b : I}
    (ha : a ∈ s \ t) (hb : b ∈ t \ s) :
    point s + point t = point (exchange s a b) + point (exchange t b a) := by
  obtain ⟨has, hat⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hbt, hbs⟩ := Finset.mem_sdiff.mp hb
  have hab : a ≠ b := fun he => hbs (he ▸ has)
  apply coord_ext
  intro i
  simp only [map_add, coord_point, exchange, Finset.mem_insert, Finset.mem_erase]
  by_cases hia : i = a
  · subst i; simp [has, hat, hab]
  by_cases hib : i = b
  · subst i; simp [hbt, hbs, hab.symm]
  simp [hia, hib]

-- A symmetric exchange precludes an edge between bases sharing fewer than three points.
lemma edge_close {E : Set V} (hE : IsEdge P E)
    {s t : Code} (hs : s ∈ bases) (ht : t ∈ bases) (hst : s ≠ t)
    (hsE : point s ∈ E) (htE : point t ∈ E) : Close s t := by
  by_contra hnot
  obtain ⟨i, k, hk⟩ := vertex_orbit s hs
  let p := vertexTurn i k
  have hp : Good p := good_vertexTurn i k
  obtain ⟨y, hy, hpy⟩ : t ∈ move p '' (bases : Set Code) := by rw [hp]; exact ht
  have hyne : y ≠ base := fun h => hst (hk.symm.trans ((congrArg (move p) h).symm.trans hpy))
  have hyfar : ¬ Close base y := fun h => hnot (by
    have hh := (close_move p base y).mpr h
    rwa [hk, hpy] at hh)
  obtain ⟨a, b, ha, hb, hz, hw, hzy⟩ := exchange_base y hy hyne hyfar
  let z := exchange base a b
  let w := exchange y b a
  have hzb : z ≠ base := fun h => (Finset.mem_sdiff.mp hb).2 (h ▸ Finset.mem_insert_self _ _)
  have hsum : point s + point t = point (move p z) + point (move p w) := by
    have he := congrArg (iso p) (swap_conserves ha hb)
    change iso p (point base + point y) = iso p (point z + point w) at he
    simp only [map_add, iso_point] at he
    rw [← hk, ← hpy]
    exact he
  let m := (1/2 : ℝ) • (point s + point t)
  have hm : m ∈ E := by
    dsimp only [m]
    rw [smul_add]
    exact hE.1.1 hsE htE (by norm_num) (by norm_num) (by norm_num)
  have hm' : m ∈ openSegment ℝ (point (move p z)) (point (move p w)) := by
    rw [openSegment_eq_image]
    refine ⟨1/2, by norm_num, ?_⟩
    dsimp only [m]
    rw [hsum, smul_add]
    norm_num
  have hpmz : move p z ∈ bases := by
    change move p z ∈ (bases : Set Code)
    rw [← hp]
    exact ⟨z, hz, rfl⟩
  have hpmw : move p w ∈ bases := by
    change move p w ∈ (bases : Set Code)
    rw [← hp]
    exact ⟨w, hw, rfl⟩
  have hzE := hE.1.2.left_mem_of_mem_openSegment (point_in_P hpmz) (point_in_P hpmw) hm hm'
  have hor := edge_code_eq hE hst hsE htE hzE
  have hinj : Function.Injective (move p) := (liftPerm p).injective
  exact hor.elim (fun h => hzb (hinj (h.trans hk.symm))) (fun h => hzy (hinj (h.trans hpy.symm)))

lemma edge_hull {E : Set V} (hE : IsEdge P E)
    {s t : Code} (hs : s ∈ bases) (ht : t ∈ bases) (hst : s ≠ t)
    (hsE : point s ∈ E) (htE : point t ∈ E) :
    E = convexHull ℝ {point s, point t} := by
  have h : site ∩ E = {point s, point t} := by
    ext x
    constructor
    · rintro ⟨⟨u, _, rfl⟩, hu⟩
      rcases edge_code_eq hE hst hsE htE hu with rfl | rfl <;> simp
    · intro hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨⟨s, hs, rfl⟩, hsE⟩
      · exact ⟨⟨t, ht, rfl⟩, htE⟩
  rw [face_hull hE.1.1 hE.1.2, h]

lemma edge_transitive : EdgeTransitive P := by
  intro E F hE hF
  obtain ⟨s, hs, t, ht, hst, hsE, htE⟩ := edge_codes hE
  obtain ⟨u, hu, v, hv, huv, huF, hvF⟩ := edge_codes hF
  obtain ⟨p, hp, hps, hpt⟩ := ordered_pair_orbit hs ht (edge_close hE hs ht hst hsE htE)
  obtain ⟨q, hq, hqu, hqv⟩ := ordered_pair_orbit hu hv (edge_close hF hu hv huv huF hvF)
  let r := q * p.symm
  have hr : Good r := good_mul hq (good_symm hp)
  refine ⟨(iso r).toIsometryEquiv, iso_preserves_P hr, ?_⟩
  change iso r '' E = F
  rw [edge_hull hE hs ht hst hsE htE, edge_hull hF hu hv huv huF hvF, iso_image_hull]
  rw [Set.image_pair]
  simp only [iso_point, r, move_mul]
  rw [← hps, ← hpt, move_symm_move, move_symm_move, hqu, hqv]

def cut (s : Code) : Prop := 0 ∈ s ∧ 1 ∈ s ∧ 2 ∉ s

instance (s : Code) : Decidable (cut s) :=
  inferInstanceAs (Decidable (0 ∈ s ∧ 1 ∈ s ∧ 2 ∉ s))

def faceCodes : Finset Code := bases.filter cut

-- The three coordinate equalities expose a face of the convex hull.
def specialFace : Set V :=
  {x | x ∈ P ∧ coord 0 x = 1 ∧ coord 1 x = 1 ∧ coord 2 x = 0}

lemma specialFace_isFace : IsFace P specialFace := by
  constructor
  · intro x hx y hy a b ha hb hab
    obtain ⟨hxP, hx0, hx1, hx2⟩ := hx
    obtain ⟨hyP, hy0, hy1, hy2⟩ := hy
    refine ⟨(convex_convexHull ℝ site) hxP hyP ha hb hab, ?_, ?_, ?_⟩
    all_goals simp only [map_add, map_smul, smul_eq_mul, hx0, hx1, hx2, hy0, hy1, hy2,
      mul_one, mul_zero, add_zero, hab]
  · refine ⟨fun _ hx => hx.1, ?_⟩
    intro x hx y hy z hz hseg
    obtain ⟨hzP, hz0, hz1, hz2⟩ := hz
    exact ⟨hx, (coord_boundary hx hy hseg 0 (Or.inr hz0)).trans hz0,
      (coord_boundary hx hy hseg 1 (Or.inr hz1)).trans hz1,
      (coord_boundary hx hy hseg 2 (Or.inl hz2)).trans hz2⟩

lemma extreme_specialFace : Set.extremePoints ℝ specialFace = point '' (faceCodes : Set Code) := by
  rw [specialFace_isFace.2.extremePoints_eq, extreme_P]
  ext x
  constructor
  · rintro ⟨hx, ⟨s, hs, rfl⟩⟩
    refine ⟨s, Finset.mem_filter.mpr ⟨hs, ?_⟩, rfl⟩
    obtain ⟨_, h0, h1, h2⟩ := hx
    simpa [cut] using And.intro h0 (And.intro h1 h2)
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨hs, hcut⟩ := Finset.mem_filter.mp hs
    obtain ⟨h0, h1, h2⟩ := hcut
    exact ⟨⟨point_in_P hs, by simp [h0], by simp [h1], by simp [h2]⟩, ⟨s, hs, rfl⟩⟩

def diffCount (s t : Code) : ℕ :=
  ((Finset.univ : Finset I).filter fun i => ¬(i ∈ s ↔ i ∈ t)).card

lemma dist_sq_point (s t : Code) :
    dist (point s) (point t) ^ 2 = (diffCount s t : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq]
  simp only [← coord_apply]
  have h (i : I) : dist (coord i (point s)) (coord i (point t)) ^ 2 =
      if ¬(i ∈ s ↔ i ∈ t) then (1 : ℝ) else 0 := by
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> norm_num [hs, ht, Real.dist_eq]
  simp only [h, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, diffCount]

def firstVertex : Code := {0, 1, 3, 4}
def secondVertex : Code := {0, 1, 4, 6}

def sphereCodes (s : Code) : Finset Code := faceCodes.filter fun t => diffCount s t = 2

def faceSphere (x : V) : Set V :=
  {z | z ∈ Set.extremePoints ℝ specialFace ∧ dist x z ^ 2 = 2}

lemma faceSphere_eq (s : Code) : faceSphere (point s) = point '' (sphereCodes s : Set Code) := by
  ext z
  change (z ∈ Set.extremePoints ℝ specialFace ∧ dist (point s) z ^ 2 = 2) ↔ _
  rw [extreme_specialFace]
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, h⟩
    rw [dist_sq_point] at h
    exact ⟨t, Finset.mem_filter.mpr ⟨ht, by exact_mod_cast h⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨ht, hd⟩ := Finset.mem_filter.mp ht
    exact ⟨⟨t, ht, rfl⟩, by simp [dist_sq_point, hd]⟩

lemma faceSphere_ncard (s : Code) :
    (faceSphere (point s)).ncard = (sphereCodes s).card := by
  rw [faceSphere_eq, Set.ncard_image_of_injective _ point_injective, Set.ncard_coe_finset]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
lemma face_data :
    firstVertex ∈ faceCodes ∧ secondVertex ∈ faceCodes ∧
    (sphereCodes firstVertex).card = 5 ∧ (sphereCodes secondVertex).card = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨(mem_bases _).mpr (by decide), by decide⟩
  · exact Finset.mem_filter.mpr ⟨(mem_bases _).mpr (by decide), by decide⟩
  · decide +kernel

lemma map_openSegment (g : V ≃ᵢ V) {x y z : V}
    (hz : z ∈ openSegment ℝ x y) : g z ∈ openSegment ℝ (g x) (g y) := by
  rw [openSegment_eq_image] at hz ⊢
  obtain ⟨t, ht, rfl⟩ := hz
  refine ⟨t, ht, ?_⟩
  let f := g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
  change (1 - t) • f x + t • f y = f ((1 - t) • x + t • y)
  rw [← AffineMap.lineMap_apply_module, ← AffineMap.lineMap_apply_module]
  exact (f.apply_lineMap x y t).symm

lemma map_extreme {S : Set V} (g : V ≃ᵢ V) (hS : g '' S = S)
    {x : V} (hx : x ∈ Set.extremePoints ℝ S) : g x ∈ Set.extremePoints ℝ S := by
  have hinv (y : V) (hy : y ∈ S) : g.symm y ∈ S := by
    obtain ⟨w, hw, rfl⟩ : y ∈ g '' S := by rwa [hS]
    simpa using hw
  refine ⟨?_, ?_⟩
  · rw [← hS]
    exact ⟨x, hx.1, rfl⟩
  · intro y hy z hz hseg
    have hh := map_openSegment g.symm hseg
    rw [g.symm_apply_apply] at hh
    apply g.symm.injective
    rw [g.symm_apply_apply]
    exact hx.2 (hinv y hy) (hinv z hz) hh

lemma faceSphere_image (g : V ≃ᵢ V) (hg : g '' specialFace = specialFace) (x : V) :
    g '' faceSphere x = faceSphere (g x) := by
  ext y
  constructor
  · rintro ⟨z, ⟨hz, hd⟩, rfl⟩
    exact ⟨map_extreme g hg hz, by rw [g.isometry.dist_eq]; exact hd⟩
  · rintro ⟨hy, hd⟩
    have hg' : g.symm '' specialFace = specialFace := by
      calc
        g.symm '' specialFace = g.symm '' (g '' specialFace) := by rw [hg]
        _ = _ := by simp [Set.image_image]
    refine ⟨g.symm y, ⟨map_extreme g.symm hg' hy, ?_⟩, g.apply_symm_apply _⟩
    calc
      dist x (g.symm y) ^ 2 = dist (g x) (g (g.symm y)) ^ 2 := by rw [g.isometry.dist_eq]
      _ = 2 := by simpa only [g.apply_symm_apply] using hd

lemma specialFace_not_transitive : ¬VertexTransitive specialFace := by
  intro h
  have hx : point firstVertex ∈ Set.extremePoints ℝ specialFace := by
    rw [extreme_specialFace]
    exact ⟨firstVertex, face_data.1, rfl⟩
  have hy : point secondVertex ∈ Set.extremePoints ℝ specialFace := by
    rw [extreme_specialFace]
    exact ⟨secondVertex, face_data.2.1, rfl⟩
  obtain ⟨g, hg, hxy⟩ := h _ hx _ hy
  have hc := Set.ncard_image_of_injective (faceSphere (point firstVertex)) g.injective
  rw [faceSphere_image g hg, hxy, faceSphere_ncard, faceSphere_ncard, face_data.2.2.1,
    face_data.2.2.2] at hc
  omega

end Mo322045

open Mo322045 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322045.main) := by
  intro h
  have hpoints : points.Nonempty :=
    ⟨point base, Finset.mem_map.mpr ⟨base, (mem_bases _).mpr (by decide), rfl⟩⟩
  have hu := h 8 points hpoints
  dsimp only at hu
  rw [coe_points] at hu
  have hp : Uniform P := hu ⟨vertex_transitive, edge_transitive⟩
  have hn : specialFace.Nonempty := by
    refine ⟨point firstVertex, ?_⟩
    obtain ⟨hs, h0, h1, h2⟩ := Finset.mem_filter.mp face_data.1
    exact ⟨point_in_P hs, by simp [h0], by simp [h1], by simp [h2]⟩
  exact specialFace_not_transitive (hp specialFace specialFace_isFace hn).1
