module

public import OriginalClaim

@[expose] public section

open OMA.S_mo_482644

theorem polytopeProjectiveEquivalence (d : ℕ) :
    Equivalence (@ProjectivelyEquivalent d) := by
  constructor
  · intro P
    refine ⟨LinearEquiv.refl ℝ _, ?_, ?_⟩
    · intro x hx
      exact ⟨x, hx, 1, one_ne_zero, by simp⟩
    · intro x hx
      exact ⟨x, hx, 1, one_ne_zero, by simp⟩
  · rintro P Q ⟨g, hPQ, hQP⟩
    have inverse (x y : Fin d → ℝ) (a : ℝ) (ha : a ≠ 0)
        (h : g (Fin.cons 1 x) = a • Fin.cons 1 y) :
        g.symm (Fin.cons 1 y) = a⁻¹ • Fin.cons 1 x := by
      apply g.injective
      rw [LinearEquiv.apply_symm_apply, map_smul, h, smul_smul, inv_mul_cancel₀ ha, one_smul]
    refine ⟨g.symm, ?_, ?_⟩
    · intro y hy
      obtain ⟨x, hx, a, ha, h⟩ := hQP y hy
      exact ⟨x, hx, a⁻¹, inv_ne_zero ha, inverse x y a ha h⟩
    · intro x hx
      obtain ⟨y, hy, a, ha, h⟩ := hPQ x hx
      exact ⟨y, hy, a⁻¹, inv_ne_zero ha, inverse x y a ha h⟩
  · rintro P Q T ⟨g, hPQ, hQP⟩ ⟨f, hQT, hTQ⟩
    have compose (x y z : Fin d → ℝ) (a b : ℝ)
        (h : g (Fin.cons 1 x) = a • Fin.cons 1 y)
        (k : f (Fin.cons 1 y) = b • Fin.cons 1 z) :
        (g.trans f) (Fin.cons 1 x) = (a * b) • Fin.cons 1 z := by
      change f (g (Fin.cons 1 x)) = _
      rw [h, map_smul, k, smul_smul]
    refine ⟨g.trans f, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, a, ha, h⟩ := hPQ x hx
      obtain ⟨z, hz, b, hb, k⟩ := hQT y hy
      exact ⟨z, hz, a * b, mul_ne_zero ha hb, compose x y z a b h k⟩
    · intro z hz
      obtain ⟨y, hy, b, hb, k⟩ := hTQ z hz
      obtain ⟨x, hx, a, ha, h⟩ := hQP y hy
      exact ⟨x, hx, a * b, mul_ne_zero ha hb, compose x y z a b h k⟩

abbrev PolytopeRel {d n : ℕ} (p : Fin n → Fin d → ℝ) (q r : ↥(realizations p)) :=
  ProjectivelyEquivalent (vertexHull q.val) (vertexHull r.val)

abbrev PolytopeQuotient {d n : ℕ} (p : Fin n → Fin d → ℝ) :=
  Quot (PolytopeRel p)

theorem polytopeQuotient_mk_eq {d n : ℕ} (p : Fin n → Fin d → ℝ)
    (q r : ↥(realizations p)) :
    Quot.mk (PolytopeRel p) q = Quot.mk (PolytopeRel p) r ↔ PolytopeRel p q r := by
  have he := (polytopeProjectiveEquivalence d).comap
    (fun s : ↥(realizations p) => vertexHull s.val)
  exact ⟨fun h => he.eqvGen_iff.mp (Quot.eq.mp h), Quot.sound⟩

theorem polytope_compact_connected_family {d n : ℕ}
    (p : Fin n → Fin d → ℝ) (K L : Set ↥(realizations p))
    (hK : IsCompact K) (hconn : IsPreconnected L)
    (hcover : ∀ q : ↥(realizations p), ∃ r ∈ K, PolytopeRel p q r)
    (hdiff : ∃ q ∈ L, ∃ r ∈ L, ¬ PolytopeRel p q r) :
    CompactSpace (PolytopeQuotient p) ∧ ¬ DiscreteTopology (PolytopeQuotient p) := by
  let f := Quot.mk (PolytopeRel p)
  have hc : Continuous f := continuous_quot_mk
  have hfull : f '' K = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨q, rfl⟩ := Quot.exists_rep x
    obtain ⟨r, hr, hrel⟩ := hcover q
    exact ⟨r, hr, (Quot.sound hrel).symm⟩
  refine ⟨⟨hfull ▸ hK.image hc⟩, ?_⟩
  intro hdisc
  let := hdisc
  obtain ⟨q, hq, r, hr, hne⟩ := hdiff
  have hsub := (hconn.image f hc.continuousOn).subsingleton
  exact hne ((polytopeQuotient_mk_eq p q r).mp (hsub ⟨q, hq, rfl⟩ ⟨r, hr, rfl⟩))

open scoped BigOperators

theorem polytopeHomogeneous_sum {d : ℕ} {ι : Type} [Fintype ι]
    (w : ι → ℝ) (x : ι → Fin d → ℝ) :
    (∑ i, w i • Fin.cons 1 (x i)) =
      Fin.cons (∑ i, w i) (∑ i, w i • x i) := by
  ext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [Finset.sum_apply]
  · simp [Finset.sum_apply]

theorem polytopeHomogeneous_map_convexHull {d : ℕ} {P Q : Set (Fin d → ℝ)}
    (g : (Fin (d + 1) → ℝ) ≃ₗ[ℝ] (Fin (d + 1) → ℝ))
    (hQ : Convex ℝ Q)
    (h : ∀ x ∈ P, ∃ y ∈ Q, ∃ a : ℝ, 0 < a ∧
      g (Fin.cons 1 x) = a • Fin.cons 1 y) :
    ∀ x ∈ convexHull ℝ P, ∃ y ∈ Q, ∃ a : ℝ, 0 < a ∧
      g (Fin.cons 1 x) = a • Fin.cons 1 y := by
  classical
  intro x hx
  obtain ⟨ι, _, w, z, hw₀, hw₁, hz, rfl⟩ :=
    mem_convexHull_iff_exists_fintype.mp hx
  choose y hy a ha he using fun i => h (z i) (hz i)
  let c : ℝ := ∑ i, w i * a i
  have hc : 0 < c := by
    have hex : ∃ i, 0 < w i := by
      by_contra! h
      have hsum : ∑ i, w i ≤ 0 := Finset.sum_nonpos fun i _ => h i
      linarith
    obtain ⟨i, hi⟩ := hex
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hw₀ j) (ha j).le)
      ⟨i, Finset.mem_univ _, mul_pos hi (ha i)⟩
  let v : ι → ℝ := fun i => w i * a i / c
  have hv₀ (i : ι) : 0 ≤ v i := div_nonneg (mul_nonneg (hw₀ i) (ha i).le) hc.le
  have hv₁ : ∑ i, v i = 1 := by
    simp only [v, ← Finset.sum_div]
    exact div_self hc.ne'
  refine ⟨∑ i, v i • y i, hQ.sum_mem (fun i _ => hv₀ i) hv₁ (fun i _ => hy i), c, hc, ?_⟩
  rw [← hw₁, ← polytopeHomogeneous_sum, map_sum]
  have hterm (i : ι) : g (w i • Fin.cons 1 (z i)) =
      c • (v i • Fin.cons 1 (y i)) := by
    rw [map_smul, he, smul_smul, smul_smul]
    congr 1
    dsimp [v]
    field_simp [hc.ne']
  simp_rw [hterm]
  rw [← Finset.smul_sum, polytopeHomogeneous_sum, hv₁, hw₁]

theorem polytopeProjective_of_vertices {d n : ℕ}
    (p q : Fin n → Fin d → ℝ) (e : Fin n ≃ Fin n)
    (g : (Fin (d + 1) → ℝ) ≃ₗ[ℝ] (Fin (d + 1) → ℝ))
    (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (h : ∀ i, g (Fin.cons 1 (p i)) = a i • Fin.cons 1 (q (e i))) :
    ProjectivelyEquivalent (vertexHull p) (vertexHull q) := by
  have hf : ∀ x ∈ vertexHull p, ∃ y ∈ vertexHull q, ∃ b : ℝ, 0 < b ∧
      g (Fin.cons 1 x) = b • Fin.cons 1 y := by
    refine polytopeHomogeneous_map_convexHull g (convex_convexHull _ _) ?_
    rintro x ⟨i, rfl⟩
    exact ⟨q (e i), subset_convexHull ℝ _ ⟨e i, rfl⟩, a i, ha i, h i⟩
  have hb : ∀ y ∈ vertexHull q, ∃ x ∈ vertexHull p, ∃ b : ℝ, 0 < b ∧
      g.symm (Fin.cons 1 y) = b • Fin.cons 1 x := by
    refine polytopeHomogeneous_map_convexHull g.symm (convex_convexHull _ _) ?_
    rintro y ⟨j, rfl⟩
    obtain ⟨i, rfl⟩ := e.surjective j
    refine ⟨p i, subset_convexHull ℝ _ ⟨i, rfl⟩, (a i)⁻¹, inv_pos.mpr (ha i), ?_⟩
    apply g.injective
    rw [LinearEquiv.apply_symm_apply, map_smul, h, smul_smul, inv_mul_cancel₀ (ha i).ne', one_smul]
  refine ⟨g, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, b, hb, hxy⟩ := hf x hx
    exact ⟨y, hy, b, hb.ne', hxy⟩
  · intro y hy
    obtain ⟨x, hx, b, hb, hxy⟩ := hb y hy
    refine ⟨x, hx, b⁻¹, inv_ne_zero hb.ne', ?_⟩
    apply g.symm.injective
    rw [LinearEquiv.symm_apply_apply, map_smul, hxy, smul_smul, inv_mul_cancel₀ hb.ne', one_smul]

theorem polytopeHalfspace {d : ℕ} (l : (Fin d → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) :
    Convex ℝ {x | l x ≤ c} := by
  intro x hx y hy a b ha hb hab
  change l (a • x + b • y) ≤ c
  change l x ≤ c at hx
  change l y ≤ c at hy
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  calc
    a * l x + b * l y ≤ a * c + b * c :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = c := by rw [← add_mul, hab, one_mul]

theorem polytopeSupportingLevel {d : ℕ} (P : Set (Fin d → ℝ))
    (l : (Fin d → ℝ) →ₗ[ℝ] ℝ) (c : ℝ)
    (h : ∀ x ∈ P, l x ≤ c) :
    {x ∈ convexHull ℝ P | l x = c} =
      convexHull ℝ {x ∈ P | l x = c} := by
  classical
  have hdom : convexHull ℝ P ⊆ {x | l x ≤ c} :=
    convexHull_min h (polytopeHalfspace l c)
  apply Set.Subset.antisymm
  · rintro x ⟨hx, hsat⟩
    obtain ⟨ι, _, w, z, hw₀, hw₁, hz, rfl⟩ :=
      mem_convexHull_iff_exists_fintype.mp hx
    have hlin : ∑ i, w i * l (z i) = c := by
      simpa only [map_sum, map_smul, smul_eq_mul] using hsat
    have hsum : ∑ i, w i * (c - l (z i)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw₁, one_mul, hlin, sub_self]
    have hnon (i : ι) : 0 ≤ w i * (c - l (z i)) :=
      mul_nonneg (hw₀ i) (sub_nonneg.mpr (h (z i) (hz i)))
    have heq (i : ι) (hi : 0 < w i) : l (z i) = c := by
      have hh := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hnon j)
        (Finset.mem_univ i)
      rw [hsum] at hh
      rcases mul_eq_zero.mp (le_antisymm hh (hnon i)) with hw | hh
      · exact (hi.ne' hw).elim
      · exact (sub_eq_zero.mp hh).symm
    let s : Finset ι := Finset.univ.filter fun i => 0 < w i
    have hsub : s ⊆ Finset.univ := Finset.filter_subset _ _
    have hs (i : ι) (hi : i ∉ s) : w i = 0 := by
      refine le_antisymm (le_of_not_gt fun hwi => hi ?_) (hw₀ i)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi⟩
    have hws : ∑ i ∈ s, w i = 1 := by
      rw [← hw₁]
      exact Finset.sum_subset hsub fun i _ hi => hs i hi
    have hzsum : (∑ i ∈ s, w i • z i) = ∑ i, w i • z i :=
      Finset.sum_subset hsub fun i _ hi => by rw [hs i hi, zero_smul]
    rw [← hzsum]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => hw₀ i) hws ?_
    intro i hi
    exact subset_convexHull ℝ _ ⟨hz i, heq i (Finset.mem_filter.mp hi).2⟩
  · apply convexHull_min
    · intro x hx
      exact ⟨subset_convexHull ℝ P hx.1, hx.2⟩
    · intro x hx y hy a b ha hb hab
      refine ⟨(convex_convexHull ℝ P) hx.1 hy.1 ha hb hab, ?_⟩
      change l (a • x + b • y) = c
      rw [map_add, map_smul, map_smul, hx.2, hy.2, smul_eq_mul, smul_eq_mul,
        ← add_mul, hab, one_mul]

def polytopeTightSets {d n : ℕ} (p : Fin n → Fin d → ℝ) : Set (Set (Fin n)) :=
  {I | ∃ (l : (Fin d → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
    (∀ i, l (p i) ≤ c) ∧ I = {i | l (p i) = c}}

theorem polytope_face_tight_sets {d n : ℕ} (p : Fin n → Fin d → ℝ) :
    Nonempty (↥(faces (vertexHull p)) ≃o ↥(polytopeTightSets p)) := by
  have hlevel (l : (Fin d → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) (h : ∀ i, l (p i) ≤ c) :
      {x ∈ vertexHull p | l x = c} =
        convexHull ℝ (p '' {i | l (p i) = c}) := by
    have hP : ∀ x ∈ Set.range p, l x ≤ c := by rintro x ⟨i, rfl⟩; exact h i
    rw [vertexHull, polytopeSupportingLevel _ l c hP]
    congr 1
    ext x
    constructor
    · rintro ⟨⟨i, rfl⟩, hi⟩
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, hi⟩
  have hverts (l : (Fin d → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) :
      p ⁻¹' {x ∈ vertexHull p | l x = c} = {i | l (p i) = c} := by
    ext i
    exact ⟨fun h => h.2, fun h => ⟨subset_convexHull ℝ _ ⟨i, rfl⟩, h⟩⟩
  have hnonemptyLevel (F : ↥(faces (vertexHull p))) :
      ∃ (l : (Fin d → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
        (∀ x ∈ vertexHull p, l x ≤ c) ∧ F.val = {x ∈ vertexHull p | l x = c} := by
    rcases F.property with h | h
    · refine ⟨0, 1, fun x _ => by simp, ?_⟩
      simp [h]
    · exact h
  have hto (F : ↥(faces (vertexHull p))) : p ⁻¹' F.val ∈ polytopeTightSets p := by
    obtain ⟨l, c, hl, hr⟩ := hnonemptyLevel F
    exact ⟨l, c, fun i => hl (p i) (subset_convexHull ℝ _ ⟨i, rfl⟩), hr ▸ hverts l c⟩
  have hfrom (I : ↥(polytopeTightSets p)) :
      convexHull ℝ (p '' I.val) ∈ faces (vertexHull p) := by
    obtain ⟨l, c, hl, hr⟩ := I.property
    right
    refine ⟨l, c, ?_, ?_⟩
    · exact convexHull_min (by rintro x ⟨i, rfl⟩; exact hl i) (polytopeHalfspace l c)
    · rw [hr, ← hlevel l c hl]
  have hrec (F : ↥(faces (vertexHull p))) : F.val = convexHull ℝ (p '' (p ⁻¹' F.val)) := by
    obtain ⟨l, c, hl, he⟩ := hnonemptyLevel F
    have hp (i : Fin n) : l (p i) ≤ c := hl _ (subset_convexHull ℝ _ ⟨i, rfl⟩)
    rw [he, hverts, hlevel l c hp]
  refine ⟨{ toFun := fun F => ⟨p ⁻¹' F.val, hto F⟩
            invFun := fun I => ⟨convexHull ℝ (p '' I.val), hfrom I⟩
            left_inv := fun F => Subtype.ext (hrec F).symm
            right_inv := ?_
            map_rel_iff' := ?_ }⟩
  · intro I
    obtain ⟨l, c, hl, he⟩ := I.property
    apply Subtype.ext
    change p ⁻¹' convexHull ℝ (p '' I.val) = I.val
    rw [he, ← hlevel l c hl, hverts]
  · intro F G
    change (p ⁻¹' F.val ⊆ p ⁻¹' G.val) ↔ F.val ⊆ G.val
    refine ⟨fun h => ?_, fun h => Set.preimage_mono h⟩
    rw [hrec F, hrec G]
    exact convexHull_mono (Set.image_mono h)

def polytopeVectorTightSets {ι V : Type} [AddCommGroup V] [Module ℝ V]
    (v : ι → V) : Set (Set ι) :=
  {I | ∃ l : V →ₗ[ℝ] ℝ, (∀ i, 0 ≤ l (v i)) ∧ I = {i | l (v i) = 0}}

def polytopeTailLinear (d : ℕ) : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
  LinearMap.pi fun i => LinearMap.proj i.succ

def polytopeEmbedLinear (d : ℕ) : (Fin d → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) :=
  LinearMap.pi fun j => Fin.cases 0 (fun i => LinearMap.proj i) j

theorem polytopeTightSets_eq_vectors {d n : ℕ} (p : Fin n → Fin d → ℝ) :
    polytopeTightSets p = polytopeVectorTightSets (fun i : Fin n => (Fin.cons (1 : ℝ) (p i) : Fin (d + 1) → ℝ)) := by
  ext I
  constructor
  · rintro ⟨l, c, hl, hI⟩
    let L : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ :=
      c • LinearMap.proj 0 - l.comp (polytopeTailLinear d)
    have hL (i : Fin n) : L (Fin.cons 1 (p i)) = c - l (p i) := by
      have htail : polytopeTailLinear d (Fin.cons 1 (p i)) = p i := by
        ext j
        rfl
      simp [L, htail]
    refine ⟨L, fun i => (hL i).symm ▸ sub_nonneg.mpr (hl i), ?_⟩
    rw [hI]
    ext i
    change l (p i) = c ↔ L (Fin.cons 1 (p i)) = 0
    rw [hL, sub_eq_zero, eq_comm]
  · rintro ⟨L, hL, hI⟩
    let l := -(L.comp (polytopeEmbedLinear d))
    let c := L (Fin.cons 1 (0 : Fin d → ℝ))
    have hsum (x : Fin d → ℝ) : Fin.cons 1 x =
        Fin.cons 1 (0 : Fin d → ℝ) + polytopeEmbedLinear d x := by
      ext j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp [polytopeEmbedLinear]
      · simp [polytopeEmbedLinear]
    have he (i : Fin n) : L (Fin.cons 1 (p i)) = c - l (p i) := by
      rw [hsum (p i), map_add]
      simp [c, l]
    refine ⟨l, c, fun i => sub_nonneg.mp ((he i) ▸ hL i), ?_⟩
    rw [hI]
    ext i
    change L (Fin.cons 1 (p i)) = 0 ↔ l (p i) = c
    rw [he, sub_eq_zero, eq_comm]

def polytopePositiveSupport {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (w : ι → V) (S : Set ι) : Prop :=
  ∃ a : ι → ℝ, (∀ i, 0 ≤ a i) ∧ {i | 0 < a i} = S ∧ ∑ i, a i • w i = 0

def polytopeGaleMap {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (w : ι → V) : (ι → ℝ) →ₗ[ℝ] V where
  toFun a := ∑ i, a i • w i
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c a := by simp [mul_smul, Finset.smul_sum]

def polytopeUnit {ι : Type} [DecidableEq ι] (i : ι) : ι → ℝ := Pi.single i 1

@[simp] theorem polytopeUnit_apply {ι : Type} [DecidableEq ι] (i j : ι) :
    polytopeUnit i j = if j = i then 1 else 0 := by
  by_cases h : j = i
  · subst j
    simp [polytopeUnit]
  · simp [polytopeUnit, h]

-- Use one nonpivot index for the constant row and one for each affine coordinate.
def polytopeGaleRows {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (w : ι → Fin 3 → ℝ) (k : Fin 3 → ι) (j : Fin d → ι) :
    ι → Fin d → ℝ :=
  fun i r => polytopeUnit (j r) i -
    ∑ t : Fin 3, w (j r) t * polytopeUnit (k t) i

theorem polytopeGale_row_mem {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (w : ι → Fin 3 → ℝ) (k : Fin 3 → ι) (j : Fin d → ι)
    (hk : ∀ t, w (k t) = polytopeUnit t) (r : Fin d) :
    polytopeGaleMap w (fun i => polytopeGaleRows w k j i r) = 0 := by
  rw [show (fun i => polytopeGaleRows w k j i r) =
      polytopeUnit (j r) - ∑ t : Fin 3, w (j r) t • polytopeUnit (k t) by
    ext i
    simp [polytopeGaleRows, Finset.sum_apply, smul_eq_mul]]
  have single (i : ι) : polytopeGaleMap w (polytopeUnit i) = w i := by
    classical
    change ∑ l, polytopeUnit i l • w l = w i
    unfold polytopeUnit
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ h
      rw [Pi.single_eq_of_ne h, zero_smul]
    · simp
  rw [map_sub, map_sum, single]
  simp only [map_smul, single, hk]
  ext t
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  unfold polytopeUnit
  rw [Finset.sum_eq_single t]
  · simp
  · intro b _ h
    rw [Pi.single_eq_of_ne (Ne.symm h), mul_zero]
  · simp

theorem polytopeGale_single {ι V : Type} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℝ V] (w : ι → V) (i : ι) :
    polytopeGaleMap w (polytopeUnit i) = w i := by
  change ∑ l, polytopeUnit i l • w l = w i
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hl
    simp [hl]
  · simp

theorem polytopeGale_zero_on_pivot {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : ι → Fin 3 → ℝ) (k : Fin 3 → ι) (hk : Function.Injective k)
    (hu : ∀ t, w (k t) = polytopeUnit t) (b : ι → ℝ)
    (hb : polytopeGaleMap w b = 0) (hn : ∀ i ∉ Set.range k, b i = 0) : b = 0 := by
  have he : b = ∑ t : Fin 3, b (k t) • polytopeUnit (k t) := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, polytopeUnit_apply]
    by_cases h : i ∈ Set.range k
    · obtain ⟨t, rfl⟩ := h
      rw [Finset.sum_eq_single t]
      · simp
      · intro u _ h
        simp [hk.ne (Ne.symm h)]
      · simp
    · rw [hn i h]
      symm
      apply Finset.sum_eq_zero
      intro t _
      simp [show i ≠ k t from fun he => h ⟨t, he.symm⟩]
  have hc : ∑ t : Fin 3, b (k t) • polytopeUnit t = 0 := by
    rw [he, map_sum] at hb
    simpa only [map_smul, polytopeGale_single, hu] using hb
  have hz (t : Fin 3) : b (k t) = 0 := by
    have hc' := congrFun hc t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc'
    rw [Finset.sum_eq_single t] at hc'
    · simpa using hc'
    · intro u _ hu
      simp [Ne.symm hu]
    · simp
  ext i
  by_cases h : i ∈ Set.range k
  · obtain ⟨t, rfl⟩ := h
    exact hz t
  · exact hn i h

theorem polytopeGaleRows_nonpivot {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (w : ι → Fin 3 → ℝ) (k : Fin 3 → ι) (j : Fin d → ι)
    {i : ι} (hi : i ∉ Set.range k) (r : Fin d) :
    polytopeGaleRows w k j i r = polytopeUnit (j r) i := by
  unfold polytopeGaleRows
  rw [show (∑ t : Fin 3, w (j r) t * polytopeUnit (k t) i) = 0 from
    Finset.sum_eq_zero fun t _ => by simp [show i ≠ k t from fun h => hi ⟨t, h.symm⟩]]
  ring

def polytopeEvalRows {ι : Type} {d : ℕ} (p : ι → Fin d → ℝ) :
    ((Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun l i := l (Fin.cons 1 (p i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem polytopeGale_eval_range {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (w : ι → Fin 3 → ℝ) (k : Fin 3 → ι) (j : Fin d → ι) (i₀ : ι)
    (hk : Function.Injective k) (hj : Function.Injective j)
    (h₀ : i₀ ∉ Set.range k) (h₁ : i₀ ∉ Set.range j)
    (hjk : ∀ r, j r ∉ Set.range k)
    (hfull : ∀ i, i ∉ Set.range k → i ≠ i₀ → i ∈ Set.range j)
    (hu : ∀ t, w (k t) = polytopeUnit t)
    (hbal : ∑ i, w i = 0) :
    LinearMap.range (polytopeEvalRows (polytopeGaleRows w k j)) =
      LinearMap.ker (polytopeGaleMap w) := by
  classical
  have heval (l : (Fin (d+1) → ℝ) →ₗ[ℝ] ℝ) (i : ι) :
      l (Fin.cons 1 (polytopeGaleRows w k j i)) =
        l (polytopeUnit 0) + ∑ r : Fin d, l (polytopeUnit r.succ) * polytopeGaleRows w k j i r := by
    have hsum : Fin.cons 1 (polytopeGaleRows w k j i) =
        polytopeUnit 0 + ∑ r : Fin d, polytopeGaleRows w k j i r • polytopeUnit r.succ := by
      ext t
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, polytopeUnit_apply]
      refine Fin.cases ?_ (fun r => ?_) t
      · have hh (r : Fin d) : (0 : Fin (d+1)) ≠ r.succ := (Fin.succ_ne_zero r).symm
        simp [hh]
      · rw [Finset.sum_eq_single r]
        · simp
        · intro u _ h
          simp [Ne.symm h]
        · simp
    rw [hsum, map_add, map_sum]
    simp only [map_smul, smul_eq_mul, mul_comm]
  have hconst : polytopeGaleMap w (fun _ => 1) = 0 := by
    simpa [polytopeGaleMap] using hbal
  have hfamily (c : ℝ) (b : Fin d → ℝ) :
      polytopeGaleMap w (fun i => c + ∑ r : Fin d, b r * polytopeGaleRows w k j i r) = 0 := by
    have hf : (fun i => c + ∑ r : Fin d, b r * polytopeGaleRows w k j i r) =
        c • (fun _ => 1) + ∑ r : Fin d, b r • (fun i => polytopeGaleRows w k j i r) := by
      ext i
      simp [Finset.sum_apply, smul_eq_mul]
    rw [hf, map_add, map_smul, hconst, smul_zero, zero_add, map_sum]
    apply Finset.sum_eq_zero
    intro r _
    rw [map_smul, polytopeGale_row_mem _ _ _ hu, smul_zero]
  ext a
  change (∃ l, polytopeEvalRows (polytopeGaleRows w k j) l = a) ↔ polytopeGaleMap w a = 0
  constructor
  · rintro ⟨l, rfl⟩
    change polytopeGaleMap w (fun i => l (Fin.cons 1 (polytopeGaleRows w k j i))) = 0
    simp_rw [heval]
    exact hfamily _ _
  · intro ha
    let l : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ :=
      a i₀ • LinearMap.proj 0 + ∑ r : Fin d, (a (j r) - a i₀) • LinearMap.proj r.succ
    have hl (i : ι) : l (Fin.cons 1 (polytopeGaleRows w k j i)) =
        a i₀ + ∑ r : Fin d, (a (j r) - a i₀) * polytopeGaleRows w k j i r := by
      simp [l, LinearMap.sum_apply, smul_eq_mul]
    refine ⟨l, sub_eq_zero.mp (polytopeGale_zero_on_pivot w k hk hu _ ?_ ?_)⟩
    · change polytopeGaleMap w ((fun i => l (Fin.cons 1 (polytopeGaleRows w k j i))) - a) = 0
      rw [map_sub, ha, sub_zero]
      simp_rw [hl]
      exact hfamily _ _
    · intro i hi
      change l (Fin.cons 1 (polytopeGaleRows w k j i)) - a i = 0
      rw [hl]
      simp_rw [polytopeGaleRows_nonpivot w k j hi]
      by_cases h : i = i₀
      · subst i
        have hzero : (∑ r : Fin d, (a (j r) - a i₀) * polytopeUnit (j r) i₀) = 0 := by
          apply Finset.sum_eq_zero
          intro r _
          simp [show i₀ ≠ j r from fun h => h₁ ⟨r, h.symm⟩]
        rw [hzero, add_zero, sub_self]
      · obtain ⟨r, rfl⟩ := hfull i hi h
        rw [Finset.sum_eq_single r]
        · simp
        · intro u _ h
          simp [hj.ne (Ne.symm h)]
        · simp

-- The complement of a face is the positive support of a dependency among the Gale vectors.
theorem polytopeGale_tight_iff {n d : ℕ} (p : Fin n → Fin d → ℝ)
    {V : Type} [AddCommGroup V] [Module ℝ V] (w : Fin n → V)
    (hrow : LinearMap.range (polytopeEvalRows p) = LinearMap.ker (polytopeGaleMap w))
    (I : Set (Fin n)) :
    I ∈ polytopeTightSets p ↔ polytopePositiveSupport w Iᶜ := by
  rw [polytopeTightSets_eq_vectors]
  change (∃ l : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ,
      (∀ i, 0 ≤ l (Fin.cons 1 (p i))) ∧ I = {i | l (Fin.cons 1 (p i)) = 0}) ↔ _
  constructor
  · rintro ⟨l, h, rfl⟩
    refine ⟨polytopeEvalRows p l, h, ?_, ?_⟩
    · ext i
      exact ⟨fun hp hz => hp.ne' hz, fun hz => lt_of_le_of_ne (h i) (Ne.symm hz)⟩
    · have hL : polytopeEvalRows p l ∈ LinearMap.range (polytopeEvalRows p) := ⟨l, rfl⟩
      rw [hrow, LinearMap.mem_ker] at hL
      exact hL
  · rintro ⟨a, ha, hs, hb⟩
    have hh : a ∈ LinearMap.ker (polytopeGaleMap w) := hb
    rw [← hrow] at hh
    obtain ⟨l, rfl⟩ := hh
    refine ⟨l, ha, ?_⟩
    ext i
    change i ∈ I ↔ l (Fin.cons 1 (p i)) = 0
    have he : 0 < l (Fin.cons 1 (p i)) ↔ i ∉ I := Set.ext_iff.mp hs i
    constructor
    · intro hi
      exact le_antisymm (le_of_not_gt fun h => he.mp h hi) (ha i)
    · intro hi
      by_contra hn
      exact (he.mpr hn).ne' hi

theorem polytopeGale_of_enum {n d : ℕ} (p : Fin n → Fin d → ℝ) :
    ∃ V : Type, ∃ _ : AddCommGroup V, ∃ _ : Module ℝ V, ∃ w : Fin n → V,
      Function.Surjective (polytopeGaleMap w) ∧
        LinearMap.range (polytopeEvalRows p) = LinearMap.ker (polytopeGaleMap w) := by
  let L := LinearMap.range (polytopeEvalRows p)
  let V := (Fin n → ℝ) ⧸ L
  let w : Fin n → V := fun i => L.mkQ (polytopeUnit i)
  have he : polytopeGaleMap w = L.mkQ := by
    apply LinearMap.ext
    intro a
    change ∑ i, a i • L.mkQ (polytopeUnit i) = L.mkQ a
    simp_rw [← map_smul]
    rw [← map_sum]
    congr 1
    ext j
    simp
  refine ⟨V, inferInstance, inferInstance, w, ?_, ?_⟩
  · rw [he]
    exact L.mkQ_surjective
  · rw [he, Submodule.ker_mkQ]

def polytopeSignEq (a b : ℝ) : Prop :=
  (a = 0 ↔ b = 0) ∧ (0 < a ↔ 0 < b)

-- Preserve the specified coefficient while removing a linear dependence from the other terms.
theorem polytopeGale_minimal_balance {ι V : Type} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℝ V] (v : ι → V) (S : Set ι) (i : ι)
    (hi : i ∈ S) (hS : polytopePositiveSupport v S) :
    ∃ a : ι → ℝ, a i = 1 ∧ (∀ j, 0 ≤ a j) ∧ (∀ j, 0 < a j → j ∈ S) ∧
      polytopeGaleMap v a = 0 ∧
      LinearIndependent ℝ (fun j : {j // j ≠ i ∧ 0 < a j} => v j.val) := by
  classical
  let supp (a : ι → ℝ) := Finset.univ.filter fun j => 0 < a j
  let Q (n : ℕ) := ∃ a : ι → ℝ, (supp a).card = n ∧ a i = 1 ∧
    (∀ j, 0 ≤ a j) ∧ (∀ j, 0 < a j → j ∈ S) ∧ polytopeGaleMap v a = 0
  have hQ : ∃ n, Q n := by
    obtain ⟨a, ha, he, hb⟩ := hS
    have hai : 0 < a i := (Set.ext_iff.mp he i).mpr hi
    let b : ι → ℝ := (a i)⁻¹ • a
    refine ⟨(supp b).card, b, rfl, ?_, ?_, ?_, ?_⟩
    · change (a i)⁻¹ * a i = 1
      exact inv_mul_cancel₀ hai.ne'
    · intro j
      exact mul_nonneg (inv_nonneg.mpr (ha i)) (ha j)
    · intro j hj
      change 0 < (a i)⁻¹ * a j at hj
      rw [← he]
      exact pos_of_mul_pos_right hj (inv_nonneg.mpr (ha i))
    · rw [show b = (a i)⁻¹ • a from rfl, map_smul]
      change (a i)⁻¹ • (∑ j, a j • v j) = 0
      rw [hb, smul_zero]
  obtain ⟨a, hcard, hai, ha, hmem, hb⟩ := Nat.find_spec hQ
  refine ⟨a, hai, ha, hmem, hb, ?_⟩
  let A := {j : ι // j ≠ i ∧ 0 < a j}
  by_contra hn
  change ¬ LinearIndependent ℝ (fun j : A => v j.val) at hn
  rw [Fintype.linearIndependent_iff] at hn
  push Not at hn
  obtain ⟨u, hsum, j, hj⟩ := hn
  let u' : A → ℝ := if 0 < u j then u else -u
  have hj' : 0 < u' j := by
    dsimp [u']
    split_ifs with h
    · exact h
    · exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) hj)
  have hsum' : ∑ x : A, u' x • v x.val = 0 := by
    dsimp [u']
    split_ifs
    · exact hsum
    · simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hsum, neg_zero]
  let b : ι → ℝ := fun x => if h : x ≠ i ∧ 0 < a x then u' ⟨x, h⟩ else 0
  have hbi : b i = 0 := by simp [b]
  have hbs : polytopeGaleMap v b = 0 := by
    change ∑ x, b x • v x = 0
    rw [← hsum']
    let T := Finset.univ.filter fun x => x ≠ i ∧ 0 < a x
    have ht (x : ι) : x ∈ T ↔ x ≠ i ∧ 0 < a x := by simp [T]
    refine Eq.trans ?_ (Eq.trans (Finset.sum_subtype (F := inferInstanceAs (Fintype A)) T ht (fun x => b x • v x)) ?_)
    · symm
      exact Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun x _ hx => by
        have h : ¬ (x ≠ i ∧ 0 < a x) := fun h => hx ((ht x).mpr h)
        simp [b, h]
    · apply Finset.sum_congr rfl
      intro x _
      simp [b, x.property]
  let B := Finset.univ.filter fun x => 0 < b x
  have hbpos (x : ι) (hx : x ∈ B) : 0 < b x := (Finset.mem_filter.mp hx).2
  have hab (x : ι) (hx : x ∈ B) : 0 < a x := by
    by_contra hn
    have h := hbpos x hx
    simp [b, hn] at h
  have hBn : B.Nonempty := ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    simpa [b, j.property] using hj'⟩⟩
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image B (fun x => a x / b x) hBn
  let t := a k / b k
  have ht : 0 < t := div_pos (hab k hk) (hbpos k hk)
  let c : ι → ℝ := a - t • b
  have hc (x : ι) : 0 ≤ c x := by
    change 0 ≤ a x - t * b x
    by_cases h : 0 < b x
    · have htx : t ≤ a x / b x := hmin x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact sub_nonneg.mpr ((le_div_iff₀ h).mp htx)
    · exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt h)).trans (ha x))
  have hca (x : ι) (hx : 0 < c x) : 0 < a x := by
    by_contra! h
    have hzero : b x = 0 := by simp [b, not_lt.mpr h]
    have : c x = a x := by simp [c, hzero]
    exact (not_lt.mpr h) (this ▸ hx)
  have hci : c i = 1 := by simp [c, hai, hbi]
  have hck : c k = 0 := by
    change a k - a k / b k * b k = 0
    field_simp [(hbpos k hk).ne']
    <;> ring
  have hcb : polytopeGaleMap v c = 0 := by simp [c, hb, hbs]
  have hlt : (supp c).card < (supp a).card := by
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hca x (Finset.mem_filter.mp hx).2⟩,
      ?_⟩
    intro he
    have hka : k ∈ supp a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab k hk⟩
    rw [← he] at hka
    exact (Finset.mem_filter.mp hka).2.ne' hck
  exact (not_lt_of_ge (Nat.find_min' hQ
      (show Q (supp c).card from ⟨c, rfl, hci, hc, fun x hx => hmem x (hca x hx), hcb⟩)))
    (hcard ▸ hlt)
def polytopeDet {R : Type} [CommRing R] (a b c : Fin 3 → R) : R :=
  (a 1 * b 2 - a 2 * b 1) * c 0 +
  (a 2 * b 0 - a 0 * b 2) * c 1 +
  (a 0 * b 1 - a 1 * b 0) * c 2

def polytopeCross {R : Type} [CommRing R] (a b : Fin 3 → R) : Fin 3 → R :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

@[simp] theorem polytopeVecThird {R : Type} (a b c : R) :
    ![a,b,c] (2 : Fin 3) = c := rfl

theorem polytopeDet_swap₁ {R : Type} [CommRing R] (a b c : Fin 3 → R) :
    polytopeDet b a c = -polytopeDet a b c := by unfold polytopeDet; ring

theorem polytopeDet_swap₂ {R : Type} [CommRing R] (a b c : Fin 3 → R) :
    polytopeDet a c b = -polytopeDet a b c := by unfold polytopeDet; ring

theorem polytopeDet_scale {R : Type} [CommRing R] (a b c : Fin 3 → R) (x y z : R) :
    polytopeDet (fun i => x * a i) (fun i => y * b i) (fun i => z * c i) =
      (x * y * z) * polytopeDet a b c := by unfold polytopeDet; ring

theorem polytopeDet_repeat₁ {R : Type} [CommRing R] (a b : Fin 3 → R) :
    polytopeDet a a b = 0 := by unfold polytopeDet; ring

theorem polytopeDet_repeat₂ {R : Type} [CommRing R] (a b : Fin 3 → R) :
    polytopeDet a b b = 0 := by unfold polytopeDet; ring

theorem polytopeDet_repeat₃ {R : Type} [CommRing R] (a b : Fin 3 → R) :
    polytopeDet a b a = 0 := by unfold polytopeDet; ring

theorem polytopeSignEq.neg {a b : ℝ} (h : polytopeSignEq a b) :
    polytopeSignEq (-a) (-b) := by
  refine ⟨by simpa using h.1, ?_⟩
  rw [neg_pos, neg_pos]
  constructor <;> intro ha <;> by_contra! hle
  · rcases hle.eq_or_lt with he | hp
    · exact ha.ne (h.1.mpr he.symm)
    · exact (not_lt_of_ge ha.le) (h.2.mpr hp)
  · rcases hle.eq_or_lt with he | hp
    · exact ha.ne (h.1.mp he.symm)
    · exact (not_lt_of_ge ha.le) (h.2.mp hp)

theorem polytopeDet_sort {ι : Type} [LinearOrder ι] (v w : ι → Fin 3 → ℝ)
    (h : ∀ i j k, i < j → j < k →
      polytopeSignEq (polytopeDet (v i) (v j) (v k)) (polytopeDet (w i) (w j) (w k))) :
    ∀ i j k, polytopeSignEq (polytopeDet (v i) (v j) (v k))
      (polytopeDet (w i) (w j) (w k)) := by
  intro i j k
  rcases lt_trichotomy i j with hij | rfl | hji
  · rcases lt_trichotomy j k with hjk | rfl | hkj
    · exact h i j k hij hjk
    · simp [polytopeDet_repeat₂, polytopeSignEq]
    · rcases lt_trichotomy i k with hik | rfl | hki
      · rw [polytopeDet_swap₂ (v i) (v k) (v j), polytopeDet_swap₂ (w i) (w k) (w j)]
        exact (h i k j hik hkj).neg
      · simp [polytopeDet_repeat₃, polytopeSignEq]
      · rw [polytopeDet_swap₂ (v i) (v k) (v j), polytopeDet_swap₁ (v k) (v i) (v j),
            polytopeDet_swap₂ (w i) (w k) (w j), polytopeDet_swap₁ (w k) (w i) (w j)]
        simpa only [neg_neg] using h k i j hki hij
  · simp [polytopeDet_repeat₁, polytopeSignEq]
  · rcases lt_trichotomy i k with hik | rfl | hki
    · rw [polytopeDet_swap₁ (v j) (v i) (v k), polytopeDet_swap₁ (w j) (w i) (w k)]
      exact (h j i k hji hik).neg
    · simp [polytopeDet_repeat₃, polytopeSignEq]
    · rcases lt_trichotomy j k with hjk | rfl | hkj
      · rw [polytopeDet_swap₁ (v j) (v i) (v k), polytopeDet_swap₂ (v j) (v k) (v i),
            polytopeDet_swap₁ (w j) (w i) (w k), polytopeDet_swap₂ (w j) (w k) (w i)]
        simpa only [neg_neg] using h j k i hjk hki
      · simp [polytopeDet_repeat₂, polytopeSignEq]
      · rw [polytopeDet_swap₁ (v j) (v i) (v k), polytopeDet_swap₂ (v j) (v k) (v i),
            polytopeDet_swap₁ (v k) (v j) (v i), polytopeDet_swap₁ (w j) (w i) (w k),
            polytopeDet_swap₂ (w j) (w k) (w i), polytopeDet_swap₁ (w k) (w j) (w i)]
        simpa only [neg_neg] using (h k j i hkj hji).neg

def polytopeAffine (a : Fin 3 → Fin 3 → ℤ) (x y : ℝ) : Fin 3 → ℝ :=
  fun i => (a 0 i : ℝ) + (a 1 i : ℝ) * x + (a 2 i : ℝ) * y

def polytopeMonomial (x y : ℝ) : Fin 9 → ℝ :=
  ![x, y, x^2, x*y, y^2, x^3, x^2*y, x*y^2, y^3]

def polytopeDetPolynomial (a b c : Fin 3 → Fin 3 → ℤ) : Fin 10 → ℤ :=
  let d := fun i j k => polytopeDet (a i) (b j) (c k)
  ![d 0 0 0,
    d 1 0 0 + d 0 1 0 + d 0 0 1,
    d 2 0 0 + d 0 2 0 + d 0 0 2,
    d 1 1 0 + d 1 0 1 + d 0 1 1,
    d 1 2 0 + d 2 1 0 + d 1 0 2 + d 2 0 1 + d 0 1 2 + d 0 2 1,
    d 2 2 0 + d 2 0 2 + d 0 2 2,
    d 1 1 1,
    d 1 1 2 + d 1 2 1 + d 2 1 1,
    d 1 2 2 + d 2 1 2 + d 2 2 1,
    d 2 2 2]

def polytopePolynomialEval (p : Fin 10 → ℤ) (x y : ℝ) : ℝ :=
  (p 0 : ℝ) + ∑ j : Fin 9, (p j.succ : ℝ) * polytopeMonomial x y j

set_option maxHeartbeats 1300000 in
theorem polytopeDet_polynomial_eval (a b c : Fin 3 → Fin 3 → ℤ) (x y : ℝ) :
    polytopeDet (polytopeAffine a x y) (polytopeAffine b x y) (polytopeAffine c x y) =
      polytopePolynomialEval (polytopeDetPolynomial a b c) x y := by
  simp [polytopePolynomialEval, polytopeDetPolynomial, polytopeMonomial, polytopeAffine, polytopeDet,
    Fin.sum_univ_succ]
  ring

def polytopeGoodPolynomial (p : Fin 10 → ℤ) : Prop :=
  (∀ j, p j = 0) ∨ ∑ j : Fin 9, |p j.succ| < 128 * |p 0|

instance polytopeGoodPolynomialDec (p : Fin 10 → ℤ) : Decidable (polytopeGoodPolynomial p) :=
  inferInstanceAs (Decidable ((∀ j, p j = 0) ∨ ∑ j : Fin 9, |p j.succ| < 128 * |p 0|))

theorem polytopeGood_polynomial_sign (p : Fin 10 → ℤ) (x y : ℝ)
    (hx : |x| ≤ 1 / 128) (hy : |y| ≤ 1 / 128)
    (hp : polytopeGoodPolynomial p) :
    polytopeSignEq (p 0 : ℝ) (polytopePolynomialEval p x y) := by
  rcases hp with hz | h
  · simp [polytopePolynomialEval, polytopeSignEq, hz]
  · have hm (j : Fin 9) : |polytopeMonomial x y j| ≤ 1 / 128 := by
      fin_cases j <;> simp [polytopeMonomial, abs_mul, abs_pow]
      all_goals
        first
        | exact hx
        | exact hy
        | nlinarith [sq_abs x, sq_abs y, abs_nonneg x, abs_nonneg y,
            mul_nonneg (abs_nonneg x) (show 0 ≤ 1 / 128 - |x| by linarith),
            mul_nonneg (abs_nonneg y) (show 0 ≤ 1 / 128 - |y| by linarith),
            mul_nonneg (abs_nonneg x) (show 0 ≤ 1 / 128 - |y| by linarith),
            mul_nonneg (sq_nonneg |x|) (show 0 ≤ 1 / 128 - |x| by linarith),
            mul_nonneg (sq_nonneg |x|) (show 0 ≤ 1 / 128 - |y| by linarith),
            mul_nonneg (sq_nonneg |y|) (show 0 ≤ 1 / 128 - |x| by linarith),
            mul_nonneg (sq_nonneg |y|) (show 0 ≤ 1 / 128 - |y| by linarith)]
    have hsum : |∑ j : Fin 9, (p j.succ : ℝ) * polytopeMonomial x y j| < |(p 0 : ℝ)| := by
      calc
        _ ≤ ∑ j : Fin 9, |(p j.succ : ℝ) * polytopeMonomial x y j| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin 9, |(p j.succ : ℝ)| * (1 / 128) := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hm j) (abs_nonneg _)
        _ < _ := by
          rw [← Finset.sum_mul]
          have hc : (∑ j : Fin 9, |(p j.succ : ℝ)|) < 128 * |(p 0 : ℝ)| := by
            exact_mod_cast h
          linarith
    have hc : (p 0 : ℝ) ≠ 0 := fun h => by
      rw [h, abs_zero] at hsum
      exact (abs_nonneg _).not_gt hsum
    refine ⟨⟨fun h => (hc h).elim, ?_⟩, ?_⟩
    · intro he
      simp only [polytopePolynomialEval] at he
      have hh := abs_lt.mp hsum
      rcases lt_or_gt_of_ne hc with hn | hp
      · rw [abs_of_neg hn] at hh
        linarith
      · rw [abs_of_pos hp] at hh
        linarith
    · simp only [polytopePolynomialEval]
      have hh := abs_lt.mp hsum
      rcases lt_or_gt_of_ne hc with hn | hp
      · rw [abs_of_neg hn] at hh
        constructor <;> intro H <;> linarith [hh.1, hh.2]
      · rw [abs_of_pos hp] at hh
        constructor <;> intro H <;> linarith [hh.1, hh.2]
theorem polytopeBasis_sum {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    ∑ i, x i • polytopeUnit i = x := by
  ext j
  simp

theorem polytopeDet_matrix (v : Fin 3 → Fin 3 → ℝ) :
    (Matrix.of v).det = polytopeDet (v 0) (v 1) (v 2) := by
  rw [Matrix.det_fin_three]
  change v 0 0 * v 1 1 * v 2 2 - v 0 0 * v 1 2 * v 2 1 - v 0 1 * v 1 0 * v 2 2 +
    v 0 1 * v 1 2 * v 2 0 + v 0 2 * v 1 0 * v 2 1 - v 0 2 * v 1 1 * v 2 0 = _
  unfold polytopeDet
  ring

theorem polytopeDet_product (b : Fin 3 → Fin 3 → ℝ) (x y z : Fin 3 → ℝ) :
    polytopeDet (∑ i, x i • b i) (∑ i, y i • b i) (∑ i, z i • b i) =
      polytopeDet x y z * polytopeDet (b 0) (b 1) (b 2) := by
  simp [polytopeDet, Fin.sum_univ_three, smul_eq_mul]
  ring

theorem polytopeDet_nonzero_iff (b : Fin 3 → Fin 3 → ℝ) :
    polytopeDet (b 0) (b 1) (b 2) ≠ 0 ↔ LinearIndependent ℝ b := by
  constructor
  · intro hn
    by_contra hb
    exact hn ((polytopeDet_matrix b).symm.trans
      (Matrix.det_eq_zero_of_not_linearIndependent_rows (A := Matrix.of b) hb))
  · intro hs hzero
    have hc : Fintype.card (Fin 3) = Module.finrank ℝ (Fin 3 → ℝ) := by
      rw [Module.finrank_pi]
    let B := Module.Basis.mk hs (hs.span_eq_top_of_card_eq_finrank hc).ge
    have hB (x : Fin 3 → ℝ) : ∑ i, B.repr x i • b i = x := by
      simpa only [B, Module.Basis.mk_apply] using B.sum_repr x
    have h := polytopeDet_product b (B.repr (polytopeUnit 0)) (B.repr (polytopeUnit 1))
      (B.repr (polytopeUnit 2))
    rw [hB, hB, hB, hzero, mul_zero] at h
    norm_num [polytopeDet, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide] at h

theorem polytopeDet_linearEquiv_zero (g : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ))
    (x y z : Fin 3 → ℝ) :
    polytopeDet (g x) (g y) (g z) = 0 ↔ polytopeDet x y z = 0 := by
  have oneWay (g : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (x y z : Fin 3 → ℝ)
      (hz : polytopeDet x y z = 0) : polytopeDet (g x) (g y) (g z) = 0 := by
    have h (u : Fin 3 → ℝ) : (∑ i, u i • g (polytopeUnit i)) = g u := by
      simp only [← map_smul, ← map_sum, polytopeBasis_sum]
    rw [← h x, ← h y, ← h z, polytopeDet_product, hz, zero_mul]
  exact ⟨fun h => by simpa using oneWay g.symm (g x) (g y) (g z) h, oneWay g x y z⟩

theorem polytopeDet_coord (b : Fin 3 → Fin 3 → ℝ) (x : Fin 3 → ℝ) (r : Fin 3) :
    let a := ∑ i, x i • b i
    let B := Function.update b r a
    polytopeDet (B 0) (B 1) (B 2) = x r * polytopeDet (b 0) (b 1) (b 2) := by
  fin_cases r <;> simp (disch := decide) [Function.update, polytopeDet, Fin.sum_univ_three, smul_eq_mul] <;> ring

theorem polytopeSignEq_cancel_mul {p q a b : ℝ} (h : polytopeSignEq p q)
    (hp : p ≠ 0) (he : polytopeSignEq (a * p) (b * q)) : polytopeSignEq a b := by
  have hq : q ≠ 0 := fun hq => hp (h.1.mpr hq)
  refine ⟨by simpa [hp, hq] using he.1, ?_⟩
  rcases lt_or_gt_of_ne hp with hp' | hp'
  · have hq' := neg_pos.mp (h.neg.2.mp (neg_pos.mpr hp'))
    have hm : polytopeSignEq (a * (-p)) (b * (-q)) := by
      simpa only [mul_neg] using he.neg
    exact (mul_pos_iff_of_pos_right (neg_pos.mpr hp')).symm.trans
      (hm.2.trans (mul_pos_iff_of_pos_right (neg_pos.mpr hq')))
  · have hq' := h.2.mp hp'
    exact (mul_pos_iff_of_pos_right hp').symm.trans
      (he.2.trans (mul_pos_iff_of_pos_right hq'))

theorem polytopeGale_transfer_one {ι : Type} [Fintype ι] [DecidableEq ι]
    (v w : ι → Fin 3 → ℝ) (hv : Submodule.span ℝ (Set.range v) = ⊤)
    (hs : ∀ i j k, polytopeSignEq (polytopeDet (v i) (v j) (v k))
      (polytopeDet (w i) (w j) (w k))) (S : Set ι) (i : ι)
    (hi : i ∈ S) (hS : polytopePositiveSupport v S) :
    ∃ b : ι → ℝ, 0 < b i ∧ (∀ j, 0 ≤ b j) ∧ (∀ j, 0 < b j → j ∈ S) ∧
      polytopeGaleMap w b = 0 := by
  classical
  obtain ⟨a, hai, ha, hmem, hsum, hind⟩ := polytopeGale_minimal_balance v S i hi hS
  let A : Set ι := {j | j ≠ i ∧ 0 < a j}
  change LinearIndepOn ℝ v A at hind
  let T := hind.extend (Set.subset_univ A)
  have hAT : A ⊆ T := hind.subset_extend _
  have hindT : LinearIndependent ℝ (fun j : T => v j.val) := hind.linearIndepOn_extend _
  have hspanT : Submodule.span ℝ (Set.range (fun j : T => v j.val)) = ⊤ := by
    have hh := hind.span_image_extend_eq_span_image (Set.subset_univ A)
    rw [Set.image_univ, hv] at hh
    rw [show Set.range (fun j : T => v j.val) = v '' T from by
      ext x
      exact ⟨fun ⟨j,hj⟩ => ⟨j.val,j.property,hj⟩,fun ⟨j,hj,h⟩ => ⟨⟨j,hj⟩,h⟩⟩]
    exact hh
  let B := Module.Basis.mk hindT hspanT.ge
  have hcard : Fintype.card T = 3 := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_pi, Fintype.card_fin]
  let e : Fin 3 ≃ T := (Fin.castOrderIso hcard.symm).toEquiv.trans (Fintype.equivFin T).symm
  let t : Fin 3 → ι := fun r => (e r).val
  have ht : Function.Injective t := Subtype.val_injective.comp e.injective
  let v' := v ∘ t
  let w' := w ∘ t
  have hd : polytopeDet (v' 0) (v' 1) (v' 2) ≠ 0 :=
    (polytopeDet_nonzero_iff v').mpr (hindT.comp e e.injective)
  have hD := hs (t 0) (t 1) (t 2)
  have hd' : polytopeDet (w' 0) (w' 1) (w' 2) ≠ 0 := fun h => hd (hD.1.mpr h)
  let C := Module.Basis.mk ((polytopeDet_nonzero_iff w').mp hd')
    (((polytopeDet_nonzero_iff w').mp hd').span_eq_top_of_card_eq_finrank
      (by rw [Module.finrank_pi])).ge
  let c : Fin 3 → ℝ := fun r => if t r = i then 0 else a (t r)
  have hant (j : ι) (hj : j ≠ i) (hjt : j ∉ Set.range t) : a j = 0 := by
    refine le_antisymm (le_of_not_gt fun hjp => hjt ?_) (ha j)
    obtain ⟨r, hr⟩ := e.surjective ⟨j, hAT ⟨hj, hjp⟩⟩
    exact ⟨r, congrArg Subtype.val hr⟩
  have hOne (x : Fin 3 → ℝ) (j : ι) :
      (∑ r, x r • polytopeUnit (t r)) j =
        if h : j ∈ Set.range t then x (Classical.choose h) else 0 := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, polytopeUnit_apply]
    split_ifs with h
    · obtain hr := Classical.choose_spec h
      rw [Finset.sum_eq_single (Classical.choose h)]
      · simp [hr]
      · intro u _ hu
        simp [show j ≠ t u from fun h => hu (ht (h.symm.trans hr.symm))]
      · simp
    · apply Finset.sum_eq_zero
      intro r _
      simp [show j ≠ t r from fun he => h ⟨r, he.symm⟩]
  have hae : a = polytopeUnit i + ∑ r, c r • polytopeUnit (t r) := by
    ext j
    rw [Pi.add_apply, hOne, polytopeUnit_apply]
    by_cases h : j = i
    · subst j
      simp only [if_pos rfl]
      by_cases h' : i ∈ Set.range t
      · simp [h', c, Classical.choose_spec h', hai]
      · simp [h', hai]
    · by_cases ht' : j ∈ Set.range t
      · simp [h, ht', c, Classical.choose_spec ht']
      · simp [h, ht', hant j h ht']
  have hrepresentation : ∑ r, c r • v' r = -v i := by
    rw [hae, map_add, map_sum, polytopeGale_single] at hsum
    simp only [map_smul, polytopeGale_single, v', Function.comp_apply] at hsum ⊢
    exact eq_neg_of_add_eq_zero_right hsum
  let c' : Fin 3 → ℝ := fun r => C.repr (-w i) r
  have hrep' : ∑ r, c' r • w' r = -w i := by
    simpa only [C, Module.Basis.mk_apply] using C.sum_repr (-w i)
  have hccomp (r : Fin 3) : polytopeSignEq (c r) (c' r) := by
    let tr : Fin 3 → ι := Function.update t r i
    have hf (u : ι → Fin 3 → ℝ) :
        let b := Function.update (u ∘ t) r (-u i)
        polytopeDet (b 0) (b 1) (b 2) =
          -polytopeDet (u (tr 0)) (u (tr 1)) (u (tr 2)) := by
      fin_cases r <;> simp (disch := decide) [Function.update, tr, polytopeDet] <;> ring
    have hv := polytopeDet_coord v' c r
    have hw := polytopeDet_coord w' c' r
    dsimp only at hv hw
    rw [hrepresentation] at hv
    rw [hrep'] at hw
    apply polytopeSignEq_cancel_mul (p := polytopeDet (v' 0) (v' 1) (v' 2))
      (q := polytopeDet (w' 0) (w' 1) (w' 2)) hD hd
    rw [← hv, ← hw]
    rw [hf v, hf w]
    exact (hs (tr 0) (tr 1) (tr 2)).neg
  let b : ι → ℝ := polytopeUnit i + ∑ r, c' r • polytopeUnit (t r)
  have hc' (r : Fin 3) : 0 ≤ c' r := by
    have hn : 0 ≤ c r := by
      dsimp [c]
      split_ifs
      · exact le_rfl
      · exact ha _
    rcases hn.eq_or_lt with he | hp
    · simp [(hccomp r).1.mp he.symm]
    · exact ((hccomp r).2.mp hp).le
  have hb (j : ι) : 0 ≤ (∑ r, c' r • polytopeUnit (t r)) j := by
    rw [hOne]
    split_ifs
    · exact hc' _
    · exact le_rfl
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · have hh := hb i
    change 0 < (polytopeUnit i + ∑ r, c' r • polytopeUnit (t r)) i
    have he : polytopeUnit i i = 1 := by simp
    rw [Pi.add_apply,he]
    exact add_pos_of_pos_of_nonneg zero_lt_one hh
  · intro j
    exact add_nonneg (by simp; split_ifs <;> norm_num) (hb j)
  · intro j hj
    by_cases h : j = i
    · exact h ▸ hi
    · change 0 < (polytopeUnit i + ∑ r, c' r • polytopeUnit (t r)) j at hj
      rw [Pi.add_apply, hOne, polytopeUnit_apply, if_neg h, zero_add] at hj
      split_ifs at hj with ht'
      · have hh := (hccomp _).2.mpr hj
        have he := Classical.choose_spec ht'
        simp [c, he, h] at hh
        exact hmem _ hh
      · exact (lt_irrefl _ hj).elim
  · rw [show b = polytopeUnit i + ∑ r, c' r • polytopeUnit (t r) from rfl,
      map_add, map_sum, polytopeGale_single]
    simp only [map_smul, polytopeGale_single] 
    change w i + ∑ r, c' r • w' r = 0
    rw [hrep',add_neg_cancel]

theorem polytopeGale_transfer {ι : Type} [Fintype ι] [DecidableEq ι]
    (v w : ι → Fin 3 → ℝ) (hv : Submodule.span ℝ (Set.range v) = ⊤)
    (hs : ∀ i j k, polytopeSignEq (polytopeDet (v i) (v j) (v k))
      (polytopeDet (w i) (w j) (w k))) (S : Set ι)
    (hS : polytopePositiveSupport v S) : polytopePositiveSupport w S := by
  classical
  choose b hb hb₀ hbS hbz using fun i : S =>
    polytopeGale_transfer_one v w hv hs S i i.property hS
  refine ⟨∑ i : S, b i, ?_, ?_, ?_⟩
  · intro j
    simp only [Finset.sum_apply]
    exact Finset.sum_nonneg fun i _ => hb₀ i j
  · ext j
    simp only [Set.mem_setOf_eq, Finset.sum_apply]
    constructor
    · intro h
      by_contra hn
      have hh : (∑ i : S, b i j) ≤ 0 := Finset.sum_nonpos fun i _ => le_of_not_gt fun h => hn (hbS i j h)
      exact (not_lt_of_ge hh) h
    · intro hj
      exact Finset.sum_pos' (fun i _ => hb₀ i j) ⟨⟨j, hj⟩, Finset.mem_univ _, hb ⟨j, hj⟩⟩
  · change polytopeGaleMap w (∑ i : S, b i) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => hbz i

theorem polytopeGale_repr_sum {ι : Type} [DecidableEq ι] {κ : Type} [Fintype κ]
    (e : κ → ι) (he : Function.Injective e) (b : κ → ℝ) (i : ι) :
    (∑ j, b j • polytopeUnit (e j)) i =
      if h : i ∈ Set.range e then b (Classical.choose h) else 0 := by
  classical
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, polytopeUnit_apply]
  split_ifs with h
  · have hh := Classical.choose_spec h
    rw [Finset.sum_eq_single (Classical.choose h)]
    · simp [hh]
    · intro u _ hu
      simp [show i ≠ e u from fun h => hu (he (h.symm.trans hh.symm))]
    · simp
  · apply Finset.sum_eq_zero
    intro r _
    simp [show i ≠ e r from fun hh => h ⟨r, hh.symm⟩]

theorem polytopeSupport_equiv {ι κ V : Type} [Fintype ι] [Fintype κ]
    [AddCommGroup V] [Module ℝ V] (e : ι ≃ κ) (w : κ → V) (S : Set κ) :
    polytopePositiveSupport (w ∘ e) (e ⁻¹' S) ↔ polytopePositiveSupport w S := by
  constructor
  · rintro ⟨a, ha, he, hb⟩
    refine ⟨a ∘ e.symm, fun i => ha _, ?_, ?_⟩
    · ext i
      simpa using Set.ext_iff.mp he (e.symm i)
    · rw [← e.sum_comp (fun i => (a ∘ e.symm) i • w i)]
      simpa [Function.comp_def] using hb
  · rintro ⟨a, ha, he, hb⟩
    refine ⟨a ∘ e, fun i => ha _, ?_, ?_⟩
    · ext i
      exact Set.ext_iff.mp he (e i)
    · change ∑ i, a (e i) • w (e i) = 0
      rw [e.sum_comp fun i => a i • w i]
      exact hb

theorem polytopeSupport_smul {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (w : ι → V) (c : ι → ℝ) (hc : ∀ i, 0 < c i) (S : Set ι) :
    polytopePositiveSupport (fun i => c i • w i) S ↔ polytopePositiveSupport w S := by
  constructor
  · rintro ⟨a, ha, hs, hb⟩
    refine ⟨fun i => a i * c i, fun i => mul_nonneg (ha i) (hc i).le, ?_, ?_⟩
    · ext i
      exact (mul_pos_iff_of_pos_right (hc i)).trans (Set.ext_iff.mp hs i)
    · simpa only [smul_smul] using hb
  · rintro ⟨a, ha, hs, hb⟩
    refine ⟨fun i => a i / c i, fun i => div_nonneg (ha i) (hc i).le, ?_, ?_⟩
    · ext i
      exact (div_pos_iff_of_pos_right (hc i)).trans (Set.ext_iff.mp hs i)
    · have hcancel (i : ι) : a i / c i * c i = a i := div_mul_cancel₀ _ (hc i).ne'
      simpa only [smul_smul, hcancel] using hb

theorem polytopeSupport_linearEquiv {ι V W : Type} [Fintype ι]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (e : V ≃ₗ[ℝ] W) (w : ι → V) (S : Set ι) :
    polytopePositiveSupport (e ∘ w) S ↔ polytopePositiveSupport w S := by
  constructor
  · rintro ⟨a, ha, hs, hb⟩
    refine ⟨a, ha, hs, e.injective ?_⟩
    simpa [map_sum, map_smul] using hb
  · rintro ⟨a, ha, hs, hb⟩
    refine ⟨a, ha, hs, ?_⟩
    simp only [Function.comp_apply, ← map_smul, ← map_sum, hb, map_zero]

-- Include each ray and its negative twice to obtain exposed singleton faces.
abbrev PolytopeSignedIndex (ι : Type) := ι × Bool × Bool

def polytopeSigned {ι V : Type} [AddCommGroup V] (w : ι → V) :
    PolytopeSignedIndex ι → V :=
  fun i => if i.2.1 then w i.1 else -w i.1

theorem polytopeSigned_sum {ι V : Type} [Fintype ι] [AddCommGroup V]
    (w : ι → V) : ∑ i, polytopeSigned w i = 0 := by
  simp [polytopeSigned, Fintype.sum_prod_type, Fintype.sum_bool, add_neg_cancel]

theorem polytopeSigned_nonzero {ι V : Type} [AddCommGroup V] (w : ι → V)
    (hw : ∀ i, w i ≠ 0) (i : PolytopeSignedIndex ι) : polytopeSigned w i ≠ 0 := by
  unfold polytopeSigned
  split_ifs <;> simpa using hw i.1

theorem polytopeSigned_expose {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (w : ι → V) (i : PolytopeSignedIndex ι) :
    polytopePositiveSupport (polytopeSigned w) {i}ᶜ := by
  classical
  let j : PolytopeSignedIndex ι := (i.1, i.2.1, !i.2.2)
  have he : j ≠ i := by
    intro h
    have hh := congrArg (fun x : PolytopeSignedIndex ι => x.2.2) h
    change (!i.2.2) = i.2.2 at hh
    cases hb : i.2.2 <;> simp [hb] at hh
  let a : PolytopeSignedIndex ι → ℝ := (fun _ => 1) - polytopeUnit i + polytopeUnit j
  refine ⟨a, ?_, ?_, ?_⟩
  · intro l
    change 0 ≤ 1 - polytopeUnit i l + polytopeUnit j l
    simp only [polytopeUnit_apply]
    split_ifs <;> norm_num
  · ext l
    change (0 < 1 - polytopeUnit i l + polytopeUnit j l) ↔ l ≠ i
    simp only [polytopeUnit_apply]
    split_ifs with h h' h'
    · exact (he (h'.symm.trans h)).elim
    · simp [h]
    · simp [h]
    · simp [h]
  · change polytopeGaleMap (polytopeSigned w) a = 0
    have h₀ : polytopeGaleMap (polytopeSigned w) (fun _ => 1) = 0 := by
      simpa [polytopeGaleMap] using polytopeSigned_sum w
    simp only [a, map_add, map_sub, h₀, polytopeGale_single, zero_sub]
    change -(polytopeSigned w i) + polytopeSigned w i = 0
    simp

theorem polytopeSigned_pair {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (w : ι → V) (a : ι) (j k : Bool) :
    polytopePositiveSupport (polytopeSigned w) {(a, true, j), (a, false, k)} := by
  classical
  let p : PolytopeSignedIndex ι := (a, true, j)
  let q : PolytopeSignedIndex ι := (a, false, k)
  refine ⟨polytopeUnit p + polytopeUnit q, ?_, ?_, ?_⟩
  · intro l
    simp only [Pi.add_apply, polytopeUnit_apply]
    split_ifs <;> norm_num
  · ext l
    change 0 < polytopeUnit p l + polytopeUnit q l ↔ l ∈ ({p, q} : Set _)
    simp only [polytopeUnit_apply, Set.mem_insert_iff, Set.mem_singleton_iff]
    split_ifs <;> simp_all
  · change polytopeGaleMap (polytopeSigned w) (polytopeUnit p + polytopeUnit q) = 0
    rw [map_add, polytopeGale_single, polytopeGale_single]
    simp [polytopeSigned, p, q]

theorem polytopeSupport_pair_eq {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (w : ι → V) {p q : ι} (hpq : p ≠ q) (h : polytopePositiveSupport w {p,q}) :
    ∃ c : ℝ, 0 < c ∧ w q = c • (-w p) := by
  classical
  obtain ⟨a, ha, hs, hb⟩ := h
  have hp : 0 < a p := (Set.ext_iff.mp hs p).mpr (by simp)
  have hq : 0 < a q := (Set.ext_iff.mp hs q).mpr (by simp)
  have he : a = a p • polytopeUnit p + a q • polytopeUnit q := by
    ext i
    by_cases h : i = p
    · subst i; simp [hpq]
    by_cases h' : i = q
    · subst i; simp [hpq.symm]
    have hzero : a i = 0 := le_antisymm (le_of_not_gt fun hpos =>
      (by simpa [h, h'] using (Set.ext_iff.mp hs i).mp hpos : False)) (ha i)
    simp [h, h', hzero]
  change polytopeGaleMap w a = 0 at hb
  rw [he, map_add, map_smul, map_smul, polytopeGale_single, polytopeGale_single] at hb
  refine ⟨a p / a q, div_pos hp hq, ?_⟩
  have hh : a q • w q = a p • (-w p) := by
    rw [smul_neg]
    exact eq_neg_of_add_eq_zero_right hb
  calc
    w q = (a q)⁻¹ • (a q • w q) := by rw [smul_smul, inv_mul_cancel₀ hq.ne', one_smul]
    _ = _ := by rw [hh, smul_smul, div_eq_mul_inv, mul_comm (a q)⁻¹]

theorem polytopeSigned_recover {ι V W : Type} [Fintype ι]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (v : ι → V) (w : PolytopeSignedIndex ι → W)
    (h : ∀ S, polytopePositiveSupport (polytopeSigned v) S ↔ polytopePositiveSupport w S) :
    ∃ c : PolytopeSignedIndex ι → ℝ, (∀ i, 0 < c i) ∧
      ∀ i, w i = c i • polytopeSigned (fun a => w (a, true, false)) i := by
  have hn (a : ι) (j : Bool) :
      ∃ c : ℝ, 0 < c ∧ w (a, false,j) = c • (-w (a,true,false)) :=
    polytopeSupport_pair_eq w (by simp) ((h _).mp (polytopeSigned_pair v a false j))
  have hp (a : ι) (j : Bool) : ∃ c : ℝ, 0 < c ∧ w (a,true,j) = c • w (a,true,false) := by
    obtain ⟨c, hc, he⟩ := hn a false
    have he' : polytopePositiveSupport w {(a,false,false),(a,true,j)} := by
      rw [Set.pair_comm]
      exact (h _).mp (polytopeSigned_pair v a j false)
    obtain ⟨d, hd, hd'⟩ := polytopeSupport_pair_eq w (by simp) he'
    refine ⟨d*c, mul_pos hd hc, ?_⟩
    rw [hd', he]
    simp [smul_neg,smul_smul]
  have h' (i : PolytopeSignedIndex ι) : ∃ c : ℝ, 0 < c ∧
      w i = c • polytopeSigned (fun a => w (a,true,false)) i := by
    rcases i with ⟨a,s,j⟩
    cases s
    · simpa [polytopeSigned] using hn a j
    · simpa [polytopeSigned] using hp a j
  choose c hc he using h'
  exact ⟨c, hc, he⟩

theorem polytopeSigned_relation {ι V W : Type} [Fintype ι]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (v : ι → V) (w : ι → W)
    (h : ∀ S, polytopePositiveSupport (polytopeSigned v) S →
      polytopePositiveSupport (polytopeSigned w) S) (a : ι → ℝ)
    (ha : polytopeGaleMap v a = 0) :
    ∃ b : ι → ℝ, (∀ i, polytopeSignEq (a i) (b i)) ∧ polytopeGaleMap w b = 0 := by
  let c : PolytopeSignedIndex ι → ℝ := fun i =>
    if i.2.2 then 0 else if i.2.1 then max 0 (a i.1) else max 0 (-a i.1)
  have hc : polytopePositiveSupport (polytopeSigned v) {i | 0 < c i} := by
    refine ⟨c, ?_, rfl, ?_⟩
    · intro i
      unfold c
      split_ifs
      · exact le_rfl
      · exact le_max_left _ _
      · exact le_max_left _ _
    · change ∑ i, c i • polytopeSigned v i = 0
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, c, polytopeSigned]
      change (∑ i, (((0 : ℝ) • v i + max 0 (a i) • v i) +
        ((0 : ℝ) • (-v i) + max 0 (-a i) • (-v i)))) = 0
      have hmax (i : ι) : max 0 (a i) - max 0 (-a i) = a i := by
        rcases le_total 0 (a i) with h | h
        · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h),sub_zero]
        · rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h),zero_sub,neg_neg]
      have ht (i : ι) :
          ((0 : ℝ) • v i + max 0 (a i) • v i) +
            ((0 : ℝ) • (-v i) + max 0 (-a i) • (-v i)) = a i • v i := by
        calc
          _ = (max 0 (a i) - max 0 (-a i)) • v i := by
            rw [sub_smul]
            simp [smul_neg,sub_eq_add_neg]
          _ = _ := by rw [hmax]
      simp_rw [ht]
      exact ha
  obtain ⟨d, hd, he, hb⟩ := h _ hc
  let b : ι → ℝ := fun i => d (i,true,false) - d (i,false,false)
  have hs (i : PolytopeSignedIndex ι) : 0 < d i ↔ 0 < c i := Set.ext_iff.mp he i
  have hz (i : PolytopeSignedIndex ι) (hi : c i ≤ 0) : d i = 0 :=
    le_antisymm (le_of_not_gt fun h => (not_lt_of_ge hi) ((hs i).mp h)) (hd i)
  have hz' (i : ι) (s : Bool) : d (i,s,true) = 0 := by
    apply hz
    simp [c]
  refine ⟨b, ?_, ?_⟩
  · intro i
    rcases lt_trichotomy (a i) 0 with hn | hz₀ | hp
    · have h₁ : d (i,true,false) = 0 := by
        apply hz
        simp [c, max_eq_left hn.le]
      have h₂ : 0 < d (i,false,false) := by
        apply (hs _).mpr
        simpa [c, max_eq_right (neg_nonneg.mpr hn.le)] using neg_pos.mpr hn
      constructor <;> constructor <;> intro H <;> simp only [b, h₁, zero_sub] at * <;> linarith
    · have h₁ : d (i,true,false) = 0 := by apply hz; simp [c, hz₀]
      have h₂ : d (i,false,false) = 0 := by apply hz; simp [c, hz₀]
      simp [polytopeSignEq, b, h₁, h₂, hz₀]
    · have h₁ : 0 < d (i,true,false) := by
        apply (hs _).mpr
        simpa [c, max_eq_right hp.le] using hp
      have h₂ : d (i,false,false) = 0 := by
        apply hz
        simp [c, max_eq_left (neg_nonpos.mpr hp.le)]
      constructor <;> constructor <;> intro H <;> simp only [b, h₂, sub_zero] at * <;> linarith
  · change ∑ i, b i • w i = 0
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, polytopeSigned, Bool.false_eq_true,
      if_false, if_true, hz', zero_smul, zero_add, smul_neg, ← sub_eq_add_neg,
      ← sub_smul] at hb
    exact hb

theorem polytopeRows_span {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (w : ι → Fin 3 → ℝ) (k : Fin 3 → ι) (j : Fin d → ι) (i₀ : ι)
    (hj : Function.Injective j) (h₀ : i₀ ∉ Set.range k) (h₁ : i₀ ∉ Set.range j)
    (hjk : ∀ r, j r ∉ Set.range k) :
    Submodule.span ℝ (Set.range (fun i => (Fin.cons 1 (polytopeGaleRows w k j i) :
      Fin (d+1) → ℝ))) = ⊤ := by
  let L := Submodule.span ℝ (Set.range (fun i => (Fin.cons 1 (polytopeGaleRows w k j i) :
    Fin (d+1) → ℝ)))
  have hz : polytopeGaleRows w k j i₀ = 0 := by
    ext r
    have hh : i₀ ≠ j r := fun h => h₁ ⟨r,h.symm⟩
    simp [polytopeGaleRows_nonpivot w k j h₀,hh]
  have he (r : Fin d) : polytopeGaleRows w k j (j r) = polytopeUnit r := by
    ext t
    rw [polytopeGaleRows_nonpivot w k j (hjk r), polytopeUnit_apply, polytopeUnit_apply]
    by_cases h : r = t
    · simp [h]
    · simp [Ne.symm h, hj.ne h]
  have hL₀ : polytopeUnit (0 : Fin (d+1)) ∈ L := by
    have hh : Fin.cons (1 : ℝ) (polytopeGaleRows w k j i₀) ∈ L := Submodule.subset_span ⟨i₀,rfl⟩
    rw [hz] at hh
    convert hh using 1
    ext r
    refine Fin.cases (by simp) (fun s => ?_) r
    simp [Fin.succ_ne_zero]
  have hL (r : Fin (d+1)) : polytopeUnit r ∈ L := by
    refine Fin.cases hL₀ (fun s => ?_) r
    have hh : Fin.cons (1 : ℝ) (polytopeGaleRows w k j (j s)) ∈ L := Submodule.subset_span ⟨j s,rfl⟩
    have h := L.sub_mem hh hL₀
    rw [he] at h
    convert h using 1
    ext r
    refine Fin.cases (by simp [(Fin.succ_ne_zero s).symm]) (fun t => ?_) r
    simp [Fin.succ_ne_zero]
  change L = ⊤
  apply top_unique
  intro x _
  rw [← polytopeBasis_sum x]
  exact Submodule.sum_mem _ fun r _ => L.smul_mem _ (hL r)

theorem polytopeGale_projectivity {n d : ℕ} (p q : Fin n → Fin d → ℝ)
    {V : Type} [AddCommGroup V] [Module ℝ V]
    (v : Fin n → Fin 3 → ℝ) (w : Fin n → V)
    (hp : LinearMap.range (polytopeEvalRows p) = (polytopeGaleMap v).ker)
    (hq : LinearMap.range (polytopeEvalRows q) = (polytopeGaleMap w).ker)
    (hspan : Submodule.span ℝ (Set.range (fun i => (Fin.cons 1 (p i) : Fin (d+1) → ℝ))) = ⊤)
    (g : V ≃ₗ[ℝ] (Fin 3 → ℝ)) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (h : ∀ i, g (w i) = a i • v i) :
    ProjectivelyEquivalent (vertexHull q) (vertexHull p) := by
  have hrow (r : Fin (d+1)) : ∃ l : (Fin (d+1) → ℝ) →ₗ[ℝ] ℝ,
      ∀ i : Fin n, l (Fin.cons 1 (q i)) = (a i)⁻¹ * (Fin.cons 1 (p i) : Fin (d+1) → ℝ) r := by
    let b : Fin n → ℝ := fun i => (a i)⁻¹ * (Fin.cons 1 (p i) : Fin (d+1) → ℝ) r
    have hb : b ∈ (polytopeGaleMap w).ker := by
      change ∑ i, b i • w i = 0
      apply g.injective
      rw [map_zero, map_sum]
      simp_rw [map_smul, h, smul_smul]
      have hterm (i : Fin n) : b i * a i = (Fin.cons 1 (p i) : Fin (d+1) → ℝ) r := by
        dsimp [b]
        calc
          _ = (a i)⁻¹ * a i * (Fin.cons 1 (p i) : Fin (d+1) → ℝ) r := by ring
          _ = _ := by rw [inv_mul_cancel₀ (ha i).ne',one_mul]
      simp_rw [hterm]
      have hm : polytopeEvalRows p (LinearMap.proj r) ∈ LinearMap.range (polytopeEvalRows p) :=
        ⟨_,rfl⟩
      rw [hp] at hm
      exact hm
    rw [← hq] at hb
    obtain ⟨l,hl⟩ := hb
    exact ⟨l,fun i => congrFun hl i⟩
  choose l hl using hrow
  let f : (Fin (d+1) → ℝ) →ₗ[ℝ] (Fin (d+1) → ℝ) := LinearMap.pi l
  have hf (i : Fin n) : f (Fin.cons 1 (q i)) = (a i)⁻¹ • Fin.cons 1 (p i) := by
    ext r
    exact hl r i
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top]
    apply top_unique
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    refine ⟨a i • Fin.cons 1 (q i), ?_⟩
    rw [map_smul,hf,smul_smul,mul_inv_cancel₀ (ha i).ne',one_smul]
  let e := LinearEquiv.ofBijective f ⟨LinearMap.injective_iff_surjective.mpr hsurj,hsurj⟩
  exact polytopeProjective_of_vertices q p (Equiv.refl _) e (fun i => (a i)⁻¹)
    (fun i => inv_pos.mpr (ha i)) hf

theorem polytopeKernels_equiv {U V W : Type} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f : U →ₗ[ℝ] V) (g : U →ₗ[ℝ] W)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (h : f.ker = g.ker) :
    ∃ e : V ≃ₗ[ℝ] W, ∀ u, e (f u) = g u := by
  let e := f.quotKerEquivOfSurjective hf
  let e' := g.quotKerEquivOfSurjective hg
  let q := Submodule.quotEquivOfEq f.ker g.ker h
  have hq (u : U) : q (f.ker.mkQ u) = g.ker.mkQ u := by
    exact rfl
  refine ⟨e.symm.trans (q.trans e'),fun u => ?_⟩
  have he : e (f.ker.mkQ u) = f u := rfl
  have he' : e' (g.ker.mkQ u) = g u := rfl
  change e' (q (e.symm (f u))) = g u
  rw [← he,LinearEquiv.symm_apply_apply,hq,he']

theorem polytopeMarked_gale {d n : ℕ} (p q : Fin n → Fin d → ℝ)
    (v w : Fin n → Fin 3 → ℝ)
    (hv : Function.Surjective (polytopeGaleMap v)) (hw : Function.Surjective (polytopeGaleMap w))
    (hp : LinearMap.range (polytopeEvalRows p) = (polytopeGaleMap v).ker)
    (hq : LinearMap.range (polytopeEvalRows q) = (polytopeGaleMap w).ker)
    (G : (Fin (d+1) → ℝ) ≃ₗ[ℝ] (Fin (d+1) → ℝ))
    (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (h : ∀ i, G (Fin.cons 1 (p i)) = a i • Fin.cons 1 (q i)) :
    ∃ g : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ), ∀ i, g (v i) = (a i)⁻¹ • w i := by
  let D : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    LinearMap.pi fun i => (a i)⁻¹ • LinearMap.proj i
  have hD (c : Fin n → ℝ) (i : Fin n) : D c i = (a i)⁻¹ * c i := rfl
  have hsurj : Function.Surjective D := by
    intro b
    refine ⟨fun i => a i * b i, ?_⟩
    ext i
    rw [hD,← mul_assoc,inv_mul_cancel₀ (ha i).ne',one_mul]
  have hk : (polytopeGaleMap v).ker = ((polytopeGaleMap w).comp D).ker := by
    ext b
    change b ∈ (polytopeGaleMap v).ker ↔ D b ∈ (polytopeGaleMap w).ker
    rw [← hp, ← hq]
    constructor
    · rintro ⟨l,rfl⟩
      refine ⟨l.comp G.symm.toLinearMap, ?_⟩
      ext i
      change l (G.symm (Fin.cons 1 (q i))) = D (polytopeEvalRows p l) i
      have hg : G.symm (Fin.cons 1 (q i)) = (a i)⁻¹ • Fin.cons 1 (p i) := by
        apply G.injective
        rw [LinearEquiv.apply_symm_apply,map_smul,h,smul_smul,inv_mul_cancel₀ (ha i).ne',one_smul]
      rw [hg,map_smul,hD]
      rfl
    · rintro ⟨l,hl⟩
      refine ⟨l.comp G.toLinearMap, ?_⟩
      ext i
      have hh := congrFun hl i
      rw [hD] at hh
      change l (G (Fin.cons 1 (p i))) = b i
      rw [h,map_smul,smul_eq_mul,show l (Fin.cons 1 (q i)) = (a i)⁻¹ * b i from hh,
        ←mul_assoc,mul_inv_cancel₀ (ha i).ne',one_mul]
  obtain ⟨g,hg⟩ := polytopeKernels_equiv (polytopeGaleMap v) ((polytopeGaleMap w).comp D)
    hv (hw.comp hsurj) hk
  refine ⟨g,fun i => ?_⟩
  have hh := hg (polytopeUnit i)
  rw [polytopeGale_single,LinearMap.comp_apply,show D (polytopeUnit i) = (a i)⁻¹ • polytopeUnit i from by
    ext j
    rw [hD,Pi.smul_apply,smul_eq_mul]
    by_cases h : j = i <;> simp [h], map_smul,polytopeGale_single] at hh
  exact hh

theorem polytopeLevel_extreme {d : ℕ} (Q : Set (Fin d → ℝ))
    (l : (Fin d → ℝ) →ₗ[ℝ] ℝ) (c : ℝ)
    (hl : ∀ x ∈ Q, l x ≤ c) :
    IsExtreme ℝ Q {x ∈ Q | l x = c} := by
  refine ⟨fun x hx => hx.1, ?_⟩
  intro x hx y hy z hz hzseg
  obtain ⟨a,b,ha,hb,hab,he⟩ := hzseg
  have hlin : a * l x + b * l y = c := by
    have hh := hz.2
    rw [← he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hh
    exact hh
  have hx' := hl x hx
  have hy' := hl y hy
  refine ⟨hx, le_antisymm hx' ?_⟩
  by_contra! h
  have h₀ := mul_lt_mul_of_pos_left h ha
  have h₁ := mul_le_mul_of_nonneg_left hy' hb.le
  have hf := add_lt_add_of_lt_of_le h₀ h₁
  rw [← add_mul,hab,one_mul,hlin] at hf
  exact (lt_irrefl _ hf)

theorem polytopeTight_single_enum {d n : ℕ} (p : Fin n → Fin d → ℝ)
    (h : ∀ i, {i} ∈ polytopeTightSets p) : IsVertexEnumeration p := by
  have hinj : Function.Injective p := by
    intro i j he
    obtain ⟨l,c,hl,hI⟩ := h i
    have hi : l (p i) = c := Set.ext_iff.mp hI i |>.mp rfl
    have hj : j ∈ ({i} : Set (Fin n)) := (Set.ext_iff.mp hI j).mpr (by
      change l (p j) = c
      rwa [← he])
    exact (Set.mem_singleton_iff.mp hj).symm
  refine ⟨hinj, Set.Subset.antisymm ?_ extremePoints_convexHull_subset⟩
  rintro _ ⟨i,rfl⟩
  obtain ⟨l,c,hl,hI⟩ := h i
  have hd : ∀ x ∈ Set.range p, l x ≤ c := by rintro x ⟨j,rfl⟩; exact hl j
  have hh : {x ∈ vertexHull p | l x = c} = {p i} := by
    rw [vertexHull, polytopeSupportingLevel _ _ _ hd]
    have he : {x ∈ Set.range p | l x = c} = {p i} := by
      ext x
      constructor
      · rintro ⟨⟨j,rfl⟩,hj⟩
        have hji := (Set.ext_iff.mp hI j).mpr hj
        rw [Set.mem_singleton_iff.mp hji]
        exact rfl
      · rintro (rfl : x = p i)
        exact ⟨⟨i,rfl⟩,(Set.ext_iff.mp hI i).mp rfl⟩
    rw [he,convexHull_singleton]
  rw [← isExtreme_singleton,← hh]
  exact polytopeLevel_extreme _ l c (convexHull_min hd (polytopeHalfspace l c))

theorem polytopeEnum_tight_single {d n : ℕ} (p : Fin n → Fin d → ℝ)
    (h : IsVertexEnumeration p) (i : Fin n) : {i} ∈ polytopeTightSets p := by
  let S := p '' ({i}ᶜ : Set (Fin n))
  have hs : S ⊆ Set.range p := Set.image_subset_range _ _
  have hx : p i ∉ S := by
    rintro ⟨j,hj,he⟩
    exact hj (h.1 he)
  have hext : p i ∈ (vertexHull p).extremePoints ℝ := h.2 ▸ ⟨i,rfl⟩
  have hnot : p i ∉ convexHull ℝ S := by
    intro hmem
    have hh := isExtreme_singleton.mpr hext
    have hsmall : IsExtreme ℝ (convexHull ℝ S) {p i} := by
      refine ⟨Set.singleton_subset_iff.mpr hmem, ?_⟩
      intro x hx y hy z hz hseg
      exact hh.2 (convexHull_mono hs hx) (convexHull_mono hs hy) hz hseg
    exact hx (extremePoints_convexHull_subset (isExtreme_singleton.mp hsmall))
  have hcompact : IsCompact (convexHull ℝ S) :=
    ((Set.toFinite ({i}ᶜ : Set (Fin n))).image p).isCompact_convexHull ℝ
  obtain ⟨l,c,hl,hc⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ S)
    hcompact.isClosed hnot
  have ht (j : Fin n) (hj : j ≠ i) : l (p j) < l (p i) :=
    (hl (p j) (subset_convexHull ℝ S ⟨j,hj,rfl⟩)).trans hc
  refine ⟨l.toLinearMap,l (p i),?_,?_⟩
  · intro j
    by_cases hj : j = i
    · simp [hj]
    · exact (ht j hj).le
  · ext j
    change j = i ↔ l (p j) = l (p i)
    exact ⟨fun h => h ▸ rfl, fun h => by by_contra! hn; exact (ht j hn).ne h⟩

theorem polytopeTight_empty {d n : ℕ} (p : Fin n → Fin d → ℝ) :
    ∅ ∈ polytopeTightSets p := by
  refine ⟨0,1,fun i => by simp,by simp⟩

theorem polytopeTight_relabel {d n : ℕ} (q : Fin n → Fin d → ℝ) (e : Equiv.Perm (Fin n))
    (I : Set (Fin n)) : I ∈ polytopeTightSets (q ∘ e) ↔ e '' I ∈ polytopeTightSets q := by
  constructor
  · rintro ⟨l,c,hl,hI⟩
    refine ⟨l,c,fun j => by simpa using hl (e.symm j),?_⟩
    rw [hI]
    ext j
    exact ⟨fun ⟨i,hi,he⟩ => he ▸ hi, fun hj => ⟨e.symm j, by simpa using hj, e.apply_symm_apply j⟩⟩
  · rintro ⟨l,c,hl,hI⟩
    refine ⟨l,c,fun j => hl _,?_⟩
    ext j
    change j ∈ I ↔ l (q (e j)) = c
    rw [← show e j ∈ e '' I ↔ l (q (e j)) = c from Set.ext_iff.mp hI (e j)]
    exact ⟨fun hj => ⟨j,hj,rfl⟩,fun ⟨i,hi,he⟩ => e.injective he ▸ hi⟩

theorem polytopeFaces_label {d n : ℕ} (p q : Fin n → Fin d → ℝ)
    (hp : IsVertexEnumeration p) (hq : IsVertexEnumeration q)
    (he : Nonempty (↥(faces (vertexHull p)) ≃o ↥(faces (vertexHull q)))) :
    ∃ e : Equiv.Perm (Fin n), polytopeTightSets p = polytopeTightSets (q ∘ e) := by
  classical
  obtain ⟨ep⟩ := polytope_face_tight_sets p
  obtain ⟨eq⟩ := polytope_face_tight_sets q
  obtain ⟨h⟩ := he
  let e := (ep.symm.trans h).trans eq
  let bp : ↥(polytopeTightSets p) := ⟨∅,polytopeTight_empty p⟩
  let bq : ↥(polytopeTightSets q) := ⟨∅,polytopeTight_empty q⟩
  let sp (i : Fin n) : ↥(polytopeTightSets p) := ⟨{i},polytopeEnum_tight_single p hp i⟩
  let sq (i : Fin n) : ↥(polytopeTightSets q) := ⟨{i},polytopeEnum_tight_single q hq i⟩
  have hempty : e bp = bq := by
    apply le_antisymm
    · rw [← e.apply_symm_apply bq]
      exact e.monotone (Set.empty_subset _)
    · exact Set.empty_subset _
  have h (i : Fin n) : ∃ j, e (sp i) = sq j := by
    have hn : (e (sp i)).val.Nonempty := by
      by_contra hn
      have hh : e (sp i) = bq := Subtype.ext (Set.not_nonempty_iff_eq_empty.mp hn)
      have hd : sp i = bp := e.injective (hh.trans hempty.symm)
      exact Set.singleton_ne_empty i (congrArg Subtype.val hd)
    obtain ⟨j,hj⟩ := hn
    refine ⟨j,?_⟩
    have hsub : sq j ≤ e (sp i) := Set.singleton_subset_iff.mpr hj
    have hl := e.symm.monotone hsub
    rw [e.symm_apply_apply] at hl
    have hnn : (e.symm (sq j)).val.Nonempty := by
      by_contra hn
      have hh : e.symm (sq j) = bp := Subtype.ext (Set.not_nonempty_iff_eq_empty.mp hn)
      have hd : sq j = bq := (e.apply_symm_apply (sq j)).symm.trans ((congrArg e hh).trans hempty)
      exact Set.singleton_ne_empty j (congrArg Subtype.val hd)
    obtain ⟨x,hx⟩ := hnn
    have hxi : x = i := Set.mem_singleton_iff.mp (hl hx)
    have hle : sp i ≤ e.symm (sq j) := by
      subst x
      exact Set.singleton_subset_iff.mpr hx
    apply le_antisymm ?_ hsub
    simpa using e.monotone hle
  choose f hf using h
  have hfinj : Function.Injective f := by
    intro i j hij
    have he : sp i = sp j := e.injective ((hf i).trans (hij ▸ (hf j).symm))
    exact Set.singleton_injective (congrArg Subtype.val he)
  let f' := Equiv.ofBijective f ⟨hfinj,Finite.injective_iff_surjective.mp hfinj⟩
  have hE (I : ↥(polytopeTightSets p)) : (e I).val = f' '' I.val := by
    ext j
    obtain ⟨i,rfl⟩ := f'.surjective j
    have heq : e (sp i) = sq (f' i) := hf i
    calc
      f' i ∈ (e I).val ↔ sq (f' i) ≤ e I := Set.singleton_subset_iff.symm
      _ ↔ sp i ≤ I := by rw [← heq, e.le_iff_le]
      _ ↔ i ∈ I.val := Set.singleton_subset_iff
      _ ↔ f' i ∈ f' '' I.val :=
        ⟨fun hi => ⟨i,hi,rfl⟩,fun ⟨k,hk,h⟩ => f'.injective h ▸ hk⟩
  refine ⟨f',?_⟩
  ext I
  rw [polytopeTight_relabel]
  constructor
  · intro hi
    have hh := (e ⟨I,hi⟩).property
    rwa [hE] at hh
  · intro hi
    let J := e.symm ⟨f' '' I,hi⟩
    have he : f' '' J.val = f' '' I := (hE J).symm.trans
      (congrArg Subtype.val (e.apply_symm_apply ⟨f' '' I,hi⟩))
    exact (Set.image_injective.mpr f'.injective he) ▸ J.property

theorem polytopeProjective_positive {d n : ℕ} (p q : Fin (n+1) → Fin d → ℝ)
    (h : ProjectivelyEquivalent (vertexHull p) (vertexHull q)) :
    ∃ g : (Fin (d+1) → ℝ) ≃ₗ[ℝ] (Fin (d+1) → ℝ),
      (∀ x ∈ vertexHull p, ∃ y ∈ vertexHull q, ∃ a : ℝ, 0 < a ∧
        g (Fin.cons 1 x) = a • Fin.cons 1 y) ∧
      (∀ y ∈ vertexHull q, ∃ x ∈ vertexHull p, ∃ a : ℝ, 0 < a ∧
        g (Fin.cons 1 x) = a • Fin.cons 1 y) := by
  obtain ⟨g,hPQ,hQP⟩ := h
  have hn (x : Fin d → ℝ) (hx : x ∈ vertexHull p) : g (Fin.cons 1 x) 0 ≠ 0 := by
    obtain ⟨y,hy,a,ha,he⟩ := hPQ x hx
    rw [he]
    simpa using ha
  have hsign (x y : Fin d → ℝ) (hx : x ∈ vertexHull p) (hy : y ∈ vertexHull p) :
      ¬ (0 < g (Fin.cons 1 x) 0 ∧ g (Fin.cons 1 y) 0 < 0) := by
    intro ⟨h₁,h₂⟩
    let a := -(g (Fin.cons 1 y) 0) / (g (Fin.cons 1 x) 0 - g (Fin.cons 1 y) 0)
    let b := g (Fin.cons 1 x) 0 / (g (Fin.cons 1 x) 0 - g (Fin.cons 1 y) 0)
    have hc : 0 < g (Fin.cons 1 x) 0 - g (Fin.cons 1 y) 0 := by linarith
    have ha : 0 ≤ a := (div_pos (neg_pos.mpr h₂) hc).le
    have hb : 0 ≤ b := (div_pos h₁ hc).le
    have hab : a + b = 1 := by dsimp [a,b]; field_simp [hc.ne']; ring
    have hm := (convex_convexHull ℝ (Set.range p)) hx hy ha hb hab
    apply hn _ hm
    have hv : Fin.cons (1 : ℝ) (a • x + b • y) = a • Fin.cons 1 x + b • Fin.cons 1 y := by
      ext i
      refine Fin.cases ?_ (fun _ => ?_) i
      · simpa using hab.symm
      · rfl
    rw [hv,map_add,map_smul,map_smul]
    change a * g (Fin.cons 1 x) 0 + b * g (Fin.cons 1 y) 0 = 0
    dsimp [a,b]
    field_simp [hc.ne']
    <;> ring
  have hz : p 0 ∈ vertexHull p := subset_convexHull ℝ _ ⟨0,rfl⟩
  rcases lt_or_gt_of_ne (hn _ hz) with hneg | hpos
  · let e := g.trans (LinearEquiv.smulOfUnit (Units.mk0 (-1 : ℝ) (by norm_num)))
    have hh (x : Fin d → ℝ) (hx : x ∈ vertexHull p) : g (Fin.cons 1 x) 0 < 0 :=
      lt_of_le_of_ne (le_of_not_gt fun h => hsign _ _ hx hz ⟨h,hneg⟩) (hn _ hx)
    have help (x y : Fin d → ℝ) (hx : x ∈ vertexHull p) (a : ℝ)
        (he : g (Fin.cons 1 x) = a • Fin.cons 1 y) :
        0 < -a ∧ e (Fin.cons 1 x) = (-a) • Fin.cons 1 y := by
      have hn := hh x hx
      rw [he] at hn
      exact ⟨neg_pos.mpr (by simpa using hn),by change (-1 : ℝ) • g (Fin.cons 1 x) = _; rw [he,smul_smul,neg_one_mul]⟩
    refine ⟨e,?_ ,?_⟩
    · intro x hx
      obtain ⟨y,hy,a,ha,he⟩ := hPQ x hx
      exact ⟨y,hy,-a,help x y hx a he⟩
    · intro y hy
      obtain ⟨x,hx,a,ha,he⟩ := hQP y hy
      exact ⟨x,hx,-a,help x y hx a he⟩
  · have hh (x : Fin d → ℝ) (hx : x ∈ vertexHull p) : 0 < g (Fin.cons 1 x) 0 :=
      lt_of_le_of_ne (le_of_not_gt fun h => hsign _ _ hz hx ⟨hpos,h⟩) (Ne.symm (hn _ hx))
    refine ⟨g,?_ ,?_⟩
    · intro x hx
      obtain ⟨y,hy,a,ha,he⟩ := hPQ x hx
      have hp := hh x hx
      rw [he] at hp
      exact ⟨y,hy,a,by simpa using hp,he⟩
    · intro y hy
      obtain ⟨x,hx,a,ha,he⟩ := hQP y hy
      have hp := hh x hx
      rw [he] at hp
      exact ⟨x,hx,a,by simpa using hp,he⟩

theorem polytopeProjective_vertices {d n : ℕ} (p q : Fin (n+1) → Fin d → ℝ)
    (hp : IsVertexEnumeration p) (hq : IsVertexEnumeration q)
    (h : ProjectivelyEquivalent (vertexHull p) (vertexHull q)) :
    ∃ e : Equiv.Perm (Fin (n+1)), ∃ g : (Fin (d+1) → ℝ) ≃ₗ[ℝ] (Fin (d+1) → ℝ),
      ∃ a : Fin (n+1) → ℝ, (∀ i, 0 < a i) ∧ ∀ i,
        g (Fin.cons 1 (p i)) = a i • Fin.cons 1 (q (e i)) := by
  obtain ⟨g,hf,hb⟩ := polytopeProjective_positive p q h
  have hunique (y z : Fin d → ℝ) (a b : ℝ) (ha : a ≠ 0)
      (he : a • Fin.cons 1 y = b • Fin.cons 1 z) : y = z := by
    have hab := congrFun he 0
    have hab' : a = b := by simpa using hab
    subst b
    ext j
    exact mul_left_cancel₀ ha (congrFun he j.succ)
  have hex (i : Fin (n+1)) : ∃ (j : Fin (n+1)) (a : ℝ), 0 < a ∧ g (Fin.cons 1 (p i)) = a • Fin.cons 1 (q j) := by
    obtain ⟨y,hy,a,ha,he⟩ := hf (p i) (subset_convexHull ℝ _ ⟨i,rfl⟩)
    obtain ⟨l, c, hl, hI⟩ := polytopeEnum_tight_single p hp i
    have hd : ∀ x ∈ Set.range p, l x ≤ c := by rintro _ ⟨j,rfl⟩; exact hl j
    have hs : {x ∈ vertexHull p | l x = c} = {p i} := by
      rw [vertexHull,polytopeSupportingLevel _ _ _ hd]
      have hset : {x ∈ Set.range p | l x = c} = {p i} := by
        ext x
        constructor
        · rintro ⟨⟨j,rfl⟩,hj⟩
          have hji := (Set.ext_iff.mp hI j).mpr hj
          rw [Set.mem_singleton_iff.mp hji]
          rfl
        · rintro (rfl : x = p i)
          exact ⟨⟨i,rfl⟩,(Set.ext_iff.mp hI i).mp rfl⟩
      rw [hset,convexHull_singleton]
    let L : (Fin (d+1) → ℝ) →ₗ[ℝ] ℝ := c • LinearMap.proj 0 - l.comp (polytopeTailLinear d)
    have hL (x : Fin d → ℝ) : L (Fin.cons 1 x) = c - l x := by
      have ht : polytopeTailLinear d (Fin.cons 1 x) = x := rfl
      simp [L,ht]
    let M := L.comp g.symm.toLinearMap
    have hM (z x : Fin d → ℝ) (b : ℝ) (hb : b ≠ 0)
        (he : g (Fin.cons 1 x) = b • Fin.cons 1 z) :
        M (Fin.cons 1 z) = b⁻¹ * (c - l x) := by
      have h : g.symm (Fin.cons 1 z) = b⁻¹ • Fin.cons 1 x := by
        apply g.injective
        rw [LinearEquiv.apply_symm_apply,map_smul,he,smul_smul,inv_mul_cancel₀ hb,one_smul]
      change L (g.symm (Fin.cons 1 z)) = _
      rw [h,map_smul,hL,smul_eq_mul]
    have hnon (z : Fin d → ℝ) (hz : z ∈ vertexHull q) : 0 ≤ M (Fin.cons 1 z) := by
      obtain ⟨x,hx,b,hb,he⟩ := hb z hz
      rw [hM z x b hb.ne' he]
      exact mul_nonneg (inv_nonneg.mpr hb.le)
        (sub_nonneg.mpr (convexHull_min hd (polytopeHalfspace l c) hx))
    have hface : {z ∈ vertexHull q | M (Fin.cons 1 z) = 0} = {y} := by
      ext z
      constructor
      · rintro ⟨hz,heq⟩
        obtain ⟨x,hx,b,hb,he'⟩ := hb z hz
        rw [hM z x b hb.ne' he'] at heq
        have hcl := sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left (inv_ne_zero hb.ne'))
        have hxe : x = p i := by
          have hh : x ∈ {x ∈ vertexHull p | l x = c} := ⟨hx,hcl.symm⟩
          rwa [hs] at hh
        subst x
        exact hunique z y b a hb.ne' (he'.symm.trans he)
      · intro hz
        change z = y at hz
        subst z
        exact ⟨hy,by rw [hM y (p i) a ha.ne' he,(Set.ext_iff.mp hI i).mp rfl,sub_self,mul_zero]⟩
    have hyext : y ∈ (vertexHull q).extremePoints ℝ := by
      rw [← isExtreme_singleton,← hface]
      let m := -(M.comp (polytopeEmbedLinear d))
      let b := M (Fin.cons 1 (0 : Fin d → ℝ))
      have hh (x : Fin d → ℝ) : M (Fin.cons 1 x) = b - m x := by
        have he : Fin.cons (1 : ℝ) x = Fin.cons 1 (0 : Fin d → ℝ) + polytopeEmbedLinear d x := by
          ext j
          refine Fin.cases ?_ (fun k => ?_) j <;> simp [polytopeEmbedLinear]
        simp [he,m,b]
      simp_rw [hh,sub_eq_zero,eq_comm (a := b)]
      exact polytopeLevel_extreme _ m b (fun x hx => sub_nonneg.mp ((hh x) ▸ hnon x hx))
    obtain ⟨j,rfl⟩ := hq.2.symm ▸ hyext
    exact ⟨j,a,ha,he⟩
  choose f a ha hf using hex
  have hfinj : Function.Injective f := by
    intro i j h
    have hh := hf j
    rw [← h] at hh
    have hvec : (Fin.cons 1 (p i) : Fin (d+1) → ℝ) = (a i / a j) • Fin.cons 1 (p j) := by
      apply g.injective
      rw [hf i,map_smul,hh,smul_smul,div_mul_cancel₀ _ (ha j).ne']
    exact hp.1 (hunique (p i) (p j) 1 (a i / a j) one_ne_zero (by simpa using hvec))
  exact ⟨Equiv.ofBijective f ⟨hfinj,Finite.injective_iff_surjective.mp hfinj⟩,g,a,ha,hf⟩

-- The first four anchors form a projective frame. The incidence proofs construct the rest.
def polytopeAnchors : Fin 27 → Fin 3 → ℤ :=
  ![
  ![1, 0, 0],
  ![0, 1, 0],
  ![0, 0, 1],
  ![2, 7, -8],
  ![0, 7, -8],
  ![2, 7, 0],
  ![1, 7, -4],
  ![1, 7, -8],
  ![1, 0, -8],
  ![1, 0, 4],
  ![3, 7, -8],
  ![4, 7, -4],
  ![1, 0, -1],
  ![0, 1, -1],
  ![1, -1, 0],
  ![0, 7, -4],
  ![28, -7, -24],
  ![7, 5, -6],
  ![7, -1, 0],
  ![7, -7, -4],
  ![0, 6, -1],
  ![5, -6, -4],
  ![5, -6, 37],
  ![5, -6, 1],
  ![13, 35, -48],
  ![53, -53, 362],
  ![6360, -7632, 47065]]

def polytopeMovers : Fin 7 → Fin 3 → Fin 3 → ℤ :=
  ![
  ![![1, 1, 1], ![1, 0, -1], ![0, 1, -1]],
  ![![1, -3, 0], ![1, 0, 0], ![0, 0, 0]],
  ![![0, 1, -4], ![0, 0, 0], ![0, 1, 0]],
  ![![-3816, 0, 45793], ![0, 0, -45793], ![0, 0, -45793]],
  ![![1, 10, -8], ![1, 7, -8], ![0, 0, 0]],
  ![![-7, 1, 9], ![0, 0, 0], ![-7, 1, 6]],
  ![![8, -6, 1], ![-5, 6, -1], ![-5, 6, -1]]]

def polytopeGadgetData : Fin 34 → Fin 3 → Fin 3 → ℤ :=
  ![
  ![polytopeAnchors 0, 0, 0],
  ![polytopeAnchors 1, 0, 0],
  ![polytopeAnchors 2, 0, 0],
  ![polytopeAnchors 3, 0, 0],
  ![polytopeAnchors 4, 0, 0],
  ![polytopeAnchors 5, 0, 0],
  ![polytopeAnchors 6, 0, 0],
  ![polytopeAnchors 7, 0, 0],
  ![polytopeAnchors 8, 0, 0],
  ![polytopeAnchors 9, 0, 0],
  ![polytopeAnchors 10, 0, 0],
  ![polytopeAnchors 11, 0, 0],
  ![polytopeAnchors 12, 0, 0],
  ![polytopeAnchors 13, 0, 0],
  ![polytopeAnchors 14, 0, 0],
  ![polytopeAnchors 15, 0, 0],
  ![polytopeAnchors 16, 0, 0],
  ![polytopeAnchors 17, 0, 0],
  ![polytopeAnchors 18, 0, 0],
  ![polytopeAnchors 19, 0, 0],
  ![polytopeAnchors 20, 0, 0],
  ![polytopeAnchors 21, 0, 0],
  ![polytopeAnchors 22, 0, 0],
  ![polytopeAnchors 23, 0, 0],
  ![polytopeAnchors 24, 0, 0],
  ![polytopeAnchors 25, 0, 0],
  ![polytopeAnchors 26, 0, 0],
  polytopeMovers 0,
  polytopeMovers 1,
  polytopeMovers 2,
  polytopeMovers 3,
  polytopeMovers 4,
  polytopeMovers 5,
  polytopeMovers 6]

-- The positive level lies just below the maximum of xyz on x + y + z = 3.
noncomputable def polytopeGadgetLevel : ℝ := 1 - 1 / 45793

def polytopeGadgetSet : Set (ℝ × ℝ) :=
  {u | 0 ≤ u.1 ∧ 0 ≤ u.2 ∧ 0 ≤ 3 - u.1 - u.2 ∧
    u.1 * u.2 * (3 - u.1 - u.2) = polytopeGadgetLevel}

theorem polytopeGadget_compact : IsCompact polytopeGadgetSet := by
  have hc : IsClosed polytopeGadgetSet := by
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
      ((isClosed_le continuous_const ((continuous_const.sub continuous_fst).sub continuous_snd)).inter
        (isClosed_eq ((continuous_fst.mul continuous_snd).mul
          ((continuous_const.sub continuous_fst).sub continuous_snd)) continuous_const)))
  refine (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 3))
    |>.of_isClosed_subset hc ?_
  rintro ⟨x, y⟩ ⟨hx, hy, hz, _⟩
  exact ⟨⟨hx, by linarith⟩, ⟨hy, by linarith⟩⟩

theorem polytopeGadget_xyz_pos (u : polytopeGadgetSet) :
    0 < u.val.1 ∧ 0 < u.val.2 ∧ 0 < 3 - u.val.1 - u.val.2 := by
  rcases u.property with ⟨hx, hy, hz, hc⟩
  have hp : 0 < u.val.1 * u.val.2 * (3 - u.val.1 - u.val.2) := by
    rw [hc]
    norm_num [polytopeGadgetLevel]
  have hxy : 0 < u.val.1 * u.val.2 := pos_of_mul_pos_left hp hz
  exact ⟨pos_of_mul_pos_left hxy hy, pos_of_mul_pos_right hxy hx,
    pos_of_mul_pos_right hp hxy.le⟩

theorem polytopeGadget_bound_aux (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : x + y + z = 3) (hp : x * y * z = polytopeGadgetLevel) :
    |x - 1| ≤ 1 / 128 := by
  have hmul := mul_nonneg hx (sq_nonneg (y - z))
  have hid : (x - 1)^2 * (4 - x) + 4 * (x * y * z) = 4 - x * (y - z)^2 := by
    rw [show z = 3 - x - y by linarith]
    ring
  have hgap : (x - 1)^2 * (4 - x) ≤ 4 / 45793 := by
    rw [hp, polytopeGadgetLevel] at hid
    nlinarith
  have h₁ : (x - 1)^2 ≤ 4 / 45793 := by
    have H := mul_nonneg (sq_nonneg (x - 1)) (show 0 ≤ 3 - x by linarith)
    nlinarith
  have hx₂ : x ≤ 2 := by nlinarith
  have h₂ : (x - 1)^2 ≤ 2 / 45793 := by
    have H := mul_nonneg (sq_nonneg (x - 1)) (show 0 ≤ 2 - x by linarith)
    nlinarith
  apply abs_le.mpr
  constructor <;> nlinarith

theorem polytopeGadget_bound (u : polytopeGadgetSet) :
    |u.val.1 - 1| ≤ 1/128 ∧ |u.val.2 - 1| ≤ 1/128 := by
  rcases u.property with ⟨hx, hy, hz, h⟩
  exact ⟨polytopeGadget_bound_aux _ _ _ hx hy hz (by ring) h,
    polytopeGadget_bound_aux _ _ _ hy hx hz (by ring) (by rwa [mul_comm u.val.2 u.val.1])⟩

theorem polytopeGadget_infinite : polytopeGadgetSet.Infinite := by
  have hsub : Set.Ioo (1 - 1/10000 : ℝ) (1 + 1/10000) ⊆ Prod.fst '' polytopeGadgetSet := by
    intro x hx
    rcases hx with ⟨hx₁, hx₂⟩
    have hx₀ : 0 < x := by linarith
    let a : ℝ := (3 - x) / 2
    have ha : 0 < a := by dsimp [a]; linarith
    have hc : 0 < polytopeGadgetLevel := by norm_num [polytopeGadgetLevel]
    have hgap : 0 ≤ a^2 - polytopeGadgetLevel / x := by
      apply sub_nonneg.mpr
      apply (div_le_iff₀ hx₀).mpr
      have hh : (x - 1)^2 ≤ (1/10000 : ℝ)^2 := by nlinarith
      have h₀ : 0 ≤ 4 - x := by linarith
      have h₁ : (x - 1)^2 * (4 - x) ≤ (1/10000 : ℝ)^2 * 4 :=
        mul_le_mul hh (by linarith) h₀ (sq_nonneg _)
      have h₂ : a^2 * x = 1 - (x - 1)^2 * (4 - x) / 4 := by dsimp [a]; ring
      rw [h₂, polytopeGadgetLevel]
      nlinarith
    let b := Real.sqrt (a^2 - polytopeGadgetLevel / x)
    have hb : b^2 = a^2 - polytopeGadgetLevel / x := Real.sq_sqrt hgap
    have hb₀ : 0 ≤ b := Real.sqrt_nonneg _
    have hb₁ : b < a := by nlinarith [div_pos hc hx₀]
    refine ⟨(x, a + b), ⟨hx₀.le, add_nonneg ha.le hb₀, ?_, ?_⟩, rfl⟩
    · change 0 ≤ 3 - x - (a + b)
      have hh : 3 - x = 2 * a := by dsimp [a]; ring
      rw [hh]
      linarith
    · change x * (a + b) * (3 - x - (a + b)) = _
      rw [show 3 - x - (a + b) = a - b by dsimp [a]; ring]
      rw [mul_assoc, show (a+b)*(a-b) = a^2-b^2 by ring, hb]
      field_simp [hx₀.ne']
      <;> ring
  intro hf
  exact (Set.Ioo_infinite (show (1 - 1/10000 : ℝ) < 1 + 1/10000 by norm_num)) ((hf.image _).subset hsub)

def polytopeGadget (u : ℝ × ℝ) (i : Fin 34) : Fin 3 → ℝ :=
  polytopeAffine (polytopeGadgetData i) (u.1-1) (u.2-1)

theorem polytopeGadget_continuous : Continuous (fun u : ℝ × ℝ => polytopeGadget u) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  unfold polytopeGadget polytopeAffine
  fun_prop

theorem polytopeGadget_const (u : ℝ × ℝ) (i : Fin 27) :
    polytopeGadget u (Fin.castAdd 7 i) = fun j => (polytopeAnchors i j : ℝ) := by
  have h : polytopeGadgetData (Fin.castAdd 7 i) = ![polytopeAnchors i, 0, 0] := by
    fin_cases i <;> rfl
  ext j
  simp [polytopeGadget, h, polytopeAffine]

@[simp] theorem polytopeGadget_at_0 (u : ℝ × ℝ) :
    polytopeGadget u 0 = ![1, 0, 0] := by
  ext j
  fin_cases j
  · change ((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 1
    norm_num
  · change ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 0
    norm_num
  · change ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 0
    norm_num

@[simp] theorem polytopeGadget_at_1 (u : ℝ × ℝ) :
    polytopeGadget u 1 = ![0, 1, 0] := by
  ext j
  fin_cases j
  · change ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 0
    norm_num
  · change ((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 1
    norm_num
  · change ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 0
    norm_num

@[simp] theorem polytopeGadget_at_2 (u : ℝ × ℝ) :
    polytopeGadget u 2 = ![0, 0, 1] := by
  ext j
  fin_cases j
  · change ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 0
    norm_num
  · change ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 0
    norm_num
  · change ((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 1
    norm_num

@[simp] theorem polytopeGadget_at_3 (u : ℝ × ℝ) :
    polytopeGadget u 3 = ![2, 7, -8] := by
  ext j
  fin_cases j
  · change ((2 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 2
    norm_num
  · change ((7 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 7
    norm_num
  · change ((-8 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = -8
    norm_num

@[simp] theorem polytopeGadget_at_4 (u : ℝ × ℝ) :
    polytopeGadget u 4 = ![0, 7, -8] := by
  ext j
  fin_cases j
  · change ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 0
    norm_num
  · change ((7 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 7
    norm_num
  · change ((-8 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = -8
    norm_num

@[simp] theorem polytopeGadget_at_5 (u : ℝ × ℝ) :
    polytopeGadget u 5 = ![2, 7, 0] := by
  ext j
  fin_cases j
  · change ((2 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 2
    norm_num
  · change ((7 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 7
    norm_num
  · change ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 0
    norm_num

@[simp] theorem polytopeGadget_at_6 (u : ℝ × ℝ) :
    polytopeGadget u 6 = ![1, 7, -4] := by
  ext j
  fin_cases j
  · change ((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 1
    norm_num
  · change ((7 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 7
    norm_num
  · change ((-4 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = -4
    norm_num

@[simp] theorem polytopeGadget_at_7 (u : ℝ × ℝ) :
    polytopeGadget u 7 = ![1, 7, -8] := by
  ext j
  fin_cases j
  · change ((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 1
    norm_num
  · change ((7 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 7
    norm_num
  · change ((-8 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = -8
    norm_num

@[simp] theorem polytopeGadget_at_8 (u : ℝ × ℝ) :
    polytopeGadget u 8 = ![1, 0, -8] := by
  ext j
  fin_cases j
  · change ((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 1
    norm_num
  · change ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 0
    norm_num
  · change ((-8 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = -8
    norm_num

@[simp] theorem polytopeGadget_at_9 (u : ℝ × ℝ) :
    polytopeGadget u 9 = ![1, 0, 4] := by
  ext j
  fin_cases j
  · change ((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 1
    norm_num
  · change ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 0
    norm_num
  · change ((4 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 4
    norm_num

@[simp] theorem polytopeGadget_at_10 (u : ℝ × ℝ) :
    polytopeGadget u 10 = ![3, 7, -8] := by
  ext j
  fin_cases j
  · change ((3 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 3
    norm_num
  · change ((7 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 7
    norm_num
  · change ((-8 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = -8
    norm_num

@[simp] theorem polytopeGadget_at_11 (u : ℝ × ℝ) :
    polytopeGadget u 11 = ![4, 7, -4] := by
  ext j
  fin_cases j
  · change ((4 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 4
    norm_num
  · change ((7 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 7
    norm_num
  · change ((-4 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = -4
    norm_num

@[simp] theorem polytopeGadget_at_12 (u : ℝ × ℝ) :
    polytopeGadget u 12 = ![1, 0, -1] := by
  ext j
  fin_cases j
  · change ((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 1
    norm_num
  · change ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 0
    norm_num
  · change ((-1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = -1
    norm_num

@[simp] theorem polytopeGadget_at_13 (u : ℝ × ℝ) :
    polytopeGadget u 13 = ![0, 1, -1] := by
  ext j
  fin_cases j
  · change ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 0
    norm_num
  · change ((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 1
    norm_num
  · change ((-1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = -1
    norm_num

@[simp] theorem polytopeGadget_at_14 (u : ℝ × ℝ) :
    polytopeGadget u 14 = ![1, -1, 0] := by
  ext j
  fin_cases j
  · change ((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 1
    norm_num
  · change ((-1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = -1
    norm_num
  · change ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 0
    norm_num

@[simp] theorem polytopeGadget_at_15 (u : ℝ × ℝ) :
    polytopeGadget u 15 = ![0, 7, -4] := by
  ext j
  fin_cases j
  · change ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 0
    norm_num
  · change ((7 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 7
    norm_num
  · change ((-4 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = -4
    norm_num

@[simp] theorem polytopeGadget_at_16 (u : ℝ × ℝ) :
    polytopeGadget u 16 = ![28, -7, -24] := by
  ext j
  fin_cases j
  · change ((28 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 28
    norm_num
  · change ((-7 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = -7
    norm_num
  · change ((-24 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = -24
    norm_num

@[simp] theorem polytopeGadget_at_17 (u : ℝ × ℝ) :
    polytopeGadget u 17 = ![7, 5, -6] := by
  ext j
  fin_cases j
  · change ((7 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 7
    norm_num
  · change ((5 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 5
    norm_num
  · change ((-6 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = -6
    norm_num

@[simp] theorem polytopeGadget_at_18 (u : ℝ × ℝ) :
    polytopeGadget u 18 = ![7, -1, 0] := by
  ext j
  fin_cases j
  · change ((7 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 7
    norm_num
  · change ((-1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = -1
    norm_num
  · change ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 0
    norm_num

@[simp] theorem polytopeGadget_at_19 (u : ℝ × ℝ) :
    polytopeGadget u 19 = ![7, -7, -4] := by
  ext j
  fin_cases j
  · change ((7 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 7
    norm_num
  · change ((-7 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = -7
    norm_num
  · change ((-4 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = -4
    norm_num

@[simp] theorem polytopeGadget_at_20 (u : ℝ × ℝ) :
    polytopeGadget u 20 = ![0, 6, -1] := by
  ext j
  fin_cases j
  · change ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 0
    norm_num
  · change ((6 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 6
    norm_num
  · change ((-1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = -1
    norm_num

@[simp] theorem polytopeGadget_at_21 (u : ℝ × ℝ) :
    polytopeGadget u 21 = ![5, -6, -4] := by
  ext j
  fin_cases j
  · change ((5 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 5
    norm_num
  · change ((-6 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = -6
    norm_num
  · change ((-4 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = -4
    norm_num

@[simp] theorem polytopeGadget_at_22 (u : ℝ × ℝ) :
    polytopeGadget u 22 = ![5, -6, 37] := by
  ext j
  fin_cases j
  · change ((5 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 5
    norm_num
  · change ((-6 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = -6
    norm_num
  · change ((37 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 37
    norm_num

@[simp] theorem polytopeGadget_at_23 (u : ℝ × ℝ) :
    polytopeGadget u 23 = ![5, -6, 1] := by
  ext j
  fin_cases j
  · change ((5 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 5
    norm_num
  · change ((-6 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = -6
    norm_num
  · change ((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 1
    norm_num

@[simp] theorem polytopeGadget_at_24 (u : ℝ × ℝ) :
    polytopeGadget u 24 = ![13, 35, -48] := by
  ext j
  fin_cases j
  · change ((13 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 13
    norm_num
  · change ((35 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 35
    norm_num
  · change ((-48 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = -48
    norm_num

@[simp] theorem polytopeGadget_at_25 (u : ℝ × ℝ) :
    polytopeGadget u 25 = ![53, -53, 362] := by
  ext j
  fin_cases j
  · change ((53 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 53
    norm_num
  · change ((-53 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = -53
    norm_num
  · change ((362 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 362
    norm_num

@[simp] theorem polytopeGadget_at_26 (u : ℝ × ℝ) :
    polytopeGadget u 26 = ![6360, -7632, 47065] := by
  ext j
  fin_cases j
  · change ((6360 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 6360
    norm_num
  · change ((-7632 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = -7632
    norm_num
  · change ((47065 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 47065
    norm_num

@[simp] theorem polytopeGadget_at_27 (u : ℝ × ℝ) :
    polytopeGadget u 27 = ![u.1, u.2, 3-u.1-u.2] := by
  ext j
  fin_cases j
  · change ((1 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = u.1
    norm_num <;> ring
  · change ((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((1 : ℤ) : ℝ) * (u.2-1) = u.2
    norm_num <;> ring
  · change ((1 : ℤ) : ℝ) + ((-1 : ℤ) : ℝ) * (u.1-1) +
        ((-1 : ℤ) : ℝ) * (u.2-1) = 3-u.1-u.2
    norm_num <;> ring

@[simp] theorem polytopeGadget_at_28 (u : ℝ × ℝ) :
    polytopeGadget u 28 = ![u.1, -3, 0] := by
  ext j
  fin_cases j
  · change ((1 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = u.1
    norm_num <;> ring
  · change ((-3 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = -3
    norm_num <;> ring
  · change ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 0
    norm_num <;> ring

@[simp] theorem polytopeGadget_at_29 (u : ℝ × ℝ) :
    polytopeGadget u 29 = ![0, u.2, -4] := by
  ext j
  fin_cases j
  · change ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 0
    norm_num <;> ring
  · change ((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((1 : ℤ) : ℝ) * (u.2-1) = u.2
    norm_num <;> ring
  · change ((-4 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = -4
    norm_num <;> ring

@[simp] theorem polytopeGadget_at_30 (u : ℝ × ℝ) :
    polytopeGadget u 30 = ![-3816, 0, 45793 * (3-u.1-u.2)] := by
  ext j
  fin_cases j
  · change ((-3816 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = -3816
    norm_num <;> ring
  · change ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 0
    norm_num <;> ring
  · change ((45793 : ℤ) : ℝ) + ((-45793 : ℤ) : ℝ) * (u.1-1) +
        ((-45793 : ℤ) : ℝ) * (u.2-1) = 45793 * (3-u.1-u.2)
    norm_num <;> ring

@[simp] theorem polytopeGadget_at_31 (u : ℝ × ℝ) :
    polytopeGadget u 31 = ![1 + (1) * (u.1 - 1), 10 + (7) * (u.1 - 1), -8 + (-8) * (u.1 - 1)] := by
  ext j
  fin_cases j
  · change ((1 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 1 + (1) * (u.1 - 1)
    norm_num <;> ring
  · change ((10 : ℤ) : ℝ) + ((7 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = 10 + (7) * (u.1 - 1)
    norm_num <;> ring
  · change ((-8 : ℤ) : ℝ) + ((-8 : ℤ) : ℝ) * (u.1-1) +
        ((0 : ℤ) : ℝ) * (u.2-1) = -8 + (-8) * (u.1 - 1)
    norm_num <;> ring

@[simp] theorem polytopeGadget_at_32 (u : ℝ × ℝ) :
    polytopeGadget u 32 = ![-7 + (-7) * (u.2 - 1), 1 + (1) * (u.2 - 1), 9 + (6) * (u.2 - 1)] := by
  ext j
  fin_cases j
  · change ((-7 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((-7 : ℤ) : ℝ) * (u.2-1) = -7 + (-7) * (u.2 - 1)
    norm_num <;> ring
  · change ((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((1 : ℤ) : ℝ) * (u.2-1) = 1 + (1) * (u.2 - 1)
    norm_num <;> ring
  · change ((9 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * (u.1-1) +
        ((6 : ℤ) : ℝ) * (u.2-1) = 9 + (6) * (u.2 - 1)
    norm_num <;> ring

@[simp] theorem polytopeGadget_at_33 (u : ℝ × ℝ) :
    polytopeGadget u 33 = ![8 + (-5) * (u.1 - 1) + (-5) * (u.2 - 1), -6 + (6) * (u.1 - 1) + (6) * (u.2 - 1), 1 + (-1) * (u.1 - 1) + (-1) * (u.2 - 1)] := by
  ext j
  fin_cases j
  · change ((8 : ℤ) : ℝ) + ((-5 : ℤ) : ℝ) * (u.1-1) +
        ((-5 : ℤ) : ℝ) * (u.2-1) = 8 + (-5) * (u.1 - 1) + (-5) * (u.2 - 1)
    norm_num <;> ring
  · change ((-6 : ℤ) : ℝ) + ((6 : ℤ) : ℝ) * (u.1-1) +
        ((6 : ℤ) : ℝ) * (u.2-1) = -6 + (6) * (u.1 - 1) + (6) * (u.2 - 1)
    norm_num <;> ring
  · change ((1 : ℤ) : ℝ) + ((-1 : ℤ) : ℝ) * (u.1-1) +
        ((-1 : ℤ) : ℝ) * (u.2-1) = 1 + (-1) * (u.1 - 1) + (-1) * (u.2 - 1)
    norm_num <;> ring
theorem polytopeGadget_axes (u : ℝ × ℝ) (i : Fin 3) :
    polytopeGadget u (Fin.castAdd 31 i) = polytopeUnit i := by
  fin_cases i
  · change polytopeGadget u 0 = polytopeUnit 0
    rw [polytopeGadget_at_0]
    ext j
    fin_cases j <;> simp (disch := decide)
  · change polytopeGadget u 1 = polytopeUnit 1
    rw [polytopeGadget_at_1]
    ext j
    fin_cases j <;> simp (disch := decide)
  · change polytopeGadget u 2 = polytopeUnit 2
    rw [polytopeGadget_at_2]
    ext j
    fin_cases j <;> simp (disch := decide)

theorem polytopeGadget_frame (u : ℝ × ℝ) :
    polytopeGadget u 3 = ![2, 7, -8] := polytopeGadget_at_3 u

theorem polytopeGadget_moving (u : ℝ × ℝ) :
    polytopeGadget u 27 = ![u.1, u.2, 3-u.1-u.2] := polytopeGadget_at_27 u

theorem polytopeGadget_area (u : ℝ × ℝ) :
    polytopeDet (polytopeGadget u 28) (polytopeGadget u 29) (polytopeGadget u 30) =
      45793 * (u.1 * u.2 * (3-u.1-u.2) - polytopeGadgetLevel) := by
  rw [polytopeGadget_at_28,polytopeGadget_at_29,polytopeGadget_at_30]
  norm_num [polytopeDet,polytopeGadgetLevel]
  <;> ring

def polytopeGadgetCert (i j k : Fin 34) : Prop :=
  polytopeGoodPolynomial
    (polytopeDetPolynomial (polytopeGadgetData i) (polytopeGadgetData j) (polytopeGadgetData k))

instance polytopeGadgetCertDec (i j k : Fin 34) : Decidable (polytopeGadgetCert i j k) :=
  polytopeGoodPolynomialDec _

def polytopeGoodPolynomialB (p : Fin 10 → ℤ) : Bool :=
  (List.finRange 10).all (fun i => p i == 0) ||
    decide (|p 1| + |p 2| + |p 3| + |p 4| + |p 5| + |p 6| + |p 7| + |p 8| + |p 9| <
      128 * |p 0|)

theorem polytopeGoodPolynomialB_spec (p : Fin 10 → ℤ)
    (h : polytopeGoodPolynomialB p = true) : polytopeGoodPolynomial p := by
  rw [polytopeGoodPolynomialB,Bool.or_eq_true] at h
  rcases h with hz | hp
  · left
    intro i
    exact beq_iff_eq.mp (List.all_eq_true.mp hz i (by simp))
  · right
    have hh := of_decide_eq_true hp
    simp [Fin.sum_univ_succ] 
    ring_nf at hh ⊢
    exact hh

def polytopeGadgetPolynomial (i j k : Fin 34) : Fin 10 → ℤ :=
  if i.val < 27 ∧ j.val < 27 then
    let a := polytopeGadgetData i 0
    let b := polytopeGadgetData j 0
    let c := polytopeGadgetData k
    ![polytopeDet a b (c 0), polytopeDet a b (c 1), polytopeDet a b (c 2),
      0,0,0,0,0,0,0]
  else
    polytopeDetPolynomial (polytopeGadgetData i) (polytopeGadgetData j) (polytopeGadgetData k)

theorem polytopeGadgetPolynomial_spec (i j k : Fin 34) :
    polytopeGadgetPolynomial i j k =
    polytopeDetPolynomial (polytopeGadgetData i) (polytopeGadgetData j) (polytopeGadgetData k) := by
  by_cases h : i.val < 27 ∧ j.val < 27
  · have hmatch (i : Fin 34) (hi : i.val < 27) :
        polytopeGadgetData i = ![polytopeAnchors (⟨i.val,hi⟩ : Fin 27),0,0] := by
      let q : Fin 27 := ⟨i.val,hi⟩
      change polytopeGadgetData i = ![polytopeAnchors q,0,0]
      have he : i = Fin.castAdd 7 q := Fin.ext rfl
      have hh (j : Fin 27) : polytopeGadgetData (Fin.castAdd 7 j) = ![polytopeAnchors j,0,0] := by
        fin_cases j <;> rfl
      rw [he]
      exact hh q
    unfold polytopeGadgetPolynomial
    rw [if_pos h,hmatch i h.1,hmatch j h.2]
    ext r
    fin_cases r <;> simp [polytopeDetPolynomial,polytopeDet]
  · simp [polytopeGadgetPolynomial,h]

def polytopeGadgetCheckRow (i : Fin 34) (k : Fin 7) : Bool :=
  (List.finRange 34).all fun j =>
    if i < j ∧ j < Fin.natAdd 27 k ∧ ¬ (i = 28 ∧ j = 29 ∧ k = 3) then
      polytopeGoodPolynomialB (polytopeGadgetPolynomial i j (Fin.natAdd 27 k))
    else true

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 10000 in
theorem polytopeGadgetCheckRow_0 (i : Fin 34) :
    polytopeGadgetCheckRow i 0 = true := by
  fin_cases i <;> rfl

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 10000 in
theorem polytopeGadgetCheckRow_1 (i : Fin 34) :
    polytopeGadgetCheckRow i 1 = true := by
  fin_cases i <;> rfl

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 10000 in
theorem polytopeGadgetCheckRow_2 (i : Fin 34) :
    polytopeGadgetCheckRow i 2 = true := by
  fin_cases i <;> rfl

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 10000 in
theorem polytopeGadgetCheckRow_3 (i : Fin 34) :
    polytopeGadgetCheckRow i 3 = true := by
  fin_cases i <;> rfl

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 10000 in
theorem polytopeGadgetCheckRow_4 (i : Fin 34) :
    polytopeGadgetCheckRow i 4 = true := by
  fin_cases i <;> rfl

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 10000 in
theorem polytopeGadgetCheckRow_5 (i : Fin 34) :
    polytopeGadgetCheckRow i 5 = true := by
  fin_cases i <;> rfl

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 10000 in
theorem polytopeGadgetCheckRow_6 (i : Fin 34) :
    polytopeGadgetCheckRow i 6 = true := by
  fin_cases i <;> rfl

theorem polytopeGadgetCheckRow_true (i : Fin 34) (k : Fin 7) :
    polytopeGadgetCheckRow i k = true := by
  fin_cases k
  · exact polytopeGadgetCheckRow_0 i
  · exact polytopeGadgetCheckRow_1 i
  · exact polytopeGadgetCheckRow_2 i
  · exact polytopeGadgetCheckRow_3 i
  · exact polytopeGadgetCheckRow_4 i
  · exact polytopeGadgetCheckRow_5 i
  · exact polytopeGadgetCheckRow_6 i

theorem polytopeGadget_cert (i j : Fin 34) (k : Fin 7)
    (hi : i < j) (hj : j < Fin.natAdd 27 k)
    (hne : ¬ (i = 28 ∧ j = 29 ∧ k = 3)) :
    polytopeGadgetCert i j (Fin.natAdd 27 k) := by
  apply polytopeGoodPolynomialB_spec
  have hh := List.all_eq_true.mp (polytopeGadgetCheckRow_true i k) j
    (by simp : j ∈ List.finRange 34)
  have h : i < j ∧ j < Fin.natAdd 27 k ∧ ¬ (i = 28 ∧ j = 29 ∧ k = 3) := ⟨hi,hj,hne⟩
  simpa only [if_pos h,polytopeGadgetPolynomial_spec] using hh

theorem polytopeGadget_signs (s t : polytopeGadgetSet) (i j k : Fin 34) :
    polytopeSignEq (polytopeDet (polytopeGadget s i) (polytopeGadget s j) (polytopeGadget s k))
      (polytopeDet (polytopeGadget t i) (polytopeGadget t j) (polytopeGadget t k)) := by
  apply polytopeDet_sort (polytopeGadget s) (polytopeGadget t)
  intro a b c hab hbc
  by_cases hc : c.val < 27
  · have get (i : Fin 34) (hi : i.val < 27) : polytopeGadget s i = polytopeGadget t i := by
      have he : i = Fin.castAdd 7 (⟨i.val,hi⟩ : Fin 27) := Fin.ext rfl
      rw [he,polytopeGadget_const,polytopeGadget_const]
    have ha : a.val < 27 := lt_trans (Fin.lt_iff_val_lt_val.mp (hab.trans hbc)) hc
    have hb : b.val < 27 := lt_trans (Fin.lt_iff_val_lt_val.mp hbc) hc
    rw [get a ha, get b hb, get c hc]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · let c' : Fin 7 := ⟨c.val - 27, by omega⟩
    have he : c = Fin.natAdd 27 c' := by
      apply Fin.ext
      change c.val = 27 + (c.val - 27)
      omega
    rw [he] at hbc ⊢
    by_cases h : a = 28 ∧ b = 29 ∧ c' = 3
    · obtain ⟨rfl, rfl, he'⟩ := h
      rw [he']
      change polytopeSignEq (polytopeDet (polytopeGadget s 28) (polytopeGadget s 29) (polytopeGadget s 30))
        (polytopeDet (polytopeGadget t 28) (polytopeGadget t 29) (polytopeGadget t 30))
      rw [polytopeGadget_area, polytopeGadget_area, s.property.2.2.2, t.property.2.2.2]
      exact ⟨Iff.rfl,Iff.rfl⟩
    · have hcert := polytopeGadget_cert a b c' hab hbc h
      have hs := polytopeGadget_bound s
      have ht := polytopeGadget_bound t
      have h₁ := polytopeGood_polynomial_sign _ _ _ hs.1 hs.2 hcert
      have h₂ := polytopeGood_polynomial_sign _ _ _ ht.1 ht.2 hcert
      unfold polytopeGadget
      rw [polytopeDet_polynomial_eval, polytopeDet_polynomial_eval]
      exact ⟨h₁.1.symm.trans h₂.1, h₁.2.symm.trans h₂.2⟩

theorem polytopeCross_intersection₁ (a b c d : Fin 3 → ℝ) :
    polytopeDet a b (polytopeCross (polytopeCross a b) (polytopeCross c d)) = 0 := by
  simp [polytopeDet, polytopeCross]
  ring

theorem polytopeCross_intersection₂ (a b c d : Fin 3 → ℝ) :
    polytopeDet c d (polytopeCross (polytopeCross a b) (polytopeCross c d)) = 0 := by
  simp [polytopeDet, polytopeCross]
  ring

theorem polytopeCross_zero_of_intersection (a b c d w : Fin 3 → ℝ)
    (h₁ : polytopeDet a b w = 0) (h₂ : polytopeDet c d w = 0) :
    polytopeCross w (polytopeCross (polytopeCross a b) (polytopeCross c d)) = 0 := by
  have he (r : Fin 3) : (polytopeCross w (polytopeCross (polytopeCross a b) (polytopeCross c d))) r =
      (polytopeCross a b) r * polytopeDet c d w -
      (polytopeCross c d) r * polytopeDet a b w := by
    fin_cases r <;> simp [polytopeCross, polytopeDet] <;> ring
  ext r
  simp [he, h₁, h₂]

theorem polytopeCross_proportional (w v : Fin 3 → ℝ)
    (hw : w ≠ 0) (hv : v ≠ 0) (h : polytopeCross w v = 0) :
    ∃ a : ℝ, a ≠ 0 ∧ w = a • v := by
  have hv' : ∃ r, v r ≠ 0 := by
    by_contra! h
    apply hv
    ext r
    exact h r
  obtain ⟨r, hr⟩ := hv'
  have he (i j : Fin 3) : w i * v j = w j * v i := by
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    have h₂ := congrFun h 2
    simp [polytopeCross] at h₀ h₁ h₂
    fin_cases i <;> fin_cases j
    · rfl
    · exact sub_eq_zero.mp h₂
    · exact (sub_eq_zero.mp h₁).symm
    · exact (sub_eq_zero.mp h₂).symm
    · rfl
    · exact sub_eq_zero.mp h₀
    · exact sub_eq_zero.mp h₁
    · exact (sub_eq_zero.mp h₀).symm
    · rfl
  have hh : w = (w r / v r) • v := by
    ext i
    change w i = w r / v r * v i
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hr).mpr
    exact he i r
  refine ⟨w r / v r, fun h => hw ?_, hh⟩
  simpa [h] using hh

theorem polytopeGadget_fix_step (u : ℝ × ℝ) (a b c d e : Fin 27) (h : ℤ)
    (he : ∀ j, (polytopeCross (polytopeCross (polytopeAnchors a) (polytopeAnchors b))
      (polytopeCross (polytopeAnchors c) (polytopeAnchors d))) j = h * polytopeAnchors e j) :
    polytopeCross (polytopeCross (polytopeGadget u (Fin.castAdd 7 a)) (polytopeGadget u (Fin.castAdd 7 b)))
      (polytopeCross (polytopeGadget u (Fin.castAdd 7 c)) (polytopeGadget u (Fin.castAdd 7 d))) =
      (h : ℝ) • polytopeGadget u (Fin.castAdd 7 e) := by
  simp only [polytopeGadget_const]
  ext j
  have hj := congrArg (Int.cast : ℤ → ℝ) (he j)
  fin_cases j <;> simp [polytopeCross, smul_eq_mul] at hj ⊢ <;> push_cast at hj <;> exact hj

theorem polytopeGadget_nonzero (u : ℝ × ℝ) (hx : 0 < u.1) (hy : 0 < u.2)
    (hz : 0 < 3 - u.1 - u.2) (i : Fin 34) : polytopeGadget u i ≠ 0 := by
  refine Fin.addCases (m := 27) (n := 7) (fun j => ?_) (fun j => ?_) i
  · have hh : ∀ j : Fin 27, ∃ r : Fin 3, polytopeAnchors j r ≠ 0 := by decide
    obtain ⟨r, hr⟩ := hh j
    intro he
    apply hr
    exact_mod_cast (show (polytopeAnchors j r : ℝ) = 0 from
      by simpa [polytopeGadget_const] using congrFun he r)
  · fin_cases j
    · change polytopeGadget u 27 ≠ 0
      intro h
      have hh := congrFun h 0
      rw [polytopeGadget_at_27] at hh
      norm_num at hh <;> linarith
    · change polytopeGadget u 28 ≠ 0
      intro h
      have hh := congrFun h 1
      rw [polytopeGadget_at_28] at hh
      norm_num at hh <;> linarith
    · change polytopeGadget u 29 ≠ 0
      intro h
      have hh := congrFun h 2
      rw [polytopeGadget_at_29] at hh
      norm_num at hh <;> linarith
    · change polytopeGadget u 30 ≠ 0
      intro h
      have hh := congrFun h 0
      rw [polytopeGadget_at_30] at hh
      norm_num at hh <;> linarith
    · change polytopeGadget u 31 ≠ 0
      intro h
      have hh := congrFun h 0
      rw [polytopeGadget_at_31] at hh
      norm_num at hh <;> linarith
    · change polytopeGadget u 32 ≠ 0
      intro h
      have hh := congrFun h 1
      rw [polytopeGadget_at_32] at hh
      norm_num at hh <;> linarith
    · change polytopeGadget u 33 ≠ 0
      intro h
      have hh := congrFun h 2
      rw [polytopeGadget_at_33] at hh
      norm_num at hh <;> linarith

theorem polytopeGadget_coord_sign (s t : polytopeGadgetSet) (i : Fin 34) (j : Fin 3) :
    polytopeSignEq (polytopeGadget s i j) (polytopeGadget t i j) := by
  let k : Fin 3 → Fin 34 := Fin.castAdd 31
  have h₁ := polytopeGadget_signs s t (k 1) (k 2) i
  have h₂ := polytopeGadget_signs s t (k 2) (k 0) i
  have h₃ := polytopeGadget_signs s t (k 0) (k 1) i
  simp only [k, polytopeGadget_axes] at h₁ h₂ h₃
  fin_cases j
  · simpa (disch := decide) [polytopeDet] using h₁
  · simpa (disch := decide) [polytopeDet] using h₂
  · simpa (disch := decide) [polytopeDet] using h₃

theorem polytopeGadget_forced (s : polytopeGadgetSet) (w : Fin 34 → Fin 3 → ℝ)
    (hw : ∀ i, w i ≠ 0)
    (haxes : ∀ r : Fin 3, ∃ a : ℝ, a ≠ 0 ∧ w (Fin.castAdd 31 r) = a • polytopeUnit r)
    (hframe : w 3 = polytopeGadget s 3)
    (hzero : ∀ i j k, polytopeDet (polytopeGadget s i) (polytopeGadget s j) (polytopeGadget s k) = 0 →
      polytopeDet (w i) (w j) (w k) = 0)
    (hcoord : ∀ i j, polytopeSignEq (polytopeGadget s i j) (w i j)) :
    ∃ t : polytopeGadgetSet, ∃ a : Fin 34 → ℝ, (∀ i, 0 < a i) ∧
      ∀ i, w i = a i • polytopeGadget t i := by
  let Match (u : ℝ × ℝ) (i : Fin 34) := ∃ a : ℝ, a ≠ 0 ∧ w i = a • polytopeGadget u i
  let Cross (u : ℝ × ℝ) (a b c d e : Fin 34) (n : ℝ) :=
    polytopeCross (polytopeCross (polytopeGadget u a) (polytopeGadget u b))
      (polytopeCross (polytopeGadget u c) (polytopeGadget u d)) = n • polytopeGadget u e
  have hstep (u : ℝ × ℝ) (a b c d e : Fin 34) (n : ℝ) (hn : n ≠ 0)
      (hs : Cross s a b c d e n) (hu : Cross u a b c d e n) (hne : polytopeGadget u e ≠ 0)
      (ha : Match u a) (hb : Match u b) (hc : Match u c) (hd : Match u d) :
      Match u e := by
    obtain ⟨α, hα, ha⟩ := ha
    obtain ⟨β, hβ, hb⟩ := hb
    obtain ⟨γ, hγ, hc⟩ := hc
    obtain ⟨δ, hδ, hd⟩ := hd
    have hs₁ := polytopeCross_intersection₁ (polytopeGadget s a) (polytopeGadget s b)
      (polytopeGadget s c) (polytopeGadget s d)
    have hs₂ := polytopeCross_intersection₂ (polytopeGadget s a) (polytopeGadget s b)
      (polytopeGadget s c) (polytopeGadget s d)
    dsimp [Cross] at hs
    rw [hs] at hs₁ hs₂
    have hstrip (x y z : Fin 3 → ℝ) (p q r : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
        (he : polytopeDet (p • x) (q • y) (r • z) = 0) : polytopeDet x y z = 0 := by
      change polytopeDet (fun i => p * x i) (fun i => q * y i) (fun i => r * z i) = 0 at he
      rw [polytopeDet_scale] at he
      exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (mul_ne_zero hp hq) hr)
    have ho₁ := hzero _ _ _ (hstrip _ _ _ 1 1 n one_ne_zero one_ne_zero hn (by simpa using hs₁))
    have ho₂ := hzero _ _ _ (hstrip _ _ _ 1 1 n one_ne_zero one_ne_zero hn (by simpa using hs₂))
    rw [ha, hb] at ho₁
    rw [hc, hd] at ho₂
    have hcr := polytopeCross_zero_of_intersection _ _ _ _ _
      (hstrip _ _ _ α β 1 hα hβ one_ne_zero (by simpa using ho₁))
      (hstrip _ _ _ γ δ 1 hγ hδ one_ne_zero (by simpa using ho₂))
    dsimp [Cross] at hu
    rw [hu] at hcr
    obtain ⟨r, hr, he⟩ := polytopeCross_proportional _ _ (hw e) (smul_ne_zero hn hne) hcr
    exact ⟨r*n, mul_ne_zero hr hn, by rwa [smul_smul] at he⟩
  have spos := polytopeGadget_xyz_pos s
  have hmovsign (r : Fin 3) : 0 < w 27 r := by
    apply (hcoord 27 r).2.mp
    rw [polytopeGadget_moving]
    fin_cases r
    · exact spos.1
    · exact spos.2.1
    · exact spos.2.2
  let c := w 27 0 + w 27 1 + w 27 2
  have hc : 0 < c := add_pos (add_pos (hmovsign 0) (hmovsign 1)) (hmovsign 2)
  let t : ℝ × ℝ := (w 27 0 / c, w 27 1 / c)
  have ht₀ : 0 < t.1 := div_pos (hmovsign 0) hc
  have ht₁ : 0 < t.2 := div_pos (hmovsign 1) hc
  -- The homogeneous normalization uses total coordinate sum three.
  let u : ℝ × ℝ := (3 * t.1, 3 * t.2)
  have hu₂ : 3 - u.1 - u.2 = 3 * w 27 2 / c := by
    dsimp [u, t]
    field_simp [hc.ne']
    dsimp [c]
    <;> ring
  have hu₀ : 0 < u.1 := mul_pos (by norm_num) ht₀
  have hu₁ : 0 < u.2 := mul_pos (by norm_num) ht₁
  have hu₂' : 0 < 3 - u.1 - u.2 := by
    rw [hu₂]
    exact div_pos (mul_pos (by norm_num) (hmovsign 2)) hc
  have hne (i : Fin 34) : polytopeGadget u i ≠ 0 := polytopeGadget_nonzero u hu₀ hu₁ hu₂' i
  have h27 : Match u 27 := by
    refine ⟨c / 3, (div_pos hc (by norm_num)).ne', ?_⟩
    rw [polytopeGadget_moving]
    ext r
    fin_cases r
    · change w 27 0 = c / 3 * (3 * (w 27 0 / c))
      field_simp [hc.ne']
    · change w 27 1 = c / 3 * (3 * (w 27 1 / c))
      field_simp [hc.ne']
    · change w 27 2 = c / 3 * (3 - u.1 - u.2)
      rw [hu₂]
      field_simp [hc.ne']
  have h0 : Match u 0 := by
    change ∃ a : ℝ, a ≠ 0 ∧ w 0 = a • polytopeGadget u 0
    rw [show polytopeGadget u 0 = polytopeUnit 0 from polytopeGadget_axes u 0]
    exact haxes 0
  have h1 : Match u 1 := by
    change ∃ a : ℝ, a ≠ 0 ∧ w 1 = a • polytopeGadget u 1
    rw [show polytopeGadget u 1 = polytopeUnit 1 from polytopeGadget_axes u 1]
    exact haxes 1
  have h2 : Match u 2 := by
    change ∃ a : ℝ, a ≠ 0 ∧ w 2 = a • polytopeGadget u 2
    rw [show polytopeGadget u 2 = polytopeUnit 2 from polytopeGadget_axes u 2]
    exact haxes 2
  have h3 : Match u 3 := ⟨1, one_ne_zero, by rw [hframe, polytopeGadget_frame, polytopeGadget_frame, one_smul]⟩
  have cross4 (t : ℝ × ℝ) : Cross t 3 0 2 1 4 (1) := by
    have h := polytopeGadget_fix_step t 3 0 2 1 4 (1) (by decide)
    change Cross t 3 0 2 1 4 (((1 : ℤ) : ℝ)) at h
    simpa only [Int.cast_ofNat,Int.cast_neg,Int.cast_one] using h
  have h4 := hstep u 3 0 2 1 4 (1) (by norm_num) (cross4 s) (cross4 u) (hne 4)
    h3 h0 h2 h1
  have cross5 (t : ℝ × ℝ) : Cross t 3 2 1 0 5 (1) := by
    have h := polytopeGadget_fix_step t 3 2 1 0 5 (1) (by decide)
    change Cross t 3 2 1 0 5 (((1 : ℤ) : ℝ)) at h
    simpa only [Int.cast_ofNat,Int.cast_neg,Int.cast_one] using h
  have h5 := hstep u 3 2 1 0 5 (1) (by norm_num) (cross5 s) (cross5 u) (hne 5)
    h3 h2 h1 h0
  have cross6 (t : ℝ × ℝ) : Cross t 5 4 3 1 6 (32) := by
    have h := polytopeGadget_fix_step t 5 4 3 1 6 (32) (by decide)
    change Cross t 5 4 3 1 6 (((32 : ℤ) : ℝ)) at h
    simpa only [Int.cast_ofNat,Int.cast_neg,Int.cast_one] using h
  have h6 := hstep u 5 4 3 1 6 (32) (by norm_num) (cross6 s) (cross6 u) (hne 6)
    h5 h4 h3 h1
  have cross7 (t : ℝ × ℝ) : Cross t 6 2 3 0 7 (7) := by
    have h := polytopeGadget_fix_step t 6 2 3 0 7 (7) (by decide)
    change Cross t 6 2 3 0 7 (((7 : ℤ) : ℝ)) at h
    simpa only [Int.cast_ofNat,Int.cast_neg,Int.cast_one] using h
  have h7 := hstep u 6 2 3 0 7 (7) (by norm_num) (cross7 s) (cross7 u) (hne 7)
    h6 h2 h3 h0
  have cross8 (t : ℝ × ℝ) : Cross t 7 1 2 0 8 (-1) := by
    have h := polytopeGadget_fix_step t 7 1 2 0 8 (-1) (by decide)
    change Cross t 7 1 2 0 8 (((-1 : ℤ) : ℝ)) at h
    simpa only [Int.cast_ofNat,Int.cast_neg,Int.cast_one] using h
  have h8 := hstep u 7 1 2 0 8 (-1) (by norm_num) (cross8 s) (cross8 u) (hne 8)
    h7 h1 h2 h0
  have cross9 (t : ℝ × ℝ) : Cross t 5 4 2 0 9 (-14) := by
    have h := polytopeGadget_fix_step t 5 4 2 0 9 (-14) (by decide)
    change Cross t 5 4 2 0 9 (((-14 : ℤ) : ℝ)) at h
    simpa only [Int.cast_ofNat,Int.cast_neg,Int.cast_one] using h
  have h9 := hstep u 5 4 2 0 9 (-14) (by norm_num) (cross9 s) (cross9 u) (hne 9)
    h5 h4 h2 h0
  have cross10 (t : ℝ × ℝ) : Cross t 8 5 3 0 10 (56) := by
    have h := polytopeGadget_fix_step t 8 5 3 0 10 (56) (by decide)
    change Cross t 8 5 3 0 10 (((56 : ℤ) : ℝ)) at h
    simpa only [Int.cast_ofNat,Int.cast_neg,Int.cast_one] using h
  have h10 := hstep u 8 5 3 0 10 (56) (by norm_num) (cross10 s) (cross10 u) (hne 10)
    h8 h5 h3 h0
  have cross11 (t : ℝ × ℝ) : Cross t 10 9 6 0 11 (28) := by
    have h := polytopeGadget_fix_step t 10 9 6 0 11 (28) (by decide)
    change Cross t 10 9 6 0 11 (((28 : ℤ) : ℝ)) at h
    simpa only [Int.cast_ofNat,Int.cast_neg,Int.cast_one] using h
  have h11 := hstep u 10 9 6 0 11 (28) (by norm_num) (cross11 s) (cross11 u) (hne 11)
    h10 h9 h6 h0
  have cross12 (t : ℝ × ℝ) : Cross t 11 1 2 0 12 (-4) := by
    have h := polytopeGadget_fix_step t 11 1 2 0 12 (-4) (by decide)
    change Cross t 11 1 2 0 12 (((-4 : ℤ) : ℝ)) at h
    simpa only [Int.cast_ofNat,Int.cast_neg,Int.cast_one] using h
  have h12 := hstep u 11 1 2 0 12 (-4) (by norm_num) (cross12 s) (cross12 u) (hne 12)
    h11 h1 h2 h0
  have cross13 (t : ℝ × ℝ) : Cross t 12 7 2 1 13 (-7) := by
    have h := polytopeGadget_fix_step t 12 7 2 1 13 (-7) (by decide)
    change Cross t 12 7 2 1 13 (((-7 : ℤ) : ℝ)) at h
    simpa only [Int.cast_ofNat,Int.cast_neg,Int.cast_one] using h
  have h13 := hstep u 12 7 2 1 13 (-7) (by norm_num) (cross13 s) (cross13 u) (hne 13)
    h12 h7 h2 h1
  have cross14 (t : ℝ × ℝ) : Cross t 12 7 1 0 14 (-7) := by
    have h := polytopeGadget_fix_step t 12 7 1 0 14 (-7) (by decide)
    change Cross t 12 7 1 0 14 (((-7 : ℤ) : ℝ)) at h
    simpa only [Int.cast_ofNat,Int.cast_neg,Int.cast_one] using h
  have h14 := hstep u 12 7 1 0 14 (-7) (by norm_num) (cross14 s) (cross14 u) (hne 14)
    h12 h7 h1 h0
  have cross15 (t : ℝ × ℝ) : Cross t 6 0 2 1 15 (1) := by
    have h := polytopeGadget_fix_step t 6 0 2 1 15 (1) (by decide)
    change Cross t 6 0 2 1 15 (((1 : ℤ) : ℝ)) at h
    simpa only [Int.cast_ofNat,Int.cast_neg,Int.cast_one] using h
  have h15 := hstep u 6 0 2 1 15 (1) (by norm_num) (cross15 s) (cross15 u) (hne 15)
    h6 h0 h2 h1
  have cross16 (t : ℝ × ℝ) : Cross t 15 12 14 4 16 (1) := by
    have h := polytopeGadget_fix_step t 15 12 14 4 16 (1) (by decide)
    change Cross t 15 12 14 4 16 (((1 : ℤ) : ℝ)) at h
    simpa only [Int.cast_ofNat,Int.cast_neg,Int.cast_one] using h
  have h16 := hstep u 15 12 14 4 16 (1) (by norm_num) (cross16 s) (cross16 u) (hne 16)
    h15 h12 h14 h4
  have cross17 (t : ℝ × ℝ) : Cross t 16 1 14 6 17 (-16) := by
    have h := polytopeGadget_fix_step t 16 1 14 6 17 (-16) (by decide)
    change Cross t 16 1 14 6 17 (((-16 : ℤ) : ℝ)) at h
    simpa only [Int.cast_ofNat,Int.cast_neg,Int.cast_one] using h
  have h17 := hstep u 16 1 14 6 17 (-16) (by norm_num) (cross17 s) (cross17 u) (hne 17)
    h16 h1 h14 h6
  have cross18 (t : ℝ × ℝ) : Cross t 17 13 1 0 18 (-1) := by
    have h := polytopeGadget_fix_step t 17 13 1 0 18 (-1) (by decide)
    change Cross t 17 13 1 0 18 (((-1 : ℤ) : ℝ)) at h
    simpa only [Int.cast_ofNat,Int.cast_neg,Int.cast_one] using h
  have h18 := hstep u 17 13 1 0 18 (-1) (by norm_num) (cross18 s) (cross18 u) (hne 18)
    h17 h13 h1 h0
  have cross19 (t : ℝ × ℝ) : Cross t 14 2 12 6 19 (-1) := by
    have h := polytopeGadget_fix_step t 14 2 12 6 19 (-1) (by decide)
    change Cross t 14 2 12 6 19 (((-1 : ℤ) : ℝ)) at h
    simpa only [Int.cast_ofNat,Int.cast_neg,Int.cast_one] using h
  have h19 := hstep u 14 2 12 6 19 (-1) (by norm_num) (cross19 s) (cross19 u) (hne 19)
    h14 h2 h12 h6
  have cross20 (t : ℝ × ℝ) : Cross t 19 17 2 1 20 (-14) := by
    have h := polytopeGadget_fix_step t 19 17 2 1 20 (-14) (by decide)
    change Cross t 19 17 2 1 20 (((-14 : ℤ) : ℝ)) at h
    simpa only [Int.cast_ofNat,Int.cast_neg,Int.cast_one] using h
  have h20 := hstep u 19 17 2 1 20 (-14) (by norm_num) (cross20 s) (cross20 u) (hne 20)
    h19 h17 h2 h1
  have cross21 (t : ℝ × ℝ) : Cross t 20 12 14 9 21 (-5) := by
    have h := polytopeGadget_fix_step t 20 12 14 9 21 (-5) (by decide)
    change Cross t 20 12 14 9 21 (((-5 : ℤ) : ℝ)) at h
    simpa only [Int.cast_ofNat,Int.cast_neg,Int.cast_one] using h
  have h21 := hstep u 20 12 14 9 21 (-5) (by norm_num) (cross21 s) (cross21 u) (hne 21)
    h20 h12 h14 h9
  have cross22 (t : ℝ × ℝ) : Cross t 21 2 18 12 22 (-1) := by
    have h := polytopeGadget_fix_step t 21 2 18 12 22 (-1) (by decide)
    change Cross t 21 2 18 12 22 (((-1 : ℤ) : ℝ)) at h
    simpa only [Int.cast_ofNat,Int.cast_neg,Int.cast_one] using h
  have h22 := hstep u 21 2 18 12 22 (-1) (by norm_num) (cross22 s) (cross22 u) (hne 22)
    h21 h2 h18 h12
  have cross23 (t : ℝ × ℝ) : Cross t 21 22 13 14 23 (41) := by
    have h := polytopeGadget_fix_step t 21 22 13 14 23 (41) (by decide)
    change Cross t 21 22 13 14 23 (((41 : ℤ) : ℝ)) at h
    simpa only [Int.cast_ofNat,Int.cast_neg,Int.cast_one] using h
  have h23 := hstep u 21 22 13 14 23 (41) (by norm_num) (cross23 s) (cross23 u) (hne 23)
    h21 h22 h13 h14
  have cross24 (t : ℝ × ℝ) : Cross t 14 23 10 11 24 (-1) := by
    have h := polytopeGadget_fix_step t 14 23 10 11 24 (-1) (by decide)
    change Cross t 14 23 10 11 24 (((-1 : ℤ) : ℝ)) at h
    simpa only [Int.cast_ofNat,Int.cast_neg,Int.cast_one] using h
  have h24 := hstep u 14 23 10 11 24 (-1) (by norm_num) (cross24 s) (cross24 u) (hne 24)
    h14 h23 h10 h11
  have cross25 (t : ℝ × ℝ) : Cross t 22 10 2 14 25 (-1) := by
    have h := polytopeGadget_fix_step t 22 10 2 14 25 (-1) (by decide)
    change Cross t 22 10 2 14 25 (((-1 : ℤ) : ℝ)) at h
    simpa only [Int.cast_ofNat,Int.cast_neg,Int.cast_one] using h
  have h25 := hstep u 22 10 2 14 25 (-1) (by norm_num) (cross25 s) (cross25 u) (hne 25)
    h22 h10 h2 h14
  have cross26 (t : ℝ × ℝ) : Cross t 2 22 25 24 26 (2) := by
    have h := polytopeGadget_fix_step t 2 22 25 24 26 (2) (by decide)
    change Cross t 2 22 25 24 26 (((2 : ℤ) : ℝ)) at h
    simpa only [Int.cast_ofNat,Int.cast_neg,Int.cast_one] using h
  have h26 := hstep u 2 22 25 24 26 (2) (by norm_num) (cross26 s) (cross26 u) (hne 26)
    h2 h22 h25 h24
  have cross31 (t : ℝ × ℝ) : Cross t 1 8 13 27 31 (-1) := by
    ext r
    fin_cases r <;> norm_num [Cross, polytopeCross, smul_eq_mul] <;> ring
  have h31 := hstep u 1 8 13 27 31 (-1) (by norm_num) (cross31 s) (cross31 u) (hne 31)
    h1 h8 h13 h27
  have cross32 (t : ℝ × ℝ) : Cross t 2 18 12 27 32 (-1) := by
    ext r
    fin_cases r <;> norm_num [Cross, polytopeCross, smul_eq_mul] <;> ring
  have h32 := hstep u 2 18 12 27 32 (-1) (by norm_num) (cross32 s) (cross32 u) (hne 32)
    h2 h18 h12 h27
  have cross33 (t : ℝ × ℝ) : Cross t 0 20 14 27 33 (1) := by
    ext r
    fin_cases r <;> norm_num [Cross, polytopeCross, smul_eq_mul] <;> ring
  have h33 := hstep u 0 20 14 27 33 (1) (by norm_num) (cross33 s) (cross33 u) (hne 33)
    h0 h20 h14 h27
  have cross28 (t : ℝ × ℝ) : Cross t 0 1 3 31 28 (-8) := by
    ext r
    fin_cases r <;> norm_num [Cross, polytopeCross, smul_eq_mul] <;> ring
  have h28 := hstep u 0 1 3 31 28 (-8) (by norm_num) (cross28 s) (cross28 u) (hne 28)
    h0 h1 h3 h31
  have cross29 (t : ℝ × ℝ) : Cross t 1 2 16 32 29 (21) := by
    ext r
    fin_cases r <;> norm_num [Cross, polytopeCross, smul_eq_mul] <;> ring
  have h29 := hstep u 1 2 16 32 29 (21) (by norm_num) (cross29 s) (cross29 u) (hne 29)
    h1 h2 h16 h32
  have cross30 (t : ℝ × ℝ) : Cross t 2 0 26 33 30 (-6) := by
    ext r
    fin_cases r <;> norm_num [Cross, polytopeCross, smul_eq_mul] <;> ring
  have h30 := hstep u 2 0 26 33 30 (-6) (by norm_num) (cross30 s) (cross30 u) (hne 30)
    h2 h0 h26 h33
  have hh (i : Fin 34) : Match u i := by
    fin_cases i <;> assumption
  have harea := hzero 28 29 30 (by rw [polytopeGadget_area, s.property.2.2.2, sub_self, mul_zero])
  obtain ⟨a, ha, he₁⟩ := h28
  obtain ⟨b, hb, he₂⟩ := h29
  obtain ⟨c', hc', he₃⟩ := h30
  rw [he₁, he₂, he₃] at harea
  change polytopeDet (fun i => a * polytopeGadget u 28 i) (fun i => b * polytopeGadget u 29 i)
    (fun i => c' * polytopeGadget u 30 i) = 0 at harea
  rw [polytopeDet_scale, polytopeGadget_area] at harea
  have hprod := (mul_eq_zero.mp harea).resolve_left (mul_ne_zero (mul_ne_zero ha hb) hc')
  have hlev : u.1 * u.2 * (3-u.1-u.2) = polytopeGadgetLevel :=
    sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (by norm_num))
  let t' : polytopeGadgetSet := ⟨u, hu₀.le, hu₁.le, hu₂'.le, hlev⟩
  refine ⟨t', ?_⟩
  have hpos (i : Fin 34) : ∃ a : ℝ, 0 < a ∧ w i = a • polytopeGadget t' i := by
    obtain ⟨a, ha, he⟩ := hh i
    have hj : ∃ j, polytopeGadget t' i j ≠ 0 := by
      by_contra! hz
      exact hne i (funext hz)
    obtain ⟨j, hj⟩ := hj
    have hsign := polytopeGadget_coord_sign s t' i j
    have h := (hcoord i j).2.symm.trans hsign.2
    rw [he, Pi.smul_apply, smul_eq_mul] at h
    change (0 < a * polytopeGadget t' i j) ↔ 0 < polytopeGadget t' i j at h
    refine ⟨a, ?_, he⟩
    rcases lt_or_gt_of_ne ha with han | hap
    · rcases lt_or_gt_of_ne hj with hjn | hjp
      · exact ((not_lt_of_ge hjn.le) (h.mp (mul_pos_of_neg_of_neg han hjn))).elim
      · exact ((not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg han.le hjp.le)) (h.mpr hjp)).elim
    · exact hap
  choose a ha he using hpos
  exact ⟨a, ha, he⟩

theorem polytopeGale_supported_repr {ι κ : Type} [Fintype κ] [DecidableEq ι]
    (e : κ → ι) (he : Function.Injective e) (b : ι → ℝ)
    (hb : ∀ i ∉ Set.range e, b i = 0) :
    b = ∑ j, b (e j) • polytopeUnit (e j) := by
  classical
  ext i
  rw [polytopeGale_repr_sum e he]
  split_ifs with h
  · rw [Classical.choose_spec h]
  · exact hb i h

theorem polytopeGale_match_indep {ι κ V W : Type} [Fintype ι] [Fintype κ]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (v : ι → V) (w : ι → W)
    (h : ∀ a : ι → ℝ, polytopeGaleMap v a = 0 →
      ∃ b : ι → ℝ, (∀ i, polytopeSignEq (a i) (b i)) ∧ polytopeGaleMap w b = 0)
    (e : κ → ι) (hw : LinearIndependent ℝ (w ∘ e)) :
    LinearIndependent ℝ (v ∘ e) := by
  classical
  have he : Function.Injective e := fun _ _ h => hw.injective (congrArg w h)
  rw [Fintype.linearIndependent_iff]
  intro a ha j
  let c : ι → ℝ := ∑ r, a r • polytopeUnit (e r)
  have hc : polytopeGaleMap v c = 0 := by
    simp only [c, map_sum, map_smul, polytopeGale_single]
    exact ha
  obtain ⟨b, hb, hz⟩ := h c hc
  have hs : b = ∑ r, b (e r) • polytopeUnit (e r) := by
    apply polytopeGale_supported_repr e he
    intro i hi
    apply (hb i).1.mp
    simp [c, polytopeGale_repr_sum e he, hi]
  have hzt : ∑ r, b (e r) • w (e r) = 0 := by
    rw [hs,map_sum] at hz
    simpa only [map_smul,polytopeGale_single] using hz
  have hh := (hb (e j)).1.mpr ((Fintype.linearIndependent_iff.mp hw) (b ∘ e) hzt j)
  rw [show c (e j) = a j from by
    dsimp [c]
    have hj : e j ∈ Set.range e := ⟨j,rfl⟩
    rw [polytopeGale_repr_sum e he, dif_pos hj]
    congr 1
    exact he (Classical.choose_spec hj)] at hh
  exact hh

def polytopeDiagonalMap (a : Fin 3 → ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x i := a i * x i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp [smul_eq_mul, mul_left_comm]

noncomputable def polytopeDiagonalEquiv (a : Fin 3 → ℝ) (ha : ∀ i, a i ≠ 0) :
    (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  LinearEquiv.ofLinear (polytopeDiagonalMap a) (polytopeDiagonalMap fun i => (a i)⁻¹)
    (by apply LinearMap.ext; intro x; ext i; change a i * ((a i)⁻¹ * x i) = x i; rw [← mul_assoc, mul_inv_cancel₀ (ha i), one_mul])
    (by apply LinearMap.ext; intro x; ext i; change (a i)⁻¹ * (a i * x i) = x i; rw [← mul_assoc, inv_mul_cancel₀ (ha i), one_mul])

theorem polytopeGadget_normalize {W : Type} [AddCommGroup W] [Module ℝ W]
    (s : polytopeGadgetSet) (w : Fin 34 → W) (hn : ∀ i, w i ≠ 0)
    (hspan : Submodule.span ℝ (Set.range w) = ⊤)
    (h : ∀ S, polytopePositiveSupport (polytopeSigned (polytopeGadget s)) S ↔
      polytopePositiveSupport (polytopeSigned w) S) :
    ∃ (t : polytopeGadgetSet) (g : W ≃ₗ[ℝ] (Fin 3 → ℝ)) (a : Fin 34 → ℝ),
      (∀ i, 0 < a i) ∧ ∀ i, g (w i) = a i • polytopeGadget t i := by
  classical
  let v := polytopeGadget s
  let k : Fin 3 → Fin 34 := Fin.castAdd 31
  have hk : Function.Injective k := Fin.castAdd_injective 3 31
  have hv (r : Fin 3) : v (k r) = polytopeUnit r := polytopeGadget_axes s r
  have rel := polytopeSigned_relation v w (fun S => (h S).mp)
  have rel' := polytopeSigned_relation w v (fun S => (h S).mpr)
  have hkv : LinearIndependent ℝ (v ∘ k) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha r
    have hh : (∑ j, a j • (v ∘ k) j) = a := by
      simp only [Function.comp_apply,hv,polytopeBasis_sum]
    rw [hh] at ha
    exact congrFun ha r
  have hkw := polytopeGale_match_indep w v rel' k hkv
  have hh (i : Fin 34) (hi : i ∉ Set.range k) :
      ∃ b : Fin 3 → ℝ, w i = ∑ r, b r • w (k r) ∧
        ∀ r, polytopeSignEq (v i r) (b r) := by
    let a : Fin 34 → ℝ := polytopeUnit i - ∑ r, v i r • polytopeUnit (k r)
    have ha : polytopeGaleMap v a = 0 := by
      simp only [a, map_sub, map_sum, map_smul, polytopeGale_single, hv,
        polytopeBasis_sum, sub_self]
    have hai : a i = 1 := by
      simp [a, polytopeGale_repr_sum k hk, hi]
    have hak (r : Fin 3) : a (k r) = -v i r := by
      have hkr : k r ≠ i := fun h => hi ⟨r,h⟩
      have hr : k r ∈ Set.range k := ⟨r,rfl⟩
      simp only [a, Pi.sub_apply, polytopeUnit_apply, if_neg hkr, zero_sub,
        polytopeGale_repr_sum k hk, dif_pos hr]
      congr 2
      exact hk (Classical.choose_spec hr)
    obtain ⟨b, hb, hz⟩ := rel a ha
    have hbi : 0 < b i := (hb i).2.mp (hai ▸ zero_lt_one)
    let e : Option (Fin 3) → Fin 34 := fun r => r.elim i k
    have he : Function.Injective e := by
      intro r t h
      cases r <;> cases t
      · rfl
      · exact (hi ⟨_,h.symm⟩).elim
      · exact (hi ⟨_,h⟩).elim
      · congr
        exact hk h
    have hbs : b = ∑ r : Option (Fin 3), b (e r) • polytopeUnit (e r) := by
      apply polytopeGale_supported_repr e he
      intro j hj
      apply (hb j).1.mp
      have hji : j ≠ i := fun h => hj ⟨none,h.symm⟩
      have hjk : j ∉ Set.range k := fun ⟨r,h⟩ => hj ⟨some r,h⟩
      simp [a, hji, polytopeGale_repr_sum k hk, hjk]
    rw [hbs, map_sum] at hz
    simp only [map_smul, polytopeGale_single, Fintype.sum_option, e, Option.elim] at hz
    let c : Fin 3 → ℝ := fun r => -(b (k r)) / b i
    refine ⟨c, ?_, ?_⟩
    · rw [show (∑ r, c r • w (k r)) = (b i)⁻¹ • (-(∑ r, b (k r) • w (k r))) by
        simp [c, div_eq_mul_inv, Finset.smul_sum, Finset.sum_neg_distrib, smul_smul, mul_comm]]
      rw [← eq_neg_of_add_eq_zero_left hz, smul_smul, inv_mul_cancel₀ hbi.ne', one_smul]
    · intro r
      have h := hb (k r)
      rw [hak] at h
      exact ⟨by simpa [c, hbi.ne', eq_comm] using h.1,
        by simpa [c, div_pos_iff_of_pos_right hbi, neg_pos] using h.neg.2⟩
  have htop : Submodule.span ℝ (Set.range (w ∘ k)) = ⊤ := by
    apply top_unique
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    by_cases he : i ∈ Set.range k
    · obtain ⟨r,rfl⟩ := he
      exact Submodule.subset_span ⟨r,rfl⟩
    · obtain ⟨b,hb,_⟩ := hh i he
      rw [hb]
      exact Submodule.sum_mem _ fun r _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨r,rfl⟩)
  let B := Module.Basis.mk hkw htop.ge
  let g := B.equivFun
  have hg (r : Fin 3) : g (w (k r)) = polytopeUnit r := by
    have h : B r = w (k r) := Module.Basis.mk_apply _ _ _
    rw [← h]
    ext j
    change B.repr (B r) j = _
    rw [Module.Basis.repr_self,Finsupp.single_apply,polytopeUnit_apply]
    by_cases hj : j = r
    · simp [hj]
    · simp [hj,Ne.symm hj]
  have hd (i : Fin 34) (r : Fin 3) : polytopeSignEq (v i r) (g (w i) r) := by
    by_cases hi : i ∈ Set.range k
    · obtain ⟨t,rfl⟩ := hi
      rw [hv, hg]
      exact ⟨Iff.rfl,Iff.rfl⟩
    · obtain ⟨b,hb,hs⟩ := hh i hi
      have hgb : g (w i) = b := by rw [hb, map_sum]; simp only [map_smul,hg,polytopeBasis_sum]
      rw [hgb]
      exact hs r
  have hzero (i j k' : Fin 34) : polytopeDet (v i) (v j) (v k') = 0 →
      polytopeDet (g (w i)) (g (w j)) (g (w k')) = 0 := by
    intro h₀
    let e : Fin 3 → Fin 34 := ![i,j,k']
    by_contra hn
    have hlin : LinearIndependent ℝ (g ∘ w ∘ e) :=
      (polytopeDet_nonzero_iff (g ∘ w ∘ e)).mp hn
    have hw : LinearIndependent ℝ (w ∘ e) :=
      (g.toLinearMap.linearIndependent_iff (LinearMap.ker_eq_bot.mpr g.injective)).mp hlin
    exact (polytopeDet_nonzero_iff (v ∘ e)).mpr (polytopeGale_match_indep v w rel e hw) h₀
  let d : Fin 3 → ℝ := fun r => v 3 r / g (w 3) r
  have hf (r : Fin 3) : v 3 r ≠ 0 := by
    change polytopeGadget s 3 r ≠ 0
    rw [polytopeGadget_frame]
    fin_cases r <;> norm_num
  have hdpos (r : Fin 3) : 0 < d r := by
    dsimp [d]
    rcases lt_or_gt_of_ne (hf r) with hn | hp
    · exact div_pos_of_neg_of_neg hn (neg_pos.mp ((hd 3 r).neg.2.mp (neg_pos.mpr hn)))
    · exact div_pos hp ((hd 3 r).2.mp hp)
  let f := polytopeDiagonalEquiv d (fun r => (hdpos r).ne')
  let u := f ∘ g ∘ w
  have hu (i : Fin 34) (r : Fin 3) : u i r = d r * g (w i) r := rfl
  have hax (r : Fin 3) : u (k r) = d r • polytopeUnit r := by
    ext j
    rw [hu,hg]
    by_cases h : j = r <;> simp [h,smul_eq_mul]
  have hfr : u 3 = v 3 := by
    ext r
    rw [hu]
    exact div_mul_cancel₀ _ (fun h => hf r ((hd 3 r).1.mpr h))
  have hs (i : Fin 34) (r : Fin 3) : polytopeSignEq (v i r) (u i r) := by
    rw [hu]
    exact ⟨(hd i r).1.trans (by simp [(hdpos r).ne']),
      (hd i r).2.trans (mul_pos_iff_of_pos_left (hdpos r)).symm⟩
  obtain ⟨t,a,ha,he⟩ := polytopeGadget_forced s u
    (fun i h => hn i (g.injective (f.injective (by simpa [u] using h))))
    (fun r => ⟨d r,(hdpos r).ne',hax r⟩) hfr
    (fun i j k h => (polytopeDet_linearEquiv_zero f _ _ _).mpr (hzero i j k h)) hs
  exact ⟨t,g.trans f,a,ha,he⟩

theorem polytopeGadget_marked_injective (s t : polytopeGadgetSet)
    (g : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (a : Fin 34 → ℝ)
    (ha : ∀ i, 0 < a i) (h : ∀ i, g (polytopeGadget s i) = a i • polytopeGadget t i) :
    s = t := by
  let k : Fin 3 → Fin 34 := Fin.castAdd 31
  have hg (r : Fin 3) : g (polytopeUnit r) = a (k r) • polytopeUnit r := by
    simpa only [k,polytopeGadget_axes] using h (k r)
  have hdiag (x : Fin 3 → ℝ) (r : Fin 3) : g x r = a (k r) * x r := by
    have he : g x = ∑ j, x j • (a (k j) • polytopeUnit j) := by
      simp_rw [← hg, ← map_smul, ← map_sum, polytopeBasis_sum]
    rw [he]
    simp [Finset.sum_apply,smul_eq_mul,mul_comm]
  have hd (r : Fin 3) : a (k r) = a 3 := by
    have hh := congrFun (h 3) r
    rw [hdiag, polytopeGadget_frame, polytopeGadget_frame] at hh
    change a (k r) * (![2,7,-8] : Fin 3 → ℝ) r = a 3 * (![2,7,-8] : Fin 3 → ℝ) r at hh
    apply mul_right_cancel₀ (show (![2,7,-8] : Fin 3 → ℝ) r ≠ 0 by fin_cases r <;> norm_num)
    exact hh
  have hxyz (r : Fin 3) : a 3 * polytopeGadget s 27 r = a 27 * polytopeGadget t 27 r := by
    have hh := congrFun (h 27) r
    rw [hdiag, hd] at hh
    exact hh
  simp_rw [polytopeGadget_moving] at hxyz
  have h₀ := hxyz 0
  have h₁ := hxyz 1
  have h₂ := hxyz 2
  simp at h₀ h₁ h₂
  have he : a 3 = a 27 := by nlinarith
  rw [← he] at h₀ h₁
  exact Subtype.ext (Prod.ext (mul_left_cancel₀ (ha 3).ne' h₀) (mul_left_cancel₀ (ha 3).ne' h₁))

theorem polytopeGale_surj_axes {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : ι → Fin 3 → ℝ) (k : Fin 3 → ι) (h : ∀ r, w (k r) = polytopeUnit r) :
    Function.Surjective (polytopeGaleMap w) := by
  intro b
  refine ⟨∑ r, b r • polytopeUnit (k r), ?_⟩
  simp only [map_sum,map_smul,polytopeGale_single,h,polytopeBasis_sum]

theorem polytopeGale_span_of_surj {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (w : ι → V) (h : Function.Surjective (polytopeGaleMap w)) :
    Submodule.span ℝ (Set.range w) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨a,rfl⟩ := h x
  change (∑ i, a i • w i) ∈ _
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

theorem polytopeSupport_singleton {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (w : ι → V) (i : ι) : polytopePositiveSupport w {i} ↔ w i = 0 := by
  classical
  constructor
  · rintro ⟨a,ha,hs,hb⟩
    have hi : 0 < a i := (Set.ext_iff.mp hs i).mpr rfl
    have he : a = a i • polytopeUnit i := by
      ext j
      by_cases h : j = i
      · simp [h]
      · have hz : a j = 0 := le_antisymm (le_of_not_gt fun hpos =>
          h (Set.mem_singleton_iff.mp ((Set.ext_iff.mp hs j).mp hpos))) (ha j)
        simp [h,hz]
    change polytopeGaleMap w a = 0 at hb
    rw [he,map_smul,polytopeGale_single] at hb
    exact (smul_eq_zero.mp hb).resolve_left hi.ne'
  · intro h
    refine ⟨polytopeUnit i, fun j => ?_, ?_, ?_⟩
    · simp only [polytopeUnit_apply]
      split_ifs <;> norm_num
    · ext j
      change 0 < polytopeUnit i j ↔ j = i
      simp only [polytopeUnit_apply]
      split_ifs <;> simp_all
    · change polytopeGaleMap w (polytopeUnit i) = 0
      rwa [polytopeGale_single]

theorem polytopeSignEq.smul (c : ℝ) {a b : ℝ} (h : polytopeSignEq a b) :
    polytopeSignEq (c*a) (c*b) := by
  have hp (d : ℝ) (hd : 0 < d) {x y : ℝ} (h : polytopeSignEq x y) :
      polytopeSignEq (d*x) (d*y) :=
    ⟨by simpa [hd.ne'] using h.1,
      (mul_pos_iff_of_pos_left hd).trans (h.2.trans (mul_pos_iff_of_pos_left hd).symm)⟩
  rcases lt_trichotomy c 0 with hc|rfl|hc
  · have hh := hp (-c) (neg_pos.mpr hc) h.neg
    rwa [neg_mul_neg,neg_mul_neg] at hh
  · simp [polytopeSignEq]
  · exact hp c hc h

theorem polytopeSigned_det_signs {ι κ : Type} (e : ι → PolytopeSignedIndex κ)
    (v w : κ → Fin 3 → ℝ)
    (h : ∀ i j k, polytopeSignEq (polytopeDet (v i) (v j) (v k))
      (polytopeDet (w i) (w j) (w k))) :
    ∀ i j k, polytopeSignEq
      (polytopeDet (polytopeSigned v (e i)) (polytopeSigned v (e j)) (polytopeSigned v (e k)))
      (polytopeDet (polytopeSigned w (e i)) (polytopeSigned w (e j)) (polytopeSigned w (e k))) := by
  let c (i : ι) : ℝ := if (e i).2.1 then 1 else -1
  have hh (v : κ → Fin 3 → ℝ) (i : ι) : polytopeSigned v (e i) =
      fun j => c i * v (e i).1 j := by
    ext j
    simp only [polytopeSigned,c]
    split_ifs <;> simp
  intro i j k
  rw [hh v i,hh v j,hh v k,hh w i,hh w j,hh w k,polytopeDet_scale,polytopeDet_scale]
  exact (h _ _ _).smul _

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 3000 in
theorem OMA.solution : @OMA.S_mo_482644.claim := by
  classical
  letI : Infinite polytopeGadgetSet := polytopeGadget_infinite.to_subtype
  letI : CompactSpace polytopeGadgetSet := isCompact_iff_compactSpace.mp polytopeGadget_compact
  let s : polytopeGadgetSet := Classical.choice (inferInstance : Nonempty polytopeGadgetSet)
  let e : Fin 136 ≃ PolytopeSignedIndex (Fin 34) := Fintype.equivOfCardEq (by norm_num [Fintype.card_prod])
  let k : Fin 3 → Fin 136 := fun r => e.symm (Fin.castAdd 31 r,true,false)
  let i₀ : Fin 136 := e.symm (0,false,false)
  have hk : Function.Injective k := by
    intro x y he
    have h := congrArg Prod.fst (e.symm.injective he)
    exact Fin.castAdd_injective 3 31 h
  have hi₀ : i₀ ∉ Set.range k := by
    rintro ⟨r,hr⟩
    have h := congrArg (fun x : PolytopeSignedIndex (Fin 34) => x.2.1) (e.symm.injective hr)
    contradiction
  let J := {i : Fin 136 // i ∉ Set.range k ∧ i ≠ i₀}
  let d := Fintype.card J
  let je : Fin d ≃ J := (Fintype.equivFin J).symm
  let j : Fin d → Fin 136 := fun i => (je i).val
  have hj : Function.Injective j := Subtype.val_injective.comp je.injective
  have h₀j : i₀ ∉ Set.range j := by
    rintro ⟨r,hr⟩
    exact (je r).property.2 hr
  have hjk (r : Fin d) : j r ∉ Set.range k := (je r).property.1
  have hjfull (i : Fin 136) (hi : i ∉ Set.range k) (hneq : i ≠ i₀) : i ∈ Set.range j := by
    obtain ⟨r,hr⟩ := je.surjective ⟨i,hi,hneq⟩
    exact ⟨r,congrArg Subtype.val hr⟩
  let W (t : polytopeGadgetSet) := polytopeSigned (polytopeGadget t) ∘ e
  have haxes (t : polytopeGadgetSet) (r : Fin 3) : W t (k r) = polytopeUnit r := by
    simp [W,k,polytopeSigned,polytopeGadget_axes]
  have hbal (t : polytopeGadgetSet) : ∑ i, W t i = 0 := by
    change (∑ i, polytopeSigned (polytopeGadget t) (e i)) = 0
    rw [e.sum_comp,polytopeSigned_sum]
  have hsurj (t : polytopeGadgetSet) := polytopeGale_surj_axes (W t) k (haxes t)
  let P (t : polytopeGadgetSet) := polytopeGaleRows (W t) k j
  have hrange (t : polytopeGadgetSet) :
      LinearMap.range (polytopeEvalRows (P t)) = (polytopeGaleMap (W t)).ker :=
    polytopeGale_eval_range _ k j i₀ hk hj hi₀ h₀j hjk hjfull (haxes t) (hbal t)
  have hspan (t : polytopeGadgetSet) := polytopeRows_span (W t) k j i₀ hj hi₀ h₀j hjk
  have henum (t : polytopeGadgetSet) : IsVertexEnumeration (P t) := by
    apply polytopeTight_single_enum
    intro i
    apply (polytopeGale_tight_iff _ _ (hrange t) _).mpr
    have h := (polytopeSupport_equiv e (polytopeSigned (polytopeGadget t)) ({e i}ᶜ)).mpr
      (polytopeSigned_expose (polytopeGadget t) (e i))
    have he : e ⁻¹' ({e i}ᶜ : Set (PolytopeSignedIndex (Fin 34))) = ({i}ᶜ : Set (Fin 136)) := by
      ext r
      change e r ≠ e i ↔ r ≠ i
      exact ⟨fun h hr => h (congrArg e hr), fun h hr => h (e.injective hr)⟩
    rwa [he] at h
  have hT (t : polytopeGadgetSet) : polytopeTightSets (P s) = polytopeTightSets (P t) := by
    ext I
    rw [polytopeGale_tight_iff _ _ (hrange s),polytopeGale_tight_iff _ _ (hrange t)]
    constructor
    · exact polytopeGale_transfer (W s) (W t) (polytopeGale_span_of_surj _ (hsurj s))
        (polytopeSigned_det_signs e _ _ (polytopeGadget_signs s t)) Iᶜ
    · exact polytopeGale_transfer (W t) (W s) (polytopeGale_span_of_surj _ (hsurj t))
        (polytopeSigned_det_signs e _ _ (polytopeGadget_signs t s)) Iᶜ
  have hreal (t : polytopeGadgetSet) : P t ∈ realizations (P s) := by
    obtain ⟨es⟩ := polytope_face_tight_sets (P s)
    obtain ⟨et⟩ := polytope_face_tight_sets (P t)
    exact ⟨henum t,⟨(es.trans (OrderIso.setCongr _ _ (hT t))).trans et.symm⟩⟩
  let F (t : polytopeGadgetSet) : ↥(realizations (P s)) := ⟨P t,hreal t⟩
  let Q := PolytopeQuotient (P s)
  let f : polytopeGadgetSet → Q := fun t => Quot.mk _ (F t)
  have hcont : Continuous f := by
    apply continuous_quot_mk.comp
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    apply continuous_pi
    intro r
    change Continuous (fun t => polytopeUnit (j r) i -
      ∑ a : Fin 3, W t (j r) a * polytopeUnit (k a) i)
    have hC (i : Fin 136) (a : Fin 3) : Continuous (fun t : polytopeGadgetSet => W t i a) := by
      simp only [W,Function.comp_apply,polytopeSigned]
      split_ifs
      · exact (continuous_apply a).comp ((continuous_apply _).comp
          (polytopeGadget_continuous.comp continuous_subtype_val))
      · exact ((continuous_apply a).comp ((continuous_apply _).comp
          (polytopeGadget_continuous.comp continuous_subtype_val))).neg
    exact continuous_const.sub (continuous_finset_sum _ fun a _ => (hC _ _).mul continuous_const)
  have honto : Function.Surjective f := by
    intro z
    obtain ⟨q,rfl⟩ := Quot.exists_rep z
    obtain ⟨l,hl⟩ := polytopeFaces_label (P s) q.val (henum s) q.property.1 q.property.2
    let q' := q.val ∘ l
    obtain ⟨V,_,_,w,hws,hw⟩ := polytopeGale_of_enum q'
    let w' := w ∘ e.symm
    have hs (A : Set (PolytopeSignedIndex (Fin 34))) :
        polytopePositiveSupport (polytopeSigned (polytopeGadget s)) A ↔ polytopePositiveSupport w' A := by
      rw [← polytopeSupport_equiv e,← polytopeSupport_equiv e]
      simp only [w',Function.comp_def,e.symm_apply_apply]
      change polytopePositiveSupport (W s) (e ⁻¹' A) ↔ _
      rw [← compl_compl (e ⁻¹' A),← polytopeGale_tight_iff _ _ (hrange s),
        show polytopeTightSets (P s) = polytopeTightSets q' from hl,
        polytopeGale_tight_iff _ _ hw,compl_compl]
    obtain ⟨c,hc,he⟩ := polytopeSigned_recover (polytopeGadget s) w' hs
    let u : Fin 34 → V := fun i => w' (i,true,false)
    have hu (i : Fin 34) : u i ≠ 0 := by
      intro hi
      have hh := (hs {(i,true,false)}).mpr ((polytopeSupport_singleton w' (i,true,false)).mpr hi)
      have hh' := (polytopeSupport_singleton (polytopeSigned (polytopeGadget s)) (i,true,false)).mp hh
      obtain ⟨hx,hy,hz⟩ := polytopeGadget_xyz_pos s
      exact (polytopeGadget_nonzero s hx hy hz i) (by simpa [polytopeSigned] using hh')
    have hUS : Submodule.span ℝ (Set.range u) = ⊤ := by
      apply top_unique
      rw [← polytopeGale_span_of_surj w hws,Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      have h := he (e i)
      change w' (e i) = c (e i) • polytopeSigned u (e i) at h
      rw [show w' (e i) = w i by simp [w']] at h
      rw [h]
      apply Submodule.smul_mem
      unfold polytopeSigned
      split_ifs
      · exact Submodule.subset_span ⟨_,rfl⟩
      · exact Submodule.neg_mem _ (Submodule.subset_span ⟨_,rfl⟩)
    have hsu (A : Set _) : polytopePositiveSupport (polytopeSigned (polytopeGadget s)) A ↔
        polytopePositiveSupport (polytopeSigned u) A := by
      rw [hs,show w' = fun i => c i • polytopeSigned u i from funext he]
      exact polytopeSupport_smul _ _ hc _
    obtain ⟨t,g,b,hb,hg⟩ := polytopeGadget_normalize s u hu hUS hsu
    let a (i : Fin 136) := c (e i) * b (e i).1
    have heq (i : Fin 136) : g (w i) = a i • W t i := by
      have h := he (e i)
      change w' (e i) = c (e i) • polytopeSigned u (e i) at h
      rw [show w' (e i) = w i by simp [w']] at h
      rw [h,map_smul]
      simp only [W,Function.comp_apply,polytopeSigned]
      split_ifs
      · rw [hg,smul_smul]
      · rw [map_neg,hg,smul_neg,smul_neg,smul_smul]
    have hP := polytopeGale_projectivity (P t) q' (W t) w (hrange t) hw (hspan t)
      g a (fun i => mul_pos (hc _) (hb _)) heq
    have hql : vertexHull q' = vertexHull q.val := by
      unfold vertexHull
      congr 1
      ext x
      exact ⟨fun ⟨i,hi⟩ => ⟨l i,hi⟩,fun ⟨i,hi⟩ =>
        ⟨l.symm i, by simpa [q'] using hi⟩⟩
    rw [hql] at hP
    exact ⟨t,(Quot.sound (r := PolytopeRel (P s)) (a := q) (b := F t) hP).symm⟩
  refine ⟨d,135,P s,henum s,?_⟩
  change CompactSpace Q ∧ ¬ DiscreteTopology Q
  refine ⟨?_,?_⟩
  · have hK := (isCompact_univ : IsCompact (Set.univ : Set polytopeGadgetSet)).image hcont
    rw [Set.image_univ,Set.range_eq_univ.mpr honto] at hK
    exact ⟨hK⟩
  · intro hdisc
    letI := hdisc
    have hK := (isCompact_univ : IsCompact (Set.univ : Set polytopeGadgetSet)).image hcont
    rw [Set.image_univ,Set.range_eq_univ.mpr honto] at hK
    haveI : Finite Q := Set.finite_univ_iff.mp (isCompact_iff_finite.mp hK)
    choose r hr using honto
    have hchoice (t : polytopeGadgetSet) := polytopeProjective_vertices (P t) (P (r (f t)))
      (henum t) (henum _) ((polytopeQuotient_mk_eq (P s) (F t) (F (r (f t)))).mp (hr (f t)).symm)
    choose e' g a ha hg using hchoice
    -- A quotient class and a vertex permutation determine at most one oval parameter.
    let key (t : polytopeGadgetSet) : Q × Equiv.Perm (Fin 136) := (f t,e' t)
    have hkey : Function.Injective key := by
      intro x y he
      have he₁ : f x = f y := congrArg Prod.fst he
      have he₂ : e' x = e' y := congrArg Prod.snd he
      let g' := (g x).trans (g y).symm
      let c (i : Fin 136) := a x i / a y i
      have hc (i : Fin 136) : 0 < c i := div_pos (ha x i) (ha y i)
      have hz (i : Fin 136) : g' (Fin.cons 1 (P x i)) = c i • Fin.cons 1 (P y i) := by
        apply (g y).injective
        have h := hg x i
        rw [he₁,he₂] at h
        simp only [g',LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
        rw [h,map_smul,hg y,smul_smul,div_mul_cancel₀ _ (ha y i).ne']
      obtain ⟨h,hz⟩ := polytopeMarked_gale (P x) (P y) (W x) (W y) (hsurj x) (hsurj y)
        (hrange x) (hrange y) g' c hc hz
      let i (r : Fin 34) := e.symm (r,true,false)
      refine polytopeGadget_marked_injective x y h (fun r => (c (i r))⁻¹)
        (fun r => inv_pos.mpr (hc _)) ?_
      intro r
      simpa [W,i,polytopeSigned] using hz (i r)
    exact (Finite.of_injective key hkey).false
