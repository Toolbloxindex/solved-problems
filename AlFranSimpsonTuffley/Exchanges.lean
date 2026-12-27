module

public import AlFranSimpsonTuffley.ForestMoves

@[expose] public section

/-!
# Tile-Slide Lifting and Universal Exchange Lemmas

This module proves the four high-level bridge theorems built on `ForestMoves` and `Moves`:
1. `tile_slide_lift`: every legal upper-face tile slide on `UpperAssign m` lifts to
   `SlideReachable` in `Q_{m+1}` for EVERY irreducible lower signature `D` with connected
   `E(D)` (working uniformly for all `m >= 2`, with no super-rich capacity hypothesis).
2. `exchange_of_cut_and_split`: 5-class universal lower/upper exchange (3 or 4 slides via
   `quotient_exchange_universal`) replacing lower edge `b` by `a` whenever `(x, flip x b)`
   cuts `x` from `{flip x a, flip (flip x a) b}` and `x` is separated from `flip x b` in `U`.
3. `exchange_of_split_b_neighbor`: instant corollary of `exchange_of_cut_and_split` for any
   irreducible lower signature `L` (using 1-slot Hall prescription + `xorTree`).
4. `exchange_telescope_step`: 5-class 3-slide telescoping exchange (`quotient_exchange_telescope`)
   replacing lower `(x, flip x b)` by `(flip x b, flip (flip x a) b)` and upper `(x, flip x a)`
   by `(x, flip x b)`.
-/

namespace AlFranSimpsonTuffley

open Finset SimpleGraph

/-! ### Section 1: Helpers for lower-connected trees and signature updates -/

/-- Two lower-connected spanning trees of `Q_{m+1}` with identical lower face, upper face,
and vertical vertices are equal. -/
theorem spanningTree_eq_of_parts {m : ℕ}
    (T₁ T₂ : SpanningTree (m + 1))
    (hconn₁ : (faceGraph T₁.1 (Fin.last m)).Connected)
    (hconn₂ : (faceGraph T₂.1 (Fin.last m)).Connected)
    (hlo : lowerFaceTree T₁ hconn₁ = lowerFaceTree T₂ hconn₂)
    (hup : upperFaceGraph T₁ = upperFaceGraph T₂)
    (hvert : vertVerts T₁ = vertVerts T₂) :
    T₁ = T₂ := by
  apply SpanningTree.ext
  ext u v
  by_cases hu : Fin.last m ∈ u <;> by_cases hv : Fin.last m ∈ v
  · have h1 : T₁.1.Adj u v ↔ (upperFaceGraph T₁).Adj (projLower u) (projLower v) := by
      change T₁.1.Adj u v ↔ T₁.1.Adj (castUpper (projLower u)) (castUpper (projLower v))
      rw [castUpper_projLower hu, castUpper_projLower hv]
    have h2 : T₂.1.Adj u v ↔ (upperFaceGraph T₂).Adj (projLower u) (projLower v) := by
      change T₂.1.Adj u v ↔ T₂.1.Adj (castUpper (projLower u)) (castUpper (projLower v))
      rw [castUpper_projLower hu, castUpper_projLower hv]
    rw [h1, h2, hup]
  · have hvert_iff : ∀ T : SpanningTree (m + 1),
        T.1.Adj u v ↔ (projLower u = projLower v ∧ projLower u ∈ vertVerts T) := by
      intro T
      constructor
      · intro hadj
        obtain ⟨k, hk⟩ := T.2.1 hadj
        cases k using Fin.lastCases with
        | last =>
          have hv_eq : castLower (projLower u) = v := by
            rw [← flip_castUpper_last, castUpper_projLower hu, hk]
          have hpu : projLower v = projLower u := by rw [← hv_eq, projLower_castLower]
          refine ⟨hpu.symm, ?_⟩
          rw [mem_vertVerts, castUpper_projLower hu, hv_eq]
          exact hadj.symm
        | cast j =>
          exfalso
          have : Fin.last m ∈ v := by
            rw [← hk, mem_flip_of_ne u (Fin.castSucc_ne_last j).symm]; exact hu
          exact hv this
      · rintro ⟨hEq, hmem⟩
        rw [mem_vertVerts] at hmem
        rw [castUpper_projLower hu, hEq, castLower_projLower hv] at hmem
        exact hmem.symm
    rw [hvert_iff T₁, hvert_iff T₂, hvert]
  · have hvert_iff : ∀ T : SpanningTree (m + 1),
        T.1.Adj u v ↔ (projLower u = projLower v ∧ projLower u ∈ vertVerts T) := by
      intro T
      constructor
      · intro hadj
        obtain ⟨k, hk⟩ := T.2.1 hadj
        cases k using Fin.lastCases with
        | last =>
          have hv_eq : castUpper (projLower u) = v := by
            rw [← flip_castLower_last, castLower_projLower hu, hk]
          have hpu : projLower v = projLower u := by
            rw [← hv_eq]; ext i; simp [projLower, castUpper, castLower, castSuccEmb]
          refine ⟨hpu.symm, ?_⟩
          rw [mem_vertVerts, castLower_projLower hu, hv_eq]
          exact hadj
        | cast j =>
          exfalso
          have : Fin.last m ∈ u := by
            have := hv
            rw [← hk, mem_flip_of_ne u (Fin.castSucc_ne_last j).symm] at this
            exact this
          exact hu this
      · rintro ⟨hEq, hmem⟩
        rw [mem_vertVerts] at hmem
        rw [castLower_projLower hu, hEq, castUpper_projLower hv] at hmem
        exact hmem
    rw [hvert_iff T₁, hvert_iff T₂, hvert]
  · have h1 : T₁.1.Adj u v ↔ (lowerFaceTree T₁ hconn₁).1.Adj (projLower u) (projLower v) := by
      rw [lowerFaceTree_adj, castLower_projLower hu, castLower_projLower hv]
    have h2 : T₂.1.Adj u v ↔ (lowerFaceTree T₂ hconn₂).1.Adj (projLower u) (projLower v) := by
      rw [lowerFaceTree_adj, castLower_projLower hu, castLower_projLower hv]
    rw [h1, h2, hlo]

/-- Exact signature update when replacing one `b`-edge of a spanning tree `L` of `Q_m`
with one `a`-edge (not already in `L`). -/
theorem signature_replace_edge {m : ℕ} (L L' : SpanningTree m)
    {u₁ u₂ : Vertex m} {a b : Fin m} (hab : a ≠ b)
    (h_old : L.1.Adj u₁ (flip u₁ b))
    (h_not_new : ¬ L.1.Adj u₂ (flip u₂ a))
    (h_edges : L'.1.edgeSet =
      (L.1.edgeSet \ {s(u₁, flip u₁ b)}) ∪ {s(u₂, flip u₂ a)}) :
    signature L' a = signature L a + 1 ∧
    signature L' b + 1 = signature L b ∧
    (∀ j : Fin m, j ≠ a → j ≠ b → signature L' j = signature L j) := by
  classical
  have hadj_iff : ∀ x y : Vertex m, L'.1.Adj x y ↔
      (L.1.Adj x y ∧ s(x, y) ≠ s(u₁, flip u₁ b)) ∨ s(x, y) = s(u₂, flip u₂ a) := by
    intro x y
    have h := Set.ext_iff.mp h_edges s(x, y)
    simp only [SimpleGraph.mem_edgeSet, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff] at h
    exact h
  have hflip_eq : ∀ (x z : Vertex m) (d k : Fin m),
      s(x, flip x d) = s(z, flip z k) → d = k := by
    intro x z d k hEq
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, h2⟩ | ⟨h1, h2⟩
    · exact flip_eq_iff_dir_eq h2
    · rw [h1] at h2
      have h2' : flip (flip z k) d = z := h2
      by_contra hdk
      have hmem := congrArg (fun s => k ∈ s) h2'
      simp only [mem_flip, mem_flip_of_ne _ (Ne.symm hdk)] at hmem
      by_cases hzk : k ∈ z <;> simp [hzk] at hmem
  have hpair_eq : ∀ (x z : Vertex m) (d : Fin m),
      s(x, flip x d) = s(z, flip z d) ↔ (x = z ∨ x = flip z d) := by
    intro x z d
    simp only [Sym2.eq_iff]
    constructor
    · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, flip_flip z d⟩
  -- For any direction j, characterize the filter set S_j = {v | j ∉ v ∧ L.Adj v (flip v j)}.
  let filt (T : SpanningTree m) (j : Fin m) : Finset (Vertex m) :=
    Finset.univ.filter (fun v => j ∉ v ∧ T.1.Adj v (flip v j))
  have hsig_eq : ∀ (T : SpanningTree m) (j : Fin m), signature T j = (filt T j).card := by
    intro T j; unfold signature dirCount; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  -- Canonical endpoint without coordinate d:
  let base (x : Vertex m) (d : Fin m) : Vertex m := if d ∈ x then flip x d else x
  have hbase_notMem : ∀ (x : Vertex m) (d : Fin m), d ∉ base x d := by
    intro x d; dsimp only [base]; split_ifs with hx
    · simp [mem_flip, hx]
    · exact hx
  have hbase_edge : ∀ (x : Vertex m) (d : Fin m),
      s(base x d, flip (base x d) d) = s(x, flip x d) := by
    intro x d; dsimp only [base]; split_ifs with hx
    · rw [flip_flip, Sym2.eq_swap]
    · rfl
  have hbase_iff : ∀ (v x : Vertex m) (d : Fin m), d ∉ v →
      (s(v, flip v d) = s(x, flip x d) ↔ v = base x d) := by
    intro v x d hdv
    rw [← hbase_edge x d, hpair_eq]
    constructor
    · rintro (rfl | rfl)
      · rfl
      · exfalso; exact hdv (by simp [mem_flip, hbase_notMem x d])
    · rintro rfl; exact Or.inl rfl
  refine ⟨?_, ?_, ?_⟩
  · -- Direction a: filt L' a = insert (base u₂ a) (filt L a)
    rw [hsig_eq, hsig_eq]
    have hnot_in : base u₂ a ∉ filt L a := by
      simp only [filt, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      intro _ hadj
      have : L.1.Adj u₂ (flip u₂ a) := by
        dsimp only [base] at hadj; split_ifs at hadj with h2
        · rw [flip_flip] at hadj; exact hadj.symm
        · exact hadj
      exact h_not_new this
    have hfilt_eq : filt L' a = insert (base u₂ a) (filt L a) := by
      ext v
      simp only [filt, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hadj_iff]
      constructor
      · rintro ⟨hav, ⟨hL, _⟩ | hEq⟩
        · exact Or.inr ⟨hav, hL⟩
        · exact Or.inl ((hbase_iff v u₂ a hav).mp hEq)
      · rintro (rfl | ⟨hav, hL⟩)
        · exact ⟨hbase_notMem u₂ a, Or.inr (hbase_edge u₂ a)⟩
        · refine ⟨hav, Or.inl ⟨hL, fun hEq => hab (hflip_eq v u₁ a b hEq)⟩⟩
    rw [hfilt_eq, Finset.card_insert_of_notMem hnot_in]
  · -- Direction b: filt L' b = (filt L b).erase (base u₁ b)
    rw [hsig_eq, hsig_eq]
    have hin : base u₁ b ∈ filt L b := by
      simp only [filt, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hbase_notMem u₁ b, ?_⟩
      dsimp only [base]; split_ifs with h1
      · rw [flip_flip]; exact h_old.symm
      · exact h_old
    have hfilt_eq : filt L' b = (filt L b).erase (base u₁ b) := by
      ext v
      simp only [filt, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hadj_iff]
      constructor
      · rintro ⟨hbv, ⟨hL, hne⟩ | hEq⟩
        · exact ⟨fun hv => hne ((hbase_iff v u₁ b hbv).mpr hv), hbv, hL⟩
        · exact (hab (hflip_eq v u₂ b a hEq).symm).elim
      · rintro ⟨hne, hbv, hL⟩
        exact ⟨hbv, Or.inl ⟨hL, fun hEq => hne ((hbase_iff v u₁ b hbv).mp hEq)⟩⟩
    rw [hfilt_eq, Finset.card_erase_add_one hin]
  · -- Directions j ∉ {a, b}: filt L' j = filt L j
    intro j hja hjb
    rw [hsig_eq, hsig_eq]
    congr 1
    ext v
    simp only [filt, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hadj_iff]
    constructor
    · rintro ⟨hjv, ⟨hL, _⟩ | hEq⟩
      · exact ⟨hjv, hL⟩
      · exact (hja (hflip_eq v u₂ j a hEq)).elim
    · rintro ⟨hjv, hL⟩
      exact ⟨hjv, Or.inl ⟨hL, fun hEq => hjb (hflip_eq v u₁ j b hEq)⟩⟩

/-! ### Section 2: Tile slides and `tile_slide_lift` -/

/-- A single legal tile slide on `UpperAssign m`: move tile of color `c` from cell `X` to
adjacent vacant cell `Y = flip X d` (where `c ∈ Y`). -/
def TileSlide {m : ℕ} (g g' : UpperAssign m) : Prop :=
  ∃ (X Y : { v : Vertex m // v.Nonempty }) (c d : Fin m),
    Y.1 = flip X.1 d ∧
    g.1 X = some c ∧
    g.1 Y = none ∧
    c ∈ Y.1 ∧
    g'.1 X = none ∧
    g'.1 Y = some c ∧
    (∀ Z : { v : Vertex m // v.Nonempty }, Z ≠ X → Z ≠ Y → g'.1 Z = g.1 Z)

/-- Reflexive-transitive closure of `TileSlide`. -/
abbrev TileReachable {m : ℕ} : UpperAssign m → UpperAssign m → Prop :=
  Relation.ReflTransGen TileSlide

/-- In `upperFaceGraph (uprightTree (combineUpright f_L g))`, every vertex reachable from a
vertical root `r ∈ vertVerts` is a superset of `r`. -/
theorem subset_of_upperFaceGraph_reachable_root {m : ℕ}
    (f_L : UprightSection m) (g : UpperAssign m)
    {r v : Vertex m}
    (hr : r ∈ vertVerts (uprightTree (combineUpright f_L g)))
    (hreach : (upperFaceGraph (uprightTree (combineUpright f_L g))).Reachable r v) :
    r ⊆ v := by
  let U := upperFaceGraph (uprightTree (combineUpright f_L g))
  have hr_none : r = ∅ ∨ ∃ hr' : r.Nonempty, g.1 ⟨r, hr'⟩ = none :=
    (combineUpright_vertVerts f_L g r).mp hr
  have hno_down_r : ∀ w : Vertex m, ¬ (∃ (hr' : r.Nonempty) (c : Fin m),
      g.1 ⟨r, hr'⟩ = some c ∧ w = r.erase c) := by
    intro w ⟨hr', c, hgc, _⟩
    rcases hr_none with rfl | ⟨_, hgn⟩
    · exact Finset.not_nonempty_empty hr'
    · rw [hgn] at hgc; cases hgc
  obtain ⟨p⟩ := hreach
  let q := p.toPath
  have haux : ∀ {u w : Vertex m} (pw : U.Walk u w), pw.IsPath →
      (∀ (hu : u.Nonempty) (c : Fin m), g.1 ⟨u, hu⟩ = some c → u.erase c ∉ pw.support) →
      u ⊆ w := by
    intro u w pw
    induction pw with
    | nil =>
      intro _ _
      exact Finset.Subset.refl _
    | @cons u b w hub pu ih =>
      intro hpath hno_back
      have hpu_path : pu.IsPath := hpath.of_cons
      have hu_not_pu : u ∉ pu.support := by
        have hnd := hpath.support_nodup
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1
      have hadj := (combineUpright_upperFaceGraph_adj f_L g u b).mp hub
      rcases hadj with ⟨hu_ne, c, hgu, hb_eq⟩ | ⟨hb_ne, c, hgb, hu_eq⟩
      · exfalso
        apply hno_back hu_ne c hgu
        rw [← hb_eq, SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem u pu.start_mem_support
      · have hub_sub : u ⊆ b := by rw [hu_eq]; exact Finset.erase_subset c b
        have hno_back_b : ∀ (hb' : b.Nonempty) (c' : Fin m),
            g.1 ⟨b, hb'⟩ = some c' → b.erase c' ∉ pu.support := by
          intro hb' c' hgb'
          have hc_eq : c' = c := Option.some.inj (hgb'.symm.trans hgb)
          rw [hc_eq, ← hu_eq]
          exact hu_not_pu
        exact hub_sub.trans (ih hpu_path hno_back_b)
  exact haux q.1 q.2 (fun hr' c hgr _ => hno_down_r (r.erase c) ⟨hr', c, hgr, rfl⟩)

/-- Universal Tile-Slide Lifting: every legal tile slide on `UpperAssign m` lifts to
`SlideReachable` in `Q_{m+1}` for EVERY irreducible lower signature `D` with connected `E(D)`. -/
theorem tile_slide_lift {m : ℕ} (f_L : UprightSection m)
    (hirr : IsIrreducible (signature (uprightTree f_L)))
    (hDconn : EdgeSlideGraphConnected (signature (uprightTree f_L)))
    {g g' : UpperAssign m} (hslide : TileSlide g g') :
    SlideReachable (uprightTree (combineUpright f_L g)) (uprightTree (combineUpright f_L g')) := by
  classical
  obtain ⟨X, Y, c, d, hYeq, hgX, hgY, hcY, hg'X, hg'Y, hg'other⟩ := hslide
  let T := uprightTree (combineUpright f_L g)
  let T' := uprightTree (combineUpright f_L g')
  have hconn : (faceGraph T.1 (Fin.last m)).Connected := combineUpright_lower_connected f_L g
  have hconn' : (faceGraph T'.1 (Fin.last m)).Connected := combineUpright_lower_connected f_L g'
  have hlo : lowerFaceTree T hconn = uprightTree f_L := combineUpright_lowerFaceTree f_L g
  have hlo' : lowerFaceTree T' hconn' = uprightTree f_L := combineUpright_lowerFaceTree f_L g'
  have hirr_T : IsIrreducible (signature (lowerFaceTree T hconn)) := by rwa [hlo]
  have hDconn_T : EdgeSlideGraphConnected (signature (lowerFaceTree T hconn)) := by rwa [hlo]
  have hcX : c ∈ X.1 := g.2 X c hgX
  have hcd : c ≠ d := by
    intro hEq; subst hEq
    have : c ∈ flip X.1 c := hYeq ▸ hcY
    rw [mem_flip] at this
    exact (this.mp hcX) rfl
  have hXe_eq : X.1.erase c = flip X.1 c := by
    ext i; by_cases hic : i = c <;> simp [hic, mem_flip, hcX]
  have hYe_eq : Y.1.erase c = flip (flip X.1 c) d := by
    rw [hYeq]
    ext i; by_cases hic : i = c <;> by_cases hid : i = d <;>
      simp [hic, hid, hcd, hcd.symm, mem_flip, hcX]
  have he : (upperFaceGraph T).Adj X.1 (flip X.1 c) := by
    rw [combineUpright_upperFaceGraph_adj]
    exact Or.inl ⟨X.2, c, hgX, hXe_eq.symm⟩
  have hsep : ¬ ((upperFaceGraph T).deleteEdges {s(X.1, flip X.1 c)}).Reachable
      (flip X.1 d) (flip (flip X.1 c) d) := by
    intro hreach
    have hreachU : (upperFaceGraph T).Reachable Y.1 (Y.1.erase c) := by
      rw [hYe_eq, hYeq]; exact hreach.mono (SimpleGraph.deleteEdges_le _)
    have hYvert : Y.1 ∈ vertVerts T := by
      rw [combineUpright_vertVerts]; exact Or.inr ⟨Y.2, hgY⟩
    have hsub := subset_of_upperFaceGraph_reachable_root f_L g hYvert hreachU
    exact Finset.notMem_erase c Y.1 (hsub hcY)
  -- Step 1: Apply Universal Forest Slide Lemma to replace upper edge (X, X \ c) by (Y, Y \ c)
  obtain ⟨T₁, hconn₁, hreach₁, hsig₁, hup₁⟩ :=
    forest_slide_upper T hconn hirr_T hDconn_T hcd he hsep
  -- Verify upperFaceGraph T₁ = upperFaceGraph T'
  have hup₁_eq : upperFaceGraph T₁ = upperFaceGraph T' := by
    rw [hup₁]
    ext u v
    have hne_old : X.1 ≠ flip X.1 c := (flip_ne X.1 c).symm
    have hne_new : Y.1 ≠ Y.1.erase c := fun hEq =>
      Finset.notMem_erase c Y.1 (hEq ▸ hcY)
    have hXY_ne : X ≠ Y := fun hEq => by
      rw [hEq] at hgX; rw [hgY] at hgX; cases hgX
    have hX_ne_Y : X.1 ≠ Y.1 := fun hEq => hXY_ne (Subtype.ext hEq)
    have hhalf_iff : ∀ a b : Vertex m,
        (∃ (ha : a.Nonempty) (k : Fin m), g'.1 ⟨a, ha⟩ = some k ∧ b = a.erase k) ↔
        ((∃ (ha : a.Nonempty) (k : Fin m), g.1 ⟨a, ha⟩ = some k ∧ b = a.erase k) ∧
          ¬ (a = X.1 ∧ b = flip X.1 c)) ∨
        (a = Y.1 ∧ b = Y.1.erase c) := by
      intro a b
      by_cases haX : a = X.1
      · subst haX
        constructor
        · rintro ⟨ha, k, hgk, _⟩
          have : g'.1 X = some k := by convert hgk
          rw [hg'X] at this; cases this
        · rintro (⟨⟨ha, k, hgk, rfl⟩, hne⟩ | ⟨hEq, _⟩)
          · have : g.1 X = some k := by convert hgk
            rw [hgX] at this
            have hk : k = c := (Option.some.inj this).symm
            subst hk
            exact (hne ⟨rfl, hXe_eq⟩).elim
          · exact (hX_ne_Y hEq).elim
      · by_cases haY : a = Y.1
        · subst haY
          constructor
          · rintro ⟨ha, k, hgk, rfl⟩
            have : g'.1 Y = some k := by convert hgk
            rw [hg'Y] at this
            have hk : k = c := (Option.some.inj this).symm
            subst hk
            exact Or.inr ⟨rfl, rfl⟩
          · rintro (⟨⟨ha, k, hgk, _⟩, _⟩ | ⟨_, rfl⟩)
            · have : g.1 Y = some k := by convert hgk
              rw [hgY] at this; cases this
            · exact ⟨Y.2, c, hg'Y, rfl⟩
        · constructor
          · rintro ⟨ha, k, hgk, rfl⟩
            have hneX : (⟨a, ha⟩ : { v : Vertex m // v.Nonempty }) ≠ X := fun h => haX (congrArg Subtype.val h)
            have hneY : (⟨a, ha⟩ : { v : Vertex m // v.Nonempty }) ≠ Y := fun h => haY (congrArg Subtype.val h)
            rw [hg'other ⟨a, ha⟩ hneX hneY] at hgk
            exact Or.inl ⟨⟨ha, k, hgk, rfl⟩, fun h => haX h.1⟩
          · rintro (⟨⟨ha, k, hgk, rfl⟩, _⟩ | ⟨hEq, _⟩)
            · have hneX : (⟨a, ha⟩ : { v : Vertex m // v.Nonempty }) ≠ X := fun h => haX (congrArg Subtype.val h)
              have hneY : (⟨a, ha⟩ : { v : Vertex m // v.Nonempty }) ≠ Y := fun h => haY (congrArg Subtype.val h)
              refine ⟨ha, k, ?_, rfl⟩
              rw [hg'other ⟨a, ha⟩ hneX hneY]; exact hgk
            · exact (haY hEq).elim
    have hsym_old : ∀ a b : Vertex m,
        (∃ (ha : a.Nonempty) (k : Fin m), g.1 ⟨a, ha⟩ = some k ∧ b = a.erase k) →
        (s(a, b) = s(X.1, flip X.1 c) ↔ (a = X.1 ∧ b = flip X.1 c)) := by
      rintro a b ⟨ha, k, hgk, rfl⟩
      simp only [Sym2.eq_iff]
      constructor
      · rintro (⟨rfl, h2⟩ | ⟨rfl, h2⟩)
        · exact ⟨rfl, h2⟩
        · exfalso
          have h1 : (flip X.1 c).card < X.1.card := by rw [← hXe_eq]; exact Finset.card_erase_lt_of_mem hcX
          have h2' : ((flip X.1 c).erase k).card < (flip X.1 c).card :=
            Finset.card_erase_lt_of_mem (g.2 ⟨_, ha⟩ k hgk)
          rw [h2] at h2'
          omega
      · rintro ⟨rfl, h2⟩; exact Or.inl ⟨rfl, h2⟩
    have hsym_new : ∀ a b : Vertex m,
        (s(a, b) = s(flip X.1 d, flip (flip X.1 c) d) ↔
          (a = Y.1 ∧ b = Y.1.erase c) ∨ (b = Y.1 ∧ a = Y.1.erase c)) := by
      intro a b; rw [← hYeq, ← hYe_eq]; simp [and_comm]
    change (((upperFaceGraph T).Adj u v ∧ ¬ (SimpleGraph.fromEdgeSet {s(X.1, flip X.1 c)}).Adj u v) ∨
        (SimpleGraph.fromEdgeSet {s(flip X.1 d, flip (flip X.1 c) d)}).Adj u v) ↔
      (upperFaceGraph T').Adj u v
    rw [combineUpright_upperFaceGraph_adj, combineUpright_upperFaceGraph_adj,
      hhalf_iff u v, hhalf_iff v u]
    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
    constructor
    · rintro (⟨huv | hvu, hne⟩ | ⟨hnew, _⟩)
      · left; left; exact ⟨huv, fun h => hne ⟨(hsym_old u v huv).mpr h, fun hEq => by rw [h.1, h.2] at hEq; exact hne_old hEq⟩⟩
      · right; left; exact ⟨hvu, fun h => hne ⟨by rw [Sym2.eq_swap]; exact (hsym_old v u hvu).mpr h,
          fun hEq => by rw [h.1, h.2] at hEq; exact hne_old hEq.symm⟩⟩
      · rcases (hsym_new u v).mp hnew with h | h
        · left; right; exact h
        · right; right; exact h
    · rintro ((⟨huv, hne⟩ | hnew) | (⟨hvu, hne⟩ | hnew))
      · left; exact ⟨Or.inl huv, fun hm => hne ((hsym_old u v huv).mp hm.1)⟩
      · right; exact ⟨(hsym_new u v).mpr (Or.inl hnew), fun hEq => by rw [hnew.1, hnew.2] at hEq; exact hne_new hEq⟩
      · left; exact ⟨Or.inr hvu, fun hm => hne ((hsym_old v u hvu).mp (Sym2.eq_swap.trans hm.1))⟩
      · right; exact ⟨(hsym_new u v).mpr (Or.inr hnew), fun hEq => by rw [hnew.1, hnew.2] at hEq; exact hne_new hEq.symm⟩
  -- Step 2: Walk all vertical edges of T₁ to vertVerts T'
  have htarg : ∀ u : Vertex m, ∃! r : Vertex m, r ∈ vertVerts T' ∧ (upperFaceGraph T₁).Reachable u r := by
    rw [hup₁_eq]; exact exists_unique_vert_in_upper_comp T' hconn'
  obtain ⟨T₂, hconn₂, hreach₂, hlo₂, hup₂, hv₂⟩ := walk_all_vertical_edges T₁ hconn₁ (vertVerts T') htarg
  -- Step 3: Slide lower face of T₂ to uprightTree f_L
  have hLreach : SlideReachable (lowerFaceTree T₂ hconn₂) (uprightTree f_L) :=
    hDconn (lowerFaceTree T₂ hconn₂) (uprightTree f_L) (by rw [hlo₂, hsig₁, hlo]) rfl
  let T₃ := replaceLowerTree T₂ hconn₂ (uprightTree f_L)
  have hconn₃ : (faceGraph T₃.1 (Fin.last m)).Connected :=
    replaceLowerTree_lower_connected T₂ hconn₂ (uprightTree f_L)
  have hreach₃ : SlideReachable T₂ T₃ := slideReachable_replaceLowerTree T₂ hconn₂ hLreach
  have hEq : T₃ = T' := by
    apply spanningTree_eq_of_parts T₃ T' hconn₃ hconn'
    · rw [replaceLowerTree_lowerFaceTree, hlo']
    · rw [replaceLowerTree_upperFaceGraph, hup₂, hup₁_eq]
    · rw [replaceLowerTree_vertVerts, hv₂]
  change SlideReachable T T'
  rw [← hEq]
  exact hreach₁.trans (hreach₂.trans hreach₃)

/-- Multi-step tile-slide lifting: any `TileReachable` path lifts to `SlideReachable`. -/
theorem tile_reachable_lift {m : ℕ} (f_L : UprightSection m)
    (hirr : IsIrreducible (signature (uprightTree f_L)))
    (hDconn : EdgeSlideGraphConnected (signature (uprightTree f_L)))
    {g g' : UpperAssign m} (hreach : TileReachable g g') :
    SlideReachable (uprightTree (combineUpright f_L g)) (uprightTree (combineUpright f_L g')) := by
  induction hreach with
  | refl => exact .refl
  | @tail b c _ hstep ih => exact ih.trans (tile_slide_lift f_L hirr hDconn hstep)

/-! ### Section 3: Universal 5-class Exchange (`exchange_of_cut_and_split`) -/

/-- Universal Lower/Upper Exchange (`quotient_exchange_universal`, all `c7 ≠ 1`):
given lower edge `(x, flip x b)` cutting `x` from `{flip x a, flip (flip x a) b}` and
upper edge `(x, flip x a)` with `x` separated from `flip x b` in `upperFaceGraph T`,
slides `T` to a lower-connected tree `T'` whose lower signature replaces one `b`-edge
by one `a`-edge. -/
theorem exchange_of_cut_and_split {m : ℕ} (T : SpanningTree (m + 1))
    (hconn : (faceGraph T.1 (Fin.last m)).Connected)
    (x : Vertex m) {a b : Fin m} (hab : a ≠ b)
    (hf0 : (lowerFaceTree T hconn).1.Adj x (flip x b))
    (he1 : (upperFaceGraph T).Adj x (flip x a))
    (hsplit : ¬ (upperFaceGraph T).Reachable x (flip x b))
    (hcut1 : ((lowerFaceTree T hconn).1.deleteEdges {s(x, flip x b)}).Reachable
      (flip x a) (flip x b))
    (hcut2 : ((lowerFaceTree T hconn).1.deleteEdges {s(x, flip x b)}).Reachable
      (flip (flip x a) b) (flip x b)) :
    ∃ (T' : SpanningTree (m + 1)) (hconn' : (faceGraph T'.1 (Fin.last m)).Connected),
      SlideReachable T T' ∧
      signature (lowerFaceTree T' hconn') a = signature (lowerFaceTree T hconn) a + 1 ∧
      signature (lowerFaceTree T' hconn') b + 1 = signature (lowerFaceTree T hconn) b ∧
      (∀ j : Fin m, j ≠ a → j ≠ b →
        signature (lowerFaceTree T' hconn') j = signature (lowerFaceTree T hconn) j) := by
  classical
  let L := lowerFaceTree T hconn
  let U := upperFaceGraph T
  let L' := L.1.deleteEdges {s(x, flip x b)}
  let U' := U.deleteEdges {s(x, flip x a)}
  -- Step 1: Walk vertical edges of K = U-comp(x) to x, P = U-comp(flip x b) to flip x b,
  -- and if 7 = flip (flip x a) b ∉ K ∪ P, also walk C(7) to flip (flip x a) b!
  let rK := upperRoot T hconn x
  let rP := upperRoot T hconn (flip x b)
  have hrKP : rK ≠ rP := fun hEq => hsplit ((upperRoot_eq_iff T hconn _ _).mp hEq)
  obtain ⟨T₁, hconn₁, hwalk₁, hlo₁, hup₁, hv₁⟩ :=
    walk_vertical_edge_in_component T hconn (upperRoot_spec T hconn x).1
      (upperRoot_spec T hconn x).2.symm
  have hrP₁ : rP ∈ vertVerts T₁ := by
    rw [hv₁, Finset.mem_insert, Finset.mem_erase]
    exact Or.inr ⟨hrKP.symm, (upperRoot_spec T hconn (flip x b)).1⟩
  obtain ⟨T₂, hconn₂, hwalk₂, hlo₂, hup₂, hv₂⟩ :=
    walk_vertical_edge_in_component T₁ hconn₁ (w := flip x b) hrP₁
      (show (upperFaceGraph T₁).Reachable rP (flip x b) by
        rw [hup₁]; exact (upperRoot_spec T hconn (flip x b)).2.symm)
  have hU₂ : upperFaceGraph T₂ = U := hup₂.trans hup₁
  have hlo_eq₂ : lowerFaceTree T₂ hconn₂ = L := hlo₂.trans hlo₁
  have hx_v2 : x ∈ vertVerts T₂ := by
    have hx_rP : x ≠ rP := fun hEq => by
      have h : U.Reachable rP (flip x b) := (upperRoot_spec T hconn (flip x b)).2.symm
      rw [← hEq] at h; exact hsplit h
    rw [hv₂, Finset.mem_insert, Finset.mem_erase, hv₁, Finset.mem_insert]
    exact Or.inr ⟨hx_rP, Or.inl rfl⟩
  have hxb_v2 : flip x b ∈ vertVerts T₂ := by
    rw [hv₂]; exact Finset.mem_insert_self _ _
  -- Optionally walk C(7) to flip (flip x a) b if 7 ∉ K ∪ P
  have hstep3 : ∃ (T_w : SpanningTree (m + 1)) (hconn_w : (faceGraph T_w.1 (Fin.last m)).Connected),
      SlideReachable T₂ T_w ∧
      lowerFaceTree T_w hconn_w = L ∧
      upperFaceGraph T_w = U ∧
      x ∈ vertVerts T_w ∧
      flip x b ∈ vertVerts T_w ∧
      (¬ U.Reachable (flip (flip x a) b) x →
       ¬ U.Reachable (flip (flip x a) b) (flip x b) →
       flip (flip x a) b ∈ vertVerts T_w) := by
    by_cases h7in : U.Reachable (flip (flip x a) b) x ∨ U.Reachable (flip (flip x a) b) (flip x b)
    · exact ⟨T₂, hconn₂, .refl, hlo_eq₂, hU₂, hx_v2, hxb_v2, fun h1 h2 =>
        h7in.elim (fun h => (h1 h).elim) (fun h => (h2 h).elim)⟩
    · push Not at h7in
      let r7 := upperRoot T₂ hconn₂ (flip (flip x a) b)
      have hr7_spec := upperRoot_spec T₂ hconn₂ (flip (flip x a) b)
      have hr7_ne_x : r7 ≠ x := fun hEq => by
        have h : U.Reachable (flip (flip x a) b) r7 := by rw [← hU₂]; exact hr7_spec.2
        rw [hEq] at h; exact h7in.1 h
      have hr7_ne_xb : r7 ≠ flip x b := fun hEq => by
        have h : U.Reachable (flip (flip x a) b) r7 := by rw [← hU₂]; exact hr7_spec.2
        rw [hEq] at h; exact h7in.2 h
      obtain ⟨T₃, hconn₃, hwalk₃, hlo₃, hup₃, hv₃⟩ :=
        walk_vertical_edge_in_component T₂ hconn₂ (w := flip (flip x a) b) hr7_spec.1 hr7_spec.2.symm
      refine ⟨T₃, hconn₃, hwalk₃, hlo₃.trans hlo_eq₂, hup₃.trans hU₂, ?_, ?_, fun _ _ => ?_⟩
      · rw [hv₃, Finset.mem_insert, Finset.mem_erase]; exact Or.inr ⟨hr7_ne_x.symm, hx_v2⟩
      · rw [hv₃, Finset.mem_insert, Finset.mem_erase]; exact Or.inr ⟨hr7_ne_xb.symm, hxb_v2⟩
      · rw [hv₃]; exact Finset.mem_insert_self _ _
  obtain ⟨T_w, hconn_w, hwalk_w, hL_w, hU_w, hx_vw, hxb_vw, h7_vw⟩ := hstep3
  have hwalk_all : SlideReachable T T_w := hwalk₁.trans (hwalk₂.trans hwalk_w)
  -- Step 2: Set up the 3-cube pt = cubePoint (castLower x) a.castSucc b.castSucc (Fin.last m)
  have ha_last : a.castSucc ≠ Fin.last m := Fin.castSucc_ne_last a
  have hb_last : b.castSucc ≠ Fin.last m := Fin.castSucc_ne_last b
  have hab_cast : a.castSucc ≠ b.castSucc := fun hEq => hab (Fin.castSucc_injective m hEq)
  let pt := cubePoint (castLower x) a.castSucc b.castSucc (Fin.last m)
  have hpt0 : pt 0 = castLower x := by simp [pt, cubePoint]
  have hpt1 : pt 1 = castLower (flip x a) := by simp [pt, cubePoint, castLower_flip]
  have hpt2 : pt 2 = castLower (flip x b) := by simp [pt, cubePoint, castLower_flip]
  have hpt3 : pt 3 = castLower (flip (flip x a) b) := by simp [pt, cubePoint, castLower_flip]
  have hpt4 : pt 4 = castUpper x := by simp [pt, cubePoint]
  have hpt5 : pt 5 = castUpper (flip x a) := by
    change flip (flip (castLower x) a.castSucc) (Fin.last m) = castUpper (flip x a)
    rw [← castLower_flip, flip_castLower_last]
  have hpt6 : pt 6 = castUpper (flip x b) := by
    change flip (flip (castLower x) b.castSucc) (Fin.last m) = castUpper (flip x b)
    rw [← castLower_flip, flip_castLower_last]
  have hpt7 : pt 7 = castUpper (flip (flip x a) b) := by
    change flip (flip (flip (castLower x) a.castSucc) b.castSucc) (Fin.last m) =
      castUpper (flip (flip x a) b)
    rw [← castLower_flip, ← castLower_flip, flip_castLower_last]
  -- Delete the 4 edges of exchStart = [(0, 2), (4, 5), (0, 4), (2, 6)]
  let S0 := patchEdgeSet pt exchStart
  have hS0_sub : ∀ e ∈ S0, e ∈ T_w.1.edgeSet := by
    intro e he_mem
    simp only [S0, patchEdgeSet, exchStart, List.map_cons, List.map_nil, List.toFinset_cons,
      List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at he_mem
    rcases he_mem with rfl | rfl | rfl | rfl
    · rw [hpt0, hpt2]; exact (lowerFaceTree_adj T_w hconn_w x (flip x b)).mp (hL_w ▸ hf0)
    · rw [hpt4, hpt5]; change (upperFaceGraph T_w).Adj x (flip x a); rw [hU_w]; exact he1
    · rw [hpt0, hpt4]; exact (mem_vertVerts T_w x).mp hx_vw
    · rw [hpt2, hpt6]; exact (mem_vertVerts T_w (flip x b)).mp hxb_vw
  let F : SimpleGraph (Vertex (m + 1)) := T_w.1.deleteEdges (S0 : Set (Sym2 (Vertex (m + 1))))
  have hFle : F ≤ hypercube (m + 1) := le_trans (SimpleGraph.deleteEdges_le _) T_w.2.1
  have hFcard : Nat.card F.edgeSet + 4 = 2 ^ (m + 1) - 1 := by
    have h1 : Nat.card F.edgeSet + S0.card = 2 ^ (m + 1) - 1 :=
      card_deleteEdges_of_subset T_w S0 hS0_sub
    have h2 : S0.card = 4 := patchEdgeSet_card
      (cubePoint_injective (castLower x) hab_cast ha_last hb_last) (valid_exchStart 0)
    rw [h2] at h1; exact h1
  -- Edge lifting helpers for L' and U'
  have hL'_adj_F : ∀ u v : Vertex m, L'.Adj u v → F.Adj (castLower u) (castLower v) := by
    intro u v huv
    refine ⟨(lowerFaceTree_adj T_w hconn_w u v).mp (hL_w ▸ huv.1), fun hm => ?_⟩
    have heS0 : s(castLower u, castLower v) ∈ S0 := hm.1
    simp only [S0, patchEdgeSet, exchStart, List.map_cons, List.map_nil, List.toFinset_cons,
      List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at heS0
    rcases heS0 with hEq | hEq | hEq | hEq
    · rw [hpt0, hpt2] at hEq
      have hEq' : s(u, v) = s(x, flip x b) := by
        rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [castLower_injective m h1, castLower_injective m h2]
        · rw [castLower_injective m h1, castLower_injective m h2, Sym2.eq_swap]
      exact huv.2 ⟨hEq', huv.1.ne⟩
    · rw [hpt4, hpt5] at hEq; rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        exact last_notMem_castLower u (h1 ▸ last_mem_castUpper _)
    · rw [hpt0, hpt4] at hEq; rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact last_notMem_castLower v (h2 ▸ last_mem_castUpper x)
      · exact last_notMem_castLower u (h1 ▸ last_mem_castUpper x)
    · rw [hpt2, hpt6] at hEq; rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact last_notMem_castLower v (h2 ▸ last_mem_castUpper _)
      · exact last_notMem_castLower u (h1 ▸ last_mem_castUpper _)
  have hU'_adj_F : ∀ u v : Vertex m, U'.Adj u v → F.Adj (castUpper u) (castUpper v) := by
    intro u v huv
    refine ⟨by change (upperFaceGraph T_w).Adj u v; rw [hU_w]; exact huv.1, fun hm => ?_⟩
    have heS0 : s(castUpper u, castUpper v) ∈ S0 := hm.1
    simp only [S0, patchEdgeSet, exchStart, List.map_cons, List.map_nil, List.toFinset_cons,
      List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at heS0
    rcases heS0 with hEq | hEq | hEq | hEq
    · rw [hpt0, hpt2] at hEq; rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        exact last_notMem_castLower _ (h1 ▸ last_mem_castUpper u)
    · rw [hpt4, hpt5] at hEq
      have hEq' : s(u, v) = s(x, flip x a) := by
        rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [castUpper_injective m h1, castUpper_injective m h2]
        · rw [castUpper_injective m h1, castUpper_injective m h2, Sym2.eq_swap]
      exact huv.2 ⟨hEq', huv.1.ne⟩
    · rw [hpt0, hpt4] at hEq; rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact last_notMem_castLower x (h1 ▸ last_mem_castUpper u)
      · exact last_notMem_castLower x (h2 ▸ last_mem_castUpper v)
    · rw [hpt2, hpt6] at hEq; rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact last_notMem_castLower _ (h1 ▸ last_mem_castUpper u)
      · exact last_notMem_castLower _ (h2 ▸ last_mem_castUpper v)
  -- Helper: U.Reachable u x ↔ U'.Reachable u x ∨ U'.Reachable u (flip x a)
  have hU_reach_split : ∀ u : Vertex m, U.Reachable u x →
      U'.Reachable u x ∨ U'.Reachable u (flip x a) := by
    intro u ⟨p⟩
    have haux : ∀ {y z : Vertex m} (pw : U.Walk y z),
        U'.Reachable y z ∨ U'.Reachable y x ∨ U'.Reachable y (flip x a) := by
      intro y z pw
      induction pw with
      | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
      | @cons y' z' w hyz pw' ih =>
        by_cases hE : s(y', z') = s(x, flip x a)
        · rcases Sym2.eq_iff.mp hE with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Or.inr (Or.inl (SimpleGraph.Reachable.refl _))
          · exact Or.inr (Or.inr (SimpleGraph.Reachable.refl _))
        · have hyz' : U'.Adj y' z' := ⟨hyz, fun h => hE h.1⟩
          rcases ih with hi | hi | hi
          · exact Or.inl (hyz'.reachable.trans hi)
          · exact Or.inr (Or.inl (hyz'.reachable.trans hi))
          · exact Or.inr (Or.inr (hyz'.reachable.trans hi))
    rcases haux p with h | h | h
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr h
  have hxa_not_x : ¬ U'.Reachable (flip x a) x := by
    intro ⟨p⟩
    have hpT : (T.1.deleteEdges {s(castUpper x, castUpper (flip x a))}).Walk
        (castUpper (flip x a)) (castUpper x) :=
      p.map (⟨castUpper, fun {u v} huv => ⟨huv.1, fun hm => by
        apply huv.2
        have hEq' : s(u, v) = s(x, flip x a) := by
          rcases Sym2.eq_iff.mp hm.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [castUpper_injective m h1, castUpper_injective m h2]
          · rw [castUpper_injective m h1, castUpper_injective m h2, Sym2.eq_swap]
        exact ⟨hEq', huv.1.ne⟩⟩⟩ : U' →g T.1.deleteEdges {s(castUpper x, castUpper (flip x a))})
    exact deleteEdge_not_reachable T.2.2 he1 ⟨hpT.reverse⟩
  -- Define 5-class component map on Q_{m+1}
  let loCls : Vertex m → Fin 5 := fun v => if L'.Reachable v x then 1 else 0
  let upCls : Vertex m → Fin 5 := fun u =>
    if U'.Reachable u x then 3
    else if U'.Reachable u (flip x a) then 2
    else if U'.Reachable u (flip x b) then 4
    else loCls (upperRoot T_w hconn_w u)
  let comp : Vertex (m + 1) → Fin 5 := fun w =>
    if Fin.last m ∉ w then loCls (projLower w) else upCls (projLower w)
  let c7 : Fin 5 := comp (pt 7)
  have hp_up : ∀ u : Vertex m, projLower (castUpper u) = u := fun u => by
    ext i; simp [projLower, castUpper, castLower, castSuccEmb]
  -- Verify c7 ≠ 1!
  have hL'_sep : ¬ L'.Reachable (flip x b) x := fun h =>
    deleteEdge_not_reachable L.2.2 hf0 h.symm
  have hc7_ne_1 : c7 ≠ 1 := by
    dsimp only [c7]
    rw [hpt7]
    simp only [comp, last_mem_castUpper, not_true_eq_false, ↓reduceIte, hp_up, upCls]
    split_ifs with h1 h2 h3
    · decide
    · decide
    · decide
    · have hnotK : ¬ U.Reachable (flip (flip x a) b) x := fun h =>
        (hU_reach_split _ h).elim h1 h2
      have hnotP : ¬ U.Reachable (flip (flip x a) b) (flip x b) := by
        intro hreach
        obtain ⟨p⟩ := hreach
        refine h3 ⟨p.transfer U' fun e he_mem => ?_⟩
        rw [SimpleGraph.edgeSet_deleteEdges]
        refine ⟨p.edges_subset_edgeSet he_mem, fun hm => ?_⟩
        have hEq : e = s(x, flip x a) := Set.mem_singleton_iff.mp hm
        have hmem_x : x ∈ p.support :=
          SimpleGraph.Walk.fst_mem_support_of_mem_edges p (hEq ▸ he_mem)
        exact hnotK ⟨p.takeUntil x hmem_x⟩
      have h7v := h7_vw hnotK hnotP
      have hroot7 : upperRoot T_w hconn_w (flip (flip x a) b) = flip (flip x a) b :=
        (upperRoot_unique T_w hconn_w h7v (SimpleGraph.Reachable.refl _)).symm
      rw [hroot7]
      have hnotx : ¬ L'.Reachable (flip (flip x a) b) x := fun h =>
        hL'_sep (hcut2.symm.trans h)
      simp only [loCls, hnotx, ↓reduceIte]; decide
  -- Verify hclasses : ∀ p, comp (pt p) = exchCls c7 p
  have hclasses : ∀ p : Fin 8, comp (pt p) = exchCls c7 p := by
    intro p
    fin_cases p
    · change comp (pt 0) = exchCls c7 0
      simp only [hpt0, comp, last_notMem_castLower, ↓reduceIte, projLower_castLower,
        loCls, SimpleGraph.Reachable.refl]; rfl
    · change comp (pt 1) = exchCls c7 1
      have hnot : ¬ L'.Reachable (flip x a) x := fun h => hL'_sep (hcut1.symm.trans h)
      simp only [hpt1, comp, last_notMem_castLower, ↓reduceIte, projLower_castLower,
        loCls, hnot]; rfl
    · change comp (pt 2) = exchCls c7 2
      simp only [hpt2, comp, last_notMem_castLower, ↓reduceIte, projLower_castLower,
        loCls, hL'_sep]; rfl
    · change comp (pt 3) = exchCls c7 3
      have hnot : ¬ L'.Reachable (flip (flip x a) b) x := fun h => hL'_sep (hcut2.symm.trans h)
      simp only [hpt3, comp, last_notMem_castLower, ↓reduceIte, projLower_castLower,
        loCls, hnot]; rfl
    · change comp (pt 4) = exchCls c7 4
      simp only [hpt4, comp, last_mem_castUpper, not_true_eq_false, ↓reduceIte, hp_up,
        upCls, SimpleGraph.Reachable.refl]; rfl
    · change comp (pt 5) = exchCls c7 5
      simp only [hpt5, comp, last_mem_castUpper, not_true_eq_false, ↓reduceIte, hp_up,
        upCls, hxa_not_x, SimpleGraph.Reachable.refl]; rfl
    · change comp (pt 6) = exchCls c7 6
      have hn1 : ¬ U'.Reachable (flip x b) x := fun h =>
        hsplit (h.symm.mono (SimpleGraph.deleteEdges_le _))
      have hn2 : ¬ U'.Reachable (flip x b) (flip x a) := fun h =>
        hsplit (he1.reachable.trans (h.symm.mono (SimpleGraph.deleteEdges_le _)))
      simp only [hpt6, comp, last_mem_castUpper, not_true_eq_false, ↓reduceIte, hp_up,
        upCls, hn1, hn2, SimpleGraph.Reachable.refl]; rfl
    · change comp (pt 7) = c7; rfl
  -- Helper: outside K and P, u reaches castLower (upperRoot T_w hconn_w u) in F
  have hother_vert_in_F : ∀ u : Vertex m,
      ¬ U'.Reachable u x → ¬ U'.Reachable u (flip x a) → ¬ U'.Reachable u (flip x b) →
      F.Reachable (castUpper u) (castLower (upperRoot T_w hconn_w u)) := by
    intro u h1 h2 h3
    let r := upperRoot T_w hconn_w u
    have hr := upperRoot_spec T_w hconn_w u
    have hUr : U.Reachable u r := by rw [← hU_w]; exact hr.2
    have hUr' : U'.Reachable u r := by
      obtain ⟨p⟩ := hUr
      refine ⟨p.transfer U' fun e he_mem => ?_⟩
      rw [SimpleGraph.edgeSet_deleteEdges]
      refine ⟨p.edges_subset_edgeSet he_mem, fun hm => ?_⟩
      have hEq : e = s(x, flip x a) := Set.mem_singleton_iff.mp hm
      have hmem_x : x ∈ p.support :=
        SimpleGraph.Walk.fst_mem_support_of_mem_edges p (hEq ▸ he_mem)
      exact (hU_reach_split u ⟨p.takeUntil x hmem_x⟩).elim h1 h2
    have hF_up : F.Reachable (castUpper u) (castUpper r) := by
      obtain ⟨p⟩ := hUr'
      exact ⟨p.map ⟨castUpper, fun hab => hU'_adj_F _ _ hab⟩⟩
    have hr_adj_F : F.Adj (castUpper r) (castLower r) := by
      refine ⟨((mem_vertVerts T_w r).mp hr.1).symm, fun hm => ?_⟩
      have heS0 : s(castUpper r, castLower r) ∈ S0 := hm.1
      simp only [S0, patchEdgeSet, exchStart, List.map_cons, List.map_nil, List.toFinset_cons,
        List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at heS0
      have hver_eq : ∀ z : Vertex m,
          s(castUpper r, castLower r) = s(castLower z, castUpper z) → r = z := by
        intro z hEq
        rcases Sym2.eq_iff.mp hEq with ⟨ha, _⟩ | ⟨_, hb⟩
        · exact (last_notMem_castLower z (ha ▸ last_mem_castUpper r)).elim
        · exact castLower_injective m hb
      rcases heS0 with hEq | hEq | hEq | hEq
      · rw [hpt0, hpt2] at hEq; rcases Sym2.eq_iff.mp hEq with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
          exact last_notMem_castLower _ (ha ▸ last_mem_castUpper r)
      · rw [hpt4, hpt5] at hEq; rcases Sym2.eq_iff.mp hEq with ⟨_, hb⟩ | ⟨_, hb⟩ <;>
          exact last_notMem_castLower r (hb ▸ last_mem_castUpper _)
      · rw [hpt0, hpt4] at hEq; exact h1 (hver_eq x hEq ▸ hUr')
      · rw [hpt2, hpt6] at hEq; exact h3 (hver_eq (flip x b) hEq ▸ hUr')
    exact hF_up.trans hr_adj_F.reachable
  -- Verify hrespect : ∀ u v, F.Adj u v → comp u = comp v
  have hrespect : ∀ u v : Vertex (m + 1), F.Adj u v → comp u = comp v := by
    intro u v huv
    have huvT : T_w.1.Adj u v := huv.1
    have huvS0 : s(u, v) ∉ S0 := fun hm => huv.2 ⟨hm, huvT.ne⟩
    by_cases hu : Fin.last m ∈ u <;> by_cases hv : Fin.last m ∈ v
    · -- Both upper
      let u' := projLower u; let v' := projLower v
      have hadjU : U.Adj u' v' := by
        rw [← hU_w]; show T_w.1.Adj (castUpper u') (castUpper v')
        rw [castUpper_projLower hu, castUpper_projLower hv]; exact huvT
      have hadjU' : U'.Adj u' v' := by
        refine ⟨hadjU, fun hm => huvS0 ?_⟩
        have hEq : s(u', v') = s(x, flip x a) := hm.1
        simp only [S0, patchEdgeSet, exchStart, List.map_cons, List.map_nil, List.toFinset_cons,
          List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
        right; left; rw [hpt4, hpt5]
        rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← castUpper_projLower hu, ← castUpper_projLower hv]
          change s(castUpper u', castUpper v') = s(castUpper x, castUpper (flip x a))
          rw [h1, h2]
        · rw [← castUpper_projLower hu, ← castUpper_projLower hv]
          change s(castUpper u', castUpper v') = s(castUpper x, castUpper (flip x a))
          rw [h1, h2, Sym2.eq_swap]
      have hroot_eq : upperRoot T_w hconn_w u' = upperRoot T_w hconn_w v' :=
        (upperRoot_eq_iff T_w hconn_w u' v').mpr (by rw [hU_w]; exact hadjU.reachable)
      have hr_iff : ∀ z : Vertex m, U'.Reachable u' z ↔ U'.Reachable v' z := fun z =>
        ⟨fun h => hadjU'.symm.reachable.trans h, fun h => hadjU'.reachable.trans h⟩
      simp only [comp, hu, hv, not_true_eq_false, ↓reduceIte]
      change upCls u' = upCls v'
      simp only [upCls, hr_iff, hroot_eq]
    · -- Vertical edge: u upper, v lower
      have hdir : v = flip u (Fin.last m) := by
        obtain ⟨k, hk⟩ := T_w.2.1 huvT
        cases k using Fin.lastCases with
        | last => exact hk.symm
        | cast j =>
          exfalso
          have : Fin.last m ∈ v := by
            rw [← hk, mem_flip_of_ne u (Fin.castSucc_ne_last j).symm]; exact hu
          exact hv this
      let u' := projLower u
      have h1 : castUpper u' = u := castUpper_projLower hu
      have h2 : castLower u' = v := by rw [← flip_castUpper_last, h1, hdir]
      have hv_mem : u' ∈ vertVerts T_w := by rw [mem_vertVerts, h1, h2]; exact huvT.symm
      have hroot_u' : upperRoot T_w hconn_w u' = u' :=
        (upperRoot_unique T_w hconn_w hv_mem (SimpleGraph.Reachable.refl u')).symm
      have hu'_ne_x : u' ≠ x := fun hEq => huvS0 (by
        simp only [S0, patchEdgeSet, exchStart, List.map_cons, List.map_nil, List.toFinset_cons,
          List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
        right; right; left; rw [hpt0, hpt4, ← hEq, h1, h2, Sym2.eq_swap])
      have hu'_ne_b : u' ≠ flip x b := fun hEq => huvS0 (by
        simp only [S0, patchEdgeSet, exchStart, List.map_cons, List.map_nil, List.toFinset_cons,
          List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
        right; right; right; rw [hpt2, hpt6, ← hEq, h1, h2, Sym2.eq_swap])
      have hnot1 : ¬ U'.Reachable u' x := fun h => by
        have hr1 : u' = upperRoot T_w hconn_w x := upperRoot_unique T_w hconn_w hv_mem
          (show (upperFaceGraph T_w).Reachable x u' by
            rw [hU_w]; exact h.symm.mono (SimpleGraph.deleteEdges_le _))
        have hr2 : x = upperRoot T_w hconn_w x :=
          upperRoot_unique T_w hconn_w hx_vw (SimpleGraph.Reachable.refl x)
        exact hu'_ne_x (hr1.trans hr2.symm)
      have hnot2 : ¬ U'.Reachable u' (flip x a) := fun h => by
        have hr1 : u' = upperRoot T_w hconn_w x := upperRoot_unique T_w hconn_w hv_mem
          (show (upperFaceGraph T_w).Reachable x u' by
            rw [hU_w]; exact he1.reachable.trans (h.symm.mono (SimpleGraph.deleteEdges_le _)))
        have hr2 : x = upperRoot T_w hconn_w x :=
          upperRoot_unique T_w hconn_w hx_vw (SimpleGraph.Reachable.refl x)
        exact hu'_ne_x (hr1.trans hr2.symm)
      have hnot3 : ¬ U'.Reachable u' (flip x b) := fun h => by
        have hr1 : u' = upperRoot T_w hconn_w (flip x b) := upperRoot_unique T_w hconn_w hv_mem
          (show (upperFaceGraph T_w).Reachable (flip x b) u' by
            rw [hU_w]; exact h.symm.mono (SimpleGraph.deleteEdges_le _))
        have hr2 : flip x b = upperRoot T_w hconn_w (flip x b) :=
          upperRoot_unique T_w hconn_w hxb_vw (SimpleGraph.Reachable.refl _)
        exact hu'_ne_b (hr1.trans hr2.symm)
      have hpv : projLower v = u' := by rw [← h2, projLower_castLower]
      simp only [comp, hu, hv, not_true_eq_false, not_false_eq_true, ↓reduceIte]
      change upCls u' = loCls (projLower v)
      simp only [upCls, hnot1, hnot2, hnot3, ↓reduceIte, hroot_u', hpv]
    · -- Vertical edge: u lower, v upper
      have hdir : u = flip v (Fin.last m) := by
        obtain ⟨k, hk⟩ := T_w.2.1 huvT.symm
        cases k using Fin.lastCases with
        | last => exact hk.symm
        | cast j =>
          exfalso
          have : Fin.last m ∈ u := by
            rw [← hk, mem_flip_of_ne v (Fin.castSucc_ne_last j).symm]; exact hv
          exact hu this
      let v' := projLower v
      have h1 : castUpper v' = v := castUpper_projLower hv
      have h2 : castLower v' = u := by rw [← flip_castUpper_last, h1, hdir]
      have hv_mem : v' ∈ vertVerts T_w := by rw [mem_vertVerts, h1, h2]; exact huvT
      have hroot_v' : upperRoot T_w hconn_w v' = v' :=
        (upperRoot_unique T_w hconn_w hv_mem (SimpleGraph.Reachable.refl v')).symm
      have hv'_ne_x : v' ≠ x := fun hEq => huvS0 (by
        simp only [S0, patchEdgeSet, exchStart, List.map_cons, List.map_nil, List.toFinset_cons,
          List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
        right; right; left; rw [hpt0, hpt4, ← hEq, h1, h2])
      have hv'_ne_b : v' ≠ flip x b := fun hEq => huvS0 (by
        simp only [S0, patchEdgeSet, exchStart, List.map_cons, List.map_nil, List.toFinset_cons,
          List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
        right; right; right; rw [hpt2, hpt6, ← hEq, h1, h2])
      have hnot1 : ¬ U'.Reachable v' x := fun h => by
        have hr1 : v' = upperRoot T_w hconn_w x := upperRoot_unique T_w hconn_w hv_mem
          (show (upperFaceGraph T_w).Reachable x v' by
            rw [hU_w]; exact h.symm.mono (SimpleGraph.deleteEdges_le _))
        have hr2 : x = upperRoot T_w hconn_w x :=
          upperRoot_unique T_w hconn_w hx_vw (SimpleGraph.Reachable.refl x)
        exact hv'_ne_x (hr1.trans hr2.symm)
      have hnot2 : ¬ U'.Reachable v' (flip x a) := fun h => by
        have hr1 : v' = upperRoot T_w hconn_w x := upperRoot_unique T_w hconn_w hv_mem
          (show (upperFaceGraph T_w).Reachable x v' by
            rw [hU_w]; exact he1.reachable.trans (h.symm.mono (SimpleGraph.deleteEdges_le _)))
        have hr2 : x = upperRoot T_w hconn_w x :=
          upperRoot_unique T_w hconn_w hx_vw (SimpleGraph.Reachable.refl x)
        exact hv'_ne_x (hr1.trans hr2.symm)
      have hnot3 : ¬ U'.Reachable v' (flip x b) := fun h => by
        have hr1 : v' = upperRoot T_w hconn_w (flip x b) := upperRoot_unique T_w hconn_w hv_mem
          (show (upperFaceGraph T_w).Reachable (flip x b) v' by
            rw [hU_w]; exact h.symm.mono (SimpleGraph.deleteEdges_le _))
        have hr2 : flip x b = upperRoot T_w hconn_w (flip x b) :=
          upperRoot_unique T_w hconn_w hxb_vw (SimpleGraph.Reachable.refl _)
        exact hv'_ne_b (hr1.trans hr2.symm)
      have hpu : projLower u = v' := by rw [← h2, projLower_castLower]
      simp only [comp, hu, hv, not_true_eq_false, not_false_eq_true, ↓reduceIte]
      change loCls (projLower u) = upCls v'
      simp only [upCls, hnot1, hnot2, hnot3, ↓reduceIte, hroot_v', hpu]
    · -- Both lower
      let u' := projLower u; let v' := projLower v
      have hadjL : L.1.Adj u' v' := by
        rw [← hL_w, lowerFaceTree_adj, castLower_projLower hu, castLower_projLower hv]; exact huvT
      have hadjL' : L'.Adj u' v' := by
        refine ⟨hadjL, fun hm => huvS0 ?_⟩
        simp only [S0, patchEdgeSet, exchStart, List.map_cons, List.map_nil, List.toFinset_cons,
          List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
        left; rw [hpt0, hpt2]
        rcases Sym2.eq_iff.mp hm.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← castLower_projLower hu, ← castLower_projLower hv]
          change s(castLower u', castLower v') = s(castLower x, castLower (flip x b))
          rw [h1, h2]
        · rw [← castLower_projLower hu, ← castLower_projLower hv]
          change s(castLower u', castLower v') = s(castLower x, castLower (flip x b))
          rw [h1, h2, Sym2.eq_swap]
      simp only [comp, hu, hv, not_false_eq_true, ↓reduceIte]
      change loCls u' = loCls v'
      simp only [loCls]
      have hiff : L'.Reachable u' x ↔ L'.Reachable v' x :=
        ⟨fun h => hadjL'.symm.reachable.trans h, fun h => hadjL'.reachable.trans h⟩
      simp only [hiff]
  -- Verify hinside : ∀ u v, comp u = comp v → F.Reachable u v
  let rep : Fin 5 → Vertex (m + 1) := ![pt 2, pt 0, pt 5, pt 4, pt 6]
  have hto_rep : ∀ w : Vertex (m + 1), F.Reachable w (rep (comp w)) := by
    intro w
    have hlo_to_rep : ∀ v : Vertex m, F.Reachable (castLower v) (rep (loCls v)) := by
      intro v
      have hlift : ∀ {p q : Vertex m}, L'.Reachable p q →
          F.Reachable (castLower p) (castLower q) := fun ⟨pw⟩ =>
        ⟨pw.map ⟨castLower, fun h => hL'_adj_F _ _ h⟩⟩
      by_cases hvx : L'.Reachable v x
      · simp only [loCls, hvx, ↓reduceIte]
        change F.Reachable (castLower v) (pt 0); rw [hpt0]; exact hlift hvx
      · simp only [loCls, hvx, ↓reduceIte]
        change F.Reachable (castLower v) (pt 2); rw [hpt2]
        rcases deleteEdge_reachable_or L.2.2 hf0 v with h1 | h2
        · exact (hvx h1).elim
        · exact hlift h2
    by_cases hw : Fin.last m ∈ w
    · let u := projLower w
      have hcu : castUpper u = w := castUpper_projLower hw
      have hliftU : ∀ {p q : Vertex m}, U'.Reachable p q →
          F.Reachable (castUpper p) (castUpper q) := fun ⟨pw⟩ =>
        ⟨pw.map ⟨castUpper, fun h => hU'_adj_F _ _ h⟩⟩
      simp only [comp, hw, not_true_eq_false, ↓reduceIte]
      change F.Reachable w (rep (upCls u))
      by_cases h1 : U'.Reachable u x
      · simp only [upCls, h1, ↓reduceIte]; change F.Reachable w (pt 4); rw [← hcu, hpt4]; exact hliftU h1
      · by_cases h2 : U'.Reachable u (flip x a)
        · simp only [upCls, h1, h2, ↓reduceIte]; change F.Reachable w (pt 5); rw [← hcu, hpt5]; exact hliftU h2
        · by_cases h3 : U'.Reachable u (flip x b)
          · simp only [upCls, h1, h2, h3, ↓reduceIte]; change F.Reachable w (pt 6); rw [← hcu, hpt6]; exact hliftU h3
          · simp only [upCls, h1, h2, h3, ↓reduceIte]
            rw [← hcu]
            exact (hother_vert_in_F u h1 h2 h3).trans (hlo_to_rep (upperRoot T_w hconn_w u))
    · simp only [comp, hw, not_false_eq_true, ↓reduceIte]
      have hlo := hlo_to_rep (projLower w)
      rwa [castLower_projLower hw] at hlo
  have hinside : ∀ u v : Vertex (m + 1), comp u = comp v → F.Reachable u v := fun u v hEq =>
    (hto_rep u).trans (hEq ▸ (hto_rep v).symm)
  -- Identify T_w with quotientTree ... exchStart and invoke quotient_exchange_universal!
  let T_start := quotientTree F hFle hFcard comp hinside hrespect (castLower x)
    hab_cast ha_last hb_last (exchCls c7) hclasses exchStart (valid_exchStart c7)
  have hTw_eq : T_w = T_start := by
    apply SpanningTree.ext_edgeSet
    change T_w.1.edgeSet = (patchGraph F pt exchStart).edgeSet
    rw [patchGraph_edgeSet hclasses (valid_exchStart c7).cross]
    ext e
    simp only [F, SimpleGraph.edgeSet_deleteEdges, Set.mem_union, Set.mem_sdiff, Finset.mem_coe]
    exact ⟨fun hew => by by_cases hS : e ∈ S0; exact Or.inr hS; exact Or.inl ⟨hew, hS⟩,
      fun h => h.elim (fun h1 => h1.1) (fun h2 => hS0_sub e h2)⟩
  obtain ⟨E_end, h_end, hslide_q, h01_in, hlo_only⟩ :=
    quotient_exchange_universal F hFle hFcard comp hinside hrespect (castLower x)
      hab_cast ha_last hb_last c7 hc7_ne_1 hclasses
  let T_end := quotientTree F hFle hFcard comp hinside hrespect (castLower x)
    hab_cast ha_last hb_last (exchCls c7) hclasses E_end h_end
  have hreach_end : SlideReachable T T_end := hwalk_all.trans (hTw_eq ▸ hslide_q)
  -- Characterize lower edges of T_end: exactly (L \ {s(x, flip x b)}) ∪ {s(x, flip x a)}
  have hEnd_edges : T_end.1.edgeSet =
      (T_w.1.edgeSet \ (S0 : Set (Sym2 (Vertex (m + 1))))) ∪
      (patchEdgeSet pt E_end : Set (Sym2 (Vertex (m + 1)))) := by
    change (patchGraph F pt E_end).edgeSet = _
    rw [patchGraph_edgeSet hclasses h_end.cross]
    simp [F, SimpleGraph.edgeSet_deleteEdges]
  have hpt_last : ∀ p : Fin 8, Fin.last m ∈ pt p ↔ 4 ≤ p.1 := by
    intro p
    fin_cases p
    · simp [hpt0, last_notMem_castLower]
    · simp [hpt1, last_notMem_castLower]
    · simp [hpt2, last_notMem_castLower]
    · simp [hpt3, last_notMem_castLower]
    · simp [hpt4, last_mem_castUpper]
    · simp [hpt5, last_mem_castUpper]
    · simp [hpt6, last_mem_castUpper]
    · simp [hpt7, last_mem_castUpper]
  have hlo_end_iff : ∀ u v : Vertex m, T_end.1.Adj (castLower u) (castLower v) ↔
      (L.1.Adj u v ∧ s(u, v) ≠ s(x, flip x b)) ∨ s(u, v) = s(x, flip x a) := by
    intro u v
    have h := Set.ext_iff.mp hEnd_edges s(castLower u, castLower v)
    simp only [SimpleGraph.mem_edgeSet, Set.mem_union, Set.mem_sdiff, Finset.mem_coe] at h
    rw [h]
    have hcast : ∀ p q : Vertex m,
        s(castLower u, castLower v) = s(castLower p, castLower q) ↔ s(u, v) = s(p, q) := by
      intro p q; simp only [Sym2.eq_iff]; constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl ⟨castLower_injective m h1, castLower_injective m h2⟩
        · exact Or.inr ⟨castLower_injective m h1, castLower_injective m h2⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩]
    have hno_up : ∀ p q : Vertex (m + 1), Fin.last m ∈ q →
        s(castLower u, castLower v) ≠ s(p, q) := by
      intro p q hq hEq; rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact last_notMem_castLower v (h2 ▸ hq)
      · exact last_notMem_castLower u (h1 ▸ hq)
    have h_lo_S0 : s(castLower u, castLower v) ∈ S0 ↔ s(u, v) = s(x, flip x b) := by
      simp only [S0, patchEdgeSet, exchStart, List.map_cons, List.map_nil, List.toFinset_cons,
        List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
      rw [hpt0, hpt2, hpt4, hpt5, hpt6]
      simp only [hcast, hno_up _ _ (last_mem_castUpper _), or_false]
    have h_lo_End : s(castLower u, castLower v) ∈ patchEdgeSet pt E_end ↔
        s(u, v) = s(x, flip x a) := by
      simp only [patchEdgeSet, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨⟨p, q⟩, hpq, hEq⟩
        have hp_lt : p.1 < 4 := by
          by_contra hge
          have hmem : Fin.last m ∈ pt p := (hpt_last p).mpr (Nat.le_of_not_lt hge)
          exact hno_up (pt q) (pt p) hmem (hEq.symm.trans Sym2.eq_swap)
        have hq_lt : q.1 < 4 := by
          by_contra hge
          have hmem : Fin.last m ∈ pt q := (hpt_last q).mpr (Nat.le_of_not_lt hge)
          exact hno_up (pt p) (pt q) hmem hEq.symm
        have hpq01 := hlo_only (p, q) hpq hp_lt hq_lt
        rcases Prod.mk.inj hpq01 with ⟨rfl, rfl⟩
        rw [hpt0, hpt1] at hEq
        exact (hcast x (flip x a)).mp hEq.symm
      · intro hEq
        refine ⟨(0, 1), h01_in, ?_⟩
        rw [hpt0, hpt1]; exact ((hcast x (flip x a)).mpr hEq).symm
    have hTw_lo : T_w.1.Adj (castLower u) (castLower v) ↔ L.1.Adj u v := by
      rw [← hL_w, lowerFaceTree_adj]
    rw [h_lo_S0, h_lo_End, hTw_lo]
  -- Prove lower face of T_end is connected!
  have hconn_end : (faceGraph T_end.1 (Fin.last m)).Connected := by
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
      ⟨⟨castLower x, last_notMem_castLower x⟩, fun ⟨w, hw⟩ => ?_⟩
    have hlift_L' : ∀ {p q : Vertex m}, L'.Reachable p q →
        (faceGraph T_end.1 (Fin.last m)).Reachable
          ⟨castLower p, last_notMem_castLower p⟩ ⟨castLower q, last_notMem_castLower q⟩ := by
      intro p q ⟨pw⟩
      let fL : L' →g faceGraph T_end.1 (Fin.last m) :=
        ⟨fun z => ⟨castLower z, last_notMem_castLower z⟩, fun {y z} hyz =>
          (hlo_end_iff y z).mpr (Or.inl ⟨hyz.1, fun hEq => hyz.2 ⟨hEq, hyz.1.ne⟩⟩)⟩
      exact ⟨pw.map fL⟩
    have hxa_adj : (faceGraph T_end.1 (Fin.last m)).Adj
        ⟨castLower x, last_notMem_castLower x⟩
        ⟨castLower (flip x a), last_notMem_castLower (flip x a)⟩ :=
      (hlo_end_iff x (flip x a)).mpr (Or.inr rfl)
    have hEq_w : (⟨castLower (projLower w), last_notMem_castLower (projLower w)⟩ :
        { z : Vertex (m + 1) // Fin.last m ∉ z }) = ⟨w, hw⟩ := Subtype.ext (castLower_projLower hw)
    rw [← hEq_w]
    rcases deleteEdge_reachable_or L.2.2 hf0 (projLower w) with h1 | h2
    · exact (hlift_L' h1).symm
    · exact hxa_adj.reachable.trans (hlift_L' (hcut1.trans h2.symm))
  -- Compute signature of lowerFaceTree T_end hconn_end
  have h_not_new : ¬ L.1.Adj x (flip x a) := by
    intro hadj
    have hL'adj : L'.Adj x (flip x a) := by
      refine ⟨hadj, fun hm => ?_⟩
      have hEq : s(x, flip x a) = s(x, flip x b) := hm.1
      rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hab (flip_eq_iff_dir_eq h2)
      · exact flip_ne x b h1.symm
    exact hL'_sep (hcut1.symm.trans hL'adj.symm.reachable)
  have h_edgeSet : (lowerFaceTree T_end hconn_end).1.edgeSet =
      (L.1.edgeSet \ {s(x, flip x b)}) ∪ {s(x, flip x a)} := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
      rw [lowerFaceTree_adj]
      exact hlo_end_iff u v
  obtain ⟨hsa, hsb, hsother⟩ := signature_replace_edge L (lowerFaceTree T_end hconn_end)
    hab hf0 h_not_new h_edgeSet
  exact ⟨T_end, hconn_end, hreach_end, hsa, hsb, hsother⟩

/-! ### Section 4: Instant Corollary for Irreducible Lower Face (`exchange_of_split_b_neighbor`) -/

/-- For ANY lower-connected tree `T` whose lower signature `L` is irreducible (with `E(L)`
connected), any upper `a`-edge `(x, flip x a)` whose endpoint `x` is separated from `flip x b`
in `upperFaceGraph T` triggers an immediate `(b -> a)` lower-face signature exchange! -/
theorem exchange_of_split_b_neighbor {m : ℕ} (T : SpanningTree (m + 1))
    (hconn : (faceGraph T.1 (Fin.last m)).Connected)
    (hirr : IsIrreducible (signature (lowerFaceTree T hconn)))
    (hLconn : EdgeSlideGraphConnected (signature (lowerFaceTree T hconn)))
    (x : Vertex m) {a b : Fin m} (hab : a ≠ b)
    (he1 : (upperFaceGraph T).Adj x (flip x a))
    (hsplit : ¬ (upperFaceGraph T).Reachable x (flip x b)) :
    ∃ (T' : SpanningTree (m + 1)) (hconn' : (faceGraph T'.1 (Fin.last m)).Connected),
      SlideReachable T T' ∧
      signature (lowerFaceTree T' hconn') a = signature (lowerFaceTree T hconn) a + 1 ∧
      signature (lowerFaceTree T' hconn') b + 1 = signature (lowerFaceTree T hconn) b ∧
      (∀ j : Fin m, j ≠ a → j ≠ b →
        signature (lowerFaceTree T' hconn') j = signature (lowerFaceTree T hconn) j) := by
  classical
  -- Prescribe upright f₀ of signature L with f₀ {a, b} = b, then shift by xorTree (flip x b)!
  let Wab : Vertex m := {a, b}
  have hWab : Wab.Nonempty := ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
  have hbWab : b ∈ Wab := Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  obtain ⟨f₀, hf₀_sig, hf₀_val⟩ := prescribe_one_of_irreducible hirr Wab hWab b hbWab
  let y := flip x b
  let Lstar : SpanningTree m := xorTree y (uprightTree f₀)
  have hLstar_sig : signature Lstar = signature (lowerFaceTree T hconn) := by
    rw [xorTree_signature, hf₀_sig]
  have hLreach : SlideReachable (lowerFaceTree T hconn) Lstar :=
    hLconn (lowerFaceTree T hconn) Lstar rfl hLstar_sig
  let T₁ := replaceLowerTree T hconn Lstar
  have hconn₁ : (faceGraph T₁.1 (Fin.last m)).Connected :=
    replaceLowerTree_lower_connected T hconn Lstar
  have hslide₁ : SlideReachable T T₁ := slideReachable_replaceLowerTree T hconn hLreach
  have hlo₁ : lowerFaceTree T₁ hconn₁ = Lstar := replaceLowerTree_lowerFaceTree T hconn Lstar
  have hup₁ : upperFaceGraph T₁ = upperFaceGraph T := replaceLowerTree_upperFaceGraph T hconn Lstar
  -- Check the 3 edges of Lstar: (x, flip x b), (flip x b, flip (flip x a) b), (flip (flip x a) b, flip x a)!
  have hsym_x : symmDiff x y = {b} := by
    dsimp only [y, flip]; exact symmDiff_symmDiff_cancel_left x {b}
  have hsym_xb : symmDiff (flip x b) y = ∅ := symmDiff_self y
  have hsym_xab : symmDiff (flip (flip x a) b) y = {a} := by
    dsimp only [y]
    ext i; simp only [flip, Finset.mem_symmDiff, Finset.mem_singleton]
    by_cases hia : i = a <;> by_cases hib : i = b <;> by_cases hix : i ∈ x <;>
      simp_all [hab.symm]
  have hsym_xa : symmDiff (flip x a) y = Wab := by
    dsimp only [y, Wab]
    ext i; simp only [flip, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
    by_cases hia : i = a <;> by_cases hib : i = b <;> by_cases hix : i ∈ x <;>
      simp_all [hab.symm]
  have hf0_Lstar : Lstar.1.Adj x (flip x b) := by
    rw [xorTree_adj_iff, hsym_x, hsym_xb]
    have hsb : f₀.1 ⟨{b}, Finset.singleton_nonempty b⟩ = b :=
      Finset.mem_singleton.mp (f₀.2 ⟨{b}, Finset.singleton_nonempty b⟩)
    have hadj := uprightGraph_adj_erase f₀ (Finset.singleton_nonempty b)
    rwa [hsb, Finset.erase_singleton] at hadj
  have h_xb_xab : Lstar.1.Adj (flip x b) (flip (flip x a) b) := by
    rw [xorTree_adj_iff, hsym_xb, hsym_xab]
    have hsa : f₀.1 ⟨{a}, Finset.singleton_nonempty a⟩ = a :=
      Finset.mem_singleton.mp (f₀.2 ⟨{a}, Finset.singleton_nonempty a⟩)
    have hadj := uprightGraph_adj_erase f₀ (Finset.singleton_nonempty a)
    rw [hsa, Finset.erase_singleton] at hadj
    exact hadj.symm
  have h_xab_xa : Lstar.1.Adj (flip (flip x a) b) (flip x a) := by
    rw [xorTree_adj_iff, hsym_xab, hsym_xa]
    have hadj := uprightGraph_adj_erase f₀ hWab
    rw [hf₀_val] at hadj
    have her : Wab.erase b = {a} := by
      ext i; simp only [Wab, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl⟩; exact rfl; exact (hne rfl).elim
      · rintro rfl; exact ⟨hab, Or.inl rfl⟩
    rw [her] at hadj
    exact hadj.symm
  -- Neither (flip x b, flip (flip x a) b) nor (flip (flip x a) b, flip x a) equals s(x, flip x b)!
  have hne_x_xab : x ≠ flip (flip x a) b := by
    intro hEq
    have hmem := congrArg (fun s => a ∈ s) hEq
    simp only [mem_flip_of_ne _ hab, mem_flip] at hmem
    by_cases hxa : a ∈ x <;> simp [hxa] at hmem
  have hcut2_Lstar : (Lstar.1.deleteEdges {s(x, flip x b)}).Reachable
      (flip (flip x a) b) (flip x b) := by
    refine SimpleGraph.Adj.reachable ⟨h_xb_xab.symm, fun hm => ?_⟩
    rcases Sym2.eq_iff.mp hm.1 with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hne_x_xab h1.symm
    · exact flip_ne x b h2
  have hcut1_Lstar : (Lstar.1.deleteEdges {s(x, flip x b)}).Reachable
      (flip x a) (flip x b) := by
    have hadj : (Lstar.1.deleteEdges {s(x, flip x b)}).Adj (flip x a) (flip (flip x a) b) := by
      refine ⟨h_xab_xa.symm, fun hm => ?_⟩
      rcases Sym2.eq_iff.mp hm.1 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact flip_ne x a h1
      · exact hne_x_xab h2.symm
    exact hadj.reachable.trans hcut2_Lstar
  obtain ⟨T', hconn', hslide₂, hsa, hsb, hsother⟩ :=
    exchange_of_cut_and_split T₁ hconn₁ x hab
      (hlo₁.symm ▸ hf0_Lstar) (hup₁.symm ▸ he1) (hup₁.symm ▸ hsplit)
      (hlo₁.symm ▸ hcut1_Lstar) (hlo₁.symm ▸ hcut2_Lstar)
  rw [hlo₁, hLstar_sig] at hsa hsb hsother
  exact ⟨T', hconn', hslide₁.trans hslide₂, hsa, hsb, hsother⟩

/-! ### Section 5: 5-class Telescoping Exchange (`exchange_telescope_step`) -/

/-- 5-class 3-slide Telescoping Exchange (`quotient_exchange_telescope`):
replaces lower edge `(x, flip x b)` by `(flip x b, flip (flip x a) b)` and
upper edge `(x, flip x a)` by `(x, flip x b)`! -/
theorem exchange_telescope_step {m : ℕ} (T : SpanningTree (m + 1))
    (hconn : (faceGraph T.1 (Fin.last m)).Connected)
    (x : Vertex m) {a b : Fin m} (hab : a ≠ b)
    (hf0 : (lowerFaceTree T hconn).1.Adj x (flip x b))
    (he1 : (upperFaceGraph T).Adj x (flip x a))
    (hsplit : ¬ (upperFaceGraph T).Reachable x (flip x b))
    (hcut1 : ((lowerFaceTree T hconn).1.deleteEdges {s(x, flip x b)}).Reachable (flip x a) x)
    (hcut2 : ((lowerFaceTree T hconn).1.deleteEdges {s(x, flip x b)}).Reachable
      (flip (flip x a) b) x)
    (h7_not_Ku : ¬ ((upperFaceGraph T).deleteEdges {s(x, flip x a)}).Reachable
      (flip (flip x a) b) x)
    (h7_not_P : ¬ (upperFaceGraph T).Reachable (flip (flip x a) b) (flip x b)) :
    ∃ (T' : SpanningTree (m + 1)) (hconn' : (faceGraph T'.1 (Fin.last m)).Connected),
      SlideReachable T T' ∧
      (lowerFaceTree T' hconn').1 =
        ((lowerFaceTree T hconn).1.deleteEdges {s(x, flip x b)}) ⊔
        SimpleGraph.fromEdgeSet {s(flip x b, flip (flip x a) b)} ∧
      upperFaceGraph T' =
        ((upperFaceGraph T).deleteEdges {s(x, flip x a)}) ⊔
        SimpleGraph.fromEdgeSet {s(x, flip x b)} ∧
      signature (lowerFaceTree T' hconn') a = signature (lowerFaceTree T hconn) a + 1 ∧
      signature (lowerFaceTree T' hconn') b + 1 = signature (lowerFaceTree T hconn) b ∧
      (∀ j : Fin m, j ≠ a → j ≠ b →
        signature (lowerFaceTree T' hconn') j = signature (lowerFaceTree T hconn) j) := by
  classical
  let L := lowerFaceTree T hconn
  let U := upperFaceGraph T
  let L' := L.1.deleteEdges {s(x, flip x b)}
  let U' := U.deleteEdges {s(x, flip x a)}
  -- Step 1: Walk vertical edges of K to flip x a, P to flip x b, and if 7 ∉ K, C(7) to flip (flip x a) b!
  let rK := upperRoot T hconn (flip x a)
  let rP := upperRoot T hconn (flip x b)
  have hsplit_xa : ¬ U.Reachable (flip x a) (flip x b) := fun h =>
    hsplit (he1.reachable.trans h)
  have hrKP : rK ≠ rP := fun hEq => hsplit_xa ((upperRoot_eq_iff T hconn _ _).mp hEq)
  obtain ⟨T₁, hconn₁, hwalk₁, hlo₁, hup₁, hv₁⟩ :=
    walk_vertical_edge_in_component T hconn (upperRoot_spec T hconn (flip x a)).1
      (upperRoot_spec T hconn (flip x a)).2.symm
  have hrP₁ : rP ∈ vertVerts T₁ := by
    rw [hv₁, Finset.mem_insert, Finset.mem_erase]
    exact Or.inr ⟨hrKP.symm, (upperRoot_spec T hconn (flip x b)).1⟩
  obtain ⟨T₂, hconn₂, hwalk₂, hlo₂, hup₂, hv₂⟩ :=
    walk_vertical_edge_in_component T₁ hconn₁ (w := flip x b) hrP₁
      (show (upperFaceGraph T₁).Reachable rP (flip x b) by
        rw [hup₁]; exact (upperRoot_spec T hconn (flip x b)).2.symm)
  have hU₂ : upperFaceGraph T₂ = U := hup₂.trans hup₁
  have hlo_eq₂ : lowerFaceTree T₂ hconn₂ = L := hlo₂.trans hlo₁
  have hxa_v2 : flip x a ∈ vertVerts T₂ := by
    have hxa_rP : flip x a ≠ rP := fun hEq => by
      have h : U.Reachable rP (flip x b) := (upperRoot_spec T hconn (flip x b)).2.symm
      rw [← hEq] at h; exact hsplit_xa h
    rw [hv₂, Finset.mem_insert, Finset.mem_erase, hv₁, Finset.mem_insert]
    exact Or.inr ⟨hxa_rP, Or.inl rfl⟩
  have hxb_v2 : flip x b ∈ vertVerts T₂ := by
    rw [hv₂]; exact Finset.mem_insert_self _ _
  have hstep3 : ∃ (T_w : SpanningTree (m + 1)) (hconn_w : (faceGraph T_w.1 (Fin.last m)).Connected),
      SlideReachable T₂ T_w ∧
      lowerFaceTree T_w hconn_w = L ∧
      upperFaceGraph T_w = U ∧
      flip x a ∈ vertVerts T_w ∧
      flip x b ∈ vertVerts T_w ∧
      (¬ U.Reachable (flip (flip x a) b) (flip x a) → flip (flip x a) b ∈ vertVerts T_w) := by
    by_cases h7K : U.Reachable (flip (flip x a) b) (flip x a)
    · exact ⟨T₂, hconn₂, .refl, hlo_eq₂, hU₂, hxa_v2, hxb_v2, fun h => (h h7K).elim⟩
    · let r7 := upperRoot T₂ hconn₂ (flip (flip x a) b)
      have hr7_spec := upperRoot_spec T₂ hconn₂ (flip (flip x a) b)
      have hr7_ne_xa : r7 ≠ flip x a := fun hEq => by
        have h : U.Reachable (flip (flip x a) b) r7 := by rw [← hU₂]; exact hr7_spec.2
        rw [hEq] at h; exact h7K h
      have hr7_ne_xb : r7 ≠ flip x b := fun hEq => by
        have h : U.Reachable (flip (flip x a) b) r7 := by rw [← hU₂]; exact hr7_spec.2
        rw [hEq] at h; exact h7_not_P h
      obtain ⟨T₃, hconn₃, hwalk₃, hlo₃, hup₃, hv₃⟩ :=
        walk_vertical_edge_in_component T₂ hconn₂ (w := flip (flip x a) b) hr7_spec.1 hr7_spec.2.symm
      refine ⟨T₃, hconn₃, hwalk₃, hlo₃.trans hlo_eq₂, hup₃.trans hU₂, ?_, ?_, fun _ => ?_⟩
      · rw [hv₃, Finset.mem_insert, Finset.mem_erase]; exact Or.inr ⟨hr7_ne_xa.symm, hxa_v2⟩
      · rw [hv₃, Finset.mem_insert, Finset.mem_erase]; exact Or.inr ⟨hr7_ne_xb.symm, hxb_v2⟩
      · rw [hv₃]; exact Finset.mem_insert_self _ _
  obtain ⟨T_w, hconn_w, hwalk_w, hL_w, hU_w, hxa_vw, hxb_vw, h7_vw⟩ := hstep3
  have hwalk_all : SlideReachable T T_w := hwalk₁.trans (hwalk₂.trans hwalk_w)
  -- Step 2: Set up 3-cube pt and delete teleS0 = [(0, 2), (4, 5), (1, 5), (2, 6)]
  have ha_last : a.castSucc ≠ Fin.last m := Fin.castSucc_ne_last a
  have hb_last : b.castSucc ≠ Fin.last m := Fin.castSucc_ne_last b
  have hab_cast : a.castSucc ≠ b.castSucc := fun hEq => hab (Fin.castSucc_injective m hEq)
  let pt := cubePoint (castLower x) a.castSucc b.castSucc (Fin.last m)
  have hpt0 : pt 0 = castLower x := by simp [pt, cubePoint]
  have hpt1 : pt 1 = castLower (flip x a) := by simp [pt, cubePoint, castLower_flip]
  have hpt2 : pt 2 = castLower (flip x b) := by simp [pt, cubePoint, castLower_flip]
  have hpt3 : pt 3 = castLower (flip (flip x a) b) := by simp [pt, cubePoint, castLower_flip]
  have hpt4 : pt 4 = castUpper x := by simp [pt, cubePoint]
  have hpt5 : pt 5 = castUpper (flip x a) := by
    change flip (flip (castLower x) a.castSucc) (Fin.last m) = castUpper (flip x a)
    rw [← castLower_flip, flip_castLower_last]
  have hpt6 : pt 6 = castUpper (flip x b) := by
    change flip (flip (castLower x) b.castSucc) (Fin.last m) = castUpper (flip x b)
    rw [← castLower_flip, flip_castLower_last]
  have hpt7 : pt 7 = castUpper (flip (flip x a) b) := by
    change flip (flip (flip (castLower x) a.castSucc) b.castSucc) (Fin.last m) =
      castUpper (flip (flip x a) b)
    rw [← castLower_flip, ← castLower_flip, flip_castLower_last]
  let S0 := patchEdgeSet pt teleS0
  have hS0_sub : ∀ e ∈ S0, e ∈ T_w.1.edgeSet := by
    intro e he_mem
    simp only [S0, patchEdgeSet, teleS0, List.map_cons, List.map_nil, List.toFinset_cons,
      List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at he_mem
    rcases he_mem with rfl | rfl | rfl | rfl
    · rw [hpt0, hpt2]; exact (lowerFaceTree_adj T_w hconn_w x (flip x b)).mp (hL_w ▸ hf0)
    · rw [hpt4, hpt5]; change (upperFaceGraph T_w).Adj x (flip x a); rw [hU_w]; exact he1
    · rw [hpt1, hpt5]; exact (mem_vertVerts T_w (flip x a)).mp hxa_vw
    · rw [hpt2, hpt6]; exact (mem_vertVerts T_w (flip x b)).mp hxb_vw
  let F : SimpleGraph (Vertex (m + 1)) := T_w.1.deleteEdges (S0 : Set (Sym2 (Vertex (m + 1))))
  have hFle : F ≤ hypercube (m + 1) := le_trans (SimpleGraph.deleteEdges_le _) T_w.2.1
  have hFcard : Nat.card F.edgeSet + 4 = 2 ^ (m + 1) - 1 := by
    have h1 : Nat.card F.edgeSet + S0.card = 2 ^ (m + 1) - 1 :=
      card_deleteEdges_of_subset T_w S0 hS0_sub
    have h2 : S0.card = 4 := patchEdgeSet_card
      (cubePoint_injective (castLower x) hab_cast ha_last hb_last) (valid_teleS0 0)
    rw [h2] at h1; exact h1
  have hL'_adj_F : ∀ u v : Vertex m, L'.Adj u v → F.Adj (castLower u) (castLower v) := by
    intro u v huv
    refine ⟨(lowerFaceTree_adj T_w hconn_w u v).mp (hL_w ▸ huv.1), fun hm => ?_⟩
    have heS0 : s(castLower u, castLower v) ∈ S0 := hm.1
    simp only [S0, patchEdgeSet, teleS0, List.map_cons, List.map_nil, List.toFinset_cons,
      List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at heS0
    rcases heS0 with hEq | hEq | hEq | hEq
    · rw [hpt0, hpt2] at hEq
      have hEq' : s(u, v) = s(x, flip x b) := by
        rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [castLower_injective m h1, castLower_injective m h2]
        · rw [castLower_injective m h1, castLower_injective m h2, Sym2.eq_swap]
      exact huv.2 ⟨hEq', huv.1.ne⟩
    · rw [hpt4, hpt5] at hEq; rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        exact last_notMem_castLower u (h1 ▸ last_mem_castUpper _)
    · rw [hpt1, hpt5] at hEq; rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact last_notMem_castLower v (h2 ▸ last_mem_castUpper _)
      · exact last_notMem_castLower u (h1 ▸ last_mem_castUpper _)
    · rw [hpt2, hpt6] at hEq; rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact last_notMem_castLower v (h2 ▸ last_mem_castUpper _)
      · exact last_notMem_castLower u (h1 ▸ last_mem_castUpper _)
  have hU'_adj_F : ∀ u v : Vertex m, U'.Adj u v → F.Adj (castUpper u) (castUpper v) := by
    intro u v huv
    refine ⟨by change (upperFaceGraph T_w).Adj u v; rw [hU_w]; exact huv.1, fun hm => ?_⟩
    have heS0 : s(castUpper u, castUpper v) ∈ S0 := hm.1
    simp only [S0, patchEdgeSet, teleS0, List.map_cons, List.map_nil, List.toFinset_cons,
      List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at heS0
    rcases heS0 with hEq | hEq | hEq | hEq
    · rw [hpt0, hpt2] at hEq; rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        exact last_notMem_castLower _ (h1 ▸ last_mem_castUpper u)
    · rw [hpt4, hpt5] at hEq
      have hEq' : s(u, v) = s(x, flip x a) := by
        rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [castUpper_injective m h1, castUpper_injective m h2]
        · rw [castUpper_injective m h1, castUpper_injective m h2, Sym2.eq_swap]
      exact huv.2 ⟨hEq', huv.1.ne⟩
    · rw [hpt1, hpt5] at hEq; rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact last_notMem_castLower _ (h1 ▸ last_mem_castUpper u)
      · exact last_notMem_castLower _ (h2 ▸ last_mem_castUpper v)
    · rw [hpt2, hpt6] at hEq; rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact last_notMem_castLower _ (h1 ▸ last_mem_castUpper u)
      · exact last_notMem_castLower _ (h2 ▸ last_mem_castUpper v)
  have hU_reach_split : ∀ u : Vertex m, U.Reachable u x →
      U'.Reachable u x ∨ U'.Reachable u (flip x a) := by
    intro u ⟨p⟩
    have haux : ∀ {y z : Vertex m} (pw : U.Walk y z),
        U'.Reachable y z ∨ U'.Reachable y x ∨ U'.Reachable y (flip x a) := by
      intro y z pw
      induction pw with
      | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
      | @cons y' z' w hyz pw' ih =>
        by_cases hE : s(y', z') = s(x, flip x a)
        · rcases Sym2.eq_iff.mp hE with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Or.inr (Or.inl (SimpleGraph.Reachable.refl _))
          · exact Or.inr (Or.inr (SimpleGraph.Reachable.refl _))
        · have hyz' : U'.Adj y' z' := ⟨hyz, fun h => hE h.1⟩
          rcases ih with hi | hi | hi
          · exact Or.inl (hyz'.reachable.trans hi)
          · exact Or.inr (Or.inl (hyz'.reachable.trans hi))
          · exact Or.inr (Or.inr (hyz'.reachable.trans hi))
    rcases haux p with h | h | h
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr h
  have hxa_not_x : ¬ U'.Reachable (flip x a) x := by
    intro ⟨p⟩
    have hpT : (T.1.deleteEdges {s(castUpper x, castUpper (flip x a))}).Walk
        (castUpper (flip x a)) (castUpper x) :=
      p.map (⟨castUpper, fun {u v} huv => ⟨huv.1, fun hm => by
        apply huv.2
        have hEq' : s(u, v) = s(x, flip x a) := by
          rcases Sym2.eq_iff.mp hm.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [castUpper_injective m h1, castUpper_injective m h2]
          · rw [castUpper_injective m h1, castUpper_injective m h2, Sym2.eq_swap]
        exact ⟨hEq', huv.1.ne⟩⟩⟩ : U' →g T.1.deleteEdges {s(castUpper x, castUpper (flip x a))})
    exact deleteEdge_not_reachable T.2.2 he1 ⟨hpT.reverse⟩
  -- Define 5-class map matching teleCls c7 = ![0, 0, 1, 0, 2, 3, 4, c7]
  let loCls : Vertex m → Fin 5 := fun v => if L'.Reachable v (flip x b) then 1 else 0
  let upCls : Vertex m → Fin 5 := fun u =>
    if U'.Reachable u x then 2
    else if U'.Reachable u (flip x a) then 3
    else if U'.Reachable u (flip x b) then 4
    else loCls (upperRoot T_w hconn_w u)
  let comp : Vertex (m + 1) → Fin 5 := fun w =>
    if Fin.last m ∉ w then loCls (projLower w) else upCls (projLower w)
  let c7 : Fin 5 := comp (pt 7)
  have hp_up : ∀ u : Vertex m, projLower (castUpper u) = u := fun u => by
    ext i; simp [projLower, castUpper, castLower, castSuccEmb]
  have hL'_sep : ¬ L'.Reachable x (flip x b) := deleteEdge_not_reachable L.2.2 hf0
  have hc7_cases : c7 = 0 ∨ c7 = 3 := by
    dsimp only [c7]
    rw [hpt7]
    simp only [comp, last_mem_castUpper, not_true_eq_false, ↓reduceIte, hp_up, upCls]
    have h7_not_Ku' : ¬ U'.Reachable (flip (flip x a) b) x := h7_not_Ku
    have h7_not_P' : ¬ U'.Reachable (flip (flip x a) b) (flip x b) := fun h =>
      h7_not_P (h.mono (SimpleGraph.deleteEdges_le _))
    simp only [h7_not_Ku', h7_not_P', ↓reduceIte]
    by_cases h7Kv : U'.Reachable (flip (flip x a) b) (flip x a)
    · simp only [h7Kv, ↓reduceIte]; exact Or.inr trivial
    · simp only [h7Kv, ↓reduceIte]
      have h7_not_K : ¬ U.Reachable (flip (flip x a) b) (flip x a) := fun h =>
        (hU_reach_split _ (h.trans he1.symm.reachable)).elim h7_not_Ku h7Kv
      have h7v := h7_vw h7_not_K
      have hroot7 : upperRoot T_w hconn_w (flip (flip x a) b) = flip (flip x a) b :=
        (upperRoot_unique T_w hconn_w h7v (SimpleGraph.Reachable.refl _)).symm
      rw [hroot7]
      have hnotb : ¬ L'.Reachable (flip (flip x a) b) (flip x b) := fun h =>
        hL'_sep (hcut2.symm.trans h)
      simp only [loCls, hnotb, ↓reduceIte]; exact Or.inl trivial
  have hclasses : ∀ p : Fin 8, comp (pt p) = teleCls c7 p := by
    intro p
    fin_cases p
    · change comp (pt 0) = teleCls c7 0
      simp only [hpt0, comp, last_notMem_castLower, ↓reduceIte, projLower_castLower,
        loCls, hL'_sep]; rfl
    · change comp (pt 1) = teleCls c7 1
      have hnot : ¬ L'.Reachable (flip x a) (flip x b) := fun h => hL'_sep (hcut1.symm.trans h)
      simp only [hpt1, comp, last_notMem_castLower, ↓reduceIte, projLower_castLower,
        loCls, hnot]; rfl
    · change comp (pt 2) = teleCls c7 2
      simp only [hpt2, comp, last_notMem_castLower, ↓reduceIte, projLower_castLower,
        loCls, SimpleGraph.Reachable.refl]; rfl
    · change comp (pt 3) = teleCls c7 3
      have hnot : ¬ L'.Reachable (flip (flip x a) b) (flip x b) := fun h => hL'_sep (hcut2.symm.trans h)
      simp only [hpt3, comp, last_notMem_castLower, ↓reduceIte, projLower_castLower,
        loCls, hnot]; rfl
    · change comp (pt 4) = teleCls c7 4
      simp only [hpt4, comp, last_mem_castUpper, not_true_eq_false, ↓reduceIte, hp_up,
        upCls, SimpleGraph.Reachable.refl]; rfl
    · change comp (pt 5) = teleCls c7 5
      simp only [hpt5, comp, last_mem_castUpper, not_true_eq_false, ↓reduceIte, hp_up,
        upCls, hxa_not_x, SimpleGraph.Reachable.refl]; rfl
    · change comp (pt 6) = teleCls c7 6
      have hn1 : ¬ U'.Reachable (flip x b) x := fun h =>
        hsplit (h.symm.mono (SimpleGraph.deleteEdges_le _))
      have hn2 : ¬ U'.Reachable (flip x b) (flip x a) := fun h =>
        hsplit (he1.reachable.trans (h.symm.mono (SimpleGraph.deleteEdges_le _)))
      simp only [hpt6, comp, last_mem_castUpper, not_true_eq_false, ↓reduceIte, hp_up,
        upCls, hn1, hn2, SimpleGraph.Reachable.refl]; rfl
    · change comp (pt 7) = c7; rfl
  have hother_vert_in_F : ∀ u : Vertex m,
      ¬ U'.Reachable u x → ¬ U'.Reachable u (flip x a) → ¬ U'.Reachable u (flip x b) →
      F.Reachable (castUpper u) (castLower (upperRoot T_w hconn_w u)) := by
    intro u h1 h2 h3
    let r := upperRoot T_w hconn_w u
    have hr := upperRoot_spec T_w hconn_w u
    have hUr : U.Reachable u r := by rw [← hU_w]; exact hr.2
    have hUr' : U'.Reachable u r := by
      obtain ⟨p⟩ := hUr
      refine ⟨p.transfer U' fun e he_mem => ?_⟩
      rw [SimpleGraph.edgeSet_deleteEdges]
      refine ⟨p.edges_subset_edgeSet he_mem, fun hm => ?_⟩
      have hEq : e = s(x, flip x a) := Set.mem_singleton_iff.mp hm
      have hmem_x : x ∈ p.support :=
        SimpleGraph.Walk.fst_mem_support_of_mem_edges p (hEq ▸ he_mem)
      exact (hU_reach_split u ⟨p.takeUntil x hmem_x⟩).elim h1 h2
    have hF_up : F.Reachable (castUpper u) (castUpper r) := by
      obtain ⟨p⟩ := hUr'
      exact ⟨p.map ⟨castUpper, fun hab => hU'_adj_F _ _ hab⟩⟩
    have hr_adj_F : F.Adj (castUpper r) (castLower r) := by
      refine ⟨((mem_vertVerts T_w r).mp hr.1).symm, fun hm => ?_⟩
      have heS0 : s(castUpper r, castLower r) ∈ S0 := hm.1
      simp only [S0, patchEdgeSet, teleS0, List.map_cons, List.map_nil, List.toFinset_cons,
        List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at heS0
      have hver_eq : ∀ z : Vertex m,
          s(castUpper r, castLower r) = s(castLower z, castUpper z) → r = z := by
        intro z hEq
        rcases Sym2.eq_iff.mp hEq with ⟨ha, _⟩ | ⟨_, hb⟩
        · exact (last_notMem_castLower z (ha ▸ last_mem_castUpper r)).elim
        · exact castLower_injective m hb
      rcases heS0 with hEq | hEq | hEq | hEq
      · rw [hpt0, hpt2] at hEq; rcases Sym2.eq_iff.mp hEq with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
          exact last_notMem_castLower _ (ha ▸ last_mem_castUpper r)
      · rw [hpt4, hpt5] at hEq; rcases Sym2.eq_iff.mp hEq with ⟨_, hb⟩ | ⟨_, hb⟩ <;>
          exact last_notMem_castLower r (hb ▸ last_mem_castUpper _)
      · rw [hpt1, hpt5] at hEq; exact h2 (hver_eq (flip x a) hEq ▸ hUr')
      · rw [hpt2, hpt6] at hEq; exact h3 (hver_eq (flip x b) hEq ▸ hUr')
    exact hF_up.trans hr_adj_F.reachable
  have hrespect : ∀ u v : Vertex (m + 1), F.Adj u v → comp u = comp v := by
    intro u v huv
    have huvT : T_w.1.Adj u v := huv.1
    have huvS0 : s(u, v) ∉ S0 := fun hm => huv.2 ⟨hm, huvT.ne⟩
    by_cases hu : Fin.last m ∈ u <;> by_cases hv : Fin.last m ∈ v
    · let u' := projLower u; let v' := projLower v
      have hadjU : U.Adj u' v' := by
        rw [← hU_w]; show T_w.1.Adj (castUpper u') (castUpper v')
        rw [castUpper_projLower hu, castUpper_projLower hv]; exact huvT
      have hadjU' : U'.Adj u' v' := by
        refine ⟨hadjU, fun hm => huvS0 ?_⟩
        have hEq : s(u', v') = s(x, flip x a) := hm.1
        simp only [S0, patchEdgeSet, teleS0, List.map_cons, List.map_nil, List.toFinset_cons,
          List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
        right; left; rw [hpt4, hpt5]
        rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← castUpper_projLower hu, ← castUpper_projLower hv]
          change s(castUpper u', castUpper v') = s(castUpper x, castUpper (flip x a))
          rw [h1, h2]
        · rw [← castUpper_projLower hu, ← castUpper_projLower hv]
          change s(castUpper u', castUpper v') = s(castUpper x, castUpper (flip x a))
          rw [h1, h2, Sym2.eq_swap]
      have hroot_eq : upperRoot T_w hconn_w u' = upperRoot T_w hconn_w v' :=
        (upperRoot_eq_iff T_w hconn_w u' v').mpr (by rw [hU_w]; exact hadjU.reachable)
      have hr_iff : ∀ z : Vertex m, U'.Reachable u' z ↔ U'.Reachable v' z := fun z =>
        ⟨fun h => hadjU'.symm.reachable.trans h, fun h => hadjU'.reachable.trans h⟩
      simp only [comp, hu, hv, not_true_eq_false, ↓reduceIte]
      change upCls u' = upCls v'
      simp only [upCls, hr_iff, hroot_eq]
    · have hdir : v = flip u (Fin.last m) := by
        obtain ⟨k, hk⟩ := T_w.2.1 huvT
        cases k using Fin.lastCases with
        | last => exact hk.symm
        | cast j =>
          exfalso
          have : Fin.last m ∈ v := by
            rw [← hk, mem_flip_of_ne u (Fin.castSucc_ne_last j).symm]; exact hu
          exact hv this
      let u' := projLower u
      have h1 : castUpper u' = u := castUpper_projLower hu
      have h2 : castLower u' = v := by rw [← flip_castUpper_last, h1, hdir]
      have hv_mem : u' ∈ vertVerts T_w := by rw [mem_vertVerts, h1, h2]; exact huvT.symm
      have hroot_u' : upperRoot T_w hconn_w u' = u' :=
        (upperRoot_unique T_w hconn_w hv_mem (SimpleGraph.Reachable.refl u')).symm
      have hu'_ne_xa : u' ≠ flip x a := fun hEq => huvS0 (by
        simp only [S0, patchEdgeSet, teleS0, List.map_cons, List.map_nil, List.toFinset_cons,
          List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
        right; right; left; rw [hpt1, hpt5, ← hEq, h1, h2, Sym2.eq_swap])
      have hu'_ne_b : u' ≠ flip x b := fun hEq => huvS0 (by
        simp only [S0, patchEdgeSet, teleS0, List.map_cons, List.map_nil, List.toFinset_cons,
          List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
        right; right; right; rw [hpt2, hpt6, ← hEq, h1, h2, Sym2.eq_swap])
      have hnot1 : ¬ U'.Reachable u' x := fun h => by
        have hr1 : u' = upperRoot T_w hconn_w (flip x a) := upperRoot_unique T_w hconn_w hv_mem
          (show (upperFaceGraph T_w).Reachable (flip x a) u' by
            rw [hU_w]; exact he1.symm.reachable.trans (h.symm.mono (SimpleGraph.deleteEdges_le _)))
        have hr2 : flip x a = upperRoot T_w hconn_w (flip x a) :=
          upperRoot_unique T_w hconn_w hxa_vw (SimpleGraph.Reachable.refl _)
        exact hu'_ne_xa (hr1.trans hr2.symm)
      have hnot2 : ¬ U'.Reachable u' (flip x a) := fun h => by
        have hr1 : u' = upperRoot T_w hconn_w (flip x a) := upperRoot_unique T_w hconn_w hv_mem
          (show (upperFaceGraph T_w).Reachable (flip x a) u' by
            rw [hU_w]; exact h.symm.mono (SimpleGraph.deleteEdges_le _))
        have hr2 : flip x a = upperRoot T_w hconn_w (flip x a) :=
          upperRoot_unique T_w hconn_w hxa_vw (SimpleGraph.Reachable.refl _)
        exact hu'_ne_xa (hr1.trans hr2.symm)
      have hnot3 : ¬ U'.Reachable u' (flip x b) := fun h => by
        have hr1 : u' = upperRoot T_w hconn_w (flip x b) := upperRoot_unique T_w hconn_w hv_mem
          (show (upperFaceGraph T_w).Reachable (flip x b) u' by
            rw [hU_w]; exact h.symm.mono (SimpleGraph.deleteEdges_le _))
        have hr2 : flip x b = upperRoot T_w hconn_w (flip x b) :=
          upperRoot_unique T_w hconn_w hxb_vw (SimpleGraph.Reachable.refl _)
        exact hu'_ne_b (hr1.trans hr2.symm)
      have hpv : projLower v = u' := by rw [← h2, projLower_castLower]
      simp only [comp, hu, hv, not_true_eq_false, not_false_eq_true, ↓reduceIte]
      change upCls u' = loCls (projLower v)
      simp only [upCls, hnot1, hnot2, hnot3, ↓reduceIte, hroot_u', hpv]
    · have hdir : u = flip v (Fin.last m) := by
        obtain ⟨k, hk⟩ := T_w.2.1 huvT.symm
        cases k using Fin.lastCases with
        | last => exact hk.symm
        | cast j =>
          exfalso
          have : Fin.last m ∈ u := by
            rw [← hk, mem_flip_of_ne v (Fin.castSucc_ne_last j).symm]; exact hv
          exact hu this
      let v' := projLower v
      have h1 : castUpper v' = v := castUpper_projLower hv
      have h2 : castLower v' = u := by rw [← flip_castUpper_last, h1, hdir]
      have hv_mem : v' ∈ vertVerts T_w := by rw [mem_vertVerts, h1, h2]; exact huvT
      have hroot_v' : upperRoot T_w hconn_w v' = v' :=
        (upperRoot_unique T_w hconn_w hv_mem (SimpleGraph.Reachable.refl v')).symm
      have hv'_ne_xa : v' ≠ flip x a := fun hEq => huvS0 (by
        simp only [S0, patchEdgeSet, teleS0, List.map_cons, List.map_nil, List.toFinset_cons,
          List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
        right; right; left; rw [hpt1, hpt5, ← hEq, h1, h2])
      have hv'_ne_b : v' ≠ flip x b := fun hEq => huvS0 (by
        simp only [S0, patchEdgeSet, teleS0, List.map_cons, List.map_nil, List.toFinset_cons,
          List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
        right; right; right; rw [hpt2, hpt6, ← hEq, h1, h2])
      have hnot1 : ¬ U'.Reachable v' x := fun h => by
        have hr1 : v' = upperRoot T_w hconn_w (flip x a) := upperRoot_unique T_w hconn_w hv_mem
          (show (upperFaceGraph T_w).Reachable (flip x a) v' by
            rw [hU_w]; exact he1.symm.reachable.trans (h.symm.mono (SimpleGraph.deleteEdges_le _)))
        have hr2 : flip x a = upperRoot T_w hconn_w (flip x a) :=
          upperRoot_unique T_w hconn_w hxa_vw (SimpleGraph.Reachable.refl _)
        exact hv'_ne_xa (hr1.trans hr2.symm)
      have hnot2 : ¬ U'.Reachable v' (flip x a) := fun h => by
        have hr1 : v' = upperRoot T_w hconn_w (flip x a) := upperRoot_unique T_w hconn_w hv_mem
          (show (upperFaceGraph T_w).Reachable (flip x a) v' by
            rw [hU_w]; exact h.symm.mono (SimpleGraph.deleteEdges_le _))
        have hr2 : flip x a = upperRoot T_w hconn_w (flip x a) :=
          upperRoot_unique T_w hconn_w hxa_vw (SimpleGraph.Reachable.refl _)
        exact hv'_ne_xa (hr1.trans hr2.symm)
      have hnot3 : ¬ U'.Reachable v' (flip x b) := fun h => by
        have hr1 : v' = upperRoot T_w hconn_w (flip x b) := upperRoot_unique T_w hconn_w hv_mem
          (show (upperFaceGraph T_w).Reachable (flip x b) v' by
            rw [hU_w]; exact h.symm.mono (SimpleGraph.deleteEdges_le _))
        have hr2 : flip x b = upperRoot T_w hconn_w (flip x b) :=
          upperRoot_unique T_w hconn_w hxb_vw (SimpleGraph.Reachable.refl _)
        exact hv'_ne_b (hr1.trans hr2.symm)
      have hpu : projLower u = v' := by rw [← h2, projLower_castLower]
      simp only [comp, hu, hv, not_true_eq_false, not_false_eq_true, ↓reduceIte]
      change loCls (projLower u) = upCls v'
      simp only [upCls, hnot1, hnot2, hnot3, ↓reduceIte, hroot_v', hpu]
    · let u' := projLower u; let v' := projLower v
      have hadjL : L.1.Adj u' v' := by
        rw [← hL_w, lowerFaceTree_adj, castLower_projLower hu, castLower_projLower hv]; exact huvT
      have hadjL' : L'.Adj u' v' := by
        refine ⟨hadjL, fun hm => huvS0 ?_⟩
        simp only [S0, patchEdgeSet, teleS0, List.map_cons, List.map_nil, List.toFinset_cons,
          List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
        left; rw [hpt0, hpt2]
        rcases Sym2.eq_iff.mp hm.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← castLower_projLower hu, ← castLower_projLower hv]
          change s(castLower u', castLower v') = s(castLower x, castLower (flip x b))
          rw [h1, h2]
        · rw [← castLower_projLower hu, ← castLower_projLower hv]
          change s(castLower u', castLower v') = s(castLower x, castLower (flip x b))
          rw [h1, h2, Sym2.eq_swap]
      simp only [comp, hu, hv, not_false_eq_true, ↓reduceIte]
      change loCls u' = loCls v'
      simp only [loCls]
      have hiff : L'.Reachable u' (flip x b) ↔ L'.Reachable v' (flip x b) :=
        ⟨fun h => hadjL'.symm.reachable.trans h, fun h => hadjL'.reachable.trans h⟩
      simp only [hiff]
  let rep : Fin 5 → Vertex (m + 1) := ![pt 0, pt 2, pt 4, pt 5, pt 6]
  have hto_rep : ∀ w : Vertex (m + 1), F.Reachable w (rep (comp w)) := by
    intro w
    have hlo_to_rep : ∀ v : Vertex m, F.Reachable (castLower v) (rep (loCls v)) := by
      intro v
      have hlift : ∀ {p q : Vertex m}, L'.Reachable p q →
          F.Reachable (castLower p) (castLower q) := fun ⟨pw⟩ =>
        ⟨pw.map ⟨castLower, fun h => hL'_adj_F _ _ h⟩⟩
      by_cases hvb : L'.Reachable v (flip x b)
      · simp only [loCls, hvb, ↓reduceIte]
        change F.Reachable (castLower v) (pt 2); rw [hpt2]; exact hlift hvb
      · simp only [loCls, hvb, ↓reduceIte]
        change F.Reachable (castLower v) (pt 0); rw [hpt0]
        rcases deleteEdge_reachable_or L.2.2 hf0 v with h1 | h2
        · exact hlift h1
        · exact (hvb h2).elim
    by_cases hw : Fin.last m ∈ w
    · let u := projLower w
      have hcu : castUpper u = w := castUpper_projLower hw
      have hliftU : ∀ {p q : Vertex m}, U'.Reachable p q →
          F.Reachable (castUpper p) (castUpper q) := fun ⟨pw⟩ =>
        ⟨pw.map ⟨castUpper, fun h => hU'_adj_F _ _ h⟩⟩
      simp only [comp, hw, not_true_eq_false, ↓reduceIte]
      change F.Reachable w (rep (upCls u))
      by_cases h1 : U'.Reachable u x
      · simp only [upCls, h1, ↓reduceIte]; change F.Reachable w (pt 4); rw [← hcu, hpt4]; exact hliftU h1
      · by_cases h2 : U'.Reachable u (flip x a)
        · simp only [upCls, h1, h2, ↓reduceIte]; change F.Reachable w (pt 5); rw [← hcu, hpt5]; exact hliftU h2
        · by_cases h3 : U'.Reachable u (flip x b)
          · simp only [upCls, h1, h2, h3, ↓reduceIte]; change F.Reachable w (pt 6); rw [← hcu, hpt6]; exact hliftU h3
          · simp only [upCls, h1, h2, h3, ↓reduceIte]
            rw [← hcu]
            exact (hother_vert_in_F u h1 h2 h3).trans (hlo_to_rep (upperRoot T_w hconn_w u))
    · simp only [comp, hw, not_false_eq_true, ↓reduceIte]
      have hlo := hlo_to_rep (projLower w)
      rwa [castLower_projLower hw] at hlo
  have hinside : ∀ u v : Vertex (m + 1), comp u = comp v → F.Reachable u v := fun u v hEq =>
    (hto_rep u).trans (hEq ▸ (hto_rep v).symm)
  let T_start := quotientTree F hFle hFcard comp hinside hrespect (castLower x)
    hab_cast ha_last hb_last (teleCls c7) hclasses teleS0 (valid_teleS0 c7)
  let T_end := quotientTree F hFle hFcard comp hinside hrespect (castLower x)
    hab_cast ha_last hb_last (teleCls c7) hclasses teleS3 (valid_teleS3 c7)
  have hTw_eq : T_w = T_start := by
    apply SpanningTree.ext_edgeSet
    change T_w.1.edgeSet = (patchGraph F pt teleS0).edgeSet
    rw [patchGraph_edgeSet hclasses (valid_teleS0 c7).cross]
    ext e
    simp only [F, SimpleGraph.edgeSet_deleteEdges, Set.mem_union, Set.mem_sdiff, Finset.mem_coe]
    exact ⟨fun hew => by by_cases hS : e ∈ S0; exact Or.inr hS; exact Or.inl ⟨hew, hS⟩,
      fun h => h.elim (fun h1 => h1.1) (fun h2 => hS0_sub e h2)⟩
  have hslide_q : SlideReachable T_start T_end :=
    quotient_exchange_telescope F hFle hFcard comp hinside hrespect (castLower x)
      hab_cast ha_last hb_last c7 hc7_cases hclasses
  have hreach_end : SlideReachable T T_end := hwalk_all.trans (hTw_eq ▸ hslide_q)
  have hEnd_edges : T_end.1.edgeSet =
      (T_w.1.edgeSet \ (S0 : Set (Sym2 (Vertex (m + 1))))) ∪
      (patchEdgeSet pt teleS3 : Set (Sym2 (Vertex (m + 1)))) := by
    change (patchGraph F pt teleS3).edgeSet = _
    rw [patchGraph_edgeSet hclasses (valid_teleS3 c7).cross]
    simp [F, SimpleGraph.edgeSet_deleteEdges]
  have hlo_end_iff : ∀ u v : Vertex m, T_end.1.Adj (castLower u) (castLower v) ↔
      (L.1.Adj u v ∧ s(u, v) ≠ s(x, flip x b)) ∨ s(u, v) = s(flip x b, flip (flip x a) b) := by
    intro u v
    have h := Set.ext_iff.mp hEnd_edges s(castLower u, castLower v)
    simp only [SimpleGraph.mem_edgeSet, Set.mem_union, Set.mem_sdiff, Finset.mem_coe] at h
    rw [h]
    have hcast : ∀ p q : Vertex m,
        s(castLower u, castLower v) = s(castLower p, castLower q) ↔ s(u, v) = s(p, q) := by
      intro p q; simp only [Sym2.eq_iff]; constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl ⟨castLower_injective m h1, castLower_injective m h2⟩
        · exact Or.inr ⟨castLower_injective m h1, castLower_injective m h2⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩]
    have hno_up : ∀ p q : Vertex (m + 1), Fin.last m ∈ q →
        s(castLower u, castLower v) ≠ s(p, q) := by
      intro p q hq hEq; rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact last_notMem_castLower v (h2 ▸ hq)
      · exact last_notMem_castLower u (h1 ▸ hq)
    have h_lo_S0 : s(castLower u, castLower v) ∈ S0 ↔ s(u, v) = s(x, flip x b) := by
      simp only [S0, patchEdgeSet, teleS0, List.map_cons, List.map_nil, List.toFinset_cons,
        List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
      rw [hpt0, hpt1, hpt2, hpt4, hpt5, hpt6]
      simp only [hcast, hno_up _ _ (last_mem_castUpper _), or_false]
    have h_lo_S3 : s(castLower u, castLower v) ∈ patchEdgeSet pt teleS3 ↔
        s(u, v) = s(flip x b, flip (flip x a) b) := by
      simp only [patchEdgeSet, teleS3, List.map_cons, List.map_nil, List.toFinset_cons,
        List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
      rw [hpt1, hpt2, hpt3, hpt4, hpt5, hpt6]
      simp only [hcast, hno_up _ _ (last_mem_castUpper _), or_false]
    have hTw_lo : T_w.1.Adj (castLower u) (castLower v) ↔ L.1.Adj u v := by
      rw [← hL_w, lowerFaceTree_adj]
    rw [h_lo_S0, h_lo_S3, hTw_lo]
  have hconn_end : (faceGraph T_end.1 (Fin.last m)).Connected := by
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
      ⟨⟨castLower x, last_notMem_castLower x⟩, fun ⟨w, hw⟩ => ?_⟩
    have hlift_L' : ∀ {p q : Vertex m}, L'.Reachable p q →
        (faceGraph T_end.1 (Fin.last m)).Reachable
          ⟨castLower p, last_notMem_castLower p⟩ ⟨castLower q, last_notMem_castLower q⟩ := by
      intro p q ⟨pw⟩
      let fL : L' →g faceGraph T_end.1 (Fin.last m) :=
        ⟨fun z => ⟨castLower z, last_notMem_castLower z⟩, fun {y z} hyz =>
          (hlo_end_iff y z).mpr (Or.inl ⟨hyz.1, fun hEq => hyz.2 ⟨hEq, hyz.1.ne⟩⟩)⟩
      exact ⟨pw.map fL⟩
    have h23_adj : (faceGraph T_end.1 (Fin.last m)).Adj
        ⟨castLower (flip (flip x a) b), last_notMem_castLower _⟩
        ⟨castLower (flip x b), last_notMem_castLower _⟩ :=
      (hlo_end_iff _ _).mpr (Or.inr Sym2.eq_swap)
    have hEq_w : (⟨castLower (projLower w), last_notMem_castLower (projLower w)⟩ :
        { z : Vertex (m + 1) // Fin.last m ∉ z }) = ⟨w, hw⟩ := Subtype.ext (castLower_projLower hw)
    rw [← hEq_w]
    rcases deleteEdge_reachable_or L.2.2 hf0 (projLower w) with h1 | h2
    · exact (hlift_L' h1).symm
    · exact (hlift_L' hcut2.symm).trans (h23_adj.reachable.trans (hlift_L' h2.symm))
  have hne_23 : flip x b ≠ flip (flip x a) b := by
    rw [flip_comm x a b]; exact (flip_ne (flip x b) a).symm
  have hlo_graph_eq : (lowerFaceTree T_end hconn_end).1 =
      (L.1.deleteEdges {s(x, flip x b)}) ⊔ SimpleGraph.fromEdgeSet {s(flip x b, flip (flip x a) b)} := by
    ext u v
    rw [lowerFaceTree_adj, hlo_end_iff]
    simp only [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, SimpleGraph.fromEdgeSet_adj,
      Set.mem_singleton_iff]
    constructor
    · rintro (⟨hL, hne⟩ | hnew)
      · left; exact ⟨hL, fun hm => hne hm⟩
      · right; refine ⟨hnew, fun hab' => ?_⟩; subst hab'
        rcases Sym2.eq_iff.mp hnew with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hne_23 (h1.symm.trans h2)
        · exact hne_23 (h2.symm.trans h1)
    · rintro (⟨hL, hne⟩ | ⟨hnew, _⟩)
      · left; exact ⟨hL, fun hEq => hne hEq⟩
      · right; exact hnew
  have hup_graph_eq : upperFaceGraph T_end =
      (U.deleteEdges {s(x, flip x a)}) ⊔ SimpleGraph.fromEdgeSet {s(x, flip x b)} := by
    ext u v
    change T_end.1.Adj (castUpper u) (castUpper v) ↔ _
    have h := Set.ext_iff.mp hEnd_edges s(castUpper u, castUpper v)
    simp only [SimpleGraph.mem_edgeSet, Set.mem_union, Set.mem_sdiff, Finset.mem_coe] at h
    rw [h]
    have hcast : ∀ p q : Vertex m,
        s(castUpper u, castUpper v) = s(castUpper p, castUpper q) ↔ s(u, v) = s(p, q) := by
      intro p q; simp only [Sym2.eq_iff]; constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl ⟨castUpper_injective m h1, castUpper_injective m h2⟩
        · exact Or.inr ⟨castUpper_injective m h1, castUpper_injective m h2⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩]
    have hno_lo : ∀ p q : Vertex (m + 1), Fin.last m ∉ p →
        s(castUpper u, castUpper v) ≠ s(p, q) := by
      intro p q hp hEq; rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hp (h1 ▸ last_mem_castUpper u)
      · exact hp (h2 ▸ last_mem_castUpper v)
    have h_up_S0 : s(castUpper u, castUpper v) ∈ S0 ↔ s(u, v) = s(x, flip x a) := by
      simp only [S0, patchEdgeSet, teleS0, List.map_cons, List.map_nil, List.toFinset_cons,
        List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
      rw [hpt0, hpt1, hpt2, hpt4, hpt5, hpt6]
      simp only [hcast, hno_lo _ _ (last_notMem_castLower _), false_or, or_false]
    have h_up_S3 : s(castUpper u, castUpper v) ∈ patchEdgeSet pt teleS3 ↔
        s(u, v) = s(x, flip x b) := by
      simp only [patchEdgeSet, teleS3, List.map_cons, List.map_nil, List.toFinset_cons,
        List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
      rw [hpt1, hpt2, hpt3, hpt4, hpt5, hpt6]
      simp only [hcast, hno_lo _ _ (last_notMem_castLower _), false_or, or_false]
    have hTw_up : T_w.1.Adj (castUpper u) (castUpper v) ↔ U.Adj u v := by
      change (upperFaceGraph T_w).Adj u v ↔ U.Adj u v; rw [hU_w]
    rw [h_up_S0, h_up_S3, hTw_up]
    simp only [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, SimpleGraph.fromEdgeSet_adj,
      Set.mem_singleton_iff]
    have hne_xb : x ≠ flip x b := (flip_ne x b).symm
    constructor
    · rintro (⟨hUuv, hne⟩ | hnew)
      · left; exact ⟨hUuv, fun hm => hne hm⟩
      · right; refine ⟨hnew, fun hab' => ?_⟩; subst hab'
        rcases Sym2.eq_iff.mp hnew with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hne_xb (h1.symm.trans h2)
        · exact hne_xb (h2.symm.trans h1)
    · rintro (⟨hUuv, hne⟩ | ⟨hnew, _⟩)
      · left; exact ⟨hUuv, fun hEq => hne hEq⟩
      · right; exact hnew
  have h_not_new : ¬ L.1.Adj (flip x b) (flip (flip x b) a) := by
    intro hadj
    rw [flip_comm x b a] at hadj
    have hL'adj : L'.Adj (flip x b) (flip (flip x a) b) := by
      refine ⟨hadj, fun hm => ?_⟩
      rcases Sym2.eq_iff.mp hm.1 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact flip_ne x b h1
      · have hmem := congrArg (fun s => a ∈ s) h2
        simp only [mem_flip_of_ne _ hab, mem_flip] at hmem
        by_cases hxa : a ∈ x <;> simp [hxa] at hmem
    exact hL'_sep (hcut2.symm.trans hL'adj.symm.reachable)
  have h_edgeSet : (lowerFaceTree T_end hconn_end).1.edgeSet =
      (L.1.edgeSet \ {s(x, flip x b)}) ∪ {s(flip x b, flip (flip x b) a)} := by
    rw [flip_comm x b a]
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
      rw [lowerFaceTree_adj]
      exact hlo_end_iff u v
  obtain ⟨hsa, hsb, hsother⟩ := signature_replace_edge L (lowerFaceTree T_end hconn_end)
    hab hf0 h_not_new h_edgeSet
  exact ⟨T_end, hconn_end, hreach_end, hlo_graph_eq, hup_graph_eq, hsa, hsb, hsother⟩

end AlFranSimpsonTuffley
