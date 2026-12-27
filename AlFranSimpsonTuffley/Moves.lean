module

public import AlFranSimpsonTuffley.Structure
public import AlFranSimpsonTuffley.Water

@[expose] public section

/-!
# Edge-slide gadgets, quotient-forest moves, and upper-face lifting

This module formalizes the core multi-slide constructions on `Q_{m+1}`:
1. A general `k`-class quotient-forest engine (`cubePoint`, `quotientTree`,
   `quotient_edgeSlide_step`) powering:
   - the 7-class 4-slide Forest V-move (`quotient_forest_vmove`),
   - the 5-class 3/4-slide Universal Exchange (`quotient_exchange_universal`),
   - the 5-class 3-slide Telescoping Exchange (`quotient_exchange_telescope`).
2. General lower-connected tree splitting (`upperFaceGraph`, `vertVerts`,
   `replaceLowerTree`, `lift_lower_slideReachable`) and split-upright coordinates
   (`UpperAssign`, `combineUpright`, `lowerPart`, `upperPart`).
3. 1-slot Hall prescription (`prescribe_one_of_irreducible`) and Free Slides 1 and 2
   (`slide_A_edge_in_lower`, `walk_vertical_edge_in_component`).
4. The Universal Forest Slide Lemma (`forest_slide_upper`), tile-slide lifting
   (`tile_slide_lift`), and the Universal Exchange theorems (`exchange_of_cut_and_split`,
   `exchange_of_split_b_neighbor`, `exchange_telescope_step`).
-/

namespace AlFranSimpsonTuffley

open Finset SimpleGraph

/-! ### Section 1: 3-cube embeddings and `k`-class quotient-forest engine -/

/-- Embed the 8 vertices of a 3-cube into `Q_n` based at `v₀` along directions `d₀, d₁, d₂`.
Bit 0 is `d₀`, bit 1 is `d₁`, bit 2 is `d₂`. -/
def cubePoint {n : ℕ} (v₀ : Vertex n) (d₀ d₁ d₂ : Fin n) (p : Fin 8) : Vertex n :=
  let v1 := if p.1 % 2 = 1 then flip v₀ d₀ else v₀
  let v2 := if (p.1 / 2) % 2 = 1 then flip v1 d₁ else v1
  if p.1 / 4 = 1 then flip v2 d₂ else v2

theorem mem_cubePoint_d0 {n : ℕ} (v₀ : Vertex n) {d₀ d₁ d₂ : Fin n}
    (h01 : d₀ ≠ d₁) (h02 : d₀ ≠ d₂) (p : Fin 8) :
    (d₀ ∈ cubePoint v₀ d₀ d₁ d₂ p) ↔ ((d₀ ∈ v₀) ≠ (p.1 % 2 = 1)) := by
  by_cases h0 : p.1 % 2 = 1 <;> by_cases h1 : (p.1 / 2) % 2 = 1 <;> by_cases h2 : p.1 / 4 = 1 <;>
    simp [cubePoint, h0, h1, h2, mem_flip, mem_flip_of_ne _ h01, mem_flip_of_ne _ h02]

theorem mem_cubePoint_d1 {n : ℕ} (v₀ : Vertex n) {d₀ d₁ d₂ : Fin n}
    (h01 : d₀ ≠ d₁) (h12 : d₁ ≠ d₂) (p : Fin 8) :
    (d₁ ∈ cubePoint v₀ d₀ d₁ d₂ p) ↔ ((d₁ ∈ v₀) ≠ ((p.1 / 2) % 2 = 1)) := by
  by_cases h0 : p.1 % 2 = 1 <;> by_cases h1 : (p.1 / 2) % 2 = 1 <;> by_cases h2 : p.1 / 4 = 1 <;>
    simp [cubePoint, h0, h1, h2, mem_flip, mem_flip_of_ne _ h01.symm, mem_flip_of_ne _ h12]

theorem mem_cubePoint_d2 {n : ℕ} (v₀ : Vertex n) {d₀ d₁ d₂ : Fin n}
    (h02 : d₀ ≠ d₂) (h12 : d₁ ≠ d₂) (p : Fin 8) :
    (d₂ ∈ cubePoint v₀ d₀ d₁ d₂ p) ↔ ((d₂ ∈ v₀) ≠ (p.1 / 4 = 1)) := by
  by_cases h0 : p.1 % 2 = 1 <;> by_cases h1 : (p.1 / 2) % 2 = 1 <;> by_cases h2 : p.1 / 4 = 1 <;>
    simp [cubePoint, h0, h1, h2, mem_flip, mem_flip_of_ne _ h02.symm, mem_flip_of_ne _ h12.symm]

theorem mem_cubePoint_other {n : ℕ} (v₀ : Vertex n) {d₀ d₁ d₂ x : Fin n}
    (hx0 : x ≠ d₀) (hx1 : x ≠ d₁) (hx2 : x ≠ d₂) (p : Fin 8) :
    x ∈ cubePoint v₀ d₀ d₁ d₂ p ↔ x ∈ v₀ := by
  unfold cubePoint
  dsimp only
  split_ifs <;> simp [mem_flip_of_ne _ hx0, mem_flip_of_ne _ hx1, mem_flip_of_ne _ hx2]

theorem cubePoint_injective {n : ℕ} (v₀ : Vertex n) {d₀ d₁ d₂ : Fin n}
    (h01 : d₀ ≠ d₁) (h02 : d₀ ≠ d₂) (h12 : d₁ ≠ d₂) :
    Function.Injective (cubePoint v₀ d₀ d₁ d₂) := by
  intro p q hEq
  have hb0 : (p.1 % 2 = 1) ↔ (q.1 % 2 = 1) := by
    have h := congrArg (fun s => d₀ ∈ s) hEq
    simp only [mem_cubePoint_d0 v₀ h01 h02] at h
    by_cases hv : d₀ ∈ v₀ <;> simp [hv] at h <;> omega
  have hb1 : ((p.1 / 2) % 2 = 1) ↔ ((q.1 / 2) % 2 = 1) := by
    have h := congrArg (fun s => d₁ ∈ s) hEq
    simp only [mem_cubePoint_d1 v₀ h01 h12] at h
    by_cases hv : d₁ ∈ v₀ <;> simp [hv] at h <;> omega
  have hb2 : (p.1 / 4 = 1) ↔ (q.1 / 4 = 1) := by
    have h := congrArg (fun s => d₂ ∈ s) hEq
    simp only [mem_cubePoint_d2 v₀ h02 h12] at h
    by_cases hv : d₂ ∈ v₀ <;> simp [hv] at h <;> omega
  ext
  omega

/-- Flipping bit `0, 1, 2` of a 3-cube index `p : Fin 8`. -/
def xorFin8 (p : Fin 8) (mask : Fin 3) : Fin 8 :=
  ⟨p.1 ^^^ (2 ^ mask.1), by
    fin_cases p <;> fin_cases mask <;> decide⟩

theorem cubePoint_xorFin8 {n : ℕ} (v₀ : Vertex n) {d₀ d₁ d₂ : Fin n}
    (h01 : d₀ ≠ d₁) (h02 : d₀ ≠ d₂) (h12 : d₁ ≠ d₂) (p : Fin 8) (mask : Fin 3) :
    cubePoint v₀ d₀ d₁ d₂ (xorFin8 p mask) =
      flip (cubePoint v₀ d₀ d₁ d₂ p) (![d₀, d₁, d₂] mask) := by
  ext x
  by_cases hx0 : x = d₀
  · subst hx0
    fin_cases mask <;> fin_cases p <;>
      simp [xorFin8, mem_cubePoint_d0 v₀ h01 h02, mem_flip, mem_flip_of_ne _ h01,
        mem_flip_of_ne _ h02]
  · by_cases hx1 : x = d₁
    · subst hx1
      fin_cases mask <;> fin_cases p <;>
        simp [xorFin8, mem_cubePoint_d1 v₀ h01 h12, mem_flip, mem_flip_of_ne _ h01.symm,
          mem_flip_of_ne _ h12]
    · by_cases hx2 : x = d₂
      · subst hx2
        fin_cases mask <;> fin_cases p <;>
          simp [xorFin8, mem_cubePoint_d2 v₀ h02 h12, mem_flip, mem_flip_of_ne _ h02.symm,
            mem_flip_of_ne _ h12.symm]
      · fin_cases mask <;>
          simp [mem_cubePoint_other v₀ hx0 hx1 hx2, mem_flip_of_ne _ hx0,
            mem_flip_of_ne _ hx1, mem_flip_of_ne _ hx2]

/-- A 3-cube edge `(a, b)` has bit-direction `dir : Fin 3` when `b = xorFin8 a dir`. -/
def isCubeEdge (e : Fin 8 × Fin 8) : Prop :=
  ∃ dir : Fin 3, e.2 = xorFin8 e.1 dir

theorem cubePoint_adj_of_isCubeEdge {n : ℕ} (v₀ : Vertex n) {d₀ d₁ d₂ : Fin n}
    (h01 : d₀ ≠ d₁) (h02 : d₀ ≠ d₂) (h12 : d₁ ≠ d₂) {e : Fin 8 × Fin 8}
    (he : isCubeEdge e) :
    (hypercube n).Adj (cubePoint v₀ d₀ d₁ d₂ e.1) (cubePoint v₀ d₀ d₁ d₂ e.2) := by
  obtain ⟨dir, hdir⟩ := he
  refine ⟨![d₀, d₁, d₂] dir, ?_⟩
  rw [hdir, cubePoint_xorFin8 v₀ h01 h02 h12]

/-- Quotient adjacency on `Fin k` induced by a list of 3-cube edges `E` and port labeling `cls`. -/
def qAdj {k : ℕ} (cls : Fin 8 → Fin k) (E : List (Fin 8 × Fin 8)) (q r : Fin k) : Prop :=
  ∃ uv ∈ E, (cls uv.1 = q ∧ cls uv.2 = r) ∨ (cls uv.1 = r ∧ cls uv.2 = q)

/-- Edge set of a list of 3-cube edges mapped into `Q_n` via `point`. -/
def patchEdgeSet {n : ℕ} (point : Fin 8 → Vertex n) (E : List (Fin 8 × Fin 8)) :
    Finset (Sym2 (Vertex n)) :=
  (E.map (fun uv => s(point uv.1, point uv.2))).toFinset

/-- Graph obtained by adding a patch `E` of 3-cube edges to a fixed forest `F`. -/
def patchGraph {n : ℕ} (F : SimpleGraph (Vertex n)) (point : Fin 8 → Vertex n)
    (E : List (Fin 8 × Fin 8)) : SimpleGraph (Vertex n) :=
  F ⊔ SimpleGraph.fromEdgeSet (patchEdgeSet point E : Set (Sym2 (Vertex n)))

/-- Validity conditions for a quotient-forest stage `E` on `k` classes. -/
structure ValidStage {k : ℕ} (cls : Fin 8 → Fin k) (E : List (Fin 8 × Fin 8)) : Prop where
  len : E.length + 1 = k
  cube : ∀ uv ∈ E, isCubeEdge uv
  cross : ∀ uv ∈ E, cls uv.1 ≠ cls uv.2
  nodup_sym2 : (E.map (fun uv => s(uv.1, uv.2))).Nodup
  conn : ∀ q r : Fin k, Relation.ReflTransGen (qAdj cls E) q r

theorem patchEdgeSet_disjoint_forest {n k : ℕ} {F : SimpleGraph (Vertex n)}
    {comp : Vertex n → Fin k} {cls : Fin 8 → Fin k} {point : Fin 8 → Vertex n}
    (hrespect : ∀ u v, F.Adj u v → comp u = comp v)
    (hclasses : ∀ p, comp (point p) = cls p)
    {E : List (Fin 8 × Fin 8)} (hcross : ∀ uv ∈ E, cls uv.1 ≠ cls uv.2)
    {e : Sym2 (Vertex n)} (he : e ∈ patchEdgeSet point E) :
    e ∉ F.edgeSet := by
  simp only [patchEdgeSet, List.mem_toFinset, List.mem_map] at he
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := he
  intro hF
  have h1 : comp (point a) = comp (point b) := hrespect _ _ hF
  rw [hclasses a, hclasses b] at h1
  exact hcross (a, b) hab h1

theorem patchEdgeSet_card {n k : ℕ} {cls : Fin 8 → Fin k} {point : Fin 8 → Vertex n}
    (hinj : Function.Injective point) {E : List (Fin 8 × Fin 8)}
    (hvalid : ValidStage cls E) :
    (patchEdgeSet point E).card = k - 1 := by
  have hmap_nodup : (E.map (fun uv => s(point uv.1, point uv.2))).Nodup := by
    have hcomp : E.map (fun uv => s(point uv.1, point uv.2)) =
        (E.map (fun uv => s(uv.1, uv.2))).map (Sym2.map point) := by
      rw [List.map_map]
      rfl
    rw [hcomp]
    exact hvalid.nodup_sym2.map (Sym2.map.injective hinj)
  rw [patchEdgeSet, List.toFinset_card_of_nodup hmap_nodup, List.length_map]
  have := hvalid.len
  omega

theorem patchGraph_edgeSet {n k : ℕ} {F : SimpleGraph (Vertex n)}
    {comp : Vertex n → Fin k} {cls : Fin 8 → Fin k} {point : Fin 8 → Vertex n}
    (hclasses : ∀ p, comp (point p) = cls p)
    {E : List (Fin 8 × Fin 8)} (hcross : ∀ uv ∈ E, cls uv.1 ≠ cls uv.2) :
    (patchGraph F point E).edgeSet = F.edgeSet ∪ (patchEdgeSet point E : Set (Sym2 (Vertex n))) := by
  ext e
  simp only [patchGraph, SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_fromEdgeSet,
    Set.mem_union, Set.mem_sdiff, Finset.mem_coe]
  constructor
  · rintro (hF | ⟨he, _⟩)
    · exact Or.inl hF
    · exact Or.inr he
  · rintro (hF | he)
    · exact Or.inl hF
    · refine Or.inr ⟨he, ?_⟩
      simp only [patchEdgeSet, List.mem_toFinset, List.mem_map] at he
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := he
      intro hdiag
      have hEq : point a = point b := Sym2.mk_isDiag_iff.mp hdiag
      have := congrArg comp hEq
      rw [hclasses a, hclasses b] at this
      exact hcross (a, b) hab this

/-- Build a `SpanningTree n` from a `k`-component forest `F` and a valid `k`-class patch `E`. -/
def quotientTree {n k : ℕ} [NeZero k]
    (F : SimpleGraph (Vertex n)) (hFle : F ≤ hypercube n)
    (hFcard : Nat.card F.edgeSet + (k - 1) = 2 ^ n - 1)
    (comp : Vertex n → Fin k)
    (hinside : ∀ u v, comp u = comp v → F.Reachable u v)
    (hrespect : ∀ u v, F.Adj u v → comp u = comp v)
    (v₀ : Vertex n) {d₀ d₁ d₂ : Fin n} (h01 : d₀ ≠ d₁) (h02 : d₀ ≠ d₂) (h12 : d₁ ≠ d₂)
    (cls : Fin 8 → Fin k) (hclasses : ∀ p, comp (cubePoint v₀ d₀ d₁ d₂ p) = cls p)
    (E : List (Fin 8 × Fin 8)) (hvalid : ValidStage cls E) : SpanningTree n := by
  classical
  let pt := cubePoint v₀ d₀ d₁ d₂
  refine ⟨patchGraph F pt E, ?_, ?_⟩
  · intro u v huv
    simp only [patchGraph, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe] at huv
    rcases huv with hF | ⟨he, _⟩
    · exact hFle hF
    · simp only [patchEdgeSet, List.mem_toFinset, List.mem_map] at he
      obtain ⟨⟨a, b⟩, hab, hEq⟩ := he
      have hadj := cubePoint_adj_of_isCubeEdge v₀ h01 h02 h12 (hvalid.cube (a, b) hab)
      rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
  · rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨?_, ?_⟩
    · have hwithin : ∀ u v, comp u = comp v → (patchGraph F pt E).Reachable u v :=
        fun u v h => (hinside u v h).mono le_sup_left
      have hstep : ∀ q r, qAdj cls E q r →
          ∀ u v, comp u = q → comp v = r → (patchGraph F pt E).Reachable u v := by
        intro q r hqr u v hu hv
        obtain ⟨⟨a, b⟩, hab, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ := hqr
        · have hadj : (patchGraph F pt E).Adj (pt a) (pt b) := by
            rw [patchGraph, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj]
            refine Or.inr ⟨?_, ?_⟩
            · simp only [Finset.mem_coe, patchEdgeSet, List.mem_toFinset, List.mem_map]
              exact ⟨(a, b), hab, rfl⟩
            · intro hEq
              have hc := congrArg comp hEq
              rw [hclasses a, hclasses b] at hc
              exact hvalid.cross (a, b) hab hc
          exact (hwithin u (pt a) (hu.trans (ha.symm.trans (hclasses a).symm))).trans
            (hadj.reachable.trans
              (hwithin (pt b) v ((hclasses b).trans (hb.trans hv.symm))))
        · have hadj : (patchGraph F pt E).Adj (pt b) (pt a) := by
            rw [patchGraph, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj]
            refine Or.inr ⟨?_, ?_⟩
            · simp only [Finset.mem_coe, patchEdgeSet, List.mem_toFinset, List.mem_map]
              exact ⟨(a, b), hab, Sym2.eq_swap⟩
            · intro hEq
              have hc := congrArg comp hEq
              rw [hclasses b, hclasses a] at hc
              exact hvalid.cross (a, b) hab hc.symm
          exact (hwithin u (pt b) (hu.trans (hb.symm.trans (hclasses b).symm))).trans
            (hadj.reachable.trans
              (hwithin (pt a) v ((hclasses a).trans (ha.trans hv.symm))))
      have hlift : ∀ {q r}, Relation.ReflTransGen (qAdj cls E) q r →
          ∀ u v, comp u = q → comp v = r → (patchGraph F pt E).Reachable u v := by
        intro q r h
        induction h with
        | refl => exact fun u v hu hv => hwithin u v (hu.trans hv.symm)
        | tail _ hqr ih =>
          intro u v hu hv
          obtain ⟨⟨a, b⟩, hab, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ := hqr
          · exact (ih u (pt a) hu ((hclasses a).trans ha)).trans
              (hstep _ _ ⟨(a, b), hab, Or.inl ⟨ha, hb⟩⟩ (pt a) v ((hclasses a).trans ha) hv)
          · exact (ih u (pt b) hu ((hclasses b).trans hb)).trans
              (hstep _ _ ⟨(a, b), hab, Or.inr ⟨ha, hb⟩⟩ (pt b) v ((hclasses b).trans hb) hv)
      refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨pt 0, fun u => ?_⟩
      exact hlift (hvalid.conn (cls 0) (comp u)) (pt 0) u (hclasses 0) rfl
    · have hEset : (patchGraph F pt E).edgeSet =
          F.edgeSet ∪ (patchEdgeSet pt E : Set (Sym2 (Vertex n))) :=
        patchGraph_edgeSet hclasses hvalid.cross (F := F)
      have hFfin : (Finset.univ.filter fun e : Sym2 (Vertex n) => e ∈ (patchGraph F pt E).edgeSet) =
          (Finset.univ.filter fun e : Sym2 (Vertex n) => e ∈ F.edgeSet) ∪ patchEdgeSet pt E := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hEset,
          Set.mem_union, Finset.mem_coe]
      have hdisj : Disjoint
          (Finset.univ.filter fun e : Sym2 (Vertex n) => e ∈ F.edgeSet)
          (patchEdgeSet pt E) := by
        rw [Finset.disjoint_left]
        intro e heF heP
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at heF
        exact patchEdgeSet_disjoint_forest hrespect hclasses hvalid.cross heP heF
      have hcardG : Nat.card (patchGraph F pt E).edgeSet =
          Nat.card F.edgeSet + (patchEdgeSet pt E).card := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          Fintype.card_subtype, Fintype.card_subtype, hFfin, Finset.card_union_of_disjoint hdisj]
      rw [hcardG, patchEdgeSet_card (cubePoint_injective v₀ h01 h02 h12) hvalid,
        card_vertex, hFcard]
      have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega

/-- One elementary slide between two valid stages `E₁, E₂` that replace `(a, b)` by its
translation `(xorFin8 a s, xorFin8 b s)` along `s ≠ dir(a, b)`. -/
theorem quotient_edgeSlide_step {n k : ℕ} [NeZero k]
    {F : SimpleGraph (Vertex n)} {hFle : F ≤ hypercube n}
    {hFcard : Nat.card F.edgeSet + (k - 1) = 2 ^ n - 1}
    {comp : Vertex n → Fin k}
    {hinside : ∀ u v, comp u = comp v → F.Reachable u v}
    {hrespect : ∀ u v, F.Adj u v → comp u = comp v}
    {v₀ : Vertex n} {d₀ d₁ d₂ : Fin n} {h01 : d₀ ≠ d₁} {h02 : d₀ ≠ d₂} {h12 : d₁ ≠ d₂}
    {cls : Fin 8 → Fin k} {hclasses : ∀ p, comp (cubePoint v₀ d₀ d₁ d₂ p) = cls p}
    {E₁ E₂ : List (Fin 8 × Fin 8)} (h1 : ValidStage cls E₁) (h2 : ValidStage cls E₂)
    (a : Fin 8) (dir s : Fin 3) (hds : dir ≠ s)
    (hE₁ : E₁.map (fun uv => s(uv.1, uv.2)) =
      s(a, xorFin8 a dir) :: (E₁.tail.map (fun uv => s(uv.1, uv.2))))
    (hE₂ : E₂.map (fun uv => s(uv.1, uv.2)) =
      s(xorFin8 a s, xorFin8 (xorFin8 a dir) s) :: (E₁.tail.map (fun uv => s(uv.1, uv.2)))) :
    EdgeSlide
      (quotientTree F hFle hFcard comp hinside hrespect v₀ h01 h02 h12 cls hclasses E₁ h1)
      (quotientTree F hFle hFcard comp hinside hrespect v₀ h01 h02 h12 cls hclasses E₂ h2) := by
  let pt := cubePoint v₀ d₀ d₁ d₂
  let ds : Fin 3 → Fin n := ![d₀, d₁, d₂]
  have hds_ne : ds dir ≠ ds s := by
    fin_cases dir <;> fin_cases s <;> simp [ds] at hds ⊢ <;>
      first | exact h01 | exact h02 | exact h12 | exact h01.symm | exact h02.symm | exact h12.symm
  refine ⟨pt a, ds dir, ds s, hds_ne, ?_, ?_⟩
  · have hmem : s(pt a, flip (pt a) (ds dir)) ∈ patchEdgeSet pt E₁ := by
      have hpt1 : flip (pt a) (ds dir) = pt (xorFin8 a dir) :=
        (cubePoint_xorFin8 v₀ h01 h02 h12 a dir).symm
      rw [hpt1]
      simp only [patchEdgeSet, List.mem_toFinset]
      have hcomp : E₁.map (fun uv => s(pt uv.1, pt uv.2)) =
          (E₁.map (fun uv => s(uv.1, uv.2))).map (Sym2.map pt) := by
        rw [List.map_map]; rfl
      rw [hcomp, hE₁]
      simp
    have heSet : (patchGraph F pt E₁).edgeSet =
        F.edgeSet ∪ (patchEdgeSet pt E₁ : Set (Sym2 (Vertex n))) :=
      patchGraph_edgeSet hclasses h1.cross (F := F)
    change s(pt a, flip (pt a) (ds dir)) ∈ (patchGraph F pt E₁).edgeSet
    rw [heSet]
    exact Or.inr hmem
  · have hSet1 : (patchGraph F pt E₁).edgeSet =
        F.edgeSet ∪ (patchEdgeSet pt E₁ : Set (Sym2 (Vertex n))) :=
      patchGraph_edgeSet hclasses h1.cross (F := F)
    have hSet2 : (patchGraph F pt E₂).edgeSet =
        F.edgeSet ∪ (patchEdgeSet pt E₂ : Set (Sym2 (Vertex n))) :=
      patchGraph_edgeSet hclasses h2.cross (F := F)
    change (patchGraph F pt E₂).edgeSet =
      insert s(flip (pt a) (ds s), flip (flip (pt a) (ds dir)) (ds s))
        ((patchGraph F pt E₁).edgeSet \ {s(pt a, flip (pt a) (ds dir))})
    rw [hSet1, hSet2]
    have hpt1 : flip (pt a) (ds dir) = pt (xorFin8 a dir) :=
      (cubePoint_xorFin8 v₀ h01 h02 h12 a dir).symm
    have hpt2 : flip (pt a) (ds s) = pt (xorFin8 a s) :=
      (cubePoint_xorFin8 v₀ h01 h02 h12 a s).symm
    have hpt3 : flip (flip (pt a) (ds dir)) (ds s) = pt (xorFin8 (xorFin8 a dir) s) := by
      rw [hpt1]
      exact (cubePoint_xorFin8 v₀ h01 h02 h12 (xorFin8 a dir) s).symm
    rw [hpt3, hpt1, hpt2]
    have hinj := cubePoint_injective v₀ h01 h02 h12
    have hmap1 : E₁.map (fun uv => s(pt uv.1, pt uv.2)) =
        s(pt a, pt (xorFin8 a dir)) :: (E₁.tail.map (fun uv => s(pt uv.1, pt uv.2))) := by
      have hcomp : E₁.map (fun uv => s(pt uv.1, pt uv.2)) =
          (E₁.map (fun uv => s(uv.1, uv.2))).map (Sym2.map pt) := by rw [List.map_map]; rfl
      have hcompT : E₁.tail.map (fun uv => s(pt uv.1, pt uv.2)) =
          (E₁.tail.map (fun uv => s(uv.1, uv.2))).map (Sym2.map pt) := by rw [List.map_map]; rfl
      rw [hcomp, hE₁, List.map_cons, ← hcompT]
      rfl
    have hmap2 : E₂.map (fun uv => s(pt uv.1, pt uv.2)) =
        s(pt (xorFin8 a s), pt (xorFin8 (xorFin8 a dir) s)) ::
          (E₁.tail.map (fun uv => s(pt uv.1, pt uv.2))) := by
      have hcomp : E₂.map (fun uv => s(pt uv.1, pt uv.2)) =
          (E₂.map (fun uv => s(uv.1, uv.2))).map (Sym2.map pt) := by rw [List.map_map]; rfl
      have hcompT : E₁.tail.map (fun uv => s(pt uv.1, pt uv.2)) =
          (E₁.tail.map (fun uv => s(uv.1, uv.2))).map (Sym2.map pt) := by rw [List.map_map]; rfl
      rw [hcomp, hE₂, List.map_cons, ← hcompT]
      rfl
    have hnotmem_tail : s(pt a, pt (xorFin8 a dir)) ∉
        E₁.tail.map (fun uv => s(pt uv.1, pt uv.2)) := by
      have hnd := h1.nodup_sym2.map (Sym2.map.injective hinj)
      have hcomp : (E₁.map (fun uv => s(uv.1, uv.2))).map (Sym2.map pt) =
          E₁.map (fun uv => s(pt uv.1, pt uv.2)) := by rw [List.map_map]; rfl
      rw [hcomp, hmap1, List.nodup_cons] at hnd
      exact hnd.1
    have hnotmem_F : s(pt a, pt (xorFin8 a dir)) ∉ F.edgeSet := by
      apply patchEdgeSet_disjoint_forest hrespect hclasses h1.cross (point := pt)
      simp only [patchEdgeSet, List.mem_toFinset, hmap1, List.mem_cons, true_or]
    ext e
    simp only [Set.mem_union, Finset.mem_coe, patchEdgeSet, List.mem_toFinset, hmap1, hmap2,
      List.mem_cons, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (hF | rfl | ht)
      · exact Or.inr ⟨Or.inl hF, fun hEq => hnotmem_F (hEq ▸ hF)⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨Or.inr (Or.inr ht), fun hEq => hnotmem_tail (hEq ▸ ht)⟩
    · rintro (rfl | ⟨hF | (rfl | ht), hne⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hF
      · exact (hne rfl).elim
      · exact Or.inr (Or.inr ht)

/-- Helper: reordering edges in a patch yields the exact same `quotientTree`. -/
theorem quotientTree_eq_of_perm {n k : ℕ} [NeZero k]
    {F : SimpleGraph (Vertex n)} {hFle : F ≤ hypercube n}
    {hFcard : Nat.card F.edgeSet + (k - 1) = 2 ^ n - 1}
    {comp : Vertex n → Fin k}
    {hinside : ∀ u v, comp u = comp v → F.Reachable u v}
    {hrespect : ∀ u v, F.Adj u v → comp u = comp v}
    {v₀ : Vertex n} {d₀ d₁ d₂ : Fin n} {h01 : d₀ ≠ d₁} {h02 : d₀ ≠ d₂} {h12 : d₁ ≠ d₂}
    {cls : Fin 8 → Fin k} {hclasses : ∀ p, comp (cubePoint v₀ d₀ d₁ d₂ p) = cls p}
    {E₁ E₂ : List (Fin 8 × Fin 8)} (h1 : ValidStage cls E₁) (h2 : ValidStage cls E₂)
    (hset : ∀ e : Sym2 (Fin 8),
      e ∈ E₁.map (fun uv => s(uv.1, uv.2)) ↔ e ∈ E₂.map (fun uv => s(uv.1, uv.2))) :
    quotientTree F hFle hFcard comp hinside hrespect v₀ h01 h02 h12 cls hclasses E₁ h1 =
    quotientTree F hFle hFcard comp hinside hrespect v₀ h01 h02 h12 cls hclasses E₂ h2 := by
  apply SpanningTree.ext_edgeSet
  change (patchGraph F (cubePoint v₀ d₀ d₁ d₂) E₁).edgeSet =
    (patchGraph F (cubePoint v₀ d₀ d₁ d₂) E₂).edgeSet
  rw [patchGraph_edgeSet hclasses h1.cross, patchGraph_edgeSet hclasses h2.cross]
  have hp : patchEdgeSet (cubePoint v₀ d₀ d₁ d₂) E₁ = patchEdgeSet (cubePoint v₀ d₀ d₁ d₂) E₂ := by
    ext e
    simp only [patchEdgeSet, List.mem_toFinset]
    have hcomp : ∀ E : List (Fin 8 × Fin 8),
        E.map (fun uv => s(cubePoint v₀ d₀ d₁ d₂ uv.1, cubePoint v₀ d₀ d₁ d₂ uv.2)) =
        (E.map (fun uv => s(uv.1, uv.2))).map (Sym2.map (cubePoint v₀ d₀ d₁ d₂)) := by
      intro E; rw [List.map_map]; rfl
    rw [hcomp E₁, hcomp E₂, List.mem_map, List.mem_map]
    exact ⟨fun ⟨x, hx, hEq⟩ => ⟨x, (hset x).mp hx, hEq⟩,
      fun ⟨x, hx, hEq⟩ => ⟨x, (hset x).mpr hx, hEq⟩⟩
  rw [hp]

/-! #### Concrete verified quotient slide sequences -/

private theorem qAdj_symm {k : ℕ} {cls : Fin 8 → Fin k} {E : List (Fin 8 × Fin 8)}
    {q r : Fin k} (h : qAdj cls E q r) : qAdj cls E r q := by
  obtain ⟨uv, huv, h1 | h2⟩ := h
  · exact ⟨uv, huv, Or.inr h1⟩
  · exact ⟨uv, huv, Or.inl h2⟩

private theorem qReach_symm {k : ℕ} {cls : Fin 8 → Fin k} {E : List (Fin 8 × Fin 8)}
    {q r : Fin k} (h : Relation.ReflTransGen (qAdj cls E) q r) :
    Relation.ReflTransGen (qAdj cls E) r q := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact (Relation.ReflTransGen.single (qAdj_symm hstep)).trans ih

private theorem qReach_of_all_to_zero {k : ℕ} [NeZero k] {cls : Fin 8 → Fin k}
    {E : List (Fin 8 × Fin 8)}
    (h0 : ∀ q : Fin k, Relation.ReflTransGen (qAdj cls E) q 0) :
    ∀ q r : Fin k, Relation.ReflTransGen (qAdj cls E) q r :=
  fun q r => (h0 q).trans (qReach_symm (h0 r))

private theorem qReach_mono {k : ℕ} {cls : Fin 8 → Fin k} {E₁ E₂ : List (Fin 8 × Fin 8)}
    (hsub : ∀ uv ∈ E₁, uv ∈ E₂) {q r : Fin k}
    (h : Relation.ReflTransGen (qAdj cls E₁) q r) :
    Relation.ReflTransGen (qAdj cls E₂) q r := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    obtain ⟨uv, huv, hh⟩ := hstep
    exact ih.tail ⟨uv, hsub uv huv, hh⟩

private theorem qStep {k : ℕ} {cls : Fin 8 → Fin k} {E : List (Fin 8 × Fin 8)}
    {q r : Fin k} (uv : Fin 8 × Fin 8) (hmem : uv ∈ E)
    (h : (cls uv.1 = q ∧ cls uv.2 = r) ∨ (cls uv.1 = r ∧ cls uv.2 = q)) :
    Relation.ReflTransGen (qAdj cls E) q r :=
  Relation.ReflTransGen.single ⟨uv, hmem, h⟩

/-- Quotient Stage validity for the 7-class 4-slide Forest V-move (`cls = ![0,1,0,2,3,4,5,6]`). -/
def vmoveCls : Fin 8 → Fin 7 := ![0, 1, 0, 2, 3, 4, 5, 6]

def vmoveS0 : List (Fin 8 × Fin 8) := [(0, 1), (1, 3), (4, 5), (0, 4), (2, 6), (3, 7)]
def vmoveS1 : List (Fin 8 × Fin 8) := [(2, 3), (1, 3), (4, 5), (0, 4), (2, 6), (3, 7)]
def vmoveS2 : List (Fin 8 × Fin 8) := [(6, 7), (1, 3), (4, 5), (0, 4), (2, 6), (3, 7)]
def vmoveS2' : List (Fin 8 × Fin 8) := [(3, 7), (6, 7), (1, 3), (4, 5), (0, 4), (2, 6)]
def vmoveS3 : List (Fin 8 × Fin 8) := [(1, 5), (6, 7), (1, 3), (4, 5), (0, 4), (2, 6)]
def vmoveS3' : List (Fin 8 × Fin 8) := [(4, 5), (1, 5), (6, 7), (1, 3), (0, 4), (2, 6)]
def vmoveS4 : List (Fin 8 × Fin 8) := [(0, 1), (1, 5), (6, 7), (1, 3), (0, 4), (2, 6)]

theorem valid_vmoveS0 : ValidStage vmoveCls vmoveS0 := by
  refine ⟨rfl, ?_, ?_, by decide, qReach_of_all_to_zero ?_⟩
  · intro uv huv; rcases List.mem_cons.mp huv with rfl | huv
    · exact ⟨0, by decide⟩
    · rcases List.mem_cons.mp huv with rfl | huv
      · exact ⟨1, by decide⟩
      · rcases List.mem_cons.mp huv with rfl | huv
        · exact ⟨0, by decide⟩
        · rcases List.mem_cons.mp huv with rfl | huv
          · exact ⟨2, by decide⟩
          · rcases List.mem_cons.mp huv with rfl | huv
            · exact ⟨2, by decide⟩
            · rcases List.mem_singleton.mp huv with rfl
              exact ⟨2, by decide⟩
  · intro uv huv; simp only [vmoveS0, List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro q
    have e01 : Relation.ReflTransGen (qAdj vmoveCls vmoveS0) 1 0 :=
      qStep (0, 1) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e12 : Relation.ReflTransGen (qAdj vmoveCls vmoveS0) 2 1 :=
      qStep (1, 3) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e03 : Relation.ReflTransGen (qAdj vmoveCls vmoveS0) 3 0 :=
      qStep (0, 4) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e34 : Relation.ReflTransGen (qAdj vmoveCls vmoveS0) 4 3 :=
      qStep (4, 5) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e05 : Relation.ReflTransGen (qAdj vmoveCls vmoveS0) 5 0 :=
      qStep (2, 6) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e26 : Relation.ReflTransGen (qAdj vmoveCls vmoveS0) 6 2 :=
      qStep (3, 7) (by decide) (Or.inr ⟨rfl, rfl⟩)
    fin_cases q
    · exact .refl
    · exact e01
    · exact e12.trans e01
    · exact e03
    · exact e34.trans e03
    · exact e05
    · exact e26.trans (e12.trans e01)

private theorem valid_vmoveS1 : ValidStage vmoveCls vmoveS1 := by
  refine ⟨rfl, ?_, ?_, by decide, qReach_of_all_to_zero ?_⟩
  · intro uv huv; simp only [vmoveS1, List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
  · intro uv huv; simp only [vmoveS1, List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro q
    have e02 : Relation.ReflTransGen (qAdj vmoveCls vmoveS1) 2 0 :=
      qStep (2, 3) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e12 : Relation.ReflTransGen (qAdj vmoveCls vmoveS1) 1 2 :=
      qStep (1, 3) (by decide) (Or.inl ⟨rfl, rfl⟩)
    have e03 : Relation.ReflTransGen (qAdj vmoveCls vmoveS1) 3 0 :=
      qStep (0, 4) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e34 : Relation.ReflTransGen (qAdj vmoveCls vmoveS1) 4 3 :=
      qStep (4, 5) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e05 : Relation.ReflTransGen (qAdj vmoveCls vmoveS1) 5 0 :=
      qStep (2, 6) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e26 : Relation.ReflTransGen (qAdj vmoveCls vmoveS1) 6 2 :=
      qStep (3, 7) (by decide) (Or.inr ⟨rfl, rfl⟩)
    fin_cases q
    · exact .refl
    · exact e12.trans e02
    · exact e02
    · exact e03
    · exact e34.trans e03
    · exact e05
    · exact e26.trans e02

private theorem valid_vmoveS2 : ValidStage vmoveCls vmoveS2 := by
  refine ⟨rfl, ?_, ?_, by decide, qReach_of_all_to_zero ?_⟩
  · intro uv huv; simp only [vmoveS2, List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
  · intro uv huv; simp only [vmoveS2, List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro q
    have e50 : Relation.ReflTransGen (qAdj vmoveCls vmoveS2) 5 0 :=
      qStep (2, 6) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e65 : Relation.ReflTransGen (qAdj vmoveCls vmoveS2) 6 5 :=
      qStep (6, 7) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e26 : Relation.ReflTransGen (qAdj vmoveCls vmoveS2) 2 6 :=
      qStep (3, 7) (by decide) (Or.inl ⟨rfl, rfl⟩)
    have e12 : Relation.ReflTransGen (qAdj vmoveCls vmoveS2) 1 2 :=
      qStep (1, 3) (by decide) (Or.inl ⟨rfl, rfl⟩)
    have e30 : Relation.ReflTransGen (qAdj vmoveCls vmoveS2) 3 0 :=
      qStep (0, 4) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e43 : Relation.ReflTransGen (qAdj vmoveCls vmoveS2) 4 3 :=
      qStep (4, 5) (by decide) (Or.inr ⟨rfl, rfl⟩)
    fin_cases q
    · exact .refl
    · exact e12.trans (e26.trans (e65.trans e50))
    · exact e26.trans (e65.trans e50)
    · exact e30
    · exact e43.trans e30
    · exact e50
    · exact e65.trans e50

private theorem valid_vmoveS2' : ValidStage vmoveCls vmoveS2' := by
  refine ⟨rfl, ?_, ?_, by decide, ?_⟩
  · intro uv huv; exact valid_vmoveS2.cube uv (by
      simp only [vmoveS2', vmoveS2, List.mem_cons, List.not_mem_nil, or_false] at huv ⊢; tauto)
  · intro uv huv; exact valid_vmoveS2.cross uv (by
      simp only [vmoveS2', vmoveS2, List.mem_cons, List.not_mem_nil, or_false] at huv ⊢; tauto)
  · intro q r
    exact qReach_mono (fun uv huv => by
      simp only [vmoveS2', vmoveS2, List.mem_cons, List.not_mem_nil, or_false] at huv ⊢; tauto)
      (valid_vmoveS2.conn q r)

private theorem valid_vmoveS3 : ValidStage vmoveCls vmoveS3 := by
  refine ⟨rfl, ?_, ?_, by decide, qReach_of_all_to_zero ?_⟩
  · intro uv huv; simp only [vmoveS3, List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
  · intro uv huv; simp only [vmoveS3, List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro q
    have e30 : Relation.ReflTransGen (qAdj vmoveCls vmoveS3) 3 0 :=
      qStep (0, 4) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e43 : Relation.ReflTransGen (qAdj vmoveCls vmoveS3) 4 3 :=
      qStep (4, 5) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e14 : Relation.ReflTransGen (qAdj vmoveCls vmoveS3) 1 4 :=
      qStep (1, 5) (by decide) (Or.inl ⟨rfl, rfl⟩)
    have e21 : Relation.ReflTransGen (qAdj vmoveCls vmoveS3) 2 1 :=
      qStep (1, 3) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e50 : Relation.ReflTransGen (qAdj vmoveCls vmoveS3) 5 0 :=
      qStep (2, 6) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e65 : Relation.ReflTransGen (qAdj vmoveCls vmoveS3) 6 5 :=
      qStep (6, 7) (by decide) (Or.inr ⟨rfl, rfl⟩)
    fin_cases q
    · exact .refl
    · exact e14.trans (e43.trans e30)
    · exact e21.trans (e14.trans (e43.trans e30))
    · exact e30
    · exact e43.trans e30
    · exact e50
    · exact e65.trans e50

private theorem valid_vmoveS3' : ValidStage vmoveCls vmoveS3' := by
  refine ⟨rfl, ?_, ?_, by decide, ?_⟩
  · intro uv huv; exact valid_vmoveS3.cube uv (by
      simp only [vmoveS3', vmoveS3, List.mem_cons, List.not_mem_nil, or_false] at huv ⊢; tauto)
  · intro uv huv; exact valid_vmoveS3.cross uv (by
      simp only [vmoveS3', vmoveS3, List.mem_cons, List.not_mem_nil, or_false] at huv ⊢; tauto)
  · intro q r
    exact qReach_mono (fun uv huv => by
      simp only [vmoveS3', vmoveS3, List.mem_cons, List.not_mem_nil, or_false] at huv ⊢; tauto)
      (valid_vmoveS3.conn q r)

theorem valid_vmoveS4 : ValidStage vmoveCls vmoveS4 := by
  refine ⟨rfl, ?_, ?_, by decide, qReach_of_all_to_zero ?_⟩
  · intro uv huv; simp only [vmoveS4, List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
  · intro uv huv; simp only [vmoveS4, List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro q
    have e10 : Relation.ReflTransGen (qAdj vmoveCls vmoveS4) 1 0 :=
      qStep (0, 1) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e21 : Relation.ReflTransGen (qAdj vmoveCls vmoveS4) 2 1 :=
      qStep (1, 3) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e41 : Relation.ReflTransGen (qAdj vmoveCls vmoveS4) 4 1 :=
      qStep (1, 5) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e30 : Relation.ReflTransGen (qAdj vmoveCls vmoveS4) 3 0 :=
      qStep (0, 4) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e50 : Relation.ReflTransGen (qAdj vmoveCls vmoveS4) 5 0 :=
      qStep (2, 6) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e65 : Relation.ReflTransGen (qAdj vmoveCls vmoveS4) 6 5 :=
      qStep (6, 7) (by decide) (Or.inr ⟨rfl, rfl⟩)
    fin_cases q
    · exact .refl
    · exact e10
    · exact e21.trans e10
    · exact e30
    · exact e41.trans e10
    · exact e50
    · exact e65.trans e50

/-- 7-class 4-slide Forest V-move: replaces `(4, 5)` by `(6, 7)` while restoring `(0, 1), (1, 3)`. -/
theorem quotient_forest_vmove {n : ℕ}
    (F : SimpleGraph (Vertex n)) (hFle : F ≤ hypercube n)
    (hFcard : Nat.card F.edgeSet + 6 = 2 ^ n - 1)
    (comp : Vertex n → Fin 7)
    (hinside : ∀ u v, comp u = comp v → F.Reachable u v)
    (hrespect : ∀ u v, F.Adj u v → comp u = comp v)
    (v₀ : Vertex n) {d₀ d₁ d₂ : Fin n} (h01 : d₀ ≠ d₁) (h02 : d₀ ≠ d₂) (h12 : d₁ ≠ d₂)
    (hclasses : ∀ p, comp (cubePoint v₀ d₀ d₁ d₂ p) = vmoveCls p) :
    SlideReachable
      (quotientTree F hFle hFcard comp hinside hrespect v₀ h01 h02 h12 vmoveCls hclasses vmoveS0 valid_vmoveS0)
      (quotientTree F hFle hFcard comp hinside hrespect v₀ h01 h02 h12 vmoveCls hclasses vmoveS4 valid_vmoveS4) := by
  have step1 := quotient_edgeSlide_step valid_vmoveS0 valid_vmoveS1 0 0 1 (by decide)
    (by decide) (by decide)
    (F := F) (hFle := hFle) (hFcard := hFcard) (comp := comp) (hinside := hinside)
    (hrespect := hrespect) (v₀ := v₀) (h01 := h01) (h02 := h02) (h12 := h12) (hclasses := hclasses)
  have step2 := quotient_edgeSlide_step valid_vmoveS1 valid_vmoveS2 2 0 2 (by decide)
    (by decide) (by decide)
    (F := F) (hFle := hFle) (hFcard := hFcard) (comp := comp) (hinside := hinside)
    (hrespect := hrespect) (v₀ := v₀) (h01 := h01) (h02 := h02) (h12 := h12) (hclasses := hclasses)
  have eq2 : quotientTree F hFle hFcard comp hinside hrespect v₀ h01 h02 h12 vmoveCls hclasses vmoveS2 valid_vmoveS2 =
      quotientTree F hFle hFcard comp hinside hrespect v₀ h01 h02 h12 vmoveCls hclasses vmoveS2' valid_vmoveS2' :=
    quotientTree_eq_of_perm valid_vmoveS2 valid_vmoveS2' (fun e => by
      simp only [vmoveS2, vmoveS2', List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]; tauto)
  have step3 := quotient_edgeSlide_step valid_vmoveS2' valid_vmoveS3 3 2 1 (by decide)
    (by decide) (by decide)
    (F := F) (hFle := hFle) (hFcard := hFcard) (comp := comp) (hinside := hinside)
    (hrespect := hrespect) (v₀ := v₀) (h01 := h01) (h02 := h02) (h12 := h12) (hclasses := hclasses)
  have eq3 : quotientTree F hFle hFcard comp hinside hrespect v₀ h01 h02 h12 vmoveCls hclasses vmoveS3 valid_vmoveS3 =
      quotientTree F hFle hFcard comp hinside hrespect v₀ h01 h02 h12 vmoveCls hclasses vmoveS3' valid_vmoveS3' :=
    quotientTree_eq_of_perm valid_vmoveS3 valid_vmoveS3' (fun e => by
      simp only [vmoveS3, vmoveS3', List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]; tauto)
  have step4 := quotient_edgeSlide_step valid_vmoveS3' valid_vmoveS4 4 0 2 (by decide)
    (by decide) (by decide)
    (F := F) (hFle := hFle) (hFcard := hFcard) (comp := comp) (hinside := hinside)
    (hrespect := hrespect) (v₀ := v₀) (h01 := h01) (h02 := h02) (h12 := h12) (hclasses := hclasses)
  refine (Relation.ReflTransGen.single step1).trans ?_
  refine (Relation.ReflTransGen.single step2).trans ?_
  rw [eq2]
  refine (Relation.ReflTransGen.single step3).trans ?_
  rw [eq3]
  exact Relation.ReflTransGen.single step4

/-- 5-class Universal Exchange labeling: `0 ↦ 1` (`F_1`), `1,2,3 ↦ 0` (`F_2`),
`4 ↦ 3` (`K_u`), `5 ↦ 2` (`K_v`), `6 ↦ 4` (`P`), `7 ↦ c7` (`c7 ∈ {0, 2, 3, 4}`). -/
def exchCls (c7 : Fin 5) : Fin 8 → Fin 5 := ![1, 0, 0, 0, 3, 2, 4, c7]

def exchStart : List (Fin 8 × Fin 8) := [(0, 2), (4, 5), (0, 4), (2, 6)]
def exchA1 : List (Fin 8 × Fin 8) := [(4, 6), (4, 5), (0, 4), (2, 6)]
def exchA2 : List (Fin 8 × Fin 8) := [(5, 7), (4, 5), (0, 4), (2, 6)]
def exchA2' : List (Fin 8 × Fin 8) := [(4, 5), (5, 7), (0, 4), (2, 6)]
def exchAEnd : List (Fin 8 × Fin 8) := [(0, 1), (5, 7), (0, 4), (2, 6)]

def exchB1' : List (Fin 8 × Fin 8) := [(2, 6), (4, 6), (4, 5), (0, 4)]
def exchB2 : List (Fin 8 × Fin 8) := [(3, 7), (4, 6), (4, 5), (0, 4)]
def exchB2' : List (Fin 8 × Fin 8) := [(4, 5), (3, 7), (4, 6), (0, 4)]
def exchBEnd : List (Fin 8 × Fin 8) := [(0, 1), (3, 7), (4, 6), (0, 4)]

def exchC3 : List (Fin 8 × Fin 8) := [(1, 5), (4, 6), (4, 5), (0, 4)]
def exchC3' : List (Fin 8 × Fin 8) := [(4, 5), (1, 5), (4, 6), (0, 4)]
def exchCEnd : List (Fin 8 × Fin 8) := [(0, 1), (1, 5), (4, 6), (0, 4)]

theorem valid_exchStart (c7 : Fin 5) : ValidStage (exchCls c7) exchStart := by
  refine ⟨rfl, ?_, ?_, by decide, qReach_of_all_to_zero ?_⟩
  · intro uv huv; simp only [exchStart, List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with rfl | rfl | rfl | rfl
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
  · intro uv huv; simp only [exchStart, List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with rfl | rfl | rfl | rfl <;> simp [exchCls]
  · intro q
    have e10 : Relation.ReflTransGen (qAdj (exchCls c7) exchStart) 1 0 :=
      qStep (0, 2) (by decide) (Or.inl ⟨rfl, rfl⟩)
    have e31 : Relation.ReflTransGen (qAdj (exchCls c7) exchStart) 3 1 :=
      qStep (0, 4) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e23 : Relation.ReflTransGen (qAdj (exchCls c7) exchStart) 2 3 :=
      qStep (4, 5) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e40 : Relation.ReflTransGen (qAdj (exchCls c7) exchStart) 4 0 :=
      qStep (2, 6) (by decide) (Or.inr ⟨rfl, rfl⟩)
    fin_cases q
    · exact .refl
    · exact e10
    · exact e23.trans (e31.trans e10)
    · exact e31.trans e10
    · exact e40

private theorem valid_exchA1 (c7 : Fin 5) : ValidStage (exchCls c7) exchA1 := by
  refine ⟨rfl, ?_, ?_, by decide, qReach_of_all_to_zero ?_⟩
  · intro uv huv; simp only [exchA1, List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with rfl | rfl | rfl | rfl
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
  · intro uv huv; simp only [exchA1, List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with rfl | rfl | rfl | rfl <;> simp [exchCls]
  · intro q
    have e40 : Relation.ReflTransGen (qAdj (exchCls c7) exchA1) 4 0 :=
      qStep (2, 6) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e34 : Relation.ReflTransGen (qAdj (exchCls c7) exchA1) 3 4 :=
      qStep (4, 6) (by decide) (Or.inl ⟨rfl, rfl⟩)
    have e13 : Relation.ReflTransGen (qAdj (exchCls c7) exchA1) 1 3 :=
      qStep (0, 4) (by decide) (Or.inl ⟨rfl, rfl⟩)
    have e23 : Relation.ReflTransGen (qAdj (exchCls c7) exchA1) 2 3 :=
      qStep (4, 5) (by decide) (Or.inr ⟨rfl, rfl⟩)
    fin_cases q
    · exact .refl
    · exact e13.trans (e34.trans e40)
    · exact e23.trans (e34.trans e40)
    · exact e34.trans e40
    · exact e40

private theorem valid_exchA2 {c7 : Fin 5} (hc7 : c7 = 0 ∨ c7 = 4) :
    ValidStage (exchCls c7) exchA2 := by
  refine ⟨rfl, ?_, ?_, by decide, qReach_of_all_to_zero ?_⟩
  · intro uv huv; simp only [exchA2, List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with rfl | rfl | rfl | rfl
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
  · intro uv huv; simp only [exchA2, List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with rfl | rfl | rfl | rfl
    · rcases hc7 with rfl | rfl <;> decide
    · simp [exchCls]
    · simp [exchCls]
    · simp [exchCls]
  · intro q
    have e40 : Relation.ReflTransGen (qAdj (exchCls c7) exchA2) 4 0 :=
      qStep (2, 6) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e20 : Relation.ReflTransGen (qAdj (exchCls c7) exchA2) 2 0 := by
      rcases hc7 with rfl | rfl
      · exact qStep (5, 7) (by decide) (Or.inl ⟨rfl, rfl⟩)
      · exact (qStep (5, 7) (by decide) (Or.inl ⟨rfl, rfl⟩)).trans e40
    have e32 : Relation.ReflTransGen (qAdj (exchCls c7) exchA2) 3 2 :=
      qStep (4, 5) (by decide) (Or.inl ⟨rfl, rfl⟩)
    have e13 : Relation.ReflTransGen (qAdj (exchCls c7) exchA2) 1 3 :=
      qStep (0, 4) (by decide) (Or.inl ⟨rfl, rfl⟩)
    fin_cases q
    · exact .refl
    · exact e13.trans (e32.trans e20)
    · exact e20
    · exact e32.trans e20
    · exact e40

private theorem valid_exchA2' {c7 : Fin 5} (hc7 : c7 = 0 ∨ c7 = 4) :
    ValidStage (exchCls c7) exchA2' := by
  have h := valid_exchA2 hc7
  refine ⟨rfl, ?_, ?_, by decide, ?_⟩
  · intro uv huv; exact h.cube uv (by
      simp only [exchA2', exchA2, List.mem_cons, List.not_mem_nil, or_false] at huv ⊢; tauto)
  · intro uv huv; exact h.cross uv (by
      simp only [exchA2', exchA2, List.mem_cons, List.not_mem_nil, or_false] at huv ⊢; tauto)
  · intro q r
    exact qReach_mono (fun uv huv => by
      simp only [exchA2', exchA2, List.mem_cons, List.not_mem_nil, or_false] at huv ⊢; tauto)
      (h.conn q r)

theorem valid_exchAEnd {c7 : Fin 5} (hc7 : c7 = 0 ∨ c7 = 4) :
    ValidStage (exchCls c7) exchAEnd := by
  refine ⟨rfl, ?_, ?_, by decide, qReach_of_all_to_zero ?_⟩
  · intro uv huv; simp only [exchAEnd, List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with rfl | rfl | rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
  · intro uv huv; simp only [exchAEnd, List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with rfl | rfl | rfl | rfl
    · simp [exchCls]
    · rcases hc7 with rfl | rfl <;> decide
    · simp [exchCls]
    · simp [exchCls]
  · intro q
    have e10 : Relation.ReflTransGen (qAdj (exchCls c7) exchAEnd) 1 0 :=
      qStep (0, 1) (by decide) (Or.inl ⟨rfl, rfl⟩)
    have e31 : Relation.ReflTransGen (qAdj (exchCls c7) exchAEnd) 3 1 :=
      qStep (0, 4) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e40 : Relation.ReflTransGen (qAdj (exchCls c7) exchAEnd) 4 0 :=
      qStep (2, 6) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e20 : Relation.ReflTransGen (qAdj (exchCls c7) exchAEnd) 2 0 := by
      rcases hc7 with rfl | rfl
      · exact qStep (5, 7) (by decide) (Or.inl ⟨rfl, rfl⟩)
      · exact (qStep (5, 7) (by decide) (Or.inl ⟨rfl, rfl⟩)).trans e40
    fin_cases q
    · exact .refl
    · exact e10
    · exact e20
    · exact e31.trans e10
    · exact e40

private theorem valid_exchB1' (c7 : Fin 5) : ValidStage (exchCls c7) exchB1' := by
  have h := valid_exchA1 c7
  refine ⟨rfl, ?_, ?_, by decide, ?_⟩
  · intro uv huv; exact h.cube uv (by
      simp only [exchB1', exchA1, List.mem_cons, List.not_mem_nil, or_false] at huv ⊢; tauto)
  · intro uv huv; exact h.cross uv (by
      simp only [exchB1', exchA1, List.mem_cons, List.not_mem_nil, or_false] at huv ⊢; tauto)
  · intro q r
    exact qReach_mono (fun uv huv => by
      simp only [exchB1', exchA1, List.mem_cons, List.not_mem_nil, or_false] at huv ⊢; tauto)
      (h.conn q r)

private theorem valid_exchB2 {c7 : Fin 5} (hc7 : c7 = 2 ∨ c7 = 3) :
    ValidStage (exchCls c7) exchB2 := by
  refine ⟨rfl, ?_, ?_, by decide, qReach_of_all_to_zero ?_⟩
  · intro uv huv; simp only [exchB2, List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with rfl | rfl | rfl | rfl
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
  · intro uv huv; simp only [exchB2, List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with rfl | rfl | rfl | rfl
    · rcases hc7 with rfl | rfl <;> decide
    · simp [exchCls]
    · simp [exchCls]
    · simp [exchCls]
  · intro q
    have e32 : Relation.ReflTransGen (qAdj (exchCls c7) exchB2) 3 2 :=
      qStep (4, 5) (by decide) (Or.inl ⟨rfl, rfl⟩)
    have e23 : Relation.ReflTransGen (qAdj (exchCls c7) exchB2) 2 3 :=
      qStep (4, 5) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e13 : Relation.ReflTransGen (qAdj (exchCls c7) exchB2) 1 3 :=
      qStep (0, 4) (by decide) (Or.inl ⟨rfl, rfl⟩)
    have e43 : Relation.ReflTransGen (qAdj (exchCls c7) exchB2) 4 3 :=
      qStep (4, 6) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e30 : Relation.ReflTransGen (qAdj (exchCls c7) exchB2) 3 0 := by
      rcases hc7 with rfl | rfl
      · exact e32.trans (qStep (3, 7) (by decide) (Or.inr ⟨rfl, rfl⟩))
      · exact qStep (3, 7) (by decide) (Or.inr ⟨rfl, rfl⟩)
    fin_cases q
    · exact .refl
    · exact e13.trans e30
    · exact e23.trans e30
    · exact e30
    · exact e43.trans e30

private theorem valid_exchB2' : ValidStage (exchCls 2) exchB2' := by
  have h := valid_exchB2 (Or.inl rfl)
  refine ⟨rfl, ?_, ?_, by decide, ?_⟩
  · intro uv huv; exact h.cube uv (by
      simp only [exchB2', exchB2, List.mem_cons, List.not_mem_nil, or_false] at huv ⊢; tauto)
  · intro uv huv; exact h.cross uv (by
      simp only [exchB2', exchB2, List.mem_cons, List.not_mem_nil, or_false] at huv ⊢; tauto)
  · intro q r
    exact qReach_mono (fun uv huv => by
      simp only [exchB2', exchB2, List.mem_cons, List.not_mem_nil, or_false] at huv ⊢; tauto)
      (h.conn q r)

theorem valid_exchBEnd : ValidStage (exchCls 2) exchBEnd := by
  refine ⟨rfl, ?_, ?_, by decide, qReach_of_all_to_zero ?_⟩
  · intro uv huv; simp only [exchBEnd, List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with rfl | rfl | rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
  · intro uv huv; simp only [exchBEnd, List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with rfl | rfl | rfl | rfl <;> decide
  · intro q
    have e10 : Relation.ReflTransGen (qAdj (exchCls 2) exchBEnd) 1 0 :=
      qStep (0, 1) (by decide) (Or.inl ⟨rfl, rfl⟩)
    have e20 : Relation.ReflTransGen (qAdj (exchCls 2) exchBEnd) 2 0 :=
      qStep (3, 7) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e31 : Relation.ReflTransGen (qAdj (exchCls 2) exchBEnd) 3 1 :=
      qStep (0, 4) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e43 : Relation.ReflTransGen (qAdj (exchCls 2) exchBEnd) 4 3 :=
      qStep (4, 6) (by decide) (Or.inr ⟨rfl, rfl⟩)
    fin_cases q
    · exact .refl
    · exact e10
    · exact e20
    · exact e31.trans e10
    · exact e43.trans (e31.trans e10)

private theorem valid_exchC3 : ValidStage (exchCls 3) exchC3 := by
  refine ⟨rfl, ?_, ?_, by decide, qReach_of_all_to_zero ?_⟩
  · intro uv huv; simp only [exchC3, List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with rfl | rfl | rfl | rfl
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
  · intro uv huv; simp only [exchC3, List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with rfl | rfl | rfl | rfl <;> decide
  · intro q
    have e20 : Relation.ReflTransGen (qAdj (exchCls 3) exchC3) 2 0 :=
      qStep (1, 5) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e32 : Relation.ReflTransGen (qAdj (exchCls 3) exchC3) 3 2 :=
      qStep (4, 5) (by decide) (Or.inl ⟨rfl, rfl⟩)
    have e13 : Relation.ReflTransGen (qAdj (exchCls 3) exchC3) 1 3 :=
      qStep (0, 4) (by decide) (Or.inl ⟨rfl, rfl⟩)
    have e43 : Relation.ReflTransGen (qAdj (exchCls 3) exchC3) 4 3 :=
      qStep (4, 6) (by decide) (Or.inr ⟨rfl, rfl⟩)
    fin_cases q
    · exact .refl
    · exact e13.trans (e32.trans e20)
    · exact e20
    · exact e32.trans e20
    · exact e43.trans (e32.trans e20)

private theorem valid_exchC3' : ValidStage (exchCls 3) exchC3' := by
  have h := valid_exchC3
  refine ⟨rfl, ?_, ?_, by decide, ?_⟩
  · intro uv huv; exact h.cube uv (by
      simp only [exchC3', exchC3, List.mem_cons, List.not_mem_nil, or_false] at huv ⊢; tauto)
  · intro uv huv; exact h.cross uv (by
      simp only [exchC3', exchC3, List.mem_cons, List.not_mem_nil, or_false] at huv ⊢; tauto)
  · intro q r
    exact qReach_mono (fun uv huv => by
      simp only [exchC3', exchC3, List.mem_cons, List.not_mem_nil, or_false] at huv ⊢; tauto)
      (h.conn q r)

theorem valid_exchCEnd : ValidStage (exchCls 3) exchCEnd := by
  refine ⟨rfl, ?_, ?_, by decide, qReach_of_all_to_zero ?_⟩
  · intro uv huv; simp only [exchCEnd, List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with rfl | rfl | rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
  · intro uv huv; simp only [exchCEnd, List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with rfl | rfl | rfl | rfl <;> decide
  · intro q
    have e10 : Relation.ReflTransGen (qAdj (exchCls 3) exchCEnd) 1 0 :=
      qStep (0, 1) (by decide) (Or.inl ⟨rfl, rfl⟩)
    have e20 : Relation.ReflTransGen (qAdj (exchCls 3) exchCEnd) 2 0 :=
      qStep (1, 5) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e31 : Relation.ReflTransGen (qAdj (exchCls 3) exchCEnd) 3 1 :=
      qStep (0, 4) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e43 : Relation.ReflTransGen (qAdj (exchCls 3) exchCEnd) 4 3 :=
      qStep (4, 6) (by decide) (Or.inr ⟨rfl, rfl⟩)
    fin_cases q
    · exact .refl
    · exact e10
    · exact e20
    · exact e31.trans e10
    · exact e43.trans (e31.trans e10)

/-- Universal 5-class exchange for ALL `c7 ≠ 1`: replaces lower edge `(0, 2)` (dir `d₁`) by
lower edge `(0, 1)` (dir `d₀`) with no other lower-face edges in the end patch. -/
theorem quotient_exchange_universal {n : ℕ}
    (F : SimpleGraph (Vertex n)) (hFle : F ≤ hypercube n)
    (hFcard : Nat.card F.edgeSet + 4 = 2 ^ n - 1)
    (comp : Vertex n → Fin 5)
    (hinside : ∀ u v, comp u = comp v → F.Reachable u v)
    (hrespect : ∀ u v, F.Adj u v → comp u = comp v)
    (v₀ : Vertex n) {d₀ d₁ d₂ : Fin n} (h01 : d₀ ≠ d₁) (h02 : d₀ ≠ d₂) (h12 : d₁ ≠ d₂)
    (c7 : Fin 5) (hc7 : c7 ≠ 1)
    (hclasses : ∀ p, comp (cubePoint v₀ d₀ d₁ d₂ p) = exchCls c7 p) :
    ∃ (E_end : List (Fin 8 × Fin 8)) (h_end : ValidStage (exchCls c7) E_end),
      SlideReachable
        (quotientTree F hFle hFcard comp hinside hrespect v₀ h01 h02 h12 (exchCls c7) hclasses
          exchStart (valid_exchStart c7))
        (quotientTree F hFle hFcard comp hinside hrespect v₀ h01 h02 h12 (exchCls c7) hclasses
          E_end h_end) ∧
      (0, 1) ∈ E_end ∧
      (∀ uv ∈ E_end, uv.1.1 < 4 → uv.2.1 < 4 → uv = (0, 1)) := by
  fin_cases c7
  · -- c7 = 0: 3 slides via exchA
    refine ⟨exchAEnd, valid_exchAEnd (Or.inl rfl), ?_, by decide, ?_⟩
    · have s1 := quotient_edgeSlide_step (valid_exchStart 0) (valid_exchA1 0) 0 1 2 (by decide)
        (by decide) (by decide)
        (F := F) (hFle := hFle) (hFcard := hFcard) (comp := comp) (hinside := hinside)
        (hrespect := hrespect) (v₀ := v₀) (h01 := h01) (h02 := h02) (h12 := h12) (hclasses := hclasses)
      have s2 := quotient_edgeSlide_step (valid_exchA1 0) (valid_exchA2 (Or.inl rfl)) 4 1 0 (by decide)
        (by decide) (by decide)
        (F := F) (hFle := hFle) (hFcard := hFcard) (comp := comp) (hinside := hinside)
        (hrespect := hrespect) (v₀ := v₀) (h01 := h01) (h02 := h02) (h12 := h12) (hclasses := hclasses)
      have eq2 := quotientTree_eq_of_perm (valid_exchA2 (Or.inl rfl)) (valid_exchA2' (Or.inl rfl))
        (fun e => by simp only [exchA2, exchA2', List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]; tauto)
        (F := F) (hFle := hFle) (hFcard := hFcard) (comp := comp) (hinside := hinside)
        (hrespect := hrespect) (v₀ := v₀) (h01 := h01) (h02 := h02) (h12 := h12) (hclasses := hclasses)
      have s3 := quotient_edgeSlide_step (valid_exchA2' (Or.inl rfl)) (valid_exchAEnd (Or.inl rfl))
        4 0 2 (by decide) (by decide) (by decide)
        (F := F) (hFle := hFle) (hFcard := hFcard) (comp := comp) (hinside := hinside)
        (hrespect := hrespect) (v₀ := v₀) (h01 := h01) (h02 := h02) (h12 := h12) (hclasses := hclasses)
      refine (Relation.ReflTransGen.single s1).trans ((Relation.ReflTransGen.single s2).trans ?_)
      rw [eq2]
      exact Relation.ReflTransGen.single s3
    · intro uv huv h1 h2
      simp only [exchAEnd, List.mem_cons, List.not_mem_nil, or_false] at huv
      rcases huv with rfl | rfl | rfl | rfl <;> first | rfl | (simp at h1 h2)
  · exact (hc7 rfl).elim
  · -- c7 = 2: 3 slides via exchB
    refine ⟨exchBEnd, valid_exchBEnd, ?_, by decide, ?_⟩
    · have s1 := quotient_edgeSlide_step (valid_exchStart 2) (valid_exchA1 2) 0 1 2 (by decide)
        (by decide) (by decide)
        (F := F) (hFle := hFle) (hFcard := hFcard) (comp := comp) (hinside := hinside)
        (hrespect := hrespect) (v₀ := v₀) (h01 := h01) (h02 := h02) (h12 := h12) (hclasses := hclasses)
      have eq1 := quotientTree_eq_of_perm (valid_exchA1 2) (valid_exchB1' 2)
        (fun e => by simp only [exchA1, exchB1', List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]; tauto)
        (F := F) (hFle := hFle) (hFcard := hFcard) (comp := comp) (hinside := hinside)
        (hrespect := hrespect) (v₀ := v₀) (h01 := h01) (h02 := h02) (h12 := h12) (hclasses := hclasses)
      have s2 := quotient_edgeSlide_step (valid_exchB1' 2) (valid_exchB2 (Or.inl rfl)) 2 2 0 (by decide)
        (by decide) (by decide)
        (F := F) (hFle := hFle) (hFcard := hFcard) (comp := comp) (hinside := hinside)
        (hrespect := hrespect) (v₀ := v₀) (h01 := h01) (h02 := h02) (h12 := h12) (hclasses := hclasses)
      have eq2 := quotientTree_eq_of_perm (valid_exchB2 (Or.inl rfl)) valid_exchB2'
        (fun e => by simp only [exchB2, exchB2', List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]; tauto)
        (F := F) (hFle := hFle) (hFcard := hFcard) (comp := comp) (hinside := hinside)
        (hrespect := hrespect) (v₀ := v₀) (h01 := h01) (h02 := h02) (h12 := h12) (hclasses := hclasses)
      have s3 := quotient_edgeSlide_step valid_exchB2' valid_exchBEnd 4 0 2 (by decide)
        (by decide) (by decide)
        (F := F) (hFle := hFle) (hFcard := hFcard) (comp := comp) (hinside := hinside)
        (hrespect := hrespect) (v₀ := v₀) (h01 := h01) (h02 := h02) (h12 := h12) (hclasses := hclasses)
      refine (Relation.ReflTransGen.single s1).trans ?_
      rw [eq1]
      refine (Relation.ReflTransGen.single s2).trans ?_
      rw [eq2]
      exact Relation.ReflTransGen.single s3
    · intro uv huv h1 h2
      simp only [exchBEnd, List.mem_cons, List.not_mem_nil, or_false] at huv
      rcases huv with rfl | rfl | rfl | rfl <;> first | rfl | (simp at h1 h2)
  · -- c7 = 3: 4 slides via exchC
    refine ⟨exchCEnd, valid_exchCEnd, ?_, by decide, ?_⟩
    · have s1 := quotient_edgeSlide_step (valid_exchStart 3) (valid_exchA1 3) 0 1 2 (by decide)
        (by decide) (by decide)
        (F := F) (hFle := hFle) (hFcard := hFcard) (comp := comp) (hinside := hinside)
        (hrespect := hrespect) (v₀ := v₀) (h01 := h01) (h02 := h02) (h12 := h12) (hclasses := hclasses)
      have eq1 := quotientTree_eq_of_perm (valid_exchA1 3) (valid_exchB1' 3)
        (fun e => by simp only [exchA1, exchB1', List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]; tauto)
        (F := F) (hFle := hFle) (hFcard := hFcard) (comp := comp) (hinside := hinside)
        (hrespect := hrespect) (v₀ := v₀) (h01 := h01) (h02 := h02) (h12 := h12) (hclasses := hclasses)
      have s2 := quotient_edgeSlide_step (valid_exchB1' 3) (valid_exchB2 (Or.inr rfl)) 2 2 0 (by decide)
        (by decide) (by decide)
        (F := F) (hFle := hFle) (hFcard := hFcard) (comp := comp) (hinside := hinside)
        (hrespect := hrespect) (v₀ := v₀) (h01 := h01) (h02 := h02) (h12 := h12) (hclasses := hclasses)
      have s3 := quotient_edgeSlide_step (valid_exchB2 (Or.inr rfl)) valid_exchC3 3 2 1 (by decide)
        (by decide) (by decide)
        (F := F) (hFle := hFle) (hFcard := hFcard) (comp := comp) (hinside := hinside)
        (hrespect := hrespect) (v₀ := v₀) (h01 := h01) (h02 := h02) (h12 := h12) (hclasses := hclasses)
      have eq3 := quotientTree_eq_of_perm valid_exchC3 valid_exchC3'
        (fun e => by simp only [exchC3, exchC3', List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]; tauto)
        (F := F) (hFle := hFle) (hFcard := hFcard) (comp := comp) (hinside := hinside)
        (hrespect := hrespect) (v₀ := v₀) (h01 := h01) (h02 := h02) (h12 := h12) (hclasses := hclasses)
      have s4 := quotient_edgeSlide_step valid_exchC3' valid_exchCEnd 4 0 2 (by decide)
        (by decide) (by decide)
        (F := F) (hFle := hFle) (hFcard := hFcard) (comp := comp) (hinside := hinside)
        (hrespect := hrespect) (v₀ := v₀) (h01 := h01) (h02 := h02) (h12 := h12) (hclasses := hclasses)
      refine (Relation.ReflTransGen.single s1).trans ?_
      rw [eq1]
      refine (Relation.ReflTransGen.single s2).trans ((Relation.ReflTransGen.single s3).trans ?_)
      rw [eq3]
      exact Relation.ReflTransGen.single s4
    · intro uv huv h1 h2
      simp only [exchCEnd, List.mem_cons, List.not_mem_nil, or_false] at huv
      rcases huv with rfl | rfl | rfl | rfl <;> first | rfl | (simp at h1 h2)
  · -- c7 = 4: 3 slides via exchA
    refine ⟨exchAEnd, valid_exchAEnd (Or.inr rfl), ?_, by decide, ?_⟩
    · have s1 := quotient_edgeSlide_step (valid_exchStart 4) (valid_exchA1 4) 0 1 2 (by decide)
        (by decide) (by decide)
        (F := F) (hFle := hFle) (hFcard := hFcard) (comp := comp) (hinside := hinside)
        (hrespect := hrespect) (v₀ := v₀) (h01 := h01) (h02 := h02) (h12 := h12) (hclasses := hclasses)
      have s2 := quotient_edgeSlide_step (valid_exchA1 4) (valid_exchA2 (Or.inr rfl)) 4 1 0 (by decide)
        (by decide) (by decide)
        (F := F) (hFle := hFle) (hFcard := hFcard) (comp := comp) (hinside := hinside)
        (hrespect := hrespect) (v₀ := v₀) (h01 := h01) (h02 := h02) (h12 := h12) (hclasses := hclasses)
      have eq2 := quotientTree_eq_of_perm (valid_exchA2 (Or.inr rfl)) (valid_exchA2' (Or.inr rfl))
        (fun e => by simp only [exchA2, exchA2', List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]; tauto)
        (F := F) (hFle := hFle) (hFcard := hFcard) (comp := comp) (hinside := hinside)
        (hrespect := hrespect) (v₀ := v₀) (h01 := h01) (h02 := h02) (h12 := h12) (hclasses := hclasses)
      have s3 := quotient_edgeSlide_step (valid_exchA2' (Or.inr rfl)) (valid_exchAEnd (Or.inr rfl))
        4 0 2 (by decide) (by decide) (by decide)
        (F := F) (hFle := hFle) (hFcard := hFcard) (comp := comp) (hinside := hinside)
        (hrespect := hrespect) (v₀ := v₀) (h01 := h01) (h02 := h02) (h12 := h12) (hclasses := hclasses)
      refine (Relation.ReflTransGen.single s1).trans ((Relation.ReflTransGen.single s2).trans ?_)
      rw [eq2]
      exact Relation.ReflTransGen.single s3
    · intro uv huv h1 h2
      simp only [exchAEnd, List.mem_cons, List.not_mem_nil, or_false] at huv
      rcases huv with rfl | rfl | rfl | rfl <;> first | rfl | (simp at h1 h2)

/-- 5-class Telescoping Exchange labeling (Half 1 Case I): `2 ↦ 1` (`F_1`), `0,1,3 ↦ 0` (`F_2`),
`4 ↦ 2` (`K_u`), `5 ↦ 3` (`K_v`), `6 ↦ 4` (`P`), `7 ↦ c7` (`c7 = 0 ∨ c7 = 3`). -/
def teleCls (c7 : Fin 5) : Fin 8 → Fin 5 := ![0, 0, 1, 0, 2, 3, 4, c7]

def teleS0 : List (Fin 8 × Fin 8) := [(0, 2), (4, 5), (1, 5), (2, 6)]
def teleS1 : List (Fin 8 × Fin 8) := [(4, 6), (4, 5), (1, 5), (2, 6)]
def teleS1' : List (Fin 8 × Fin 8) := [(4, 5), (4, 6), (1, 5), (2, 6)]
def teleS2 : List (Fin 8 × Fin 8) := [(6, 7), (4, 6), (1, 5), (2, 6)]
def teleS3 : List (Fin 8 × Fin 8) := [(2, 3), (4, 6), (1, 5), (2, 6)]

theorem valid_teleS0 (c7 : Fin 5) : ValidStage (teleCls c7) teleS0 := by
  refine ⟨rfl, ?_, ?_, by decide, qReach_of_all_to_zero ?_⟩
  · intro uv huv; simp only [teleS0, List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with rfl | rfl | rfl | rfl
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
  · intro uv huv; simp only [teleS0, List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with rfl | rfl | rfl | rfl <;> simp [teleCls]
  · intro q
    have e10 : Relation.ReflTransGen (qAdj (teleCls c7) teleS0) 1 0 :=
      qStep (0, 2) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e30 : Relation.ReflTransGen (qAdj (teleCls c7) teleS0) 3 0 :=
      qStep (1, 5) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e23 : Relation.ReflTransGen (qAdj (teleCls c7) teleS0) 2 3 :=
      qStep (4, 5) (by decide) (Or.inl ⟨rfl, rfl⟩)
    have e41 : Relation.ReflTransGen (qAdj (teleCls c7) teleS0) 4 1 :=
      qStep (2, 6) (by decide) (Or.inr ⟨rfl, rfl⟩)
    fin_cases q
    · exact .refl
    · exact e10
    · exact e23.trans e30
    · exact e30
    · exact e41.trans e10

private theorem valid_teleS1 (c7 : Fin 5) : ValidStage (teleCls c7) teleS1 := by
  refine ⟨rfl, ?_, ?_, by decide, qReach_of_all_to_zero ?_⟩
  · intro uv huv; simp only [teleS1, List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with rfl | rfl | rfl | rfl
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
  · intro uv huv; simp only [teleS1, List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with rfl | rfl | rfl | rfl <;> simp [teleCls]
  · intro q
    have e30 : Relation.ReflTransGen (qAdj (teleCls c7) teleS1) 3 0 :=
      qStep (1, 5) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e23 : Relation.ReflTransGen (qAdj (teleCls c7) teleS1) 2 3 :=
      qStep (4, 5) (by decide) (Or.inl ⟨rfl, rfl⟩)
    have e42 : Relation.ReflTransGen (qAdj (teleCls c7) teleS1) 4 2 :=
      qStep (4, 6) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e14 : Relation.ReflTransGen (qAdj (teleCls c7) teleS1) 1 4 :=
      qStep (2, 6) (by decide) (Or.inl ⟨rfl, rfl⟩)
    fin_cases q
    · exact .refl
    · exact e14.trans (e42.trans (e23.trans e30))
    · exact e23.trans e30
    · exact e30
    · exact e42.trans (e23.trans e30)

private theorem valid_teleS1' (c7 : Fin 5) : ValidStage (teleCls c7) teleS1' := by
  have h := valid_teleS1 c7
  refine ⟨rfl, ?_, ?_, by decide, ?_⟩
  · intro uv huv; exact h.cube uv (by
      simp only [teleS1', teleS1, List.mem_cons, List.not_mem_nil, or_false] at huv ⊢; tauto)
  · intro uv huv; exact h.cross uv (by
      simp only [teleS1', teleS1, List.mem_cons, List.not_mem_nil, or_false] at huv ⊢; tauto)
  · intro q r
    exact qReach_mono (fun uv huv => by
      simp only [teleS1', teleS1, List.mem_cons, List.not_mem_nil, or_false] at huv ⊢; tauto)
      (h.conn q r)

private theorem valid_teleS2 {c7 : Fin 5} (hc7 : c7 = 0 ∨ c7 = 3) :
    ValidStage (teleCls c7) teleS2 := by
  refine ⟨rfl, ?_, ?_, by decide, qReach_of_all_to_zero ?_⟩
  · intro uv huv; simp only [teleS2, List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with rfl | rfl | rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
  · intro uv huv; simp only [teleS2, List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with rfl | rfl | rfl | rfl
    · rcases hc7 with rfl | rfl <;> decide
    · simp [teleCls]
    · simp [teleCls]
    · simp [teleCls]
  · intro q
    have e30 : Relation.ReflTransGen (qAdj (teleCls c7) teleS2) 3 0 :=
      qStep (1, 5) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e40 : Relation.ReflTransGen (qAdj (teleCls c7) teleS2) 4 0 := by
      rcases hc7 with rfl | rfl
      · exact qStep (6, 7) (by decide) (Or.inl ⟨rfl, rfl⟩)
      · exact (qStep (6, 7) (by decide) (Or.inl ⟨rfl, rfl⟩)).trans e30
    have e24 : Relation.ReflTransGen (qAdj (teleCls c7) teleS2) 2 4 :=
      qStep (4, 6) (by decide) (Or.inl ⟨rfl, rfl⟩)
    have e14 : Relation.ReflTransGen (qAdj (teleCls c7) teleS2) 1 4 :=
      qStep (2, 6) (by decide) (Or.inl ⟨rfl, rfl⟩)
    fin_cases q
    · exact .refl
    · exact e14.trans e40
    · exact e24.trans e40
    · exact e30
    · exact e40

theorem valid_teleS3 (c7 : Fin 5) : ValidStage (teleCls c7) teleS3 := by
  refine ⟨rfl, ?_, ?_, by decide, qReach_of_all_to_zero ?_⟩
  · intro uv huv; simp only [teleS3, List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with rfl | rfl | rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
  · intro uv huv; simp only [teleS3, List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with rfl | rfl | rfl | rfl <;> simp [teleCls]
  · intro q
    have e10 : Relation.ReflTransGen (qAdj (teleCls c7) teleS3) 1 0 :=
      qStep (2, 3) (by decide) (Or.inl ⟨rfl, rfl⟩)
    have e30 : Relation.ReflTransGen (qAdj (teleCls c7) teleS3) 3 0 :=
      qStep (1, 5) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e41 : Relation.ReflTransGen (qAdj (teleCls c7) teleS3) 4 1 :=
      qStep (2, 6) (by decide) (Or.inr ⟨rfl, rfl⟩)
    have e24 : Relation.ReflTransGen (qAdj (teleCls c7) teleS3) 2 4 :=
      qStep (4, 6) (by decide) (Or.inl ⟨rfl, rfl⟩)
    fin_cases q
    · exact .refl
    · exact e10
    · exact e24.trans (e41.trans e10)
    · exact e30
    · exact e41.trans e10

/-- 5-class 3-slide Telescoping Exchange (`c7 = 0 ∨ c7 = 3`): replaces lower `(0, 2)` by `(2, 3)`
and upper `(4, 5)` by `(4, 6)`! -/
theorem quotient_exchange_telescope {n : ℕ}
    (F : SimpleGraph (Vertex n)) (hFle : F ≤ hypercube n)
    (hFcard : Nat.card F.edgeSet + 4 = 2 ^ n - 1)
    (comp : Vertex n → Fin 5)
    (hinside : ∀ u v, comp u = comp v → F.Reachable u v)
    (hrespect : ∀ u v, F.Adj u v → comp u = comp v)
    (v₀ : Vertex n) {d₀ d₁ d₂ : Fin n} (h01 : d₀ ≠ d₁) (h02 : d₀ ≠ d₂) (h12 : d₁ ≠ d₂)
    (c7 : Fin 5) (hc7 : c7 = 0 ∨ c7 = 3)
    (hclasses : ∀ p, comp (cubePoint v₀ d₀ d₁ d₂ p) = teleCls c7 p) :
    SlideReachable
      (quotientTree F hFle hFcard comp hinside hrespect v₀ h01 h02 h12 (teleCls c7) hclasses
        teleS0 (valid_teleS0 c7))
      (quotientTree F hFle hFcard comp hinside hrespect v₀ h01 h02 h12 (teleCls c7) hclasses
        teleS3 (valid_teleS3 c7)) := by
  have s1 := quotient_edgeSlide_step (valid_teleS0 c7) (valid_teleS1 c7) 0 1 2 (by decide)
    (by decide) (by decide)
    (F := F) (hFle := hFle) (hFcard := hFcard) (comp := comp) (hinside := hinside)
    (hrespect := hrespect) (v₀ := v₀) (h01 := h01) (h02 := h02) (h12 := h12) (hclasses := hclasses)
  have eq1 := quotientTree_eq_of_perm (valid_teleS1 c7) (valid_teleS1' c7)
    (fun e => by simp only [teleS1, teleS1', List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]; tauto)
    (F := F) (hFle := hFle) (hFcard := hFcard) (comp := comp) (hinside := hinside)
    (hrespect := hrespect) (v₀ := v₀) (h01 := h01) (h02 := h02) (h12 := h12) (hclasses := hclasses)
  have s2 := quotient_edgeSlide_step (valid_teleS1' c7) (valid_teleS2 hc7) 4 0 1 (by decide)
    (by decide) (by decide)
    (F := F) (hFle := hFle) (hFcard := hFcard) (comp := comp) (hinside := hinside)
    (hrespect := hrespect) (v₀ := v₀) (h01 := h01) (h02 := h02) (h12 := h12) (hclasses := hclasses)
  have s3 := quotient_edgeSlide_step (valid_teleS2 hc7) (valid_teleS3 c7) 6 0 2 (by decide)
    (by decide) (by decide)
    (F := F) (hFle := hFle) (hFcard := hFcard) (comp := comp) (hinside := hinside)
    (hrespect := hrespect) (v₀ := v₀) (h01 := h01) (h02 := h02) (h12 := h12) (hclasses := hclasses)
  refine (Relation.ReflTransGen.single s1).trans ?_
  rw [eq1]
  exact (Relation.ReflTransGen.single s2).trans (Relation.ReflTransGen.single s3)

/-! ### Section 2: Lower-connected tree splitting, lower-face lifting, and split-upright trees -/

/-- Upper-face subgraph `T_1` on `Q_m` induced by `T : SpanningTree (m + 1)`. -/
def upperFaceGraph {m : ℕ} (T : SpanningTree (m + 1)) : SimpleGraph (Vertex m) where
  Adj u v := T.1.Adj (castUpper u) (castUpper v)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => T.1.loopless.irrefl _ h⟩

theorem upperFaceGraph_le_hypercube {m : ℕ} (T : SpanningTree (m + 1)) :
    upperFaceGraph T ≤ hypercube m := by
  intro u v huv
  obtain ⟨d, hd⟩ := T.2.1 huv
  cases d using Fin.lastCases with
  | last =>
    exfalso
    have : Fin.last m ∉ castUpper v := by
      rw [← hd, flip_castUpper_last]
      exact last_notMem_castLower u
    exact this (last_mem_castUpper v)
  | cast c =>
    refine ⟨c, ?_⟩
    apply castUpper_injective m
    rw [castUpper_flip]
    exact hd

theorem upperFaceGraph_isAcyclic {m : ℕ} (T : SpanningTree (m + 1)) :
    (upperFaceGraph T).IsAcyclic := by
  intro u p hp
  let f : upperFaceGraph T →g T.1 :=
    ⟨castUpper, fun h => h⟩
  have hmap : (p.map f).IsCycle :=
    hp.map (f := f) (castUpper_injective m)
  exact T.2.2.isAcyclic (p.map f) hmap

/-- Vertices `u : Vertex m` whose vertical edge `(castLower u, castUpper u)` belongs to `T`. -/
noncomputable def vertVerts {m : ℕ} (T : SpanningTree (m + 1)) : Finset (Vertex m) := by
  classical
  exact Finset.univ.filter fun u : Vertex m => T.1.Adj (castLower u) (castUpper u)

theorem mem_vertVerts {m : ℕ} (T : SpanningTree (m + 1)) (u : Vertex m) :
    u ∈ vertVerts T ↔ T.1.Adj (castLower u) (castUpper u) := by
  classical
  simp [vertVerts]

/-- Any walk in `T` from an upper vertex to a lower vertex hits a first vertical edge,
staying inside `upperFaceGraph T` before that vertical edge. -/
private theorem walk_upper_to_lower_vert {m : ℕ} {T : SpanningTree (m + 1)}
    {x y : Vertex (m + 1)} (p : T.1.Walk x y)
    (hx : Fin.last m ∈ x) (hy : Fin.last m ∉ y) :
    ∃ r : Vertex m, r ∈ vertVerts T ∧ (upperFaceGraph T).Reachable (projLower x) r := by
  induction p with
  | nil => exact (hy hx).elim
  | @cons a b c hab p' ih =>
    by_cases hb : Fin.last m ∈ b
    · obtain ⟨r, hr, hreach⟩ := ih hb hy
      refine ⟨r, hr, ?_⟩
      have hadj : (upperFaceGraph T).Adj (projLower a) (projLower b) := by
        show T.1.Adj (castUpper (projLower a)) (castUpper (projLower b))
        rw [castUpper_projLower hx, castUpper_projLower hb]
        exact hab
      exact hadj.reachable.trans hreach
    · have hdir : b = flip a (Fin.last m) := by
        obtain ⟨d, hd⟩ := T.2.1 hab
        cases d using Fin.lastCases with
        | last => exact hd.symm
        | cast j =>
          exfalso
          have : Fin.last m ∈ b := by
            rw [← hd, mem_flip_of_ne a (Fin.castSucc_ne_last j).symm]
            exact hx
          exact hb this
      refine ⟨projLower a, ?_, SimpleGraph.Reachable.refl _⟩
      rw [mem_vertVerts]
      have h1 : castUpper (projLower a) = a := castUpper_projLower hx
      have h2 : castLower (projLower a) = b := by
        rw [← flip_castUpper_last, h1, hdir]
      rw [h1, h2]
      exact hab.symm

/-- Lift a walk in `upperFaceGraph T` to a walk in `T` staying strictly inside the upper face. -/
private def liftUpperWalk {m : ℕ} {T : SpanningTree (m + 1)} {u v : Vertex m}
    (p : (upperFaceGraph T).Walk u v) : T.1.Walk (castUpper u) (castUpper v) :=
  p.map ⟨castUpper, fun h => h⟩

private theorem liftUpperWalk_mem_upper {m : ℕ} {T : SpanningTree (m + 1)} {u v : Vertex m}
    (p : (upperFaceGraph T).Walk u v) {w : Vertex (m + 1)} (hw : w ∈ (liftUpperWalk p).support) :
    Fin.last m ∈ w := by
  rw [liftUpperWalk, SimpleGraph.Walk.support_map, List.mem_map] at hw
  obtain ⟨z, _, rfl⟩ := hw
  exact last_mem_castUpper z

/-- Lift a walk in `lowerFaceTree T hconn` to a walk in `T` staying strictly inside the lower face. -/
private def liftLowerWalk {m : ℕ} {T : SpanningTree (m + 1)}
    (hconn : (faceGraph T.1 (Fin.last m)).Connected) {u v : Vertex m}
    (p : (lowerFaceTree T hconn).1.Walk u v) : T.1.Walk (castLower u) (castLower v) :=
  p.map ⟨castLower, fun h => h⟩

private theorem liftLowerWalk_notMem_upper {m : ℕ} {T : SpanningTree (m + 1)}
    (hconn : (faceGraph T.1 (Fin.last m)).Connected) {u v : Vertex m}
    (p : (lowerFaceTree T hconn).1.Walk u v) {w : Vertex (m + 1)}
    (hw : w ∈ (liftLowerWalk hconn p).support) :
    Fin.last m ∉ w := by
  rw [liftLowerWalk, SimpleGraph.Walk.support_map, List.mem_map] at hw
  obtain ⟨z, _, rfl⟩ := hw
  exact last_notMem_castLower z

/-- When the lower face of `T` is connected, every connected component of `upperFaceGraph T`
contains a UNIQUE vertical edge attachment vertex `r ∈ vertVerts T`. -/
theorem exists_unique_vert_in_upper_comp {m : ℕ} (T : SpanningTree (m + 1))
    (hconn : (faceGraph T.1 (Fin.last m)).Connected) (u : Vertex m) :
    ∃! r : Vertex m, r ∈ vertVerts T ∧ (upperFaceGraph T).Reachable u r := by
  obtain ⟨p⟩ := T.2.2.connected (castUpper u) (castLower u)
  obtain ⟨r, hr, hreach⟩ := walk_upper_to_lower_vert p (last_mem_castUpper u) (last_notMem_castLower u)
  rw [show projLower (castUpper u) = u by
    ext i; simp [projLower, castUpper, castLower, castSuccEmb]] at hreach
  refine ⟨r, ⟨hr, hreach⟩, ?_⟩
  rintro r' ⟨hr', hreach'⟩
  by_contra hne
  have hrr' : (upperFaceGraph T).Reachable r' r := hreach'.symm.trans hreach
  obtain ⟨q_up⟩ := hrr'
  let q_up_p := q_up.toPath
  obtain ⟨q_lo⟩ := (lowerFaceTree T hconn).2.2.connected r r'
  let q_lo_p := q_lo.toPath
  have hadj1 : T.1.Adj (castLower r') (castUpper r') := (mem_vertVerts T r').mp hr'
  have hadj2 : T.1.Adj (castUpper r) (castLower r) := ((mem_vertVerts T r).mp hr).symm
  let p1 : T.1.Walk (castLower r') (castUpper r') :=
    SimpleGraph.Walk.cons hadj1 SimpleGraph.Walk.nil
  let p2 : T.1.Walk (castLower r') (castUpper r') :=
    ((liftLowerWalk hconn q_lo_p.1).reverse.append
      (SimpleGraph.Walk.cons hadj2.symm (liftUpperWalk q_up_p.1).reverse))
  have hp1_path : p1.IsPath := by
    refine SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil ?_
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
    intro hEq
    exact last_notMem_castLower r' (hEq ▸ last_mem_castUpper r')
  have hp2_path : p2.IsPath := by
    have hlo_path : (liftLowerWalk hconn q_lo_p.1).reverse.IsPath := by
      have : (liftLowerWalk hconn q_lo_p.1).IsPath :=
        q_lo_p.2.map (f := ⟨castLower, fun h => h⟩) (castLower_injective m)
      exact this.reverse
    have hup_path : (liftUpperWalk q_up_p.1).reverse.IsPath := by
      have : (liftUpperWalk q_up_p.1).IsPath :=
        q_up_p.2.map (f := ⟨castUpper, fun h => h⟩) (castUpper_injective m)
      exact this.reverse
    rw [SimpleGraph.Walk.isPath_def]
    have hsupp : p2.support =
        (liftLowerWalk hconn q_lo_p.1).reverse.support ++
        (liftUpperWalk q_up_p.1).reverse.support := by
      change ((liftLowerWalk hconn q_lo_p.1).reverse.append
        (SimpleGraph.Walk.cons hadj2.symm (liftUpperWalk q_up_p.1).reverse)).support = _
      rw [SimpleGraph.Walk.support_append]
      simp [SimpleGraph.Walk.support_cons]
    rw [hsupp, List.nodup_append]
    refine ⟨hlo_path.support_nodup, hup_path.support_nodup, ?_⟩
    intro a ha b hb hEq
    subst hEq
    have h1 := liftLowerWalk_notMem_upper hconn q_lo_p.1
      (by simpa [SimpleGraph.Walk.support_reverse] using ha)
    have h2 := liftUpperWalk_mem_upper q_up_p.1
      (by simpa [SimpleGraph.Walk.support_reverse] using hb)
    exact h1 h2
  have heq_paths : p1 = p2 :=
    (T.2.2.existsUnique_path (castLower r') (castUpper r')).unique hp1_path hp2_path
  have hlen := congrArg SimpleGraph.Walk.length heq_paths
  have hlen1 : p1.length = 1 := rfl
  have hlen2 : 2 ≤ p2.length := by
    have hlo_pos : 1 ≤ q_lo_p.1.length := by
      by_contra h0
      have hlen0 : q_lo_p.1.length = 0 := by omega
      exact hne (SimpleGraph.Walk.eq_of_length_eq_zero hlen0).symm
    change ((liftLowerWalk hconn q_lo_p.1).reverse.append
      (SimpleGraph.Walk.cons hadj2.symm (liftUpperWalk q_up_p.1).reverse)).length ≥ 2
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
      SimpleGraph.Walk.length_cons, liftLowerWalk, SimpleGraph.Walk.length_map]
    omega
  change p1.length = p2.length at hlen
  omega

/-- The unique vertical attachment vertex in the `upperFaceGraph T` component of `u`. -/
noncomputable def upperRoot {m : ℕ} (T : SpanningTree (m + 1))
    (hconn : (faceGraph T.1 (Fin.last m)).Connected) (u : Vertex m) : Vertex m :=
  Classical.choose (exists_unique_vert_in_upper_comp T hconn u)

theorem upperRoot_spec {m : ℕ} (T : SpanningTree (m + 1))
    (hconn : (faceGraph T.1 (Fin.last m)).Connected) (u : Vertex m) :
    upperRoot T hconn u ∈ vertVerts T ∧ (upperFaceGraph T).Reachable u (upperRoot T hconn u) :=
  (Classical.choose_spec (exists_unique_vert_in_upper_comp T hconn u)).1

theorem upperRoot_unique {m : ℕ} (T : SpanningTree (m + 1))
    (hconn : (faceGraph T.1 (Fin.last m)).Connected) {u r : Vertex m}
    (hr : r ∈ vertVerts T) (hreach : (upperFaceGraph T).Reachable u r) :
    r = upperRoot T hconn u :=
  (Classical.choose_spec (exists_unique_vert_in_upper_comp T hconn u)).2 r ⟨hr, hreach⟩

theorem upperRoot_eq_iff {m : ℕ} (T : SpanningTree (m + 1))
    (hconn : (faceGraph T.1 (Fin.last m)).Connected) (u v : Vertex m) :
    upperRoot T hconn u = upperRoot T hconn v ↔ (upperFaceGraph T).Reachable u v := by
  constructor
  · intro hEq
    have h1 := (upperRoot_spec T hconn u).2
    have h2 := (upperRoot_spec T hconn v).2
    rw [hEq] at h1
    exact h1.trans h2.symm
  · intro huv
    have hspec := upperRoot_spec T hconn v
    exact (upperRoot_unique T hconn hspec.1 (huv.trans hspec.2)).symm

/-- Graph obtained by replacing the lower face of `T` with an arbitrary spanning tree `L` of `Q_m`,
leaving the upper face and all vertical edges unchanged. -/
def replaceLowerGraph {m : ℕ} (T : SpanningTree (m + 1)) (L : SpanningTree m) :
    SimpleGraph (Vertex (m + 1)) where
  Adj u v :=
    if Fin.last m ∉ u ∧ Fin.last m ∉ v then
      L.1.Adj (projLower u) (projLower v)
    else
      T.1.Adj u v
  symm := ⟨fun u v h => by
    by_cases hu : Fin.last m ∈ u <;> by_cases hv : Fin.last m ∈ v <;>
      simp only [hu, hv, not_true_eq_false, not_false_eq_true, and_self, and_false, false_and,
        ↓reduceIte] at h ⊢ <;> exact h.symm⟩
  loopless := ⟨fun u h => by
    by_cases hu : Fin.last m ∈ u <;>
      simp only [hu, not_true_eq_false, not_false_eq_true, and_self, ↓reduceIte] at h
    · exact T.1.loopless.irrefl u h
    · exact L.1.loopless.irrefl _ h⟩

theorem replaceLowerGraph_adj_lower {m : ℕ} (T : SpanningTree (m + 1)) (L : SpanningTree m)
    (u v : Vertex m) :
    (replaceLowerGraph T L).Adj (castLower u) (castLower v) ↔ L.1.Adj u v := by
  simp [replaceLowerGraph]

theorem replaceLowerGraph_adj_upper {m : ℕ} (T : SpanningTree (m + 1)) (L : SpanningTree m)
    (u v : Vertex m) :
    (replaceLowerGraph T L).Adj (castUpper u) (castUpper v) ↔ T.1.Adj (castUpper u) (castUpper v) := by
  simp [replaceLowerGraph]

theorem replaceLowerGraph_adj_vert {m : ℕ} (T : SpanningTree (m + 1)) (L : SpanningTree m)
    (u v : Vertex m) :
    (replaceLowerGraph T L).Adj (castLower u) (castUpper v) ↔ T.1.Adj (castLower u) (castUpper v) := by
  simp [replaceLowerGraph]

/-- `replaceLowerGraph T L` is a spanning tree of `Q_{m+1}` whenever `T`'s lower face is connected
and `L` is ANY (not necessarily upright) spanning tree of `Q_m`. -/
def replaceLowerTree {m : ℕ} (T : SpanningTree (m + 1))
    (hconn : (faceGraph T.1 (Fin.last m)).Connected) (L : SpanningTree m) :
    SpanningTree (m + 1) := by
  classical
  refine ⟨replaceLowerGraph T L, ?_, ?_⟩
  · intro u v huv
    by_cases hlo : Fin.last m ∉ u ∧ Fin.last m ∉ v
    · dsimp only [replaceLowerGraph] at huv
      rw [ite_eq_left hlo] at huv
      obtain ⟨c, hc⟩ := L.2.1 huv
      refine ⟨c.castSucc, ?_⟩
      rw [← castLower_projLower hlo.1, ← castLower_projLower hlo.2, ← castLower_flip, hc]
    · dsimp only [replaceLowerGraph] at huv
      rw [ite_eq_right hlo] at huv
      exact T.2.1 huv
  · rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨?_, ?_⟩
    · have hloReach : ∀ u v : Vertex m,
          (replaceLowerGraph T L).Reachable (castLower u) (castLower v) := by
        intro u v
        obtain ⟨p⟩ := L.2.2.connected u v
        exact ⟨p.map ⟨castLower, fun h => (replaceLowerGraph_adj_lower T L _ _).mpr h⟩⟩
      refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨castLower ∅, fun w => ?_⟩
      by_cases hw : Fin.last m ∈ w
      · let u := projLower w
        have hcu : castUpper u = w := castUpper_projLower hw
        rw [← hcu]
        let r := upperRoot T hconn u
        have hr := upperRoot_spec T hconn u
        obtain ⟨p⟩ := hr.2
        have hup : (replaceLowerGraph T L).Reachable (castUpper u) (castUpper r) :=
          ⟨p.map ⟨castUpper, fun h => (replaceLowerGraph_adj_upper T L _ _).mpr h⟩⟩
        have hvert : (replaceLowerGraph T L).Adj (castLower r) (castUpper r) :=
          (replaceLowerGraph_adj_vert T L r r).mpr ((mem_vertVerts T r).mp hr.1)
        exact (hloReach ∅ r).trans (hvert.reachable.trans hup.symm)
      · rw [← castLower_projLower hw]
        exact hloReach ∅ (projLower w)
    · -- Edge count = lower edges (2^m - 1) + non-lower edges (same as T) = 2^(m+1) - 1!
      let isLowerE : Sym2 (Vertex (m + 1)) → Prop :=
        Sym2.lift ⟨fun u v => Fin.last m ∉ u ∧ Fin.last m ∉ v, fun _ _ => propext and_comm⟩
      have hcard_eq : Nat.card (replaceLowerGraph T L).edgeSet = Nat.card T.1.edgeSet := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          Fintype.card_subtype, Fintype.card_subtype]
        have hsplit : ∀ G : SimpleGraph (Vertex (m + 1)),
            (Finset.univ.filter fun e => e ∈ G.edgeSet).card =
            (Finset.univ.filter fun e => e ∈ G.edgeSet ∧ isLowerE e).card +
            (Finset.univ.filter fun e => e ∈ G.edgeSet ∧ ¬ isLowerE e).card := by
          intro G
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and]; tauto
          · rw [Finset.disjoint_left]; intro e h1 h2
            simp only [Finset.mem_filter] at h1 h2; exact h2.2.2 h1.2.2
        rw [hsplit (replaceLowerGraph T L), hsplit T.1]
        have hnonlo : (Finset.univ.filter fun e => e ∈ (replaceLowerGraph T L).edgeSet ∧ ¬ isLowerE e) =
            (Finset.univ.filter fun e => e ∈ T.1.edgeSet ∧ ¬ isLowerE e) := by
          ext e
          refine Sym2.ind (fun u v => ?_) e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_edgeSet,
            isLowerE, Sym2.lift_mk]
          constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, h2⟩
          · simp only [replaceLowerGraph, h2, ↓reduceIte] at h1; exact h1
          · simp only [replaceLowerGraph, h2, ↓reduceIte]; exact h1
        have hlo_card : ∀ (G : SimpleGraph (Vertex (m + 1))) (S : SpanningTree m),
            (∀ u v, G.Adj (castLower u) (castLower v) ↔ S.1.Adj u v) →
            (Finset.univ.filter fun e => e ∈ G.edgeSet ∧ isLowerE e).card = 2 ^ m - 1 := by
          intro G S hadj
          have hbij : (Finset.univ.filter fun e => e ∈ G.edgeSet ∧ isLowerE e).card =
              (Finset.univ.filter fun e : Sym2 (Vertex m) => e ∈ S.1.edgeSet).card := by
            refine Finset.card_bij (fun e _ => e.map projLower) ?_ ?_ ?_
            · intro e he
              refine Sym2.ind (fun u v => ?_) e he
              intro h
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_edgeSet,
                isLowerE, Sym2.lift_mk] at h
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.map_mk,
                SimpleGraph.mem_edgeSet]
              rw [← hadj, castLower_projLower h.2.1, castLower_projLower h.2.2]
              exact h.1
            · intro e₁ h₁ e₂ h₂ hEq
              refine Sym2.ind (fun u₁ v₁ => ?_) e₁ h₁ hEq
              refine Sym2.ind (fun u₂ v₂ => ?_) e₂ h₂
              intro h2 h1 hmap
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, isLowerE, Sym2.lift_mk] at h1 h2
              simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
              rcases hmap with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · have hu : u₁ = u₂ := calc
                  u₁ = castLower (projLower u₁) := (castLower_projLower h1.2.1).symm
                  _ = castLower (projLower u₂) := congrArg castLower ha
                  _ = u₂ := castLower_projLower h2.2.1
                have hv : v₁ = v₂ := calc
                  v₁ = castLower (projLower v₁) := (castLower_projLower h1.2.2).symm
                  _ = castLower (projLower v₂) := congrArg castLower hb
                  _ = v₂ := castLower_projLower h2.2.2
                rw [hu, hv]
              · have hu : u₁ = v₂ := calc
                  u₁ = castLower (projLower u₁) := (castLower_projLower h1.2.1).symm
                  _ = castLower (projLower v₂) := congrArg castLower ha
                  _ = v₂ := castLower_projLower h2.2.2
                have hv : v₁ = u₂ := calc
                  v₁ = castLower (projLower v₁) := (castLower_projLower h1.2.2).symm
                  _ = castLower (projLower u₂) := congrArg castLower hb
                  _ = u₂ := castLower_projLower h2.2.1
                rw [hu, hv, Sym2.eq_swap]
            · intro e he
              refine Sym2.ind (fun u v => ?_) e he
              intro h
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_edgeSet] at h
              refine ⟨s(castLower u, castLower v), ?_, by simp⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_edgeSet,
                isLowerE, Sym2.lift_mk]
              exact ⟨(hadj u v).mpr h, last_notMem_castLower u, last_notMem_castLower v⟩
          rw [hbij]
          have hS := S.card_edgeSet
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hS
          exact hS
        rw [hnonlo,
          hlo_card (replaceLowerGraph T L) L (replaceLowerGraph_adj_lower T L),
          hlo_card T.1 (lowerFaceTree T hconn) (fun u v => (lowerFaceTree_adj T hconn u v).symm)]
      rw [hcard_eq, T.card_edgeSet, card_vertex]
      have hpow : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      omega

theorem replaceLowerTree_lower_connected {m : ℕ} (T : SpanningTree (m + 1))
    (hconn : (faceGraph T.1 (Fin.last m)).Connected) (L : SpanningTree m) :
    (faceGraph (replaceLowerTree T hconn L).1 (Fin.last m)).Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    ⟨⟨castLower ∅, last_notMem_castLower ∅⟩, ?_⟩
  intro ⟨w, hw⟩
  obtain ⟨p⟩ := L.2.2.connected ∅ (projLower w)
  let f : L.1 →g faceGraph (replaceLowerTree T hconn L).1 (Fin.last m) :=
    ⟨fun u => ⟨castLower u, last_notMem_castLower u⟩,
      fun h => (replaceLowerGraph_adj_lower T L _ _).mpr h⟩
  have hwalk : (faceGraph (replaceLowerTree T hconn L).1 (Fin.last m)).Walk
      ⟨castLower ∅, last_notMem_castLower ∅⟩
      ⟨castLower (projLower w), last_notMem_castLower (projLower w)⟩ :=
    p.map f
  have hEq : (⟨castLower (projLower w), last_notMem_castLower (projLower w)⟩ :
      { v : Vertex (m + 1) // Fin.last m ∉ v }) = ⟨w, hw⟩ :=
    Subtype.ext (castLower_projLower hw)
  rw [hEq] at hwalk
  exact ⟨hwalk⟩

theorem replaceLowerTree_lowerFaceTree {m : ℕ} (T : SpanningTree (m + 1))
    (hconn : (faceGraph T.1 (Fin.last m)).Connected) (L : SpanningTree m) :
    lowerFaceTree (replaceLowerTree T hconn L) (replaceLowerTree_lower_connected T hconn L) = L := by
  apply SpanningTree.ext
  ext u v
  exact replaceLowerGraph_adj_lower T L u v

theorem replaceLowerTree_upperFaceGraph {m : ℕ} (T : SpanningTree (m + 1))
    (hconn : (faceGraph T.1 (Fin.last m)).Connected) (L : SpanningTree m) :
    upperFaceGraph (replaceLowerTree T hconn L) = upperFaceGraph T := by
  ext u v
  exact replaceLowerGraph_adj_upper T L u v

theorem replaceLowerTree_vertVerts {m : ℕ} (T : SpanningTree (m + 1))
    (hconn : (faceGraph T.1 (Fin.last m)).Connected) (L : SpanningTree m) :
    vertVerts (replaceLowerTree T hconn L) = vertVerts T := by
  ext u
  rw [mem_vertVerts, mem_vertVerts]
  exact replaceLowerGraph_adj_vert T L u u

theorem replaceLowerTree_self {m : ℕ} (T : SpanningTree (m + 1))
    (hconn : (faceGraph T.1 (Fin.last m)).Connected) :
    replaceLowerTree T hconn (lowerFaceTree T hconn) = T := by
  apply SpanningTree.ext
  ext u v
  by_cases hlo : Fin.last m ∉ u ∧ Fin.last m ∉ v
  · show (replaceLowerGraph T (lowerFaceTree T hconn)).Adj u v ↔ T.1.Adj u v
    dsimp only [replaceLowerGraph]
    rw [ite_eq_left hlo, lowerFaceTree_adj, castLower_projLower hlo.1, castLower_projLower hlo.2]
  · show (replaceLowerGraph T (lowerFaceTree T hconn)).Adj u v ↔ T.1.Adj u v
    dsimp only [replaceLowerGraph]
    rw [ite_eq_right hlo]

/-- Lifting a single lower-face edge slide `L₁ → L₂` through `replaceLowerTree`. -/
theorem lift_lower_edgeSlide {m : ℕ} (T : SpanningTree (m + 1))
    (hconn : (faceGraph T.1 (Fin.last m)).Connected)
    {L₁ L₂ : SpanningTree m} (h : EdgeSlide L₁ L₂) :
    EdgeSlide (replaceLowerTree T hconn L₁) (replaceLowerTree T hconn L₂) := by
  obtain ⟨u, d, s, hds, hmem, hset⟩ := h
  refine ⟨castLower u, d.castSucc, s.castSucc, fun hEq => hds (Fin.castSucc_injective m hEq), ?_, ?_⟩
  · change (replaceLowerGraph T L₁).Adj (castLower u) (flip (castLower u) d.castSucc)
    rw [← castLower_flip, replaceLowerGraph_adj_lower]
    exact hmem
  · ext e
    refine Sym2.ind (fun x y => ?_) e
    simp only [SimpleGraph.mem_edgeSet, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    change (replaceLowerGraph T L₂).Adj x y ↔
      s(x, y) = s(flip (castLower u) s.castSucc, flip (flip (castLower u) d.castSucc) s.castSucc) ∨
      (replaceLowerGraph T L₁).Adj x y ∧ s(x, y) ≠ s(castLower u, flip (castLower u) d.castSucc)
    rw [← castLower_flip, ← castLower_flip, ← castLower_flip]
    by_cases hlo : Fin.last m ∉ x ∧ Fin.last m ∉ y
    · dsimp only [replaceLowerGraph]
      rw [ite_eq_left hlo, ite_eq_left hlo]
      have hL := Set.ext_iff.mp hset s(projLower x, projLower y)
      simp only [SimpleGraph.mem_edgeSet, Set.mem_insert_iff, Set.mem_sdiff,
        Set.mem_singleton_iff] at hL
      have hEq1 : (s(x, y) = s(castLower (flip u s), castLower (flip (flip u d) s))) ↔
          (s(projLower x, projLower y) = s(flip u s, flip (flip u d) s)) := by
        simp only [Sym2.eq_iff]
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inl ⟨projLower_castLower _, projLower_castLower _⟩
          · exact Or.inr ⟨projLower_castLower _, projLower_castLower _⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact Or.inl ⟨by rw [← castLower_projLower hlo.1, h1],
              by rw [← castLower_projLower hlo.2, h2]⟩
          · exact Or.inr ⟨by rw [← castLower_projLower hlo.1, h1],
              by rw [← castLower_projLower hlo.2, h2]⟩
      have hEq2 : (s(x, y) = s(castLower u, castLower (flip u d))) ↔
          (s(projLower x, projLower y) = s(u, flip u d)) := by
        simp only [Sym2.eq_iff]
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inl ⟨projLower_castLower _, projLower_castLower _⟩
          · exact Or.inr ⟨projLower_castLower _, projLower_castLower _⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact Or.inl ⟨by rw [← castLower_projLower hlo.1, h1],
              by rw [← castLower_projLower hlo.2, h2]⟩
          · exact Or.inr ⟨by rw [← castLower_projLower hlo.1, h1],
              by rw [← castLower_projLower hlo.2, h2]⟩
      simp only [ne_eq, hEq1, hEq2]
      exact hL
    · dsimp only [replaceLowerGraph]
      rw [ite_eq_right hlo, ite_eq_right hlo]
      have hne1 : s(x, y) ≠ s(castLower (flip u s), castLower (flip (flip u d) s)) := by
        intro hEq
        rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact hlo ⟨last_notMem_castLower _, last_notMem_castLower _⟩
      have hne2 : s(x, y) ≠ s(castLower u, castLower (flip u d)) := by
        intro hEq
        rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact hlo ⟨last_notMem_castLower _, last_notMem_castLower _⟩
      simp [hne1, hne2]

/-- Lifting any slide path `L₁ →* L₂` in `Q_m` to `Q_{m+1}` while keeping the upper face and all
vertical edges fixed (works for completely arbitrary non-upright `L_i` and `T_1`!). -/
theorem lift_lower_slideReachable {m : ℕ} (T : SpanningTree (m + 1))
    (hconn : (faceGraph T.1 (Fin.last m)).Connected)
    {L₁ L₂ : SpanningTree m} (h : SlideReachable L₁ L₂) :
    SlideReachable (replaceLowerTree T hconn L₁) (replaceLowerTree T hconn L₂) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (lift_lower_edgeSlide T hconn hstep)

/-- Replace the lower face of `T` by any slide-reachable tree `L` of `Q_m`. -/
theorem slideReachable_replaceLowerTree {m : ℕ} (T : SpanningTree (m + 1))
    (hconn : (faceGraph T.1 (Fin.last m)).Connected)
    {L : SpanningTree m} (h : SlideReachable (lowerFaceTree T hconn) L) :
    SlideReachable T (replaceLowerTree T hconn L) := by
  have hlift := lift_lower_slideReachable T hconn h
  rwa [replaceLowerTree_self T hconn] at hlift

/-! #### Split-upright coordinates (`UpperAssign`, `combineUpright`) -/

/-- Upper-face tile assignment on nonempty subsets of `Fin m`: `some c` means a tile of color `c`
(with `c ∈ v`), and `none` means a vacancy (vertical edge to the lower face). -/
abbrev UpperAssign (m : ℕ) :=
  { g : { v : Vertex m // v.Nonempty } → Option (Fin m) // ∀ v c, g v = some c → c ∈ v.1 }

/-- Combine a lower-face upright section `f_L` on `Q_m` and an upper-face assignment `g` on `Q_m`
into an upright section on `Q_{m+1}`. -/
def combineUpright {m : ℕ} (f_L : UprightSection m) (g : UpperAssign m) : UprightSection (m + 1) :=
  ⟨fun w =>
    if hlast : Fin.last m ∈ w.1 then
      if hne : (projLower w.1).Nonempty then
        match g.1 ⟨projLower w.1, hne⟩ with
        | some c => c.castSucc
        | none => Fin.last m
      else
        Fin.last m
    else
      have hne : (projLower w.1).Nonempty := by
        obtain ⟨x, hx⟩ := w.2
        cases x using Fin.lastCases with
        | last => exact (hlast hx).elim
        | cast c => exact ⟨c, (mem_projLower w.1 c).mpr hx⟩
      (f_L.1 ⟨projLower w.1, hne⟩).castSucc,
    by
      intro w
      dsimp only
      split_ifs with hlast hne
      · cases h : g.1 ⟨projLower w.1, hne⟩ with
        | none => exact hlast
        | some c => exact (mem_projLower w.1 c).mp (g.2 ⟨projLower w.1, hne⟩ c h)
      · exact hlast
      · exact (mem_projLower w.1 _).mp (f_L.2 ⟨projLower w.1, _⟩)⟩

/-- Extract the lower-face upright section from an upright section on `Q_{m+1}`. -/
def lowerPart {m : ℕ} (f : UprightSection (m + 1)) : UprightSection m :=
  ⟨fun v =>
    let hv : (castLower v.1).Nonempty := by
      obtain ⟨c, hc⟩ := v.2
      exact ⟨c.castSucc, Finset.mem_map.mpr ⟨c, hc, rfl⟩⟩
    let d := f.1 ⟨castLower v.1, hv⟩
    have hd : d ≠ Fin.last m := fun hEq =>
      last_notMem_castLower v.1 (hEq ▸ f.2 ⟨castLower v.1, hv⟩)
    d.castPred hd,
    by
      intro v
      dsimp only
      have hv : (castLower v.1).Nonempty := by
        obtain ⟨c, hc⟩ := v.2
        exact ⟨c.castSucc, Finset.mem_map.mpr ⟨c, hc, rfl⟩⟩
      have hmem : f.1 ⟨castLower v.1, hv⟩ ∈ castLower v.1 := f.2 ⟨castLower v.1, hv⟩
      have hd : f.1 ⟨castLower v.1, hv⟩ ≠ Fin.last m := fun hEq =>
        last_notMem_castLower v.1 (hEq ▸ hmem)
      unfold castLower at hmem
      rw [Finset.mem_map] at hmem
      obtain ⟨c, hc, hEq⟩ := hmem
      have : (f.1 ⟨castLower v.1, hv⟩).castPred hd = c := by
        apply Fin.castSucc_injective m
        rw [Fin.castSucc_castPred]
        exact hEq.symm
      rwa [this]⟩

/-- Extract the upper-face tile assignment from an upright section on `Q_{m+1}`. -/
def upperPart {m : ℕ} (f : UprightSection (m + 1)) : UpperAssign m :=
  ⟨fun v =>
    let hv : (castUpper v.1).Nonempty := ⟨Fin.last m, last_mem_castUpper v.1⟩
    let d := f.1 ⟨castUpper v.1, hv⟩
    if hd : d = Fin.last m then none else some (d.castPred hd),
    by
      intro v c hc
      dsimp only at hc
      by_cases hd : f.1 ⟨castUpper v.1, ⟨Fin.last m, last_mem_castUpper v.1⟩⟩ = Fin.last m
      · simp [hd] at hc
      · simp only [hd, ↓reduceDIte, Option.some.injEq] at hc
        subst hc
        have hmem : f.1 ⟨castUpper v.1, ⟨Fin.last m, last_mem_castUpper v.1⟩⟩ ∈ castUpper v.1 :=
          f.2 ⟨castUpper v.1, ⟨Fin.last m, last_mem_castUpper v.1⟩⟩
        unfold castUpper at hmem
        rw [Finset.mem_insert] at hmem
        rcases hmem with hEq | hlo
        · exact (hd hEq).elim
        · unfold castLower at hlo
          rw [Finset.mem_map] at hlo
          obtain ⟨a, ha, haEq⟩ := hlo
          have : (f.1 ⟨castUpper v.1, ⟨Fin.last m, last_mem_castUpper v.1⟩⟩).castPred hd = a := by
            apply Fin.castSucc_injective m
            rw [Fin.castSucc_castPred]
            exact haEq.symm
          rwa [this]⟩

theorem combineUpright_eta {m : ℕ} (f : UprightSection (m + 1)) :
    combineUpright (lowerPart f) (upperPart f) = f := by
  apply Subtype.ext
  funext ⟨w, hw⟩
  by_cases hlast : Fin.last m ∈ w
  · by_cases hne : (projLower w).Nonempty
    · simp only [combineUpright, upperPart, hlast, hne, ↓reduceDIte]
      have hcu : castUpper (projLower w) = w := castUpper_projLower hlast
      have hsub : (⟨castUpper (projLower w), ⟨Fin.last m, last_mem_castUpper _⟩⟩ :
          { v : Vertex (m + 1) // v.Nonempty }) = ⟨w, hw⟩ := Subtype.ext hcu
      by_cases hd : f.1 ⟨castUpper (projLower w), ⟨Fin.last m, last_mem_castUpper _⟩⟩ = Fin.last m
      · simp only [hd, ↓reduceDIte]
        exact (hsub ▸ hd).symm
      · simp only [hd, ↓reduceDIte, Fin.castSucc_castPred]
        exact congrArg f.1 hsub
    · simp only [combineUpright, hlast, hne, ↓reduceDIte]
      have hmem := f.2 ⟨w, hw⟩
      by_contra hne_f
      have hEq : f.1 ⟨w, hw⟩ ≠ Fin.last m := Ne.symm hne_f
      exact hne ⟨(f.1 ⟨w, hw⟩).castPred hEq,
        (mem_projLower w _).mpr (by rwa [Fin.castSucc_castPred])⟩
  · simp only [combineUpright, lowerPart, hlast, ↓reduceDIte, Fin.castSucc_castPred]
    have hcl : castLower (projLower w) = w := castLower_projLower hlast
    have hsub : (⟨castLower (projLower w), by
        obtain ⟨x, hx⟩ := hw
        cases x using Fin.lastCases with
        | last => exact (hlast hx).elim
        | cast c => exact ⟨c.castSucc, Finset.mem_map.mpr ⟨c, (mem_projLower w c).mpr hx, rfl⟩⟩⟩ :
        { v : Vertex (m + 1) // v.Nonempty }) = ⟨w, hw⟩ := Subtype.ext hcl
    exact congrArg f.1 hsub

theorem combineUpright_lower_connected {m : ℕ} (f_L : UprightSection m) (g : UpperAssign m) :
    (faceGraph (uprightTree (combineUpright f_L g)).1 (Fin.last m)).Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    ⟨⟨castLower ∅, last_notMem_castLower ∅⟩, ?_⟩
  intro ⟨w, hw⟩
  let hwalk := uprightDownWalk (combineUpright f_L g) w
  have hsub := mem_support_uprightDownWalk_subset (combineUpright f_L g) w
  have hface : (faceGraph (uprightTree (combineUpright f_L g)).1 (Fin.last m)).Walk
      ⟨w, hw⟩ ⟨∅, Finset.notMem_empty _⟩ :=
    hwalk.induce { v : Vertex (m + 1) | Fin.last m ∉ v }
      (fun x hx hmem => hw (hsub x hx hmem))
  have hEq : (⟨castLower ∅, last_notMem_castLower ∅⟩ :
      { v : Vertex (m + 1) // Fin.last m ∉ v }) = ⟨∅, Finset.notMem_empty _⟩ := by
    apply Subtype.ext; simp [castLower]
  rw [hEq]
  exact ⟨hface.reverse⟩

theorem combineUpright_lowerFaceTree {m : ℕ} (f_L : UprightSection m) (g : UpperAssign m) :
    lowerFaceTree (uprightTree (combineUpright f_L g))
      (combineUpright_lower_connected f_L g) = uprightTree f_L := by
  apply SpanningTree.ext
  ext u v
  rw [lowerFaceTree_adj]
  change (uprightGraph (combineUpright f_L g)).Adj (castLower u) (castLower v) ↔
    (uprightGraph f_L).Adj u v
  unfold uprightGraph
  have hhalf : ∀ a b : Vertex m,
      (∃ h : (castLower a).Nonempty,
        castLower b = (castLower a).erase ((combineUpright f_L g).1 ⟨castLower a, h⟩)) ↔
      (∃ h : a.Nonempty, b = a.erase (f_L.1 ⟨a, h⟩)) := by
    intro a b
    constructor
    · rintro ⟨ha, hEq⟩
      have ha' : a.Nonempty := by
        obtain ⟨x, hx⟩ := ha
        simp only [castLower, castSuccEmb, Finset.mem_map, Function.Embedding.coeFn_mk] at hx
        obtain ⟨c, hc, _⟩ := hx
        exact ⟨c, hc⟩
      refine ⟨ha', ?_⟩
      have hval : (combineUpright f_L g).1 ⟨castLower a, ha⟩ = (f_L.1 ⟨a, ha'⟩).castSucc := by
        simp only [combineUpright, last_notMem_castLower, ↓reduceDIte]
        exact congrArg Fin.castSucc (congrArg f_L.1 (Subtype.ext (projLower_castLower a)))
      rw [hval] at hEq
      apply castLower_injective m
      rw [hEq]
      ext x
      cases x using Fin.lastCases with
      | last => simp [last_notMem_castLower]
      | cast c => simp [castLower, castSuccEmb, Fin.castSucc_inj]
    · rintro ⟨ha', hEq⟩
      have ha : (castLower a).Nonempty := by
        obtain ⟨c, hc⟩ := ha'
        exact ⟨c.castSucc, Finset.mem_map.mpr ⟨c, hc, rfl⟩⟩
      refine ⟨ha, ?_⟩
      have hval : (combineUpright f_L g).1 ⟨castLower a, ha⟩ = (f_L.1 ⟨a, ha'⟩).castSucc := by
        simp only [combineUpright, last_notMem_castLower, ↓reduceDIte]
        exact congrArg Fin.castSucc (congrArg f_L.1 (Subtype.ext (projLower_castLower a)))
      rw [hval, hEq]
      ext x
      cases x using Fin.lastCases with
      | last => simp [last_notMem_castLower]
      | cast c => simp [castLower, castSuccEmb, Fin.castSucc_inj]
  exact or_congr (hhalf u v) (hhalf v u)

theorem combineUpright_upperFaceGraph_adj {m : ℕ} (f_L : UprightSection m) (g : UpperAssign m)
    (u v : Vertex m) :
    (upperFaceGraph (uprightTree (combineUpright f_L g))).Adj u v ↔
      (∃ (hu : u.Nonempty) (c : Fin m), g.1 ⟨u, hu⟩ = some c ∧ v = u.erase c) ∨
      (∃ (hv : v.Nonempty) (c : Fin m), g.1 ⟨v, hv⟩ = some c ∧ u = v.erase c) := by
  change (uprightGraph (combineUpright f_L g)).Adj (castUpper u) (castUpper v) ↔ _
  unfold uprightGraph
  have hhalf : ∀ a b : Vertex m,
      (∃ h : (castUpper a).Nonempty,
        castUpper b = (castUpper a).erase ((combineUpright f_L g).1 ⟨castUpper a, h⟩)) ↔
      (∃ (ha : a.Nonempty) (c : Fin m), g.1 ⟨a, ha⟩ = some c ∧ b = a.erase c) := by
    intro a b
    have hpa : projLower (castUpper a) = a := by
      ext i; simp [projLower, castUpper, castLower, castSuccEmb]
    constructor
    · rintro ⟨ha, hEq⟩
      simp only [combineUpright, last_mem_castUpper, ↓reduceDIte] at hEq
      split_ifs at hEq with hne
      · cases hg : g.1 ⟨projLower (castUpper a), hne⟩ with
        | none =>
          rw [hg] at hEq
          exfalso
          have : Fin.last m ∈ (castUpper a).erase (Fin.last m) := hEq ▸ last_mem_castUpper b
          exact (Finset.notMem_erase _ _) this
        | some c =>
          rw [hg] at hEq
          have ha' : a.Nonempty := hpa ▸ hne
          refine ⟨ha', c, ?_, ?_⟩
          · convert hg using 2; exact Subtype.ext hpa.symm
          · apply castUpper_injective m
            rw [hEq]
            ext x
            cases x using Fin.lastCases with
            | last => simp [castUpper, (Fin.castSucc_ne_last c).symm]
            | cast j => simp [castUpper, castLower, castSuccEmb, Fin.castSucc_inj]
      · exfalso
        have : Fin.last m ∈ (castUpper a).erase (Fin.last m) := hEq ▸ last_mem_castUpper b
        exact (Finset.notMem_erase _ _) this
    · rintro ⟨ha', c, hg, rfl⟩
      have ha : (castUpper a).Nonempty := ⟨Fin.last m, last_mem_castUpper a⟩
      refine ⟨ha, ?_⟩
      simp only [combineUpright, last_mem_castUpper, ↓reduceDIte]
      have hne : (projLower (castUpper a)).Nonempty := by rwa [hpa]
      rw [dite_eq_left hne]
      have hg' : g.1 ⟨projLower (castUpper a), hne⟩ = some c := by
        convert hg using 2; exact Subtype.ext hpa
      rw [hg']
      ext x
      cases x using Fin.lastCases with
      | last => simp [castUpper, (Fin.castSucc_ne_last c).symm]
      | cast j => simp [castUpper, castLower, castSuccEmb, Fin.castSucc_inj]
  exact or_congr (hhalf u v) (hhalf v u)

theorem combineUpright_vertVerts {m : ℕ} (f_L : UprightSection m) (g : UpperAssign m)
    (u : Vertex m) :
    u ∈ vertVerts (uprightTree (combineUpright f_L g)) ↔
      (u = ∅ ∨ ∃ hu : u.Nonempty, g.1 ⟨u, hu⟩ = none) := by
  rw [mem_vertVerts]
  change (uprightGraph (combineUpright f_L g)).Adj (castLower u) (castUpper u) ↔ _
  unfold uprightGraph
  have hpa : projLower (castUpper u) = u := by
    ext i; simp [projLower, castUpper, castLower, castSuccEmb]
  have h1 : ¬ ∃ h : (castLower u).Nonempty,
      castUpper u = (castLower u).erase ((combineUpright f_L g).1 ⟨castLower u, h⟩) := by
    rintro ⟨_, hEq⟩
    have : Fin.last m ∈ (castLower u).erase _ := hEq ▸ last_mem_castUpper u
    exact last_notMem_castLower u (Finset.mem_of_mem_erase this)
  simp only [h1, false_or]
  constructor
  · rintro ⟨_, hEq⟩
    simp only [combineUpright, last_mem_castUpper, ↓reduceDIte] at hEq
    split_ifs at hEq with hne
    · cases hg : g.1 ⟨projLower (castUpper u), hne⟩ with
      | none =>
        right
        have hu : u.Nonempty := hpa ▸ hne
        exact ⟨hu, by convert hg using 2; exact Subtype.ext hpa.symm⟩
      | some c =>
        rw [hg] at hEq
        exfalso
        have : Fin.last m ∈ castLower u := by
          rw [hEq, Finset.mem_erase]
          exact ⟨(Fin.castSucc_ne_last c).symm, last_mem_castUpper u⟩
        exact last_notMem_castLower u this
    · left
      rw [hpa, Finset.not_nonempty_iff_eq_empty] at hne
      exact hne
  · intro h
    refine ⟨⟨Fin.last m, last_mem_castUpper u⟩, ?_⟩
    simp only [combineUpright, last_mem_castUpper, ↓reduceDIte]
    rcases h with rfl | ⟨hu, hg⟩
    · have hne : ¬ (projLower (castUpper (∅ : Vertex m))).Nonempty := by
        rw [hpa]; simp
      rw [dite_eq_right hne]
      simp [castUpper, castLower]
    · have hne : (projLower (castUpper u)).Nonempty := by rwa [hpa]
      rw [dite_eq_left hne]
      have hg' : g.1 ⟨projLower (castUpper u), hne⟩ = none := by
        convert hg using 2; exact Subtype.ext hpa
      rw [hg']
      simp [castUpper]

theorem combineUpright_signature_castSucc {m : ℕ} (f_L : UprightSection m) (g : UpperAssign m)
    (c : Fin m) :
    signature (uprightTree (combineUpright f_L g)) c.castSucc =
      signature (uprightTree f_L) c +
        (Finset.univ.filter fun v : { v : Vertex m // v.Nonempty } => g.1 v = some c).card := by
  classical
  rw [uprightTree_signature, uprightTree_signature]
  have hsplit : (Finset.univ.filter fun w : { w : Vertex (m + 1) // w.Nonempty } =>
      (combineUpright f_L g).1 w = c.castSucc).card =
      (Finset.univ.filter fun w : { w : Vertex (m + 1) // w.Nonempty } =>
        (combineUpright f_L g).1 w = c.castSucc ∧ Fin.last m ∉ w.1).card +
      (Finset.univ.filter fun w : { w : Vertex (m + 1) // w.Nonempty } =>
        (combineUpright f_L g).1 w = c.castSucc ∧ Fin.last m ∈ w.1).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    · rw [Finset.disjoint_left]; intro w h1 h2
      simp only [Finset.mem_filter] at h1 h2; exact h1.2.2 h2.2.2
  rw [hsplit]
  congr 1
  · refine Finset.card_bij (fun w hw => ⟨projLower w.1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        obtain ⟨x, hx⟩ := w.2
        cases x using Fin.lastCases with
        | last => exact (hw.2 hx).elim
        | cast j => exact ⟨j, (mem_projLower w.1 j).mpr hx⟩⟩) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      have hval := hw.1
      simp only [combineUpright, hw.2, ↓reduceDIte] at hval
      exact Fin.castSucc_injective m hval
    · intro w₁ h₁ w₂ h₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      have hp : projLower w₁.1 = projLower w₂.1 := congrArg Subtype.val hEq
      exact Subtype.ext (by rw [← castLower_projLower h₁.2, ← castLower_projLower h₂.2, hp])
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hne : (castLower v.1).Nonempty := by
        obtain ⟨a, ha⟩ := v.2
        exact ⟨a.castSucc, Finset.mem_map.mpr ⟨a, ha, rfl⟩⟩
      refine ⟨⟨castLower v.1, hne⟩, ?_, Subtype.ext (projLower_castLower v.1)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, last_notMem_castLower,
        combineUpright, ↓reduceDIte]
      have hsub : (⟨projLower (castLower v.1), by rw [projLower_castLower]; exact v.2⟩ :
          { u : Vertex m // u.Nonempty }) = v := Subtype.ext (projLower_castLower v.1)
      exact ⟨by rw [hsub, hv], not_false⟩
  · refine Finset.card_bij (fun w hw => ⟨projLower w.1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        have hval := hw.1
        simp only [combineUpright, hw.2, ↓reduceDIte] at hval
        split_ifs at hval with hne
        · exact hne
        · exact (Fin.castSucc_ne_last c hval.symm).elim⟩) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      have hval := hw.1
      simp only [combineUpright, hw.2, ↓reduceDIte] at hval
      split_ifs at hval with hne
      · cases hg : g.1 ⟨projLower w.1, hne⟩ with
        | none => rw [hg] at hval; exact (Fin.castSucc_ne_last c hval.symm).elim
        | some d =>
          rw [hg] at hval
          have : d = c := Fin.castSucc_injective m hval
          exact congrArg some this
      · exact (Fin.castSucc_ne_last c hval.symm).elim
    · intro w₁ h₁ w₂ h₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      have hp : projLower w₁.1 = projLower w₂.1 := congrArg Subtype.val hEq
      exact Subtype.ext (by rw [← castUpper_projLower h₁.2, ← castUpper_projLower h₂.2, hp])
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hpa : projLower (castUpper v.1) = v.1 := by
        ext i; simp [projLower, castUpper, castLower, castSuccEmb]
      refine ⟨⟨castUpper v.1, ⟨Fin.last m, last_mem_castUpper v.1⟩⟩, ?_, Subtype.ext hpa⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, last_mem_castUpper, and_true,
        combineUpright, ↓reduceDIte]
      have hne : (projLower (castUpper v.1)).Nonempty := by rw [hpa]; exact v.2
      rw [dite_eq_left hne]
      have hsub : (⟨projLower (castUpper v.1), hne⟩ : { u : Vertex m // u.Nonempty }) = v :=
        Subtype.ext hpa
      rw [hsub, hv]

theorem combineUpright_signature_last {m : ℕ} (f_L : UprightSection m) (g : UpperAssign m) :
    signature (uprightTree (combineUpright f_L g)) (Fin.last m) =
      1 + (Finset.univ.filter fun v : { v : Vertex m // v.Nonempty } => g.1 v = none).card := by
  classical
  rw [uprightTree_signature]
  let rootW : { w : Vertex (m + 1) // w.Nonempty } :=
    ⟨{Fin.last m}, ⟨Fin.last m, Finset.mem_singleton_self _⟩⟩
  have hroot_mem : rootW ∈ Finset.univ.filter fun w : { w : Vertex (m + 1) // w.Nonempty } =>
      (combineUpright f_L g).1 w = Fin.last m := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, combineUpright, rootW,
      Finset.mem_singleton_self, ↓reduceDIte]
    have hne : ¬ (projLower ({Fin.last m} : Vertex (m + 1))).Nonempty := by
      simp [projLower, Fin.castSucc_ne_last]
    rw [dite_eq_right hne]
  rw [← Finset.card_erase_add_one hroot_mem, add_comm]
  congr 1
  refine Finset.card_bij (fun w hw => ⟨projLower w.1, by
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hlast : Fin.last m ∈ w.1 := by
        by_contra hno
        have hval := hw.2
        simp only [combineUpright, hno, ↓reduceDIte] at hval
        exact Fin.castSucc_ne_last _ hval
      apply hw.1
      apply Subtype.ext
      rw [← castUpper_projLower hlast, hne]
      simp [castUpper, castLower, rootW]⟩) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    have hlast : Fin.last m ∈ w.1 := by
      by_contra hno
      have hval := hw.2
      simp only [combineUpright, hno, ↓reduceDIte] at hval
      exact Fin.castSucc_ne_last _ hval
    have hval := hw.2
    simp only [combineUpright, hlast, ↓reduceDIte] at hval
    split_ifs at hval with hne
    · cases hg : g.1 ⟨projLower w.1, hne⟩ with
      | none => rfl
      | some c => rw [hg] at hval; exact (Fin.castSucc_ne_last c hval).elim
    · exfalso
      apply hw.1
      apply Subtype.ext
      rw [← castUpper_projLower hlast, Finset.not_nonempty_iff_eq_empty.mp hne]
      simp [castUpper, castLower, rootW]
  · intro w₁ h₁ w₂ h₂ hEq
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    have hlast1 : Fin.last m ∈ w₁.1 := by
      by_contra hno; have hval := h₁.2; simp only [combineUpright, hno, ↓reduceDIte] at hval
      exact Fin.castSucc_ne_last _ hval
    have hlast2 : Fin.last m ∈ w₂.1 := by
      by_contra hno; have hval := h₂.2; simp only [combineUpright, hno, ↓reduceDIte] at hval
      exact Fin.castSucc_ne_last _ hval
    have hp : projLower w₁.1 = projLower w₂.1 := congrArg Subtype.val hEq
    exact Subtype.ext (by rw [← castUpper_projLower hlast1, ← castUpper_projLower hlast2, hp])
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hpa : projLower (castUpper v.1) = v.1 := by
      ext i; simp [projLower, castUpper, castLower, castSuccEmb]
    refine ⟨⟨castUpper v.1, ⟨Fin.last m, last_mem_castUpper v.1⟩⟩, ?_, Subtype.ext hpa⟩
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · intro hEq
      have hv0 := congrArg (fun s : { w : Vertex (m + 1) // w.Nonempty } => projLower s.1) hEq
      rw [hpa] at hv0
      obtain ⟨c, hc⟩ := v.2
      rw [hv0] at hc
      simp [rootW, projLower, Fin.castSucc_ne_last] at hc
    · simp only [combineUpright, last_mem_castUpper, ↓reduceDIte]
      have hne : (projLower (castUpper v.1)).Nonempty := by rw [hpa]; exact v.2
      rw [dite_eq_left hne]
      have hsub : (⟨projLower (castUpper v.1), hne⟩ : { u : Vertex m // u.Nonempty }) = v :=
        Subtype.ext hpa
      rw [hsub, hv]

end AlFranSimpsonTuffley
