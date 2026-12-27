module

public import AlFranSimpsonTuffley.Structure

@[expose] public section

/-!
# Saturated reduction (AST19 Theorem 8.3) and necessity (AST19 Theorem 7.1)

This module proves:
- Al Fran, Simpson & Tuffley (2019), Theorem 8.3 (`edgeSlideGraphConnected_iff_of_saturated`):
  deleting a saturated coordinate `S k = 2^m` in dimension `m + 1 ≥ 2` preserves connectivity
  of the edge-slide graph `E(S)` (and preserves `IsSignature`).
- Al Fran, Simpson & Tuffley (2019), Theorem 7.1 (`not_edgeSlideGraphConnected_of_reducible_unsat`
  and `not_edgeSlideGraphConnected_of_not_unsatIrreducible`):
  if `S` is a signature that is neither irreducible nor quasi-irreducible (equivalently
  `¬ IsUnsatIrreducible S`), then `E(S)` is disconnected.
-/

namespace AlFranSimpsonTuffley

open Finset SimpleGraph

/-! ### Part 1: Saturated reduction (AST19 Theorem 8.3) -/

/-- If `signature T (Fin.last m) = 2 ^ m`, then EVERY vertical edge `s(castLower v, castUpper v)`
belongs to `T`. -/
theorem saturated_all_vertical {m : ℕ} {T : SpanningTree (m + 1)}
    (hsat : signature T (Fin.last m) = 2 ^ m) (v : Vertex m) :
    T.1.Adj (castLower v) (castUpper v) := by
  classical
  have hcard_filt : (Finset.univ.filter fun u : Vertex (m + 1) =>
      Fin.last m ∉ u ∧ T.1.Adj u (flip u (Fin.last m))).card = 2 ^ m := by
    have h1 : signature T (Fin.last m) =
        Nat.card { u : Vertex (m + 1) // Fin.last m ∉ u ∧ T.1.Adj u (flip u (Fin.last m)) } := rfl
    rw [hsat, Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
    exact h1.symm
  have hcard_all : (Finset.univ.filter fun u : Vertex (m + 1) => Fin.last m ∉ u).card = 2 ^ m := by
    have h1 := card_lower_face_vertices (Fin.last m)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
    simpa using h1
  have hsub : (Finset.univ.filter fun u : Vertex (m + 1) =>
      Fin.last m ∉ u ∧ T.1.Adj u (flip u (Fin.last m))) ⊆
      (Finset.univ.filter fun u : Vertex (m + 1) => Fin.last m ∉ u) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact hu.1
  have hEq := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hmem : castLower v ∈ Finset.univ.filter (fun u : Vertex (m + 1) =>
      Fin.last m ∉ u ∧ T.1.Adj u (flip u (Fin.last m))) := by
    rw [hEq]
    simp
  have hadj := (Finset.mem_filter.mp hmem).2.2
  rwa [flip_castLower_last] at hadj

/-- Under saturation at `Fin.last m`, no hypercube edge of `Q_m` can appear in BOTH the lower
and upper faces of `T`. -/
theorem saturated_not_both_faces {m : ℕ} {T : SpanningTree (m + 1)}
    (hsat : signature T (Fin.last m) = 2 ^ m) {u v : Vertex m}
    (hl : T.1.Adj (castLower u) (castLower v)) :
    ¬ T.1.Adj (castUpper u) (castUpper v) := by
  intro hu
  have hvu : T.1.Adj (castLower u) (castUpper u) := saturated_all_vertical hsat u
  have hvv : T.1.Adj (castUpper v) (castLower v) := (saturated_all_vertical hsat v).symm
  have hne1 : s(castLower u, castUpper u) ≠ s(castLower u, castLower v) := by
    intro hEq
    have hmem : castUpper u ∈ (s(castLower u, castLower v) : Sym2 (Vertex (m + 1))) := by
      rw [← hEq]; exact Sym2.mem_mk_right _ _
    simp only [Sym2.mem_iff] at hmem
    rcases hmem with h1 | h2
    · exact last_notMem_castLower u (h1 ▸ last_mem_castUpper u)
    · exact last_notMem_castLower v (h2 ▸ last_mem_castUpper u)
  have hne2 : s(castUpper u, castUpper v) ≠ s(castLower u, castLower v) := by
    intro hEq
    have hmem : castUpper u ∈ (s(castLower u, castLower v) : Sym2 (Vertex (m + 1))) := by
      rw [← hEq]; exact Sym2.mem_mk_left _ _
    simp only [Sym2.mem_iff] at hmem
    rcases hmem with h1 | h2
    · exact last_notMem_castLower u (h1 ▸ last_mem_castUpper u)
    · exact last_notMem_castLower v (h2 ▸ last_mem_castUpper u)
  have hne3 : s(castUpper v, castLower v) ≠ s(castLower u, castLower v) := by
    intro hEq
    have hmem : castUpper v ∈ (s(castLower u, castLower v) : Sym2 (Vertex (m + 1))) := by
      rw [← hEq]; exact Sym2.mem_mk_left _ _
    simp only [Sym2.mem_iff] at hmem
    rcases hmem with h1 | h2
    · exact last_notMem_castLower u (h1 ▸ last_mem_castUpper v)
    · exact last_notMem_castLower v (h2 ▸ last_mem_castUpper v)
  have ha1 : (T.1.deleteEdges {s(castLower u, castLower v)}).Adj (castLower u) (castUpper u) :=
    SimpleGraph.deleteEdges_adj.mpr ⟨hvu, by simpa using hne1⟩
  have ha2 : (T.1.deleteEdges {s(castLower u, castLower v)}).Adj (castUpper u) (castUpper v) :=
    SimpleGraph.deleteEdges_adj.mpr ⟨hu, by simpa using hne2⟩
  have ha3 : (T.1.deleteEdges {s(castLower u, castLower v)}).Adj (castUpper v) (castLower v) :=
    SimpleGraph.deleteEdges_adj.mpr ⟨hvv, by simpa using hne3⟩
  exact deleteEdge_not_reachable T.2.2 hl (ha1.reachable.trans (ha2.reachable.trans ha3.reachable))

/-- Projected graph on `Q_m` obtained by collapsing vertical edges in direction `Fin.last m`. -/
def projGraph {m : ℕ} (T : SpanningTree (m + 1)) : SimpleGraph (Vertex m) where
  Adj u v := T.1.Adj (castLower u) (castLower v) ∨ T.1.Adj (castUpper u) (castUpper v)
  symm := ⟨fun _ _ h => h.elim (fun h1 => Or.inl h1.symm) (fun h2 => Or.inr h2.symm)⟩
  loopless := ⟨fun _ h => h.elim (T.1.loopless.irrefl _) (T.1.loopless.irrefl _)⟩

/-- The spanning tree of `Q_m` obtained by contracting the saturated direction `Fin.last m`. -/
def projTree {m : ℕ} (T : SpanningTree (m + 1))
    (hsat : signature T (Fin.last m) = 2 ^ m) : SpanningTree m :=
  ⟨projGraph T, by
    refine ⟨?_, ?_⟩
    · intro u v huv
      rcases huv with hl | hu
      · obtain ⟨d, hd⟩ := T.2.1 hl
        cases d using Fin.lastCases with
        | last =>
          exfalso
          have : Fin.last m ∈ castLower v := by rw [← hd]; simp
          exact last_notMem_castLower v this
        | cast c =>
          refine ⟨c, castLower_injective m ?_⟩
          rw [castLower_flip]; exact hd
      · obtain ⟨d, hd⟩ := T.2.1 hu
        cases d using Fin.lastCases with
        | last =>
          exfalso
          have : Fin.last m ∉ castUpper v := by rw [← hd]; simp
          exact this (last_mem_castUpper v)
        | cast c =>
          refine ⟨c, castUpper_injective m ?_⟩
          rw [castUpper_flip]; exact hd
    · refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨?_, ?_⟩
      · refine SimpleGraph.Connected.mk fun u v => ?_
        obtain ⟨w⟩ := T.2.2.connected (castLower u) (castLower v)
        have hwalk : ∀ {a b : Vertex (m + 1)} (p : T.1.Walk a b),
            (projGraph T).Reachable (projLower a) (projLower b) := by
          intro a b p
          induction p with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons x y z hxy _ ih =>
            obtain ⟨d, hd⟩ := T.2.1 hxy
            cases d using Fin.lastCases with
            | last =>
              rw [← hd, projLower_flip_last] at ih
              exact ih
            | cast c =>
              have hadj : (projGraph T).Adj (projLower x) (projLower y) := by
                by_cases hmx : Fin.last m ∈ x
                · have hmy : Fin.last m ∈ y := by
                    rw [← hd]; simp [mem_flip_of_ne _ (Fin.castSucc_ne_last c).symm, hmx]
                  right
                  rwa [castUpper_projLower hmx, castUpper_projLower hmy]
                · have hmy : Fin.last m ∉ y := by
                    rw [← hd]; simp [mem_flip_of_ne _ (Fin.castSucc_ne_last c).symm, hmx]
                  left
                  rwa [castLower_projLower hmx, castLower_projLower hmy]
              exact hadj.reachable.trans ih
        have h1 := hwalk w
        simpa using h1
      · -- Count edges: `2 * |V(Q_m)| - 1 = 2^m + |E(projGraph T)|`.
        classical
        rw [card_vertex, Nat.card_eq_fintype_card, Fintype.card_subtype]
        have hTcard : (Finset.univ.filter fun e : Sym2 (Vertex (m + 1)) =>
            e ∈ T.1.edgeSet).card = 2 ^ (m + 1) - 1 := by
          have := T.card_edgeSet
          rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
        have hTvert : (Finset.univ.filter fun e : Sym2 (Vertex (m + 1)) =>
            e ∈ T.1.edgeSet ∧ ∃ u, e = s(u, flip u (Fin.last m))).card = 2 ^ m := by
          have h1 := dirCount_eq_card_edgeSet_dir T.1 (Fin.last m)
          change signature T (Fin.last m) = _ at h1
          rw [hsat, Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
          exact h1.symm
        let E_nonv := Finset.univ.filter fun e : Sym2 (Vertex (m + 1)) =>
          e ∈ T.1.edgeSet ∧ ¬ ∃ u, e = s(u, flip u (Fin.last m))
        have hsplit : E_nonv.card + 2 ^ m = 2 ^ (m + 1) - 1 := by
          rw [← hTvert, ← hTcard]
          have hdisj : Disjoint E_nonv (Finset.univ.filter fun e : Sym2 (Vertex (m + 1)) =>
              e ∈ T.1.edgeSet ∧ ∃ u, e = s(u, flip u (Fin.last m))) := by
            rw [Finset.disjoint_left]
            intro e h1 h2
            exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
          rw [← Finset.card_union_of_disjoint hdisj]
          congr 1; ext e
          simp only [E_nonv, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
        have hbij : (Finset.univ.filter fun e : Sym2 (Vertex m) =>
            e ∈ (projGraph T).edgeSet).card = E_nonv.card := by
          symm
          refine Finset.card_bij (fun e _ => Sym2.map projLower e) ?_ ?_ ?_
          · intro e he
            simp only [E_nonv, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
            induction e using Sym2.ind with
            | _ x y =>
              obtain ⟨hxy, hnv⟩ := he
              change T.1.Adj x y at hxy
              obtain ⟨d, hd⟩ := T.2.1 hxy
              cases d using Fin.lastCases with
              | last => exact (hnv ⟨x, by rw [hd]⟩).elim
              | cast c =>
                simp only [Sym2.map_mk, SimpleGraph.mem_edgeSet]
                by_cases hmx : Fin.last m ∈ x
                · have hmy : Fin.last m ∈ y := by
                    rw [← hd]; simp [mem_flip_of_ne _ (Fin.castSucc_ne_last c).symm, hmx]
                  right; rwa [castUpper_projLower hmx, castUpper_projLower hmy]
                · have hmy : Fin.last m ∉ y := by
                    rw [← hd]; simp [mem_flip_of_ne _ (Fin.castSucc_ne_last c).symm, hmx]
                  left; rwa [castLower_projLower hmx, castLower_projLower hmy]
          · intro e₁ he₁ e₂ he₂ hEq
            simp only [E_nonv, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
            induction e₁ using Sym2.ind with
            | _ x₁ y₁ =>
              induction e₂ using Sym2.ind with
              | _ x₂ y₂ =>
                obtain ⟨h1, hnv1⟩ := he₁
                obtain ⟨h2, hnv2⟩ := he₂
                change T.1.Adj x₁ y₁ at h1
                change T.1.Adj x₂ y₂ at h2
                obtain ⟨d₁, hd₁⟩ := T.2.1 h1
                obtain ⟨d₂, hd₂⟩ := T.2.1 h2
                have hd1_ne : d₁ ≠ Fin.last m := fun h => hnv1 ⟨x₁, by rw [← h, hd₁]⟩
                have hd2_ne : d₂ ≠ Fin.last m := fun h => hnv2 ⟨x₂, by rw [← h, hd₂]⟩
                have hsame1 : (Fin.last m ∈ x₁) ↔ (Fin.last m ∈ y₁) := by
                  rw [← hd₁]; simp [mem_flip_of_ne _ hd1_ne.symm]
                have hsame2 : (Fin.last m ∈ x₂) ↔ (Fin.last m ∈ y₂) := by
                  rw [← hd₂]; simp [mem_flip_of_ne _ hd2_ne.symm]
                simp only [Sym2.map_mk, Sym2.eq_iff] at hEq
                rcases hEq with ⟨hx, hy⟩ | ⟨hx, hy⟩
                · by_cases hm1 : Fin.last m ∈ x₁ <;> by_cases hm2 : Fin.last m ∈ x₂
                  · have hx' : x₁ = x₂ := by
                      rw [← castUpper_projLower hm1, ← castUpper_projLower hm2, hx]
                    have hy' : y₁ = y₂ := by
                      rw [← castUpper_projLower (hsame1.mp hm1),
                        ← castUpper_projLower (hsame2.mp hm2), hy]
                    rw [hx', hy']
                  · exfalso
                    have hl : T.1.Adj (castLower (projLower x₁)) (castLower (projLower y₁)) := by
                      rw [hx, hy, castLower_projLower hm2, castLower_projLower (mt hsame2.mpr hm2)]
                      exact h2
                    have hu : T.1.Adj (castUpper (projLower x₁)) (castUpper (projLower y₁)) := by
                      rw [castUpper_projLower hm1, castUpper_projLower (hsame1.mp hm1)]
                      exact h1
                    exact saturated_not_both_faces hsat hl hu
                  · exfalso
                    have hl : T.1.Adj (castLower (projLower x₁)) (castLower (projLower y₁)) := by
                      rw [castLower_projLower hm1, castLower_projLower (mt hsame1.mpr hm1)]
                      exact h1
                    have hu : T.1.Adj (castUpper (projLower x₁)) (castUpper (projLower y₁)) := by
                      rw [hx, hy, castUpper_projLower hm2, castUpper_projLower (hsame2.mp hm2)]
                      exact h2
                    exact saturated_not_both_faces hsat hl hu
                  · have hx' : x₁ = x₂ := by
                      rw [← castLower_projLower hm1, ← castLower_projLower hm2, hx]
                    have hy' : y₁ = y₂ := by
                      rw [← castLower_projLower (mt hsame1.mpr hm1),
                        ← castLower_projLower (mt hsame2.mpr hm2), hy]
                    rw [hx', hy']
                · by_cases hm1 : Fin.last m ∈ x₁ <;> by_cases hm2 : Fin.last m ∈ x₂
                  · have hx' : x₁ = y₂ := by
                      rw [← castUpper_projLower hm1, ← castUpper_projLower (hsame2.mp hm2), hx]
                    have hy' : y₁ = x₂ := by
                      rw [← castUpper_projLower (hsame1.mp hm1), ← castUpper_projLower hm2, hy]
                    rw [hx', hy', Sym2.eq_swap]
                  · exfalso
                    have hl : T.1.Adj (castLower (projLower x₁)) (castLower (projLower y₁)) := by
                      rw [hx, hy, castLower_projLower (mt hsame2.mpr hm2), castLower_projLower hm2]
                      exact h2.symm
                    have hu : T.1.Adj (castUpper (projLower x₁)) (castUpper (projLower y₁)) := by
                      rw [castUpper_projLower hm1, castUpper_projLower (hsame1.mp hm1)]
                      exact h1
                    exact saturated_not_both_faces hsat hl hu
                  · exfalso
                    have hl : T.1.Adj (castLower (projLower x₁)) (castLower (projLower y₁)) := by
                      rw [castLower_projLower hm1, castLower_projLower (mt hsame1.mpr hm1)]
                      exact h1
                    have hu : T.1.Adj (castUpper (projLower x₁)) (castUpper (projLower y₁)) := by
                      rw [hx, hy, castUpper_projLower (hsame2.mp hm2), castUpper_projLower hm2]
                      exact h2.symm
                    exact saturated_not_both_faces hsat hl hu
                  · have hx' : x₁ = y₂ := by
                      rw [← castLower_projLower hm1,
                        ← castLower_projLower (mt hsame2.mpr hm2), hx]
                    have hy' : y₁ = x₂ := by
                      rw [← castLower_projLower (mt hsame1.mpr hm1),
                        ← castLower_projLower hm2, hy]
                    rw [hx', hy', Sym2.eq_swap]
          · intro e he
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
            induction e using Sym2.ind with
            | _ u v =>
              change (projGraph T).Adj u v at he
              rcases he with hl | hu
              · refine ⟨s(castLower u, castLower v), ?_, by simp⟩
                simp only [E_nonv, Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨hl, ?_⟩
                rintro ⟨w, hEq⟩
                have hmem : Fin.last m ∈ flip w (Fin.last m) ∨ Fin.last m ∈ w := by
                  by_cases h : Fin.last m ∈ w
                  · exact Or.inr h
                  · left; simp [h]
                rcases hmem with h1 | h1
                · have hm : flip w (Fin.last m) ∈ (s(castLower u, castLower v) : Sym2 (Vertex (m + 1))) := by
                    rw [hEq]; exact Sym2.mem_mk_right _ _
                  simp only [Sym2.mem_iff] at hm
                  rcases hm with h2 | h2
                  · exact last_notMem_castLower u (h2 ▸ h1)
                  · exact last_notMem_castLower v (h2 ▸ h1)
                · have hm : w ∈ (s(castLower u, castLower v) : Sym2 (Vertex (m + 1))) := by
                    rw [hEq]; exact Sym2.mem_mk_left _ _
                  simp only [Sym2.mem_iff] at hm
                  rcases hm with h2 | h2
                  · exact last_notMem_castLower u (h2 ▸ h1)
                  · exact last_notMem_castLower v (h2 ▸ h1)
              · refine ⟨s(castUpper u, castUpper v), ?_, by simp⟩
                simp only [E_nonv, Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨hu, ?_⟩
                rintro ⟨w, hEq⟩
                have hmem : Fin.last m ∉ flip w (Fin.last m) ∨ Fin.last m ∉ w := by
                  by_cases h : Fin.last m ∈ w
                  · left; simp [h]
                  · exact Or.inr h
                rcases hmem with h1 | h1
                · have hm : flip w (Fin.last m) ∈ (s(castUpper u, castUpper v) : Sym2 (Vertex (m + 1))) := by
                    rw [hEq]; exact Sym2.mem_mk_right _ _
                  simp only [Sym2.mem_iff] at hm
                  rcases hm with h2 | h2
                  · exact h1 (h2.symm ▸ last_mem_castUpper u)
                  · exact h1 (h2.symm ▸ last_mem_castUpper v)
                · have hm : w ∈ (s(castUpper u, castUpper v) : Sym2 (Vertex (m + 1))) := by
                    rw [hEq]; exact Sym2.mem_mk_left _ _
                  simp only [Sym2.mem_iff] at hm
                  rcases hm with h2 | h2
                  · exact h1 (h2.symm ▸ last_mem_castUpper u)
                  · exact h1 (h2.symm ▸ last_mem_castUpper v)
        have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; ring
        have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        omega⟩

theorem projTree_signature {m : ℕ} (T : SpanningTree (m + 1))
    (hsat : signature T (Fin.last m) = 2 ^ m) (d : Fin m) :
    signature (projTree T hsat) d = signature T d.castSucc := by
  classical
  change dirCount (projGraph T) d = dirCount T.1 d.castSucc
  unfold dirCount
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]
  symm
  refine Finset.card_bij (fun w _ => projLower w) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    refine ⟨by simpa using hw.1, ?_⟩
    by_cases hmw : Fin.last m ∈ w
    · have hmf : Fin.last m ∈ flip w d.castSucc := by
        simp [mem_flip_of_ne _ (Fin.castSucc_ne_last d).symm, hmw]
      right
      rw [castUpper_projLower hmw, ← projLower_flip_castSucc, castUpper_projLower hmf]
      exact hw.2
    · have hmf : Fin.last m ∉ flip w d.castSucc := by
        simp [mem_flip_of_ne _ (Fin.castSucc_ne_last d).symm, hmw]
      left
      rw [castLower_projLower hmw, ← projLower_flip_castSucc, castLower_projLower hmf]
      exact hw.2
  · intro w₁ hw₁ w₂ hw₂ hEq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
    by_cases hm1 : Fin.last m ∈ w₁ <;> by_cases hm2 : Fin.last m ∈ w₂
    · rw [← castUpper_projLower hm1, ← castUpper_projLower hm2, hEq]
    · exfalso
      have hu : T.1.Adj (castUpper (projLower w₁)) (castUpper (flip (projLower w₁) d)) := by
        rw [castUpper_projLower hm1, ← projLower_flip_castSucc,
          castUpper_projLower (by simp [mem_flip_of_ne _ (Fin.castSucc_ne_last d).symm, hm1])]
        exact hw₁.2
      have hl : T.1.Adj (castLower (projLower w₁)) (castLower (flip (projLower w₁) d)) := by
        rw [hEq, castLower_projLower hm2, ← projLower_flip_castSucc,
          castLower_projLower (by simp [mem_flip_of_ne _ (Fin.castSucc_ne_last d).symm, hm2])]
        exact hw₂.2
      exact saturated_not_both_faces hsat hl hu
    · exfalso
      have hl : T.1.Adj (castLower (projLower w₁)) (castLower (flip (projLower w₁) d)) := by
        rw [castLower_projLower hm1, ← projLower_flip_castSucc,
          castLower_projLower (by simp [mem_flip_of_ne _ (Fin.castSucc_ne_last d).symm, hm1])]
        exact hw₁.2
      have hu : T.1.Adj (castUpper (projLower w₁)) (castUpper (flip (projLower w₁) d)) := by
        rw [hEq, castUpper_projLower hm2, ← projLower_flip_castSucc,
          castUpper_projLower (by simp [mem_flip_of_ne _ (Fin.castSucc_ne_last d).symm, hm2])]
        exact hw₂.2
      exact saturated_not_both_faces hsat hl hu
    · rw [← castLower_projLower hm1, ← castLower_projLower hm2, hEq]
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rcases hu.2 with hl | hu'
    · refine ⟨castLower u, ?_, projLower_castLower u⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · simp [castLower, castSuccEmb, hu.1]
      · rwa [← castLower_flip]
    · refine ⟨castUpper u, ?_, projLower_castUpper u⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · have hne : d.castSucc ≠ Fin.last m := Fin.castSucc_ne_last d
        simp [castUpper, castLower, castSuccEmb, hne, hu.1]
      · rwa [← castUpper_flip]

/-- Canonical lift of a spanning tree `L` of `Q_m` to a saturated spanning tree of `Q_{m+1}`
having `L` on the lower face, all `2^m` vertical edges, and no upper-face edges. -/
def liftGraph {m : ℕ} (L : SpanningTree m) : SimpleGraph (Vertex (m + 1)) where
  Adj x y :=
    (Fin.last m ∉ x ∧ Fin.last m ∉ y ∧ L.1.Adj (projLower x) (projLower y)) ∨
    flip x (Fin.last m) = y
  symm := ⟨fun x y h => by
    rcases h with ⟨hx, hy, hadj⟩ | hfl
    · exact Or.inl ⟨hy, hx, hadj.symm⟩
    · exact Or.inr (flip_eq_iff.mp hfl).symm⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨_, _, hadj⟩ | hfl
    · exact L.1.loopless.irrefl _ hadj
    · exact flip_ne x (Fin.last m) hfl⟩

def liftTree {m : ℕ} (L : SpanningTree m) : SpanningTree (m + 1) :=
  ⟨liftGraph L, by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      rcases hxy with ⟨hx, hy, hadj⟩ | hfl
      · obtain ⟨d, hd⟩ := L.2.1 hadj
        refine ⟨d.castSucc, ?_⟩
        rw [← castLower_projLower hx, ← castLower_projLower hy, ← castLower_flip, hd]
      · exact ⟨Fin.last m, hfl⟩
    · refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨?_, ?_⟩
      · refine SimpleGraph.Connected.mk fun x y => ?_
        have hdown : ∀ w : Vertex (m + 1), (liftGraph L).Reachable w (castLower (projLower w)) := by
          intro w
          by_cases hm : Fin.last m ∈ w
          · have hfl : flip w (Fin.last m) = castLower (projLower w) := by
              conv_lhs => rw [← castUpper_projLower hm]
              exact flip_castUpper_last (projLower w)
            exact (SimpleGraph.Adj.reachable (Or.inr hfl))
          · conv_rhs => rw [castLower_projLower hm]
        have hlower : ∀ u v : Vertex m, (liftGraph L).Reachable (castLower u) (castLower v) := by
          intro u v
          obtain ⟨p⟩ := L.2.2.connected u v
          induction p with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons a b c hab _ ih =>
            have hadj : (liftGraph L).Adj (castLower a) (castLower b) :=
              Or.inl ⟨last_notMem_castLower a, last_notMem_castLower b, by simpa using hab⟩
            exact hadj.reachable.trans ih
        exact (hdown x).trans ((hlower _ _).trans (hdown y).symm)
      · classical
        rw [card_vertex, Nat.card_eq_fintype_card, Fintype.card_subtype]
        let E_lo := Finset.univ.filter fun e : Sym2 (Vertex (m + 1)) =>
          e ∈ (liftGraph L).edgeSet ∧ ∀ w ∈ e, Fin.last m ∉ w
        let E_v := Finset.univ.filter fun e : Sym2 (Vertex (m + 1)) =>
          e ∈ (liftGraph L).edgeSet ∧ ¬ ∀ w ∈ e, Fin.last m ∉ w
        have hdisj : Disjoint E_lo E_v := by
          rw [Finset.disjoint_left]
          intro e h1 h2
          exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
        have hunion : (Finset.univ.filter fun e : Sym2 (Vertex (m + 1)) =>
            e ∈ (liftGraph L).edgeSet) = E_lo ∪ E_v := by
          ext e
          simp only [E_lo, E_v, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
        have hcard_lo : E_lo.card = 2 ^ m - 1 := by
          have hLcard := L.card_edgeSet
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hLcard
          rw [← hLcard]
          refine Finset.card_bij (fun e _ => Sym2.map projLower e) ?_ ?_ ?_
          · intro e he
            simp only [E_lo, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
            induction e using Sym2.ind with
            | _ x y =>
              obtain ⟨hxy, hnm⟩ := he
              have hx : Fin.last m ∉ x := hnm x (Sym2.mem_mk_left _ _)
              have hy : Fin.last m ∉ y := hnm y (Sym2.mem_mk_right _ _)
              change (liftGraph L).Adj x y at hxy
              rcases hxy with ⟨_, _, hadj⟩ | hfl
              · exact hadj
              · exfalso; apply hy; rw [← hfl]; simp [hx]
          · intro e₁ he₁ e₂ he₂ hEq
            simp only [E_lo, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
            induction e₁ using Sym2.ind with
            | _ x₁ y₁ =>
              induction e₂ using Sym2.ind with
              | _ x₂ y₂ =>
                have hx1 := he₁.2 x₁ (Sym2.mem_mk_left _ _)
                have hy1 := he₁.2 y₁ (Sym2.mem_mk_right _ _)
                have hx2 := he₂.2 x₂ (Sym2.mem_mk_left _ _)
                have hy2 := he₂.2 y₂ (Sym2.mem_mk_right _ _)
                simp only [Sym2.map_mk, Sym2.eq_iff] at hEq
                rcases hEq with ⟨hx, hy⟩ | ⟨hx, hy⟩
                · rw [← castLower_projLower hx1, ← castLower_projLower hy1,
                    ← castLower_projLower hx2, ← castLower_projLower hy2, hx, hy]
                · rw [← castLower_projLower hx1, ← castLower_projLower hy1,
                    ← castLower_projLower hx2, ← castLower_projLower hy2, hx, hy, Sym2.eq_swap]
          · intro e he
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
            induction e using Sym2.ind with
            | _ u v =>
              refine ⟨s(castLower u, castLower v), ?_, by simp⟩
              simp only [E_lo, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨Or.inl ⟨last_notMem_castLower u, last_notMem_castLower v, by simpa using he⟩,
                fun w hw => ?_⟩
              simp only [Sym2.mem_iff] at hw
              rcases hw with rfl | rfl <;> exact last_notMem_castLower _
        have hcard_v : E_v.card = 2 ^ m := by
          have hvcard : (Finset.univ : Finset (Vertex m)).card = 2 ^ m := by
            rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
          rw [← hvcard]
          symm
          refine Finset.card_bij (fun v _ => s(castLower v, castUpper v)) ?_ ?_ ?_
          · intro v _
            simp only [E_v, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨Or.inr (flip_castLower_last v), fun hall =>
              hall (castUpper v) (Sym2.mem_mk_right _ _) (last_mem_castUpper v)⟩
          · intro v₁ _ v₂ _ hEq
            rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact castLower_injective m h1
            · exact (last_notMem_castLower v₁ (h1 ▸ last_mem_castUpper v₂)).elim
          · intro e he
            simp only [E_v, Finset.mem_filter, Finset.mem_univ, true_and] at he
            induction e using Sym2.ind with
            | _ x y =>
              obtain ⟨hxy, hnot⟩ := he
              change (liftGraph L).Adj x y at hxy
              rcases hxy with ⟨hx, hy, _⟩ | hfl
              · exfalso
                apply hnot
                intro w hw
                simp only [Sym2.mem_iff] at hw
                rcases hw with rfl | rfl <;> assumption
              · by_cases hmx : Fin.last m ∈ x
                · have hmy : Fin.last m ∉ y := by rw [← hfl]; simp [hmx]
                  refine ⟨projLower y, Finset.mem_univ _, ?_⟩
                  rw [castLower_projLower hmy, ← flip_castLower_last, castLower_projLower hmy,
                    ← hfl, flip_flip, Sym2.eq_swap]
                · refine ⟨projLower x, Finset.mem_univ _, ?_⟩
                  rw [castLower_projLower hmx, ← flip_castLower_last, castLower_projLower hmx, hfl]
        rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_lo, hcard_v]
        have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; ring
        have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        omega⟩

theorem liftTree_signature_last {m : ℕ} (L : SpanningTree m) :
    signature (liftTree L) (Fin.last m) = 2 ^ m := by
  classical
  change dirCount (liftGraph L) (Fin.last m) = 2 ^ m
  unfold dirCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hEq : (Finset.univ.filter fun u : Vertex (m + 1) =>
      Fin.last m ∉ u ∧ (liftGraph L).Adj u (flip u (Fin.last m))) =
      (Finset.univ.filter fun u : Vertex (m + 1) => Fin.last m ∉ u) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    intro _; exact Or.inr rfl
  rw [hEq]
  have h1 := card_lower_face_vertices (Fin.last m)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
  simpa using h1

theorem projTree_liftTree {m : ℕ} (L : SpanningTree m) :
    projTree (liftTree L) (liftTree_signature_last L) = L := by
  apply SpanningTree.ext
  ext u v
  change (projGraph (liftTree L)).Adj u v ↔ L.1.Adj u v
  simp only [projGraph, liftTree, liftGraph]
  constructor
  · rintro ((⟨_, _, h⟩ | hfl) | (⟨h1, _, _⟩ | hfl))
    · simpa using h
    · exfalso
      have : Fin.last m ∈ castLower v := by rw [← hfl]; simp
      exact last_notMem_castLower v this
    · exact (h1 (last_mem_castUpper u)).elim
    · exfalso
      have : Fin.last m ∉ castUpper v := by rw [← hfl]; simp
      exact this (last_mem_castUpper v)
  · intro huv
    exact Or.inl (Or.inl ⟨last_notMem_castLower u, last_notMem_castLower v, by simpa using huv⟩)

theorem liftTree_signature_castSucc {m : ℕ} (L : SpanningTree m) (d : Fin m) :
    signature (liftTree L) d.castSucc = signature L d := by
  have h := projTree_signature (liftTree L) (liftTree_signature_last L) d
  rw [projTree_liftTree] at h
  exact h.symm

/-- Every saturated spanning tree `T` is slide-reachable to `liftTree (projTree T hsat)` by
sliding each upper-face edge straight down in direction `Fin.last m`. -/
theorem saturated_slide_to_lift {m : ℕ} (T : SpanningTree (m + 1))
    (hsat : signature T (Fin.last m) = 2 ^ m) :
    SlideReachable T (liftTree (projTree T hsat)) := by
  classical
  let upperCount (T₀ : SpanningTree (m + 1)) : ℕ :=
    (Finset.univ.filter fun e : Sym2 (Vertex (m + 1)) =>
      e ∈ T₀.1.edgeSet ∧ ∀ w ∈ e, Fin.last m ∈ w).card
  have aux : ∀ r : ℕ, ∀ (T₀ : SpanningTree (m + 1)) (hs₀ : signature T₀ (Fin.last m) = 2 ^ m),
      upperCount T₀ = r → SlideReachable T₀ (liftTree (projTree T₀ hs₀)) := by
    intro r
    induction r with
    | zero =>
      intro T₀ hs₀ hr
      have hEq : T₀ = liftTree (projTree T₀ hs₀) := by
        apply SpanningTree.ext
        ext x y
        constructor
        · intro hxy
          obtain ⟨d, hd⟩ := T₀.2.1 hxy
          cases d using Fin.lastCases with
          | last => exact Or.inr hd
          | cast c =>
            by_cases hmx : Fin.last m ∈ x
            · exfalso
              have hmy : Fin.last m ∈ y := by
                rw [← hd]; simp [mem_flip_of_ne _ (Fin.castSucc_ne_last c).symm, hmx]
              have hmem : s(x, y) ∈ Finset.univ.filter (fun e : Sym2 (Vertex (m + 1)) =>
                  e ∈ T₀.1.edgeSet ∧ ∀ w ∈ e, Fin.last m ∈ w) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨hxy, fun w hw => ?_⟩
                simp only [Sym2.mem_iff] at hw
                rcases hw with rfl | rfl <;> assumption
              have hpos : 0 < upperCount T₀ := Finset.card_pos.mpr ⟨s(x, y), hmem⟩
              omega
            · have hmy : Fin.last m ∉ y := by
                rw [← hd]; simp [mem_flip_of_ne _ (Fin.castSucc_ne_last c).symm, hmx]
              left
              refine ⟨hmx, hmy, Or.inl ?_⟩
              rwa [castLower_projLower hmx, castLower_projLower hmy]
        · intro hxy
          rcases hxy with ⟨hx, hy, hadj⟩ | hfl
          · rcases hadj with hl | hu
            · rwa [castLower_projLower hx, castLower_projLower hy] at hl
            · exfalso
              have hmem : s(castUpper (projLower x), castUpper (projLower y)) ∈
                  Finset.univ.filter (fun e : Sym2 (Vertex (m + 1)) =>
                    e ∈ T₀.1.edgeSet ∧ ∀ w ∈ e, Fin.last m ∈ w) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨hu, fun w hw => ?_⟩
                simp only [Sym2.mem_iff] at hw
                rcases hw with rfl | rfl <;> exact last_mem_castUpper _
              have hpos : 0 < upperCount T₀ := Finset.card_pos.mpr ⟨_, hmem⟩
              omega
          · by_cases hmx : Fin.last m ∈ x
            · have hmy : Fin.last m ∉ y := by rw [← hfl]; simp [hmx]
              have hyx : flip y (Fin.last m) = x := by rw [← hfl, flip_flip]
              have h1 := saturated_all_vertical hs₀ (projLower y)
              rw [castLower_projLower hmy, ← flip_castLower_last, castLower_projLower hmy,
                hyx] at h1
              exact h1.symm
            · have h1 := saturated_all_vertical hs₀ (projLower x)
              rwa [castLower_projLower hmx, ← flip_castLower_last, castLower_projLower hmx,
                hfl] at h1
      conv_lhs => rw [hEq]
    | succ r ih =>
      intro T₀ hs₀ hr
      have hne : (Finset.univ.filter fun e : Sym2 (Vertex (m + 1)) =>
          e ∈ T₀.1.edgeSet ∧ ∀ w ∈ e, Fin.last m ∈ w).Nonempty := by
        dsimp only [upperCount] at hr
        exact Finset.card_pos.mp (by omega)
      obtain ⟨e, he⟩ := hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      induction e using Sym2.ind with
      | _ x y =>
        obtain ⟨hxy, hboth⟩ := he
        have hmx : Fin.last m ∈ x := hboth x (Sym2.mem_mk_left _ _)
        have hmy : Fin.last m ∈ y := hboth y (Sym2.mem_mk_right _ _)
        change T₀.1.Adj x y at hxy
        obtain ⟨d, hd⟩ := T₀.2.1 hxy
        have hdl : d ≠ Fin.last m := by
          rintro rfl
          have : Fin.last m ∉ y := by rw [← hd]; simp [hmx]
          exact this hmy
        -- Show `flip x (Fin.last m)` and `flip y (Fin.last m)` are separated in `T₀ \ {s(x, y)}`.
        have hcut : ¬ (T₀.1.deleteEdges {s(x, flip x d)}).Reachable
            (flip x (Fin.last m)) (flip (flip x d) (Fin.last m)) := by
          rw [hd]
          intro hreach
          have hvx : T₀.1.Adj (flip x (Fin.last m)) x := by
            have h1 := saturated_all_vertical hs₀ (projLower x)
            rwa [← flip_castUpper_last, castUpper_projLower hmx] at h1
          have hvy : T₀.1.Adj (flip y (Fin.last m)) y := by
            have h1 := saturated_all_vertical hs₀ (projLower y)
            rwa [← flip_castUpper_last, castUpper_projLower hmy] at h1
          have hne_vx : s(flip x (Fin.last m), x) ≠ s(x, y) := by
            intro hEq
            have hmem : flip x (Fin.last m) ∈ (s(x, y) : Sym2 (Vertex (m + 1))) := by
              rw [← hEq]; exact Sym2.mem_mk_left _ _
            simp only [Sym2.mem_iff] at hmem
            rcases hmem with h1 | h2
            · exact flip_ne x (Fin.last m) h1
            · have : Fin.last m ∉ y := by rw [← h2]; simp [hmx]
              exact this hmy
          have hne_vy : s(flip y (Fin.last m), y) ≠ s(x, y) := by
            intro hEq
            have hmem : flip y (Fin.last m) ∈ (s(x, y) : Sym2 (Vertex (m + 1))) := by
              rw [← hEq]; exact Sym2.mem_mk_left _ _
            simp only [Sym2.mem_iff] at hmem
            rcases hmem with h1 | h2
            · have : Fin.last m ∉ x := by rw [← h1]; simp [hmy]
              exact this hmx
            · exact flip_ne y (Fin.last m) h2
          have hrx : (T₀.1.deleteEdges {s(x, y)}).Reachable x (flip x (Fin.last m)) :=
            (SimpleGraph.deleteEdges_adj.mpr ⟨hvx.symm, by
              simpa [Sym2.eq_swap] using hne_vx⟩).reachable
          have hry : (T₀.1.deleteEdges {s(x, y)}).Reachable (flip y (Fin.last m)) y :=
            (SimpleGraph.deleteEdges_adj.mpr ⟨hvy, by simpa using hne_vy⟩).reachable
          exact deleteEdge_not_reachable T₀.2.2 hxy (hrx.trans (hreach.trans hry))
        have hadj_d : T₀.1.Adj x (flip x d) := by rwa [hd]
        obtain ⟨T₁, hslide, hset⟩ := edgeSlide_of_cut T₀ hdl hadj_d hcut
        have hs₁ : signature T₁ (Fin.last m) = 2 ^ m := by
          rw [← hslide.signature_eq, hs₀]
        have hproj_eq : projTree T₁ hs₁ = projTree T₀ hs₀ := by
          apply SpanningTree.ext
          ext u v
          change (projGraph T₁).Adj u v ↔ (projGraph T₀).Adj u v
          have hmem_iff : ∀ a b : Vertex (m + 1), T₁.1.Adj a b ↔
              s(a, b) = s(flip x (Fin.last m), flip (flip x d) (Fin.last m)) ∨
              (T₀.1.Adj a b ∧ s(a, b) ≠ s(x, flip x d)) := by
            intro a b
            have h := Set.ext_iff.mp hset s(a, b)
            simpa [SimpleGraph.mem_edgeSet] using h
          simp only [projGraph, hmem_iff]
          constructor
          · rintro ((h1 | ⟨h1, _⟩) | (h2 | ⟨h2, _⟩))
            · right
              have hfx : flip x (Fin.last m) = castLower (projLower x) := by
                conv_lhs => rw [← castUpper_projLower hmx]
                exact flip_castUpper_last (projLower x)
              have hfy : flip (flip x d) (Fin.last m) = castLower (projLower y) := by
                rw [hd]
                conv_lhs => rw [← castUpper_projLower hmy]
                exact flip_castUpper_last (projLower y)
              rw [hfx, hfy, Sym2.eq_iff] at h1
              rcases h1 with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
              · rw [castLower_injective m hu1, castLower_injective m hv1,
                  castUpper_projLower hmx, castUpper_projLower hmy]
                exact hxy
              · rw [castLower_injective m hu1, castLower_injective m hv1,
                  castUpper_projLower hmx, castUpper_projLower hmy]
                exact hxy.symm
            · exact Or.inl h1
            · exfalso
              have hmem : castUpper u ∈
                  (s(flip x (Fin.last m), flip (flip x d) (Fin.last m)) : Sym2 (Vertex (m + 1))) := by
                rw [← h2]; exact Sym2.mem_mk_left _ _
              simp only [Sym2.mem_iff] at hmem
              rcases hmem with h1 | h1
              · have : Fin.last m ∉ castUpper u := by rw [h1]; simp [hmx]
                exact this (last_mem_castUpper u)
              · have : Fin.last m ∉ castUpper u := by rw [h1, hd]; simp [hmy]
                exact this (last_mem_castUpper u)
            · exact Or.inr h2
          · rintro (hl | hu)
            · left; right
              refine ⟨hl, fun hEq => ?_⟩
              have hmem : x ∈ (s(castLower u, castLower v) : Sym2 (Vertex (m + 1))) := by
                rw [hEq]; exact Sym2.mem_mk_left _ _
              simp only [Sym2.mem_iff] at hmem
              rcases hmem with rfl | rfl <;> exact last_notMem_castLower _ hmx
            · by_cases hEq : s(castUpper u, castUpper v) = s(x, flip x d)
              · left; left
                rw [hd] at hEq ⊢
                rw [Sym2.eq_iff] at hEq
                rcases hEq with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
                · rw [← hu1, ← hv1, flip_castUpper_last, flip_castUpper_last]
                · rw [← hu1, ← hv1, flip_castUpper_last, flip_castUpper_last, Sym2.eq_swap]
              · exact Or.inr (Or.inr ⟨hu, hEq⟩)
        have hcount₁ : upperCount T₁ = r := by
          have hEq_filt : (Finset.univ.filter fun e : Sym2 (Vertex (m + 1)) =>
              e ∈ T₁.1.edgeSet ∧ ∀ w ∈ e, Fin.last m ∈ w) =
              (Finset.univ.filter fun e : Sym2 (Vertex (m + 1)) =>
                e ∈ T₀.1.edgeSet ∧ ∀ w ∈ e, Fin.last m ∈ w).erase s(x, flip x d) := by
            ext e'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
              hset, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨rfl | ⟨h1, h2⟩, hall⟩
              · exfalso
                have : Fin.last m ∈ flip x (Fin.last m) := hall _ (Sym2.mem_mk_left _ _)
                simp [hmx] at this
              · exact ⟨h2, h1, hall⟩
            · rintro ⟨h2, h1, hall⟩
              exact ⟨Or.inr ⟨h1, h2⟩, hall⟩
          have hmem0 : s(x, flip x d) ∈ Finset.univ.filter (fun e : Sym2 (Vertex (m + 1)) =>
              e ∈ T₀.1.edgeSet ∧ ∀ w ∈ e, Fin.last m ∈ w) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨hadj_d, fun w hw => ?_⟩
            rw [hd] at hw
            exact hboth w hw
          have hdec := Finset.card_erase_add_one hmem0
          change upperCount T₁ = r
          dsimp only [upperCount] at hr ⊢
          rw [hEq_filt]
          omega
        have htail := ih T₁ hs₁ hcount₁
        rw [hproj_eq] at htail
        exact Relation.ReflTransGen.head hslide htail
  exact aux (upperCount T) T hsat rfl

/-- An edge slide in `Q_m` lifts directly to an edge slide between `liftTree`s in `Q_{m+1}`. -/
theorem liftTree_edgeSlide {m : ℕ} {L₁ L₂ : SpanningTree m} (h : EdgeSlide L₁ L₂) :
    EdgeSlide (liftTree L₁) (liftTree L₂) := by
  obtain ⟨u, d, s, hds, he, hset⟩ := h
  have hds' : d.castSucc ≠ s.castSucc := fun hEq => hds (Fin.castSucc_injective m hEq)
  refine ⟨castLower u, d.castSucc, s.castSucc, hds', ?_, ?_⟩
  · change (liftGraph L₁).Adj (castLower u) (flip (castLower u) d.castSucc)
    rw [← castLower_flip]
    exact Or.inl ⟨last_notMem_castLower _, last_notMem_castLower _, by simpa using he⟩
  · ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
        SimpleGraph.mem_edgeSet]
      change (liftGraph L₂).Adj x y ↔
        s(x, y) = s(flip (castLower u) s.castSucc, flip (flip (castLower u) d.castSucc) s.castSucc) ∨
        ((liftGraph L₁).Adj x y ∧ s(x, y) ≠ s(castLower u, flip (castLower u) d.castSucc))
      rw [← castLower_flip, ← castLower_flip, ← castLower_flip]
      have hsym : ∀ a b : Vertex m,
          (Fin.last m ∉ x → Fin.last m ∉ y →
            ((s(x, y) : Sym2 (Vertex (m + 1))) = s(castLower a, castLower b) ↔
              s(projLower x, projLower y) = s(a, b))) := by
        intro a b hx hy
        rw [Sym2.eq_iff, Sym2.eq_iff]
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; rw [← castLower_projLower hx, ← castLower_projLower hy, h1, h2]; exact ⟨rfl, rfl⟩
          · right; rw [← castLower_projLower hx, ← castLower_projLower hy, h1, h2]; exact ⟨rfl, rfl⟩
      by_cases hx : Fin.last m ∉ x
      · by_cases hy : Fin.last m ∉ y
        · have hnot_fl : flip x (Fin.last m) ≠ y := by
            intro hfl; apply hy; rw [← hfl]; simp [hx]
          rw [hsym _ _ hx hy, ne_eq, hsym _ _ hx hy, ← ne_eq]
          simp only [liftGraph, hx, hy, hnot_fl, or_false]
          have hmem := Set.ext_iff.mp hset s(projLower x, projLower y)
          simpa [SimpleGraph.mem_edgeSet] using hmem
        · have hne1 : s(x, y) ≠ s(castLower (flip u s), castLower (flip (flip u d) s)) := by
            intro hEq
            have hm : y ∈ (s(castLower (flip u s), castLower (flip (flip u d) s)) :
                Sym2 (Vertex (m + 1))) := by
              rw [← hEq]; exact Sym2.mem_mk_right _ _
            simp only [Sym2.mem_iff] at hm
            rcases hm with rfl | rfl <;> exact hy (last_notMem_castLower _)
          have hne2 : s(x, y) ≠ s(castLower u, castLower (flip u d)) := by
            intro hEq
            have hm : y ∈ (s(castLower u, castLower (flip u d)) : Sym2 (Vertex (m + 1))) := by
              rw [← hEq]; exact Sym2.mem_mk_right _ _
            simp only [Sym2.mem_iff] at hm
            rcases hm with rfl | rfl <;> exact hy (last_notMem_castLower _)
          simp [liftGraph, hy, hne1, hne2]
      · have hne1 : s(x, y) ≠ s(castLower (flip u s), castLower (flip (flip u d) s)) := by
          intro hEq
          have hm : x ∈ (s(castLower (flip u s), castLower (flip (flip u d) s)) :
              Sym2 (Vertex (m + 1))) := by
            rw [← hEq]; exact Sym2.mem_mk_left _ _
          simp only [Sym2.mem_iff] at hm
          rcases hm with rfl | rfl <;> exact hx (last_notMem_castLower _)
        have hne2 : s(x, y) ≠ s(castLower u, castLower (flip u d)) := by
          intro hEq
          have hm : x ∈ (s(castLower u, castLower (flip u d)) : Sym2 (Vertex (m + 1))) := by
            rw [← hEq]; exact Sym2.mem_mk_left _ _
          simp only [Sym2.mem_iff] at hm
          rcases hm with rfl | rfl <;> exact hx (last_notMem_castLower _)
        simp [liftGraph, hx, hne1, hne2]

theorem liftTree_slideReachable {m : ℕ} {L₁ L₂ : SpanningTree m} (h : SlideReachable L₁ L₂) :
    SlideReachable (liftTree L₁) (liftTree L₂) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (liftTree_edgeSlide hstep)

/-- Under saturation at `Fin.last m`, any single edge slide either leaves `projTree` unchanged
or induces a single edge slide on `projTree`. -/
theorem projTree_edgeSlide_or_eq {m : ℕ} {T₁ T₂ : SpanningTree (m + 1)}
    (hsat₁ : signature T₁ (Fin.last m) = 2 ^ m) (h : EdgeSlide T₁ T₂) :
    let hsat₂ : signature T₂ (Fin.last m) = 2 ^ m := by rw [← h.signature_eq, hsat₁]
    projTree T₁ hsat₁ = projTree T₂ hsat₂ ∨ EdgeSlide (projTree T₁ hsat₁) (projTree T₂ hsat₂) := by
  intro hsat₂
  obtain ⟨u, d, s, hds, he, hset⟩ := h
  have hnot := EdgeSlide.not_mem_old hds he hset
  cases d using Fin.lastCases with
  | last =>
    -- Impossible: `T₁` already contains ALL vertical edges!
    exfalso
    apply hnot
    by_cases hmu : Fin.last m ∈ u
    · have hms : Fin.last m ∈ flip u s := by
        simp [hds, hmu]
      have h1 := saturated_all_vertical hsat₁ (projLower (flip u s))
      rw [← flip_castUpper_last, castUpper_projLower hms, flip_comm] at h1
      exact h1.symm
    · have hms : Fin.last m ∉ flip u s := by
        simp [hds, hmu]
      have h1 := saturated_all_vertical hsat₁ (projLower (flip u s))
      rw [castLower_projLower hms, ← flip_castLower_last, castLower_projLower hms, flip_comm] at h1
      exact h1
  | cast d' =>
    have hmem_iff : ∀ a b : Vertex (m + 1), T₂.1.Adj a b ↔
        s(a, b) = s(flip u s, flip (flip u d'.castSucc) s) ∨
        (T₁.1.Adj a b ∧ s(a, b) ≠ s(u, flip u d'.castSucc)) := by
      intro a b
      have h1 := Set.ext_iff.mp hset s(a, b)
      simpa [SimpleGraph.mem_edgeSet] using h1
    cases s using Fin.lastCases with
    | last =>
      -- Vertical slide of a non-vertical edge leaves `projTree` invariant!
      left
      apply SpanningTree.ext
      ext x y
      change (projGraph T₁).Adj x y ↔ (projGraph T₂).Adj x y
      simp only [projGraph, hmem_iff]
      have h_proj_same : ∀ w : Vertex (m + 1),
          (Fin.last m ∈ w →
            (s(castUpper x, castUpper y) = s(w, flip w d'.castSucc) ↔
            s(castLower x, castLower y) = s(flip w (Fin.last m), flip (flip w d'.castSucc) (Fin.last m)))) ∧
          (Fin.last m ∉ w →
            (s(castLower x, castLower y) = s(w, flip w d'.castSucc) ↔
            s(castUpper x, castUpper y) = s(flip w (Fin.last m), flip (flip w d'.castSucc) (Fin.last m)))) := by
        intro w
        constructor
        · intro _hmw
          rw [Sym2.eq_iff, Sym2.eq_iff]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · left; rw [← h2, ← h1, flip_castUpper_last, flip_castUpper_last]; exact ⟨rfl, rfl⟩
            · right; rw [← h1, ← h2, flip_castUpper_last, flip_castUpper_last]; exact ⟨rfl, rfl⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · left
              exact ⟨by simpa using congrArg (fun z => flip z (Fin.last m)) h1,
                by simpa using congrArg (fun z => flip z (Fin.last m)) h2⟩
            · right
              exact ⟨by simpa using congrArg (fun z => flip z (Fin.last m)) h1,
                by simpa using congrArg (fun z => flip z (Fin.last m)) h2⟩
        · intro _hmw
          rw [Sym2.eq_iff, Sym2.eq_iff]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · left; rw [← h2, ← h1, flip_castLower_last, flip_castLower_last]; exact ⟨rfl, rfl⟩
            · right; rw [← h1, ← h2, flip_castLower_last, flip_castLower_last]; exact ⟨rfl, rfl⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · left
              exact ⟨by simpa using congrArg (fun z => flip z (Fin.last m)) h1,
                by simpa using congrArg (fun z => flip z (Fin.last m)) h2⟩
            · right
              exact ⟨by simpa using congrArg (fun z => flip z (Fin.last m)) h1,
                by simpa using congrArg (fun z => flip z (Fin.last m)) h2⟩
      by_cases hmu : Fin.last m ∈ u
      · have heq := (h_proj_same u).1 hmu
        constructor
        · rintro (hl | hu)
          · left; right
            refine ⟨hl, fun hEq => ?_⟩
            have hm : u ∈ (s(castLower x, castLower y) : Sym2 (Vertex (m + 1))) := by
              rw [hEq]; exact Sym2.mem_mk_left _ _
            simp only [Sym2.mem_iff] at hm
            rcases hm with rfl | rfl <;> exact last_notMem_castLower _ hmu
          · by_cases hEq : s(castUpper x, castUpper y) = s(u, flip u d'.castSucc)
            · left; left; exact heq.mp hEq
            · exact Or.inr (Or.inr ⟨hu, hEq⟩)
        · rintro ((h1 | ⟨h1, _⟩) | (h2 | ⟨h2, _⟩))
          · right
            have hEq := heq.mpr h1
            rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨hA, hB⟩ | ⟨hA, hB⟩
            · rw [hA, hB]; exact he
            · rw [hA, hB]; exact SimpleGraph.Adj.symm he
          · exact Or.inl h1
          · exfalso
            have hm : flip u (Fin.last m) ∈ (s(castUpper x, castUpper y) : Sym2 (Vertex (m + 1))) := by
              rw [h2]; exact Sym2.mem_mk_left _ _
            simp only [Sym2.mem_iff] at hm
            rcases hm with h1 | h1
            · have : Fin.last m ∉ castUpper x := by rw [← h1]; simp [hmu]
              exact this (last_mem_castUpper x)
            · have : Fin.last m ∉ castUpper y := by rw [← h1]; simp [hmu]
              exact this (last_mem_castUpper y)
          · exact Or.inr h2
      · have heq := (h_proj_same u).2 hmu
        constructor
        · rintro (hl | hu)
          · by_cases hEq : s(castLower x, castLower y) = s(u, flip u d'.castSucc)
            · right; left; exact heq.mp hEq
            · exact Or.inl (Or.inr ⟨hl, hEq⟩)
          · right; right
            refine ⟨hu, fun hEq => ?_⟩
            have hm : u ∈ (s(castUpper x, castUpper y) : Sym2 (Vertex (m + 1))) := by
              rw [hEq]; exact Sym2.mem_mk_left _ _
            simp only [Sym2.mem_iff] at hm
            rcases hm with rfl | rfl <;> exact hmu (last_mem_castUpper _)
        · rintro ((h1 | ⟨h1, _⟩) | (h2 | ⟨h2, _⟩))
          · exfalso
            have hm : flip u (Fin.last m) ∈ (s(castLower x, castLower y) : Sym2 (Vertex (m + 1))) := by
              rw [h1]; exact Sym2.mem_mk_left _ _
            simp only [Sym2.mem_iff] at hm
            rcases hm with h1' | h1'
            · have : Fin.last m ∈ castLower x := by rw [← h1']; simp [hmu]
              exact last_notMem_castLower x this
            · have : Fin.last m ∈ castLower y := by rw [← h1']; simp [hmu]
              exact last_notMem_castLower y this
          · exact Or.inl h1
          · left
            have hEq := heq.mpr h2
            rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨hA, hB⟩ | ⟨hA, hB⟩
            · rw [hA, hB]; exact he
            · rw [hA, hB]; exact SimpleGraph.Adj.symm he
          · exact Or.inr h2
    | cast s' =>
      -- Horizontal slide induces an `EdgeSlide` on `projTree`!
      right
      have hds' : d' ≠ s' := fun hEq => hds (congrArg Fin.castSucc hEq)
      refine ⟨projLower u, d', s', hds', ?_, ?_⟩
      · change (projGraph T₁).Adj (projLower u) (flip (projLower u) d')
        rw [← projLower_flip_castSucc]
        by_cases hmu : Fin.last m ∈ u
        · have hmd : Fin.last m ∈ flip u d'.castSucc := by
            simp [mem_flip_of_ne _ (Fin.castSucc_ne_last d').symm, hmu]
          right; rwa [castUpper_projLower hmu, castUpper_projLower hmd]
        · have hmd : Fin.last m ∉ flip u d'.castSucc := by
            simp [mem_flip_of_ne _ (Fin.castSucc_ne_last d').symm, hmu]
          left; rwa [castLower_projLower hmu, castLower_projLower hmd]
      · ext e
        induction e using Sym2.ind with
        | _ x y =>
          simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
            SimpleGraph.mem_edgeSet]
          change (projGraph T₂).Adj x y ↔ _
          simp only [projGraph, hmem_iff]
          have hlo_old : s(castLower x, castLower y) = s(u, flip u d'.castSucc) →
              s(x, y) = s(projLower u, flip (projLower u) d') := by
            intro hEq
            have := congrArg (Sym2.map projLower) hEq
            simpa [projLower_flip_castSucc] using this
          have hup_old : s(castUpper x, castUpper y) = s(u, flip u d'.castSucc) →
              s(x, y) = s(projLower u, flip (projLower u) d') := by
            intro hEq
            have := congrArg (Sym2.map projLower) hEq
            simpa [projLower_flip_castSucc] using this
          have hlo_new : s(castLower x, castLower y) = s(flip u s'.castSucc, flip (flip u d'.castSucc) s'.castSucc) →
              s(x, y) = s(flip (projLower u) s', flip (flip (projLower u) d') s') := by
            intro hEq
            have := congrArg (Sym2.map projLower) hEq
            simpa [projLower_flip_castSucc] using this
          have hup_new : s(castUpper x, castUpper y) = s(flip u s'.castSucc, flip (flip u d'.castSucc) s'.castSucc) →
              s(x, y) = s(flip (projLower u) s', flip (flip (projLower u) d') s') := by
            intro hEq
            have := congrArg (Sym2.map projLower) hEq
            simpa [projLower_flip_castSucc] using this
          constructor
          · rintro ((h1 | ⟨h1, hne1⟩) | (h2 | ⟨h2, hne2⟩))
            · exact Or.inl (hlo_new h1)
            · right; refine ⟨Or.inl h1, fun hEq => ?_⟩
              -- If `s(x, y) = s(projLower u, flip (projLower u) d')`, then `u` must be in upper face
              -- (else `hne1` fails), contradicting `saturated_not_both_faces`!
              by_cases hmu : Fin.last m ∈ u
              · have hmd : Fin.last m ∈ flip u d'.castSucc := by
                  simp [mem_flip_of_ne _ (Fin.castSucc_ne_last d').symm, hmu]
                have hu_adj : T₁.1.Adj (castUpper x) (castUpper y) := by
                  rw [← projLower_flip_castSucc, Sym2.eq_iff] at hEq
                  rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · rwa [castUpper_projLower hmu, castUpper_projLower hmd]
                  · rw [castUpper_projLower hmd, castUpper_projLower hmu]; exact he.symm
                exact saturated_not_both_faces hsat₁ h1 hu_adj
              · apply hne1
                have hmd : Fin.last m ∉ flip u d'.castSucc := by
                  simp [mem_flip_of_ne _ (Fin.castSucc_ne_last d').symm, hmu]
                rw [← projLower_flip_castSucc, Sym2.eq_iff] at hEq
                rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rw [castLower_projLower hmu, castLower_projLower hmd]
                · rw [castLower_projLower hmd, castLower_projLower hmu, Sym2.eq_swap]
            · exact Or.inl (hup_new h2)
            · right; refine ⟨Or.inr h2, fun hEq => ?_⟩
              by_cases hmu : Fin.last m ∈ u
              · apply hne2
                have hmd : Fin.last m ∈ flip u d'.castSucc := by
                  simp [mem_flip_of_ne _ (Fin.castSucc_ne_last d').symm, hmu]
                rw [← projLower_flip_castSucc, Sym2.eq_iff] at hEq
                rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rw [castUpper_projLower hmu, castUpper_projLower hmd]
                · rw [castUpper_projLower hmd, castUpper_projLower hmu, Sym2.eq_swap]
              · have hmd : Fin.last m ∉ flip u d'.castSucc := by
                  simp [mem_flip_of_ne _ (Fin.castSucc_ne_last d').symm, hmu]
                have hl_adj : T₁.1.Adj (castLower x) (castLower y) := by
                  rw [← projLower_flip_castSucc, Sym2.eq_iff] at hEq
                  rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · rwa [castLower_projLower hmu, castLower_projLower hmd]
                  · rw [castLower_projLower hmd, castLower_projLower hmu]; exact he.symm
                exact saturated_not_both_faces hsat₁ hl_adj h2
          · rintro (hnew | ⟨hl | hu, hne⟩)
            · by_cases hmu : Fin.last m ∈ u
              · have hms : Fin.last m ∈ flip u s'.castSucc := by
                  simp [mem_flip_of_ne _ (Fin.castSucc_ne_last s').symm, hmu]
                have hmds : Fin.last m ∈ flip (flip u d'.castSucc) s'.castSucc := by
                  simp [mem_flip_of_ne _ (Fin.castSucc_ne_last s').symm,
                    mem_flip_of_ne _ (Fin.castSucc_ne_last d').symm, hmu]
                right; left
                rw [← projLower_flip_castSucc, ← projLower_flip_castSucc,
                  ← projLower_flip_castSucc, Sym2.eq_iff] at hnew
                rcases hnew with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rw [castUpper_projLower hms, castUpper_projLower hmds]
                · rw [castUpper_projLower hmds, castUpper_projLower hms, Sym2.eq_swap]
              · have hms : Fin.last m ∉ flip u s'.castSucc := by
                  simp [mem_flip_of_ne _ (Fin.castSucc_ne_last s').symm, hmu]
                have hmds : Fin.last m ∉ flip (flip u d'.castSucc) s'.castSucc := by
                  simp [mem_flip_of_ne _ (Fin.castSucc_ne_last s').symm,
                    mem_flip_of_ne _ (Fin.castSucc_ne_last d').symm, hmu]
                left; left
                rw [← projLower_flip_castSucc, ← projLower_flip_castSucc,
                  ← projLower_flip_castSucc, Sym2.eq_iff] at hnew
                rcases hnew with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rw [castLower_projLower hms, castLower_projLower hmds]
                · rw [castLower_projLower hmds, castLower_projLower hms, Sym2.eq_swap]
            · exact Or.inl (Or.inr ⟨hl, fun hEq => hne (hlo_old hEq)⟩)
            · exact Or.inr (Or.inr ⟨hu, fun hEq => hne (hup_old hEq)⟩)

theorem projTree_slideReachable {m : ℕ} {T₁ T₂ : SpanningTree (m + 1)}
    (hsat₁ : signature T₁ (Fin.last m) = 2 ^ m) (h : SlideReachable T₁ T₂) :
    let hsat₂ : signature T₂ (Fin.last m) = 2 ^ m := by
      rw [← SlideReachable.signature_eq h, hsat₁]
    SlideReachable (projTree T₁ hsat₁) (projTree T₂ hsat₂) := by
  induction h with
  | refl => exact .refl
  | @tail b c hreach hstep ih =>
    have hsatb : signature b (Fin.last m) = 2 ^ m := by
      rw [← SlideReachable.signature_eq hreach, hsat₁]
    rcases projTree_edgeSlide_or_eq hsatb hstep with hEq | hslide
    · dsimp only
      rw [← hEq]
      exact ih
    · exact ih.tail hslide

/-- AST19 Theorem 8.3 (last-coordinate form): deleting a saturated last coordinate `Fin.last m`
preserves connectivity of `E(S)`. -/
theorem edgeSlideGraphConnected_iff_of_saturated_last {m : ℕ} {S : Fin (m + 1) → ℕ}
    (hsat : S (Fin.last m) = 2 ^ m) :
    EdgeSlideGraphConnected S ↔ EdgeSlideGraphConnected (fun i : Fin m => S i.castSucc) := by
  constructor
  · intro hconn L₁ L₂ hL₁ hL₂
    have h1 : signature (liftTree L₁) = S := by
      funext d
      cases d using Fin.lastCases with
      | last => rw [liftTree_signature_last, hsat]
      | cast c => rw [liftTree_signature_castSucc, hL₁]
    have h2 : signature (liftTree L₂) = S := by
      funext d
      cases d using Fin.lastCases with
      | last => rw [liftTree_signature_last, hsat]
      | cast c => rw [liftTree_signature_castSucc, hL₂]
    have hreach := hconn (liftTree L₁) (liftTree L₂) h1 h2
    have hproj := projTree_slideReachable (liftTree_signature_last L₁) hreach
    simpa [projTree_liftTree] using hproj
  · intro hconn T₁ T₂ hT₁ hT₂
    have hs₁ : signature T₁ (Fin.last m) = 2 ^ m := by rw [hT₁, hsat]
    have hs₂ : signature T₂ (Fin.last m) = 2 ^ m := by rw [hT₂, hsat]
    have hp₁ : signature (projTree T₁ hs₁) = fun i : Fin m => S i.castSucc := by
      funext i; rw [projTree_signature, hT₁]
    have hp₂ : signature (projTree T₂ hs₂) = fun i : Fin m => S i.castSucc := by
      funext i; rw [projTree_signature, hT₂]
    have h1 := saturated_slide_to_lift T₁ hs₁
    have h2 := liftTree_slideReachable (hconn _ _ hp₁ hp₂)
    have h3 := (saturated_slide_to_lift T₂ hs₂).symm
    exact h1.trans (h2.trans h3)

theorem isSignature_iff_of_saturated_last {m : ℕ} {S : Fin (m + 1) → ℕ}
    (hsat : S (Fin.last m) = 2 ^ m) :
    IsSignature S ↔ IsSignature (fun i : Fin m => S i.castSucc) := by
  constructor
  · rintro ⟨T, rfl⟩
    exact ⟨projTree T hsat, funext fun i => projTree_signature T hsat i⟩
  · rintro ⟨L, hL⟩
    refine ⟨liftTree L, funext fun d => ?_⟩
    cases d using Fin.lastCases with
    | last => rw [liftTree_signature_last, hsat]
    | cast c => rw [liftTree_signature_castSucc, hL]

/-- Permutation sending `Fin.last m ↦ k` and `i.castSucc ↦ k.succAbove i`. -/
noncomputable def fromLastPerm {m : ℕ} (k : Fin (m + 1)) : Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective (Fin.lastCases k k.succAbove) <|
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro x y hEq
      cases x using Fin.lastCases with
      | last =>
        cases y using Fin.lastCases with
        | last => rfl
        | cast j =>
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hEq
          exact (Fin.succAbove_ne k j hEq.symm).elim
      | cast i =>
        cases y using Fin.lastCases with
        | last =>
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hEq
          exact (Fin.succAbove_ne k i hEq).elim
        | cast j =>
          simp only [Fin.lastCases_castSucc] at hEq
          exact congrArg Fin.castSucc (Fin.succAbove_right_injective hEq), rfl⟩

/-- Al Fran, Simpson & Tuffley (2019), Theorem 8.3: deleting any saturated coordinate `S k = 2^m`
preserves connectivity of the edge-slide graph `E(S)`. -/
theorem edgeSlideGraphConnected_iff_of_saturated {m : ℕ} {S : Fin (m + 1) → ℕ}
    (k : Fin (m + 1)) (hsat : S k = 2 ^ m) :
    EdgeSlideGraphConnected S ↔ EdgeSlideGraphConnected (S ∘ k.succAbove) := by
  let σ := (fromLastPerm k).symm
  have hperm : EdgeSlideGraphConnected S ↔ EdgeSlideGraphConnected (S ∘ σ.symm) := by
    constructor
    · exact edgeSlideGraphConnected_perm σ
    · intro h
      have h1 := edgeSlideGraphConnected_perm σ.symm h
      have hEq : (S ∘ σ.symm) ∘ σ.symm.symm = S := by funext x; simp
      rwa [hEq] at h1
  have hlast : (S ∘ σ.symm) (Fin.last m) = 2 ^ m := by
    change S (fromLastPerm k (Fin.last m)) = 2 ^ m
    simpa [fromLastPerm] using hsat
  have hcast : (fun i : Fin m => (S ∘ σ.symm) i.castSucc) = S ∘ k.succAbove := by
    funext i
    change S (fromLastPerm k i.castSucc) = S (k.succAbove i)
    simp [fromLastPerm]
  rw [hperm, edgeSlideGraphConnected_iff_of_saturated_last hlast, hcast]

theorem isSignature_iff_of_saturated {m : ℕ} {S : Fin (m + 1) → ℕ}
    (k : Fin (m + 1)) (hsat : S k = 2 ^ m) :
    IsSignature S ↔ IsSignature (S ∘ k.succAbove) := by
  let σ := (fromLastPerm k).symm
  have hperm : IsSignature S ↔ IsSignature (S ∘ σ.symm) := by
    constructor
    · exact isSignature_perm σ
    · intro h
      have h1 := isSignature_perm σ.symm h
      have hEq : (S ∘ σ.symm) ∘ σ.symm.symm = S := by funext x; simp
      rwa [hEq] at h1
  have hlast : (S ∘ σ.symm) (Fin.last m) = 2 ^ m := by
    change S (fromLastPerm k (Fin.last m)) = 2 ^ m
    simpa [fromLastPerm] using hsat
  have hcast : (fun i : Fin m => (S ∘ σ.symm) i.castSucc) = S ∘ k.succAbove := by
    funext i
    change S (fromLastPerm k i.castSucc) = S (k.succAbove i)
    simp [fromLastPerm]
  rw [hperm, isSignature_iff_of_saturated_last hlast, hcast]

/-! ### Part 2: Necessity (AST19 Theorem 7.1) -/

/-- Directional edge count inside the `Aᶜ`-fiber `{ v : Vertex n | v ∩ A = x }`. -/
noncomputable def fiberDirCount {n : ℕ} (T : SpanningTree n) (A : Finset (Fin n))
    (x : Vertex n) (d : Fin n) : ℕ :=
  Nat.card { u : Vertex n // u ∩ A = x ∧ d ∉ u ∧ T.1.Adj u (flip u d) }

/-- When `A` is reducible for `signature T₁`, every single edge slide preserves the directional
edge counts of every `Aᶜ`-fiber. -/
theorem edgeSlide_preserves_fiberDirCount {n : ℕ} {T₁ T₂ : SpanningTree n}
    {A : Finset (Fin n)} (hA : ∑ d ∈ A, signature T₁ d = 2 ^ A.card - 1)
    (hslide : EdgeSlide T₁ T₂) (x : Vertex n) (_hx : x ⊆ A) (c : Fin n) (hcA : c ∉ A) :
    fiberDirCount T₂ A x c = fiberDirCount T₁ A x c := by
  classical
  obtain ⟨u, d, s, hds, he, hset⟩ := hslide
  have hsig_eq : signature T₁ = signature T₂ := EdgeSlide.signature_eq ⟨u, d, s, hds, he, hset⟩
  have hA2 : ∑ j ∈ A, signature T₂ j = 2 ^ A.card - 1 := by rw [← hsig_eq, hA]
  have hnot := EdgeSlide.not_mem_old hds he hset
  -- Helper: fiber edge count equals `2^(n - |A|) - 1` in both `T₁` and `T₂`.
  have hfiber_card : ∀ (T : SpanningTree n), (∑ j ∈ A, signature T j = 2 ^ A.card - 1) →
      ∀ y ⊆ A, (Finset.univ.filter fun e : Sym2 (Vertex n) =>
        e ∈ T.1.edgeSet ∧ ∀ w ∈ e, w ∩ A = y).card = 2 ^ (n - A.card) - 1 := by
    intro T hAT y hy
    have htree := reducible_fiber_isTree T hAT y hy
    have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp htree).2
    have hcardV : Nat.card { v : Vertex n | v ∩ A = y } = 2 ^ (n - A.card) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hEq : (Finset.univ.filter fun v : Vertex n => v ∩ A = y).card =
          (Finset.univ \ A).powerset.card := by
        refine Finset.card_bij (fun v _ => v \ A) ?_ ?_ ?_
        · intro v _
          rw [Finset.mem_powerset]
          intro j hj
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hj).2⟩
        · intro v₁ hv₁ v₂ hv₂ hEq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
          ext j
          by_cases hj : j ∈ A
          · have h1 : j ∈ v₁ ∩ A ↔ j ∈ v₂ ∩ A := by rw [hv₁, hv₂]
            simpa [hj] using h1
          · have h1 : j ∈ v₁ \ A ↔ j ∈ v₂ \ A := by rw [hEq]
            simpa [hj] using h1
        · intro z hz
          have hzsub : z ⊆ Finset.univ \ A := Finset.mem_powerset.mp hz
          refine ⟨y ∪ z, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            ext j
            by_cases hj : j ∈ A
            · have hjz : j ∉ z := fun h => (Finset.mem_sdiff.mp (hzsub h)).2 hj
              simp [hj, hjz]
            · have hjy : j ∉ y := fun h => hj (hy h)
              simp [hj, hjy]
          · ext j
            by_cases hj : j ∈ A
            · have hjz : j ∉ z := fun h => (Finset.mem_sdiff.mp (hzsub h)).2 hj
              simp [hj, hjz]
            · have hjy : j ∉ y := fun h => hj (hy h)
              simp [hj, hjy]
      change (Finset.univ.filter fun v : Vertex n => v ∩ A = y).card = 2 ^ (n - A.card)
      rw [hEq, Finset.card_powerset, Finset.card_sdiff_of_subset (Finset.subset_univ A),
        Finset.card_univ, Fintype.card_fin]
    have hcardE : Nat.card (T.1.induce { v : Vertex n | v ∩ A = y }).edgeSet =
        (Finset.univ.filter fun e : Sym2 (Vertex n) =>
          e ∈ T.1.edgeSet ∧ ∀ w ∈ e, w ∩ A = y).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        induction e using Sym2.ind with
        | _ a b =>
          refine ⟨he, fun w hw => ?_⟩
          simp only [Sym2.map_mk, Sym2.mem_iff] at hw
          rcases hw with rfl | rfl
          · exact a.2
          · exact b.2
      · intro e₁ _ e₂ _ hEq
        exact Sym2.map.injective Subtype.coe_injective hEq
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        induction e using Sym2.ind with
        | _ a b =>
          obtain ⟨hab, hall⟩ := he
          have ha : a ∩ A = y := hall a (Sym2.mem_mk_left _ _)
          have hb : b ∩ A = y := hall b (Sym2.mem_mk_right _ _)
          refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hab
    omega
  -- Express `fiberDirCount T A x c` via edges (since `c ∉ A`).
  have hdir : ∀ (T : SpanningTree n), fiberDirCount T A x c =
      (Finset.univ.filter fun e : Sym2 (Vertex n) =>
        e ∈ T.1.edgeSet ∧ (∀ w ∈ e, w ∩ A = x) ∧ ∃ w, e = s(w, flip w c)).card := by
    intro T
    unfold fiberDirCount
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_bij (fun w _ => s(w, flip w c)) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      refine ⟨hw.2.2, fun z hz => ?_, w, rfl⟩
      simp only [Sym2.mem_iff] at hz
      rcases hz with rfl | rfl
      · exact hw.1
      · rw [← hw.1]
        ext j
        by_cases hjc : j = c
        · subst hjc; simp [hcA]
        · simp [mem_flip_of_ne _ hjc]
    · intro w₁ hw₁ w₂ hw₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · exfalso
        have : c ∈ w₂ := by rw [← h2]; simp [hw₁.2.1]
        exact hw₂.2.1 this
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      obtain ⟨heT, hfib, w, rfl⟩ := he
      have hadj : T.1.Adj w (flip w c) := heT
      by_cases hcw : c ∈ w
      · refine ⟨flip w c, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hfib (flip w c) (Sym2.mem_mk_right _ _), by simp [hcw], ?_⟩
          rw [flip_flip]; exact hadj.symm
        · rw [flip_flip, Sym2.eq_swap]
      · exact ⟨w, by simp [hfib w (Sym2.mem_mk_left _ _), hcw, hadj], rfl⟩
  rw [hdir T₂, hdir T₁]
  by_cases hcd : c = d
  · subst hcd
    -- Impossible for `s ∈ A` because sliding `e` out of fiber `u ∩ A` would drop its edge count!
    have hsA : s ∉ A := by
      intro hs_in
      let y := u ∩ A
      have hyA : y ⊆ A := Finset.inter_subset_right
      have hc1 := hfiber_card T₁ hA y hyA
      have hc2 := hfiber_card T₂ hA2 y hyA
      have hold_in : ∀ w ∈ (s(u, flip u c) : Sym2 (Vertex n)), w ∩ A = y := by
        intro w hw
        simp only [Sym2.mem_iff] at hw
        rcases hw with rfl | rfl
        · rfl
        · ext j
          by_cases hjc : j = c
          · subst hjc; simp [y, hcA]
          · simp [y, mem_flip_of_ne _ hjc]
      have hnew_not : ¬ ∀ w ∈ (s(flip u s, flip (flip u c) s) : Sym2 (Vertex n)), w ∩ A = y := by
        intro hall
        have h1 := hall (flip u s) (Sym2.mem_mk_left _ _)
        have h2 : s ∈ flip u s ∩ A ↔ s ∈ u ∩ A := by rw [h1]
        simp [hs_in] at h2
      have hEq_fib : (Finset.univ.filter fun e : Sym2 (Vertex n) =>
          e ∈ T₂.1.edgeSet ∧ ∀ w ∈ e, w ∩ A = y) =
          (Finset.univ.filter fun e : Sym2 (Vertex n) =>
            e ∈ T₁.1.edgeSet ∧ ∀ w ∈ e, w ∩ A = y).erase s(u, flip u c) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          hset, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | ⟨h1, h2⟩, hall⟩
          · exact (hnew_not hall).elim
          · exact ⟨h2, h1, hall⟩
        · rintro ⟨h2, h1, hall⟩
          exact ⟨Or.inr ⟨h1, h2⟩, hall⟩
      have hmem0 : s(u, flip u c) ∈ Finset.univ.filter (fun e : Sym2 (Vertex n) =>
          e ∈ T₁.1.edgeSet ∧ ∀ w ∈ e, w ∩ A = y) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hold_in⟩
      have hdec := Finset.card_erase_add_one hmem0
      rw [← hEq_fib, hc2, hc1] at hdec
      omega
    -- Since `c ∉ A` and `s ∉ A`, both `e` and `e'` lie in the SAME `Aᶜ`-fiber `u ∩ A`!
    have hboth : (∀ w ∈ (s(u, flip u c) : Sym2 (Vertex n)), w ∩ A = x) ↔
        (∀ w ∈ (s(flip u s, flip (flip u c) s) : Sym2 (Vertex n)), w ∩ A = x) := by
      have hf : ∀ w : Vertex n, ∀ j ∉ A, (flip w j) ∩ A = w ∩ A := by
        intro w j hj
        ext t
        by_cases htj : t = j
        · subst htj; simp [hj]
        · simp [mem_flip_of_ne _ htj]
      simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, hf _ s hsA, hf _ c hcA]
    by_cases hux : ∀ w ∈ (s(u, flip u c) : Sym2 (Vertex n)), w ∩ A = x
    · have hux' := hboth.mp hux
      have hEq : (Finset.univ.filter fun e : Sym2 (Vertex n) =>
          e ∈ T₂.1.edgeSet ∧ (∀ w ∈ e, w ∩ A = x) ∧ ∃ w, e = s(w, flip w c)) =
          insert s(flip u s, flip (flip u c) s)
            ((Finset.univ.filter fun e : Sym2 (Vertex n) =>
              e ∈ T₁.1.edgeSet ∧ (∀ w ∈ e, w ∩ A = x) ∧ ∃ w, e = s(w, flip w c)).erase
              s(u, flip u c)) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase, hset, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | ⟨he1, hne1⟩, hfib, hw⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hne1, he1, hfib, hw⟩
        · rintro (rfl | ⟨hne1, he1, hfib, hw⟩)
          · exact ⟨Or.inl rfl, hux', flip u s, by rw [flip_comm]⟩
          · exact ⟨Or.inr ⟨he1, hne1⟩, hfib, hw⟩
      rw [hEq, Finset.card_insert_of_notMem, Finset.card_erase_add_one]
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hux, u, rfl⟩
      · intro hm; exact hnot (Finset.mem_filter.mp (Finset.mem_of_mem_erase hm)).2.1
    · have hux' : ¬ ∀ w ∈ (s(flip u s, flip (flip u c) s) : Sym2 (Vertex n)), w ∩ A = x :=
        fun h => hux (hboth.mpr h)
      congr 1; ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hset,
        Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | ⟨he1, _⟩, hfib, hw⟩
        · exact (hux' hfib).elim
        · exact ⟨he1, hfib, hw⟩
      · rintro ⟨he1, hfib, hw⟩
        exact ⟨Or.inr ⟨he1, fun hEq => hux (hEq ▸ hfib)⟩, hfib, hw⟩
  · congr 1; ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hset,
      Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | ⟨he1, _⟩, hfib, w, heq⟩
      · exfalso
        rw [flip_comm u d s] at heq
        exact hcd (dir_of_sym2_eq heq.symm)
      · exact ⟨he1, hfib, w, heq⟩
    · rintro ⟨he1, hfib, w, rfl⟩
      exact ⟨Or.inr ⟨he1, sym2_flip_ne_of_dir_ne w u hcd⟩, hfib, w, rfl⟩

theorem slideReachable_preserves_fiberDirCount {n : ℕ} {T₁ T₂ : SpanningTree n}
    {A : Finset (Fin n)} (hA : ∑ d ∈ A, signature T₁ d = 2 ^ A.card - 1)
    (hreach : SlideReachable T₁ T₂) (x : Vertex n) (hx : x ⊆ A) (c : Fin n) (hcA : c ∉ A) :
    fiberDirCount T₂ A x c = fiberDirCount T₁ A x c := by
  induction hreach with
  | refl => rfl
  | @tail T_mid T_end hr hstep ih =>
    have hAmid : ∑ d ∈ A, signature T_mid d = 2 ^ A.card - 1 := by
      rw [← SlideReachable.signature_eq hr, hA]
    rw [edgeSlide_preserves_fiberDirCount hAmid hstep x hx c hcA, ih]

/-! ### Gluing spanning trees on `Q_a` and `Q_b` into `Q_{a + b}` -/

def splitLeft {a b : ℕ} (v : Vertex (a + b)) : Vertex a :=
  Finset.univ.filter fun i : Fin a => Fin.castAdd b i ∈ v

def splitRight {a b : ℕ} (v : Vertex (a + b)) : Vertex b :=
  Finset.univ.filter fun j : Fin b => Fin.natAdd a j ∈ v

def joinVertex {a b : ℕ} (x : Vertex a) (y : Vertex b) : Vertex (a + b) :=
  x.map ⟨Fin.castAdd b, Fin.castAdd_injective a b⟩ ∪
  y.map ⟨Fin.natAdd a, Fin.natAdd_injective b a⟩

@[simp] theorem splitLeft_join {a b : ℕ} (x : Vertex a) (y : Vertex b) :
    splitLeft (joinVertex x y) = x := by
  ext i
  simp only [splitLeft, joinVertex, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro (⟨i', hi', hEq⟩ | ⟨j, _, hEq⟩)
    · exact Fin.castAdd_injective a b hEq ▸ hi'
    · exfalso; have := congrArg Fin.val hEq; simp at this; omega
  · intro hi; exact Or.inl ⟨i, hi, rfl⟩

@[simp] theorem splitRight_join {a b : ℕ} (x : Vertex a) (y : Vertex b) :
    splitRight (joinVertex x y) = y := by
  ext j
  simp only [splitRight, joinVertex, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro (⟨i, _, hEq⟩ | ⟨j', hj', hEq⟩)
    · exfalso; have := congrArg Fin.val hEq; simp at this; omega
    · exact Fin.natAdd_injective b a hEq ▸ hj'
  · intro hj; exact Or.inr ⟨j, hj, rfl⟩

@[simp] theorem join_split {a b : ℕ} (v : Vertex (a + b)) :
    joinVertex (splitLeft v) (splitRight v) = v := by
  ext k
  simp only [joinVertex, splitLeft, splitRight, Finset.mem_union, Finset.mem_map,
    Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  by_cases hk : k.1 < a
  · constructor
    · rintro (⟨i, hi, hEq⟩ | ⟨j, _, hEq⟩)
      · rwa [← hEq]
      · exfalso; have := congrArg Fin.val hEq; simp at this; omega
    · intro hkv
      refine Or.inl ⟨⟨k.1, hk⟩, ?_, Fin.ext rfl⟩
      exact hkv
  · constructor
    · rintro (⟨i, _, hEq⟩ | ⟨j, hj, hEq⟩)
      · exfalso; have := congrArg Fin.val hEq; simp at this; omega
      · rwa [← hEq]
    · intro hkv
      refine Or.inr ⟨⟨k.1 - a, by omega⟩, ?_, Fin.ext (by simp; omega)⟩
      have hEq : Fin.natAdd a ⟨k.1 - a, by omega⟩ = k := Fin.ext (by simp; omega)
      rwa [hEq]

theorem joinVertex_flip_left {a b : ℕ} (x : Vertex a) (y : Vertex b) (i : Fin a) :
    joinVertex (flip x i) y = flip (joinVertex x y) (Fin.castAdd b i) := by
  ext k
  simp only [joinVertex, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk, mem_flip]
  by_cases hk : k.1 < a
  · have hk_eq : k = Fin.castAdd b ⟨k.1, hk⟩ := Fin.ext rfl
    rw [hk_eq]
    have hno_r : ∀ j : Fin b, Fin.natAdd a j ≠ Fin.castAdd b ⟨k.1, hk⟩ := fun j hEq => by
      have := congrArg Fin.val hEq; simp at this; omega
    constructor
    · rintro (⟨i', hi', hEq⟩ | ⟨j, _, hEq⟩)
      · have h1 : i' = ⟨k.1, hk⟩ := Fin.castAdd_injective a b hEq
        rw [h1] at hi'
        refine ⟨fun h => ?_, fun hne => ?_⟩
        · rcases h with ⟨i'', hi'', hEq'⟩ | ⟨j, _, hEq'⟩
          · have h2 : i'' = ⟨k.1, hk⟩ := Fin.castAdd_injective a b hEq'
            rw [h2] at hi''
            exact fun hcd => hi'.mp hi'' (Fin.castAdd_injective a b hcd)
          · exact (hno_r j hEq').elim
        · exact Or.inl ⟨⟨k.1, hk⟩, hi'.mpr (fun h => hne (congrArg (Fin.castAdd b) h)), rfl⟩
      · exact (hno_r j hEq).elim
    · intro h
      left
      refine ⟨⟨k.1, hk⟩, ?_, rfl⟩
      constructor
      · intro hm hEq
        exact h.mp (Or.inl ⟨⟨k.1, hk⟩, hm, rfl⟩) (congrArg (Fin.castAdd b) hEq)
      · intro hne
        rcases h.mpr (fun hEq => hne (Fin.castAdd_injective a b hEq)) with
          ⟨i', hi', hEq'⟩ | ⟨j, _, hEq'⟩
        · exact Fin.castAdd_injective a b hEq' ▸ hi'
        · exact (hno_r j hEq').elim
  · have hkne : k ≠ Fin.castAdd b i := fun hEq => hk (by rw [hEq]; exact i.2)
    have hno_l : ∀ i' : Fin a, Fin.castAdd b i' ≠ k := fun i' hEq => hk (by rw [← hEq]; exact i'.2)
    simp [hkne, hno_l]

theorem joinVertex_flip_right {a b : ℕ} (x : Vertex a) (y : Vertex b) (j : Fin b) :
    joinVertex x (flip y j) = flip (joinVertex x y) (Fin.natAdd a j) := by
  ext k
  simp only [joinVertex, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk, mem_flip]
  by_cases hk : k.1 < a
  · have hkne : k ≠ Fin.natAdd a j := fun hEq => by
      have := congrArg Fin.val hEq; simp at this; omega
    have hno_r : ∀ j' : Fin b, Fin.natAdd a j' ≠ k := fun j' hEq => by
      have := congrArg Fin.val hEq; simp at this; omega
    simp [hkne, hno_r]
  · have hk_eq : k = Fin.natAdd a ⟨k.1 - a, by omega⟩ := Fin.ext (by simp; omega)
    rw [hk_eq]
    have hno_l : ∀ i : Fin a, Fin.castAdd b i ≠ Fin.natAdd a ⟨k.1 - a, by omega⟩ := fun i hEq => by
      have := congrArg Fin.val hEq; simp at this; omega
    constructor
    · rintro (⟨i, _, hEq⟩ | ⟨j', hj', hEq⟩)
      · exact (hno_l i hEq).elim
      · have h1 : j' = ⟨k.1 - a, by omega⟩ := Fin.natAdd_injective b a hEq
        rw [h1] at hj'
        refine ⟨fun h => ?_, fun hne => ?_⟩
        · rcases h with ⟨i, _, hEq'⟩ | ⟨j'', hj'', hEq'⟩
          · exact (hno_l i hEq').elim
          · have h2 : j'' = ⟨k.1 - a, by omega⟩ := Fin.natAdd_injective b a hEq'
            rw [h2] at hj''
            exact fun hcd => hj'.mp hj'' (Fin.natAdd_injective b a hcd)
        · exact Or.inr ⟨⟨k.1 - a, by omega⟩, hj'.mpr (fun h => hne (congrArg (Fin.natAdd a) h)), rfl⟩
    · intro h
      right
      refine ⟨⟨k.1 - a, by omega⟩, ?_, rfl⟩
      constructor
      · intro hm hEq
        exact h.mp (Or.inr ⟨⟨k.1 - a, by omega⟩, hm, rfl⟩) (congrArg (Fin.natAdd a) hEq)
      · intro hne
        rcases h.mpr (fun hEq => hne (Fin.natAdd_injective b a hEq)) with
          ⟨i, _, hEq'⟩ | ⟨j', hj', hEq'⟩
        · exact (hno_l i hEq').elim
        · exact Fin.natAdd_injective b a hEq' ▸ hj'

/-- Glue a spanning tree `T_A` of `Q_a` (along the `y = ∅` slice) with a family of spanning
trees `F x` of `Q_b` on each fiber `{x} × Q_b`. -/
def glueGraph {a b : ℕ} (T_A : SpanningTree a) (F : Vertex a → SpanningTree b) :
    SimpleGraph (Vertex (a + b)) where
  Adj u v :=
    (splitLeft u = splitLeft v ∧ (F (splitLeft u)).1.Adj (splitRight u) (splitRight v)) ∨
    (splitRight u = ∅ ∧ splitRight v = ∅ ∧ T_A.1.Adj (splitLeft u) (splitLeft v))
  symm := ⟨fun u v h => by
    rcases h with ⟨hL, hR⟩ | ⟨hu, hv, hL⟩
    · exact Or.inl ⟨hL.symm, by rw [← hL]; exact hR.symm⟩
    · exact Or.inr ⟨hv, hu, hL.symm⟩⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨_, hR⟩ | ⟨_, _, hL⟩
    · exact (F _).1.loopless.irrefl _ hR
    · exact T_A.1.loopless.irrefl _ hL⟩

def glueTree {a b : ℕ} (T_A : SpanningTree a) (F : Vertex a → SpanningTree b) :
    SpanningTree (a + b) :=
  ⟨glueGraph T_A F, by
    refine ⟨?_, ?_⟩
    · intro u v huv
      rcases huv with ⟨hL, hR⟩ | ⟨hu, hv, hL⟩
      · obtain ⟨j, hj⟩ := (F (splitLeft u)).2.1 hR
        refine ⟨Fin.natAdd a j, ?_⟩
        rw [← join_split u, ← join_split v, ← joinVertex_flip_right, hL, hj]
      · obtain ⟨i, hi⟩ := T_A.2.1 hL
        refine ⟨Fin.castAdd b i, ?_⟩
        rw [← join_split u, ← join_split v, ← joinVertex_flip_left, hu, hv, hi]
    · refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨?_, ?_⟩
      · refine SimpleGraph.Connected.mk fun u v => ?_
        have hfib : ∀ x : Vertex a, ∀ y₁ y₂ : Vertex b,
            (glueGraph T_A F).Reachable (joinVertex x y₁) (joinVertex x y₂) := by
          intro x y₁ y₂
          obtain ⟨p⟩ := (F x).2.2.connected y₁ y₂
          induction p with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons r s t hrs _ ih =>
            have hadj : (glueGraph T_A F).Adj (joinVertex x r) (joinVertex x s) :=
              Or.inl ⟨by simp, by simpa using hrs⟩
            exact hadj.reachable.trans ih
        have hbase : ∀ x₁ x₂ : Vertex a,
            (glueGraph T_A F).Reachable (joinVertex x₁ ∅) (joinVertex x₂ ∅) := by
          intro x₁ x₂
          obtain ⟨p⟩ := T_A.2.2.connected x₁ x₂
          induction p with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons r s t hrs _ ih =>
            have hadj : (glueGraph T_A F).Adj (joinVertex r ∅) (joinVertex s ∅) :=
              Or.inr ⟨by simp, by simp, by simpa using hrs⟩
            exact hadj.reachable.trans ih
        rw [← join_split u, ← join_split v]
        exact (hfib _ _ ∅).trans ((hbase _ _).trans (hfib _ ∅ _))
      · classical
        rw [card_vertex, Nat.card_eq_fintype_card, Fintype.card_subtype]
        let E_A := Finset.univ.filter fun e : Sym2 (Vertex (a + b)) =>
          e ∈ (glueGraph T_A F).edgeSet ∧ ∀ w ∈ e, splitRight w = ∅
        let E_B := Finset.univ.filter fun e : Sym2 (Vertex (a + b)) =>
          e ∈ (glueGraph T_A F).edgeSet ∧ ¬ ∀ w ∈ e, splitRight w = ∅
        have hdisj : Disjoint E_A E_B := by
          rw [Finset.disjoint_left]
          intro e h1 h2
          exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
        have hunion : (Finset.univ.filter fun e : Sym2 (Vertex (a + b)) =>
            e ∈ (glueGraph T_A F).edgeSet) = E_A ∪ E_B := by
          ext e
          simp only [E_A, E_B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
        -- Notice `E_A` contains ALL `T_A`-edges (and NO `F x`-edges because `F x` is loopless!).
        have hEA : E_A.card = 2 ^ a - 1 := by
          have hTcard := T_A.card_edgeSet
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hTcard
          rw [← hTcard]
          symm
          refine Finset.card_bij (fun e _ => Sym2.map (fun x => joinVertex x ∅) e) ?_ ?_ ?_
          · intro e he
            simp only [E_A, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
            induction e using Sym2.ind with
            | _ x₁ x₂ =>
              refine ⟨Or.inr ⟨by simp, by simp, by simpa using he⟩, fun w hw => ?_⟩
              simp only [Sym2.map_mk, Sym2.mem_iff] at hw
              rcases hw with rfl | rfl <;> simp
          · intro e₁ _ e₂ _ hEq
            refine Sym2.map.injective (fun x₁ x₂ h => ?_) hEq
            simpa using congrArg splitLeft h
          · intro e he
            simp only [E_A, Finset.mem_filter, Finset.mem_univ, true_and] at he
            induction e using Sym2.ind with
            | _ u v =>
              obtain ⟨huv, hzero⟩ := he
              have hu0 : splitRight u = ∅ := hzero u (Sym2.mem_mk_left _ _)
              have hv0 : splitRight v = ∅ := hzero v (Sym2.mem_mk_right _ _)
              change (glueGraph T_A F).Adj u v at huv
              rcases huv with ⟨_, hR⟩ | ⟨_, _, hL⟩
              · rw [hu0, hv0] at hR
                exact ((F _).1.loopless.irrefl ∅ hR).elim
              · refine ⟨s(splitLeft u, splitLeft v), ?_, ?_⟩
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hL
                · simp only [Sym2.map_mk]
                  have hu' : joinVertex (splitLeft u) ∅ = u := by rw [← hu0, join_split]
                  have hv' : joinVertex (splitLeft v) ∅ = v := by rw [← hv0, join_split]
                  rw [hu', hv']
        have hEB : E_B.card = 2 ^ a * (2 ^ b - 1) := by
          have hpart : E_B = (Finset.univ : Finset (Vertex a)).biUnion fun x =>
              (Finset.univ.filter fun e : Sym2 (Vertex b) => e ∈ (F x).1.edgeSet).map
                ⟨Sym2.map (joinVertex x), Sym2.map.injective fun y₁ y₂ h => by
                  simpa using congrArg splitRight h⟩ := by
            ext e
            simp only [E_B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
              Finset.mem_map, Function.Embedding.coeFn_mk]
            constructor
            · intro ⟨he, hnz⟩
              induction e using Sym2.ind with
              | _ u v =>
                change (glueGraph T_A F).Adj u v at he
                rcases he with ⟨hL, hR⟩ | ⟨hu, hv, _⟩
                · refine ⟨splitLeft u, s(splitRight u, splitRight v), hR, ?_⟩
                  simp only [Sym2.map_mk]
                  rw [join_split, hL, join_split]
                · exfalso; apply hnz; intro w hw
                  simp only [Sym2.mem_iff] at hw
                  rcases hw with rfl | rfl <;> assumption
            · rintro ⟨x, e', he', rfl⟩
              induction e' using Sym2.ind with
              | _ y₁ y₂ =>
                refine ⟨Or.inl ⟨by simp, by simpa using he'⟩, fun hall => ?_⟩
                have h1 : y₁ = ∅ := by simpa using hall (joinVertex x y₁) (Sym2.mem_mk_left _ _)
                have h2 : y₂ = ∅ := by simpa using hall (joinVertex x y₂) (Sym2.mem_mk_right _ _)
                have hadj : (F x).1.Adj y₁ y₂ := he'
                rw [h1, h2] at hadj
                exact (F x).1.loopless.irrefl ∅ hadj
          rw [hpart, Finset.card_biUnion]
          · calc ∑ x : Vertex a, ((Finset.univ.filter fun e : Sym2 (Vertex b) =>
                    e ∈ (F x).1.edgeSet).map _).card
                = ∑ x : Vertex a, (2 ^ b - 1) := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  rw [Finset.card_map]
                  have := (F x).card_edgeSet
                  rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
              _ = 2 ^ a * (2 ^ b - 1) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
                    smul_eq_mul]
          · intro x₁ _ x₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro e h1 h2
            simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
            obtain ⟨e₁, _, rfl⟩ := h1
            obtain ⟨e₂, _, hEq⟩ := h2
            induction e₁ using Sym2.ind with
            | _ y₁ z₁ =>
              induction e₂ using Sym2.ind with
              | _ y₂ z₂ =>
                simp only [Sym2.map_mk, Sym2.eq_iff] at hEq
                rcases hEq with ⟨hL, _⟩ | ⟨hL, _⟩
                · exact hne (by simpa using congrArg splitLeft hL.symm)
                · exact hne (by simpa using congrArg splitLeft hL.symm)
        rw [hunion, Finset.card_union_of_disjoint hdisj, hEA, hEB]
        have hposA : 1 ≤ 2 ^ a := Nat.one_le_two_pow
        have hposB : 1 ≤ 2 ^ b := Nat.one_le_two_pow
        have hmul : 2 ^ a * (2 ^ b - 1) = 2 ^ (a + b) - 2 ^ a := by
          rw [Nat.mul_sub_left_distrib, mul_one, ← Nat.pow_add]
        have hle : 2 ^ a ≤ 2 ^ (a + b) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right a b)
        omega⟩

theorem glueTree_signature_left {a b : ℕ} (T_A : SpanningTree a) (F : Vertex a → SpanningTree b)
    (i : Fin a) :
    signature (glueTree T_A F) (Fin.castAdd b i) = signature T_A i := by
  classical
  change dirCount (glueGraph T_A F) (Fin.castAdd b i) = dirCount T_A.1 i
  unfold dirCount
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]
  symm
  refine Finset.card_bij (fun x _ => joinVertex x ∅) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    refine ⟨?_, ?_⟩
    · simp only [joinVertex, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
        Finset.notMem_empty, false_and, exists_false, or_false, not_exists, not_and]
      intro i' hi' hEq
      exact hx.1 (Fin.castAdd_injective a b hEq ▸ hi')
    · rw [← joinVertex_flip_left]
      exact Or.inr ⟨by simp, by simp, by simpa using hx.2⟩
  · intro x₁ _ x₂ _ hEq
    simpa using congrArg splitLeft hEq
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hfl : flip u (Fin.castAdd b i) = joinVertex (flip (splitLeft u) i) (splitRight u) := by
      rw [joinVertex_flip_left, join_split]
    have hadj := hu.2
    rw [hfl] at hadj
    rcases hadj with ⟨hL, _⟩ | ⟨hu0, _, hL⟩
    · exfalso
      simp only [splitLeft_join] at hL
      exact flip_ne (splitLeft u) i hL.symm
    · refine ⟨splitLeft u, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by simpa [splitLeft] using hu.1, ?_⟩
        simpa using hL
      · rw [← hu0, join_split]

theorem glueTree_fiberDirCount {a b : ℕ} (T_A : SpanningTree a) (F : Vertex a → SpanningTree b)
    (x : Vertex a) (j : Fin b) :
    let A : Finset (Fin (a + b)) := Finset.univ.map ⟨Fin.castAdd b, Fin.castAdd_injective a b⟩
    fiberDirCount (glueTree T_A F) A (x.map ⟨Fin.castAdd b, Fin.castAdd_injective a b⟩)
      (Fin.natAdd a j) = signature (F x) j := by
  classical
  intro A
  change Nat.card { u : Vertex (a + b) //
    u ∩ A = x.map ⟨Fin.castAdd b, Fin.castAdd_injective a b⟩ ∧
    Fin.natAdd a j ∉ u ∧ (glueGraph T_A F).Adj u (flip u (Fin.natAdd a j)) } = dirCount (F x).1 j
  unfold dirCount
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]
  symm
  refine Finset.card_bij (fun y _ => joinVertex x y) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    refine ⟨?_, ?_, ?_⟩
    · ext k
      simp only [A, joinVertex, Finset.mem_inter, Finset.mem_union, Finset.mem_map,
        Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨(⟨i, hi, rfl⟩ | ⟨j', _, rfl⟩), ⟨i', hEq⟩⟩
        · exact ⟨i, hi, rfl⟩
        · exfalso; have := congrArg Fin.val hEq; simp at this; omega
      · rintro ⟨i, hi, rfl⟩
        exact ⟨Or.inl ⟨i, hi, rfl⟩, ⟨i, rfl⟩⟩
    · simp only [joinVertex, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
        not_or, not_exists, not_and]
      refine ⟨fun i _ hEq => ?_, fun j' hj' hEq => hy.1 (Fin.natAdd_injective b a hEq ▸ hj')⟩
      have := congrArg Fin.val hEq; simp at this; omega
    · rw [← joinVertex_flip_right]
      exact Or.inl ⟨by simp, by simpa using hy.2⟩
  · intro y₁ _ y₂ _ hEq
    simpa using congrArg splitRight hEq
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hx_eq : splitLeft u = x := by
      ext i
      have hmem : Fin.castAdd b i ∈ u ∩ A ↔
          Fin.castAdd b i ∈ x.map ⟨Fin.castAdd b, Fin.castAdd_injective a b⟩ := by rw [hu.1]
      simp only [A, Finset.mem_inter, Finset.mem_map, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk] at hmem
      simp only [splitLeft, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hi
        obtain ⟨i', hi', hEq⟩ := hmem.mp ⟨hi, i, rfl⟩
        exact Fin.castAdd_injective a b hEq ▸ hi'
      · intro hi
        exact (hmem.mpr ⟨i, hi, rfl⟩).1
    have hfl : flip u (Fin.natAdd a j) = joinVertex (splitLeft u) (flip (splitRight u) j) := by
      rw [joinVertex_flip_right, join_split]
    have hadj := hu.2.2
    rw [hfl] at hadj
    rcases hadj with ⟨_, hR⟩ | ⟨_, hR0, _⟩
    · refine ⟨splitRight u, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by simpa [splitRight] using hu.2.1, ?_⟩
        rw [hx_eq] at hR
        simpa using hR
      · rw [← hx_eq, join_split]
    · exfalso
      simp only [splitRight_join] at hR0
      have : j ∈ flip (splitRight u) j := by
        simp [splitRight, hu.2.1]
      rw [hR0] at this
      exact Finset.notMem_empty j this

theorem glueTree_signature_right {a b : ℕ} (T_A : SpanningTree a) (F : Vertex a → SpanningTree b)
    (j : Fin b) :
    signature (glueTree T_A F) (Fin.natAdd a j) = ∑ x : Vertex a, signature (F x) j := by
  classical
  let A : Finset (Fin (a + b)) := Finset.univ.map ⟨Fin.castAdd b, Fin.castAdd_injective a b⟩
  change dirCount (glueGraph T_A F) (Fin.natAdd a j) = _
  unfold dirCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hpart : (Finset.univ.filter fun u : Vertex (a + b) =>
      Fin.natAdd a j ∉ u ∧ (glueGraph T_A F).Adj u (flip u (Fin.natAdd a j))) =
      (Finset.univ : Finset (Vertex a)).biUnion fun x =>
        Finset.univ.filter fun u : Vertex (a + b) =>
          u ∩ A = x.map ⟨Fin.castAdd b, Fin.castAdd_injective a b⟩ ∧
          Fin.natAdd a j ∉ u ∧ (glueGraph T_A F).Adj u (flip u (Fin.natAdd a j)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro hu
      refine ⟨splitLeft u, ?_, hu⟩
      ext k
      simp only [A, splitLeft, Finset.mem_inter, Finset.mem_map, Finset.mem_filter,
        Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hku, i, rfl⟩; exact ⟨i, hku, rfl⟩
      · rintro ⟨i, hiu, rfl⟩; exact ⟨hiu, i, rfl⟩
    · rintro ⟨_, _, hu⟩; exact hu
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun x _ => ?_
    have h1 := glueTree_fiberDirCount T_A F x j
    dsimp only at h1
    unfold fiberDirCount at h1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
    exact h1
  · intro x₁ _ x₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have hEq := h1.1.symm.trans h2.1
    exact hne (Finset.map_injective ⟨Fin.castAdd b, Fin.castAdd_injective a b⟩ hEq)

/-- Transferring one unit from coordinate `y` to coordinate `x` preserves `IsSignature`
whenever every proper nonempty subset containing `y` is non-reducible. -/
private theorem isSignature_transfer_one {b : ℕ} {τ : Fin b → ℕ}
    (hτ : IsSignature τ) {x y : Fin b} (hxy : x ≠ y)
    (hstrict : ∀ Z : Finset (Fin b), Z.Nonempty → Z ≠ Finset.univ → y ∈ Z → 2 ^ Z.card ≤ ∑ j ∈ Z, τ j) :
    IsSignature (fun j => if j = x then τ j + 1 else if j = y then τ j - 1 else τ j) := by
  let f : Fin b → ℕ := fun j => if j = x then τ j + 1 else if j = y then τ j - 1 else τ j
  obtain ⟨hsum_τ, hineq_τ⟩ := (isSignature_iff τ).mp hτ
  have hpy : 1 ≤ τ y := by
    have h := hineq_τ {y}
    simpa using h
  have hsum_cases : ∀ Z : Finset (Fin b),
      (x ∈ Z → y ∈ Z → ∑ j ∈ Z, f j = ∑ j ∈ Z, τ j) ∧
      (x ∉ Z → y ∉ Z → ∑ j ∈ Z, f j = ∑ j ∈ Z, τ j) ∧
      (x ∈ Z → y ∉ Z → ∑ j ∈ Z, f j = ∑ j ∈ Z, τ j + 1) ∧
      (x ∉ Z → y ∈ Z → ∑ j ∈ Z, f j + 1 = ∑ j ∈ Z, τ j) := by
    intro Z
    refine ⟨fun hx hy => ?_, fun hx hy => ?_, fun hx hy => ?_, fun hx hy => ?_⟩
    · have hy' : y ∈ Z.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
      have h1 := Finset.sum_erase_add Z f hx
      have h2 := Finset.sum_erase_add (Z.erase x) f hy'
      have h3 := Finset.sum_erase_add Z τ hx
      have h4 := Finset.sum_erase_add (Z.erase x) τ hy'
      have hrest : ∑ j ∈ (Z.erase x).erase y, f j = ∑ j ∈ (Z.erase x).erase y, τ j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hny : j ≠ y := (Finset.mem_erase.mp hj).1
        have hnx : j ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [f, hnx, hny]
      have hfx : f x = τ x + 1 := by simp [f]
      have hfy : f y = τ y - 1 := by simp [f, hxy.symm]
      omega
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hnx : j ≠ x := fun h => hx (h ▸ hj)
      have hny : j ≠ y := fun h => hy (h ▸ hj)
      simp [f, hnx, hny]
    · have h1 := Finset.sum_erase_add Z f hx
      have h2 := Finset.sum_erase_add Z τ hx
      have hrest : ∑ j ∈ Z.erase x, f j = ∑ j ∈ Z.erase x, τ j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hnx : j ≠ x := (Finset.mem_erase.mp hj).1
        have hny : j ≠ y := fun h => hy (h ▸ (Finset.mem_erase.mp hj).2)
        simp [f, hnx, hny]
      have hfx : f x = τ x + 1 := by simp [f]
      omega
    · have h1 := Finset.sum_erase_add Z f hy
      have h2 := Finset.sum_erase_add Z τ hy
      have hrest : ∑ j ∈ Z.erase y, f j = ∑ j ∈ Z.erase y, τ j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hny : j ≠ y := (Finset.mem_erase.mp hj).1
        have hnx : j ≠ x := fun h => hx (h ▸ (Finset.mem_erase.mp hj).2)
        simp [f, hnx, hny]
      have hfy : f y = τ y - 1 := by simp [f, hxy.symm]
      omega
  rw [isSignature_iff]
  refine ⟨?_, fun Z => ?_⟩
  · change ∑ j, f j = 2 ^ b - 1
    rw [(hsum_cases Finset.univ).1 (Finset.mem_univ _) (Finset.mem_univ _), hsum_τ]
  · change 2 ^ Z.card - 1 ≤ ∑ j ∈ Z, f j
    by_cases hx : x ∈ Z <;> by_cases hy : y ∈ Z
    · rw [(hsum_cases Z).1 hx hy]; exact hineq_τ Z
    · rw [(hsum_cases Z).2.2.1 hx hy]; have := hineq_τ Z; omega
    · have hZne : Z.Nonempty := ⟨y, hy⟩
      have hZneU : Z ≠ Finset.univ := fun h => hx (h ▸ Finset.mem_univ _)
      have hs := hstrict Z hZne hZneU hy
      have heq := (hsum_cases Z).2.2.2 hx hy
      omega
    · rw [(hsum_cases Z).2.1 hx hy]; exact hineq_τ Z

/-- The `∅`-fiber of a tree with reducible prefix `A' = castAdd '' univ` has a valid `Q_b`-signature. -/
private theorem fiber_zero_isSignature {a b : ℕ} (T₁ : SpanningTree (a + b))
    (hA'sum : ∑ d ∈ (Finset.univ.map ⟨Fin.castAdd b, Fin.castAdd_injective a b⟩),
      signature T₁ d = 2 ^ a - 1) :
    IsSignature (fun j : Fin b =>
      fiberDirCount T₁ (Finset.univ.map ⟨Fin.castAdd b, Fin.castAdd_injective a b⟩) ∅
        (Fin.natAdd a j)) := by
  classical
  let A' : Finset (Fin (a + b)) := Finset.univ.map ⟨Fin.castAdd b, Fin.castAdd_injective a b⟩
  have hA'card : A'.card = a := by simp [A']
  have hA'sum' : ∑ d ∈ A', signature T₁ d = 2 ^ A'.card - 1 := by rw [hA'card]; exact hA'sum
  have htree0 := reducible_fiber_isTree T₁ hA'sum' ∅ (Finset.empty_subset A')
  have hjoin_empty : ∀ y : Vertex b, joinVertex (∅ : Vertex a) y ∩ A' = ∅ := by
    intro y
    ext k
    simp only [A', joinVertex, Finset.mem_inter, Finset.mem_union, Finset.mem_map,
      Finset.notMem_empty, false_and, exists_false, false_or, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, iff_false, not_and, not_exists]
    rintro ⟨j, _, rfl⟩ i hEq
    have := congrArg Fin.val hEq; simp at this; omega
  let eqv0 : Vertex b ≃ { v : Vertex (a + b) // v ∩ A' = ∅ } :=
    { toFun := fun y => ⟨joinVertex ∅ y, hjoin_empty y⟩
      invFun := fun v => splitRight v.1
      left_inv := fun y => splitRight_join ∅ y
      right_inv := fun ⟨v, hv⟩ => by
        apply Subtype.ext
        change joinVertex ∅ (splitRight v) = v
        have hL : splitLeft v = ∅ := by
          ext i
          simp only [splitLeft, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false]
          intro hi
          have hm : Fin.castAdd b i ∈ v ∩ A' :=
            Finset.mem_inter.mpr ⟨hi, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
          rw [hv] at hm
          exact Finset.notMem_empty _ hm
        rw [← hL, join_split] }
  let G0 : SimpleGraph (Vertex b) := (T₁.1.induce { v : Vertex (a + b) | v ∩ A' = ∅ }).comap eqv0
  let T0 : SpanningTree b := ⟨G0, by
    refine ⟨?_, isTree_of_iso (SimpleGraph.Iso.comap eqv0 _).symm htree0⟩
    intro y₁ y₂ hy
    have hy' : T₁.1.Adj (joinVertex ∅ y₁) (joinVertex ∅ y₂) := hy
    obtain ⟨d, hd⟩ := T₁.2.1 hy'
    cases d using Fin.addCases with
    | left i =>
      exfalso
      have hno : ∀ x : Fin b, Fin.natAdd a x ≠ Fin.castAdd b i := fun x hEq => by
        have := congrArg Fin.val hEq; simp at this; omega
      have hm : Fin.castAdd b i ∈ joinVertex ∅ y₂ := by
        rw [← hd]
        simp [joinVertex, hno]
      simp only [joinVertex, Finset.mem_union, Finset.mem_map, Finset.notMem_empty,
        false_and, exists_false, false_or, Function.Embedding.coeFn_mk] at hm
      obtain ⟨j, _, hEq⟩ := hm
      exact hno j hEq
    | right j =>
      refine ⟨j, ?_⟩
      rw [← joinVertex_flip_right] at hd
      simpa using congrArg splitRight hd⟩
  refine ⟨T0, funext fun j => ?_⟩
  change dirCount G0 j = fiberDirCount T₁ A' ∅ (Fin.natAdd a j)
  unfold dirCount fiberDirCount
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]
  refine Finset.card_bij (fun y _ => joinVertex ∅ y) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    refine ⟨hjoin_empty y, ?_, ?_⟩
    · simp only [joinVertex, Finset.mem_union, Finset.mem_map, Finset.notMem_empty,
        false_and, exists_false, false_or, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro j' hj' hEq
      exact hy.1 (Fin.natAdd_injective b a hEq ▸ hj')
    · rw [← joinVertex_flip_right]
      exact hy.2
  · intro y₁ _ y₂ _ hEq
    simpa using congrArg splitRight hEq
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hL : splitLeft u = ∅ := by
      ext i
      simp only [splitLeft, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      intro hi
      have hm : Fin.castAdd b i ∈ u ∩ A' :=
        Finset.mem_inter.mpr ⟨hi, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
      rw [hu.1] at hm
      exact Finset.notMem_empty _ hm
    refine ⟨splitRight u, ?_, by rw [← hL, join_split]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by simpa [splitRight] using hu.2.1, ?_⟩
    change T₁.1.Adj (joinVertex ∅ (splitRight u)) (joinVertex ∅ (flip (splitRight u) j))
    rw [joinVertex_flip_right, ← hL, join_split]
    exact hu.2.2

/-- Prefix-reducible unsaturated signatures are disconnected. -/
private theorem not_conn_of_prefix_reducible_unsat {a b : ℕ} (ha1 : 1 ≤ a) (hb2 : 2 ≤ b)
    {S' : Fin (a + b) → ℕ} (hS' : IsSignature S')
    (hA'sum : ∑ d ∈ (Finset.univ.map ⟨Fin.castAdd b, Fin.castAdd_injective a b⟩), S' d = 2 ^ a - 1)
    (hunsat' : ∀ k : Fin (a + b), S' k ≠ 2 ^ (a + b - 1)) :
    ¬ EdgeSlideGraphConnected S' := by
  classical
  intro hconn'
  let A' : Finset (Fin (a + b)) := Finset.univ.map ⟨Fin.castAdd b, Fin.castAdd_injective a b⟩
  have hA'card : A'.card = a := by simp [A']
  have hA'sum' : ∑ d ∈ A', S' d = 2 ^ A'.card - 1 := by rw [hA'card]; exact hA'sum
  have ⟨T₁, hT₁⟩ := hS'
  by_cases hdiff : ∃ (x₁ x₂ : Vertex (a + b)) (j : Fin b),
      x₁ ⊆ A' ∧ x₂ ⊆ A' ∧
      fiberDirCount T₁ A' x₁ (Fin.natAdd a j) ≠ fiberDirCount T₁ A' x₂ (Fin.natAdd a j)
  · obtain ⟨x₁, x₂, j, hx₁, hx₂, hne⟩ := hdiff
    let y := symmDiff x₁ x₂
    have hyA : y ⊆ A' := by
      intro d hd
      rw [Finset.mem_symmDiff] at hd
      rcases hd with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hx₁ h1
      · exact hx₂ h2
    let T₂ := xorTree y T₁
    have hT₂ : signature T₂ = S' := by rw [xorTree_signature, hT₁]
    have hreach : SlideReachable T₁ T₂ := hconn' T₁ T₂ hT₁ hT₂
    have hjA : Fin.natAdd a j ∉ A' := by
      simp only [A', Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk,
        not_exists]
      intro i hEq
      have := congrArg Fin.val hEq; simp at this; omega
    have hpres := slideReachable_preserves_fiberDirCount (hT₁.symm ▸ hA'sum') hreach x₁ hx₁
      (Fin.natAdd a j) hjA
    have hswap : fiberDirCount T₂ A' x₁ (Fin.natAdd a j) =
        fiberDirCount T₁ A' x₂ (Fin.natAdd a j) := by
      unfold fiberDirCount
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_subtype, Fintype.card_subtype]
      refine Finset.card_bij (fun u _ => symmDiff u y) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        refine ⟨?_, ?_, ?_⟩
        · have h1 : (symmDiff u y) ∩ A' = symmDiff (u ∩ A') (y ∩ A') := by
            ext d; simp only [Finset.mem_inter, Finset.mem_symmDiff]; tauto
          rw [h1, hu.1, Finset.inter_eq_left.mpr hyA]
          simp [y]
        · have hjy : Fin.natAdd a j ∉ y := fun h => hjA (hyA h)
          simp [Finset.mem_symmDiff, hu.2.1, hjy]
        · have hadj := hu.2.2
          rw [xorTree_adj_iff, xor_flip] at hadj
          exact hadj
      · intro u₁ _ u₂ _ hEq
        simpa using congrArg (fun z => symmDiff z y) hEq
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        refine ⟨symmDiff v y, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_, ?_⟩
        · have h1 : (symmDiff v y) ∩ A' = symmDiff (v ∩ A') (y ∩ A') := by
            ext d; simp only [Finset.mem_inter, Finset.mem_symmDiff]; tauto
          rw [h1, hv.1, Finset.inter_eq_left.mpr hyA]
          simp [y, symmDiff_comm x₁ x₂]
        · have hjy : Fin.natAdd a j ∉ y := fun h => hjA (hyA h)
          simp [Finset.mem_symmDiff, hv.2.1, hjy]
        · rw [xorTree_adj_iff, ← xor_flip]
          simpa using hv.2.2
    exact hne (hpres.symm.trans hswap)
  · push Not at hdiff
    let τ : Fin b → ℕ := fun j => fiberDirCount T₁ A' ∅ (Fin.natAdd a j)
    have hS'_B : ∀ j : Fin b, S' (Fin.natAdd a j) = 2 ^ a * τ j := by
      intro j
      rw [← hT₁]
      change dirCount T₁.1 (Fin.natAdd a j) = 2 ^ a * τ j
      unfold dirCount
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hpart : (Finset.univ.filter fun u : Vertex (a + b) =>
          Fin.natAdd a j ∉ u ∧ T₁.1.Adj u (flip u (Fin.natAdd a j))) =
          A'.powerset.biUnion fun x =>
            Finset.univ.filter fun u : Vertex (a + b) =>
              u ∩ A' = x ∧ Fin.natAdd a j ∉ u ∧ T₁.1.Adj u (flip u (Fin.natAdd a j)) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_powerset]
        constructor
        · intro hu; exact ⟨u ∩ A', Finset.inter_subset_right, rfl, hu⟩
        · rintro ⟨_, _, _, hu⟩; exact hu
      rw [hpart, Finset.card_biUnion]
      · calc ∑ x ∈ A'.powerset, (Finset.univ.filter fun u : Vertex (a + b) =>
                u ∩ A' = x ∧ Fin.natAdd a j ∉ u ∧ T₁.1.Adj u (flip u (Fin.natAdd a j))).card
            = ∑ _x ∈ A'.powerset, τ j := by
              refine Finset.sum_congr rfl fun x hx => ?_
              have hxA : x ⊆ A' := Finset.mem_powerset.mp hx
              have hEq := hdiff x ∅ j hxA (Finset.empty_subset A')
              unfold τ fiberDirCount at hEq ⊢
              rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at hEq
          _ = 2 ^ a * τ j := by
              rw [Finset.sum_const, Finset.card_powerset, hA'card, smul_eq_mul]
      · intro x₁ _ x₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro u h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.1.symm.trans h2.1)
    have hτ_sig : IsSignature τ := fiber_zero_isSignature T₁ (hT₁.symm ▸ hA'sum)
    have hτ_unsat : ∀ j : Fin b, τ j ≠ 2 ^ (b - 1) := by
      intro j hEq
      have h1 := hS'_B j
      rw [hEq, ← Nat.pow_add] at h1
      have hexp : a + (b - 1) = a + b - 1 := by omega
      rw [hexp] at h1
      exact hunsat' (Fin.natAdd a j) h1
    have hpair : ∃ j₁ j₂ : Fin b, j₁ ≠ j₂ ∧
        ∀ Z : Finset (Fin b), Z.Nonempty → Z ≠ Finset.univ →
          (j₁ ∈ Z ∨ j₂ ∈ Z) → 2 ^ Z.card ≤ ∑ j ∈ Z, τ j := by
      by_cases hτ_red : IsReducible τ
      · obtain ⟨C, _, hCneU, hCsum, hCmax⟩ := exists_max_reducible hτ_sig hτ_red
        have hc_compl : 2 ≤ (Finset.univ \ C).card := by
          by_contra! hlt
          have hpos : 1 ≤ (Finset.univ \ C).card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, Fintype.card_fin]
            have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hCneU)
            simp at this; omega
          have h1 : (Finset.univ \ C).card = 1 := by omega
          obtain ⟨j0, hj0⟩ := Finset.card_eq_one.mp h1
          obtain ⟨hsum_τ, _⟩ := (isSignature_iff τ).mp hτ_sig
          have hsplit : ∑ j ∈ C, τ j + ∑ j ∈ Finset.univ \ C, τ j = ∑ j : Fin b, τ j := by
            have := Finset.sum_sdiff (s₁ := C) (s₂ := Finset.univ) (f := τ) (Finset.subset_univ C)
            linarith
          rw [hCsum, hj0, Finset.sum_singleton, hsum_τ] at hsplit
          have hCcard : C.card = b - 1 := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ,
              Fintype.card_fin] at h1
            omega
          rw [hCcard] at hsplit
          have hpow : 2 ^ b = 2 ^ (b - 1) + 2 ^ (b - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ b), Nat.pow_succ]
            ring
          have hpos1 : 1 ≤ 2 ^ (b - 1) := Nat.one_le_two_pow
          exact hτ_unsat j0 (by omega)
        obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ C).card)
        refine ⟨j₁, j₂, hne, fun Z _ hZneU hmem => ?_⟩
        obtain ⟨_, hτ_in⟩ := (isSignature_iff τ).mp hτ_sig
        have hge := hτ_in Z
        have hnotEq : ∑ j ∈ Z, τ j ≠ 2 ^ Z.card - 1 := by
          intro hEq
          have hZC := hCmax Z hZneU hEq
          rcases hmem with h1 | h2
          · exact (Finset.mem_sdiff.mp hj₁).2 (hZC h1)
          · exact (Finset.mem_sdiff.mp hj₂).2 (hZC h2)
        have hpos : 1 ≤ 2 ^ Z.card := Nat.one_le_two_pow
        omega
      · have hirr : IsIrreducible τ := ⟨hτ_sig, hτ_red⟩
        have hgt1 : 1 < (Finset.univ : Finset (Fin b)).card := by
          rw [Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨j₁, _, j₂, _, hne⟩ := Finset.one_lt_card.mp hgt1
        exact ⟨j₁, j₂, hne, fun Z hZne hZneU _ => (isIrreducible_iff τ).mp hirr |>.2 Z hZne hZneU⟩
    obtain ⟨j₁, j₂, hne, hstrict⟩ := hpair
    have hτ1_pos : 1 ≤ τ j₁ := by
      have h := ((isSignature_iff τ).mp hτ_sig).2 {j₁}
      simpa using h
    have hτ2_pos : 1 ≤ τ j₂ := by
      have h := ((isSignature_iff τ).mp hτ_sig).2 {j₂}
      simpa using h
    let τ₁ : Fin b → ℕ := fun j => if j = j₁ then τ j + 1 else if j = j₂ then τ j - 1 else τ j
    let τ₂ : Fin b → ℕ := fun j => if j = j₂ then τ j + 1 else if j = j₁ then τ j - 1 else τ j
    have hτ₁_sig : IsSignature τ₁ :=
      isSignature_transfer_one hτ_sig hne (fun Z h1 h2 h3 => hstrict Z h1 h2 (Or.inr h3))
    have hτ₂_sig : IsSignature τ₂ :=
      isSignature_transfer_one hτ_sig hne.symm (fun Z h1 h2 h3 => hstrict Z h1 h2 (Or.inl h3))
    have hSA_sig : IsSignature (fun i : Fin a => S' (Fin.castAdd b i)) := by
      rw [isSignature_iff]
      obtain ⟨_, hineq_S'⟩ := (isSignature_iff S').mp hS'
      refine ⟨?_, fun Z => ?_⟩
      · have h1 : ∑ i : Fin a, S' (Fin.castAdd b i) = ∑ d ∈ A', S' d := by
          simp [A', Finset.sum_map]
        rw [h1, hA'sum]
      · have h1 := hineq_S' (Z.map ⟨Fin.castAdd b, Fin.castAdd_injective a b⟩)
        simpa [Finset.card_map, Finset.sum_map] using h1
    obtain ⟨T_A, hT_A⟩ := hSA_sig
    obtain ⟨F0, hF0⟩ := hτ_sig
    obtain ⟨F1, hF1⟩ := hτ₁_sig
    obtain ⟨F2, hF2⟩ := hτ₂_sig
    let x1 : Vertex a := {⟨0, ha1⟩}
    have hx1_ne : x1 ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr (Finset.singleton_nonempty _)
    let F : Vertex a → SpanningTree b := fun x =>
      if x = ∅ then F1 else if x = x1 then F2 else F0
    let T₂ := glueTree T_A F
    have hT₂ : signature T₂ = S' := by
      funext k
      cases k using Fin.addCases with
      | left i =>
        rw [glueTree_signature_left, hT_A]
      | right j =>
        rw [glueTree_signature_right, hS'_B j]
        have hpair_sum : τ₁ j + τ₂ j = 2 * τ j := by
          dsimp only [τ₁, τ₂]
          by_cases h1 : j = j₁
          · subst h1; simp [hne]; omega
          · by_cases h2 : j = j₂
            · subst h2; simp [hne.symm]; omega
            · simp [h1, h2]; omega
        have hcard_univ : (Finset.univ : Finset (Vertex a)).card = 2 ^ a := by
          rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
        have h2le : 2 ≤ 2 ^ a := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha1
        have h0_mem : (∅ : Vertex a) ∈ (Finset.univ : Finset (Vertex a)) := Finset.mem_univ _
        have h1_mem : x1 ∈ (Finset.univ : Finset (Vertex a)).erase ∅ :=
          Finset.mem_erase.mpr ⟨hx1_ne, Finset.mem_univ _⟩
        have hsum1 := Finset.sum_erase_add (Finset.univ : Finset (Vertex a))
          (fun x => signature (F x) j) h0_mem
        have hsum2 := Finset.sum_erase_add ((Finset.univ : Finset (Vertex a)).erase ∅)
          (fun x => signature (F x) j) h1_mem
        have hrest : ∑ x ∈ ((Finset.univ : Finset (Vertex a)).erase ∅).erase x1,
            signature (F x) j = (2 ^ a - 2) * τ j := by
          have hcongr : ∑ x ∈ ((Finset.univ : Finset (Vertex a)).erase ∅).erase x1,
              signature (F x) j =
              ∑ _x ∈ ((Finset.univ : Finset (Vertex a)).erase ∅).erase x1, τ j := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hnx1 : x ≠ x1 := (Finset.mem_erase.mp hx).1
            have hnx0 : x ≠ ∅ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
            simp [F, hnx0, hnx1, hF0]
          rw [hcongr, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem h1_mem,
            Finset.card_erase_of_mem h0_mem, hcard_univ]
          rfl
        have hF_0 : signature (F ∅) j = τ₁ j := by simp [F, hF1]
        have hF_1 : signature (F x1) j = τ₂ j := by simp [F, hx1_ne, hF2]
        rw [← hsum1, ← hsum2, hrest, hF_0, hF_1]
        have hmul : (2 ^ a - 2) * τ j + 2 * τ j = 2 ^ a * τ j := by
          rw [← Nat.add_mul, Nat.sub_add_cancel h2le]
        omega
    have hreach : SlideReachable T₁ T₂ := hconn' T₁ T₂ hT₁ hT₂
    have hj1A : Fin.natAdd a j₁ ∉ A' := by
      simp only [A', Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk,
        not_exists]
      intro i hEq
      have := congrArg Fin.val hEq; simp at this; omega
    have hpres := slideReachable_preserves_fiberDirCount (hT₁.symm ▸ hA'sum') hreach ∅
      (Finset.empty_subset A') (Fin.natAdd a j₁) hj1A
    have hfib2 := glueTree_fiberDirCount T_A F ∅ j₁
    simp only [Finset.map_empty, F, ↓reduceIte, hF1] at hfib2
    change fiberDirCount T₂ A' ∅ (Fin.natAdd a j₁) = τ₁ j₁ at hfib2
    have hfib1 : fiberDirCount T₁ A' ∅ (Fin.natAdd a j₁) = τ j₁ := rfl
    have hτ1_val : τ₁ j₁ = τ j₁ + 1 := by simp [τ₁]
    omega

/-- AST19 Theorem 7.1 (unsaturated reducible case): if `S` is a reducible signature with NO
saturated coordinate `S k = 2^(n - 1)`, then `E(S)` is disconnected. -/
theorem not_edgeSlideGraphConnected_of_reducible_unsat {n : ℕ} {S : Fin n → ℕ}
    (hS : IsSignature S) (hred : IsReducible S) (hunsat : ∀ k : Fin n, S k ≠ 2 ^ (n - 1)) :
    ¬ EdgeSlideGraphConnected S := by
  classical
  obtain ⟨A, hAne, hAneU, hAsum⟩ := hred
  have ha1 : 1 ≤ A.card := Finset.card_pos.mpr hAne
  have han : A.card < n := by
    have h := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hAneU)
    simpa using h
  generalize ha_eq : A.card = a
  rw [ha_eq] at ha1 han hAsum
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le han.le
  have hb2 : 2 ≤ b := by
    by_contra! hlt
    have hb1 : b = 1 := by omega
    have hc : (Finset.univ \ A).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hc
    obtain ⟨hsum_all, _⟩ := (isSignature_iff S).mp hS
    have hsplit : ∑ d ∈ A, S d + ∑ d ∈ Finset.univ \ A, S d = ∑ d : Fin (a + b), S d := by
      have := Finset.sum_sdiff (s₁ := A) (s₂ := Finset.univ) (f := S) (Finset.subset_univ A)
      linarith
    rw [hAsum, hk, Finset.sum_singleton, hsum_all] at hsplit
    have hpow : 2 ^ (a + b) = 2 ^ a + 2 ^ a := by rw [hb1, Nat.pow_succ]; ring
    have hpos : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    have hSk : S k = 2 ^ a := by omega
    have ha_eq2 : a = a + b - 1 := by omega
    rw [ha_eq2] at hSk
    exact hunsat k hSk
  let eA : Fin a ≃ { x : Fin (a + b) // x ∈ A } := (A.orderIsoOfFin ha_eq).toEquiv
  let eB : Fin b ≃ { x : Fin (a + b) // x ∈ Finset.univ \ A } :=
    ((Finset.univ \ A).orderIsoOfFin (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin,
        ha_eq]; omega)).toEquiv
  let eFin : Equiv.Perm (Fin (a + b)) :=
    Equiv.ofBijective (Fin.addCases (fun i => (eA i).1) (fun j => (eB j).1)) <|
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨by
        intro u v hEq
        cases u using Fin.addCases with
        | left i₁ =>
          cases v using Fin.addCases with
          | left i₂ =>
            simp only [Fin.addCases_left] at hEq
            exact congrArg (Fin.castAdd b) (eA.injective (Subtype.ext hEq))
          | right j₂ =>
            simp only [Fin.addCases_left, Fin.addCases_right] at hEq
            exact ((Finset.mem_sdiff.mp (eB j₂).2).2 (hEq ▸ (eA i₁).2)).elim
        | right j₁ =>
          cases v using Fin.addCases with
          | left i₂ =>
            simp only [Fin.addCases_left, Fin.addCases_right] at hEq
            exact ((Finset.mem_sdiff.mp (eB j₁).2).2 (hEq.symm ▸ (eA i₂).2)).elim
          | right j₂ =>
            simp only [Fin.addCases_right] at hEq
            exact congrArg (Fin.natAdd a) (eB.injective (Subtype.ext hEq)),
        rfl⟩
  let σ : Equiv.Perm (Fin (a + b)) := eFin.symm
  intro hconn
  have hconn' : EdgeSlideGraphConnected (S ∘ σ.symm) := edgeSlideGraphConnected_perm σ hconn
  have hS' : IsSignature (S ∘ σ.symm) := isSignature_perm σ hS
  have hA'sum : ∑ d ∈ (Finset.univ.map ⟨Fin.castAdd b, Fin.castAdd_injective a b⟩),
      (S ∘ σ.symm) d = 2 ^ a - 1 := by
    simp only [Finset.sum_map, Function.Embedding.coeFn_mk]
    have heq_img : (Finset.univ : Finset (Fin a)).map
        ⟨fun i => (eA i).1, fun i₁ i₂ h => eA.injective (Subtype.ext h)⟩ = A := by
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact (eA i).2
      · intro hx; exact ⟨eA.symm ⟨x, hx⟩, congrArg Subtype.val (eA.apply_symm_apply ⟨x, hx⟩)⟩
    have hsum_eq : ∑ i : Fin a, (S ∘ σ.symm) (Fin.castAdd b i) = ∑ x ∈ A, S x := by
      rw [← heq_img, Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ => ?_
      change S (eFin (Fin.castAdd b i)) = S (eA i).1
      simp [eFin]
    rw [hsum_eq, hAsum]
  have hunsat' : ∀ k : Fin (a + b), (S ∘ σ.symm) k ≠ 2 ^ (a + b - 1) :=
    fun k hEq => hunsat (eFin k) hEq
  exact not_conn_of_prefix_reducible_unsat ha1 hb2 hS' hA'sum hunsat' hconn'

/-- Necessity direction of AST19 Conjecture 8.1 for all `n ≥ 1`: if `S` is a signature
that is NOT `IsUnsatIrreducible`, then `E(S)` is disconnected. -/
theorem not_edgeSlideGraphConnected_of_not_unsatIrreducible :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {S : Fin n → ℕ}, IsSignature S → ¬ IsUnsatIrreducible S →
      ¬ EdgeSlideGraphConnected S
  | 0, hn, _, _, _ => by omega
  | 1, _, S, hS, hnot => by
    exfalso
    apply hnot
    refine IsUnsatIrreducible.base ⟨hS, ?_⟩
    rintro ⟨A, hne, hneU, _⟩
    have hcard : A.card < 1 := by
      have h := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hneU)
      simpa using h
    have hpos : 0 < A.card := Finset.card_pos.mpr hne
    omega
  | m + 2, _, S, hS, hnot => by
    by_cases hred : IsReducible S
    · by_cases hsat : ∃ k : Fin (m + 2), S k = 2 ^ (m + 1)
      · obtain ⟨k, hk⟩ := hsat
        have hS' : IsSignature (S ∘ k.succAbove) := (isSignature_iff_of_saturated k hk).mp hS
        have hnot' : ¬ IsUnsatIrreducible (S ∘ k.succAbove) := fun h =>
          hnot (IsUnsatIrreducible.sat k (by omega) hk h)
        have hdisc' := not_edgeSlideGraphConnected_of_not_unsatIrreducible (by omega) hS' hnot'
        rwa [edgeSlideGraphConnected_iff_of_saturated k hk]
      · push Not at hsat
        exact not_edgeSlideGraphConnected_of_reducible_unsat hS hred hsat
    · exact (hnot (IsUnsatIrreducible.base ⟨hS, hred⟩)).elim

end AlFranSimpsonTuffley

