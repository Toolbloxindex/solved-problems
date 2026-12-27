module

public import AlFranSimpsonTuffley.HalfOne
public import AlFranSimpsonTuffley.Tiles
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# Small-Dimension Base Cases (`n = 1, 2, 3, 4`)

This module proves connectivity of `E(S)` for every irreducible signature `S` of `Q_n`
with `n ∈ {1, 2, 3, 4}`:
- `exists_perm_monotone`: sorts any signature `S : Fin n → ℕ` by a coordinate permutation.
- `connected_dim_1`: `Q_1` has a unique spanning tree (`s(∅, {0})`).
- `no_irreducible_dim_2`: `Q_2` has no irreducible signature.
- `connected_dim_3`: constructive proof for the unique ordered irreducible signature
  `![2, 2, 3]` of `Q_3` using `exists_upright_slideReachable`, `vacancy_descent_step`,
  and `exchange_of_reducible_split` (purely structural kernel-checked proof).
- `connected_dim_4`: invokes `ast19_theorem_8_2` with `exists_water_splitting_signature`,
  `basin_class_connected_dim4`, and `connected_dim_1`/`no_irreducible_dim_2`/`connected_dim_3`.
-/

namespace AlFranSimpsonTuffley

open Finset

/-- Every signature `S : Fin n → ℕ` can be permuted to a monotone signature `S ∘ σ.symm`. -/
theorem exists_perm_monotone {n : ℕ} (S : Fin n → ℕ) :
    ∃ σ : Equiv.Perm (Fin n), Monotone (S ∘ σ.symm) := by
  refine ⟨(Tuple.sort S).symm, ?_⟩
  have h := Tuple.monotone_sort S
  simpa using h

/-- Reduction of `EdgeSlideGraphConnected S` for an irreducible signature to its sorted form. -/
theorem edgeSlideGraphConnected_of_monotone_perm {n : ℕ} {S : Fin n → ℕ} (hS : IsIrreducible S)
    (h : ∀ I : Fin n → ℕ, Monotone I → IsIrreducible I → EdgeSlideGraphConnected I) :
    EdgeSlideGraphConnected S := by
  obtain ⟨σ, hmono⟩ := exists_perm_monotone S
  have hIrr' : IsIrreducible (S ∘ σ.symm) := isIrreducible_perm σ hS
  have hconn' := h (S ∘ σ.symm) hmono hIrr'
  have hback := edgeSlideGraphConnected_perm σ.symm hconn'
  have hEq : (S ∘ σ.symm) ∘ σ.symm.symm = S := by funext i; simp
  rwa [hEq] at hback

/-! ### Dimension 1 (`Q_1`) -/

/-- For `n = 1`, `Q_1` has a single spanning tree, so `E(S)` is trivially connected. -/
theorem connected_dim_1 {S : Fin 1 → ℕ} (_hS : IsIrreducible S) :
    EdgeSlideGraphConnected S := by
  intro T₁ T₂ _ _
  suffices h : T₁ = T₂ by rw [h]
  apply SpanningTree.ext_edgeSet
  have hQ1 : (hypercube 1).edgeSet = {s(∅, ({0} : Vertex 1))} := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeSet, Set.mem_singleton_iff]
      constructor
      · rintro ⟨d, hd⟩
        fin_cases d
        have hxy : (x = ∅ ∧ y = {0}) ∨ (x = {0} ∧ y = ∅) := by
          by_cases h0 : (0 : Fin 1) ∈ x
          · right
            have hx : x = {0} := by ext z; fin_cases z; simp [h0]
            have hy : y = ∅ := by rw [← hd, hx]; decide
            exact ⟨hx, hy⟩
          · left
            have hx : x = ∅ := by ext z; fin_cases z; simp [h0]
            have hy : y = {0} := by rw [← hd, hx]; decide
            exact ⟨hx, hy⟩
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
      · intro hEq
        rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
  have heq_Q1 : ∀ T : SpanningTree 1, T.1.edgeSet = {s(∅, ({0} : Vertex 1))} := by
    intro T
    have hcard := T.card_edgeSet
    norm_num at hcard
    obtain ⟨a, ha⟩ := hcard
    have ha_in : a ∈ (hypercube 1).edgeSet := by
      have haT : a ∈ T.1.edgeSet := ha ▸ Set.mem_singleton a
      induction a using Sym2.ind with | _ x y => exact T.2.1 haT
    rw [hQ1, Set.mem_singleton_iff] at ha_in
    rw [ha, ha_in]
  rw [heq_Q1 T₁, heq_Q1 T₂]

/-! ### Dimension 2 (`Q_2`) -/

/-- `Q_2` has no irreducible signature (`S 0 + S 1 = 3` contradicts `S 0 ≥ 2` and `S 1 ≥ 2`). -/
theorem no_irreducible_dim_2 {S : Fin 2 → ℕ} : ¬ IsIrreducible S := by
  intro hS
  obtain ⟨hsum, hstrict⟩ := (isIrreducible_iff S).mp hS
  rw [Fin.sum_univ_two] at hsum
  have h0 : 2 ≤ S 0 := by
    have := hstrict {0} (Finset.singleton_nonempty _) (by decide); simpa using this
  have h1 : 2 ≤ S 1 := by
    have := hstrict {1} (Finset.singleton_nonempty _) (by decide); simpa using this
  omega

/-! ### Dimension 3 (`Q_3`) -/

/-- Constructive connectivity of the unique ordered irreducible signature `![2, 2, 3]` of `Q_3`. -/
private theorem connected_dim_3_223 : EdgeSlideGraphConnected (![2, 2, 3] : Fin 3 → ℕ) := by
  classical
  -- Canonical upright tree T_star of ![2, 2, 3]: fL12 ({0}↦0, {1}↦1, {0,1}↦1), g1 ({0}↦some 0, else none).
  let fL12 : UprightSection 2 :=
    ⟨fun v => if (1 : Fin 2) ∈ v.1 then 1 else 0, by
      intro ⟨v, hv⟩
      by_cases h1 : (1 : Fin 2) ∈ v
      · simp [h1]
      · simp only [ite_eq_right h1]
        obtain ⟨x, hx⟩ := hv; fin_cases x
        · exact hx
        · exact (h1 hx).elim⟩
  let g1 : UpperAssign 2 :=
    ⟨fun v => if v.1 = ({0} : Vertex 2) then some 0 else none, by
      intro v d hd; dsimp only at hd; split_ifs at hd with h
      · rw [h, ← Option.some.inj hd]; decide⟩
  let g2 : UpperAssign 2 :=
    ⟨fun v => if v.1 = ({0, 1} : Vertex 2) then some 0 else none, by
      intro v d hd; dsimp only at hd; split_ifs at hd with h
      · rw [h, ← Option.some.inj hd]; decide⟩
  let T_star : SpanningTree 3 := uprightTree (combineUpright fL12 g1)
  -- Helper 1: EVERY upright tree of ![2, 2, 3] with lower signature ![1, 2] reaches T_star!
  have hreach_12 : ∀ (fL : UprightSection 2) (g : UpperAssign 2),
      signature (uprightTree (combineUpright fL g)) = ![2, 2, 3] →
      signature (uprightTree fL) = ![1, 2] →
      SlideReachable (uprightTree (combineUpright fL g)) T_star := by
    intro fL g hsig hlo
    -- fL is uniquely equal to fL12!
    have hfL_eq : fL = fL12 := by
      have h0 : fL.1 ⟨{0}, by decide⟩ = 0 := by
        have := fL.2 ⟨{0}, by decide⟩; simpa using this
      have h1 : fL.1 ⟨{1}, by decide⟩ = 1 := by
        have := fL.2 ⟨{1}, by decide⟩; simpa using this
      have h01 : fL.1 ⟨{0, 1}, by decide⟩ = 1 := by
        have hcnt := congrFun hlo 0
        rw [uprightTree_signature] at hcnt
        simp only [Matrix.cons_val_zero] at hcnt
        by_contra hne
        have hval0 : fL.1 ⟨{0, 1}, by decide⟩ = 0 := by
          have := fL.2 ⟨{0, 1}, by decide⟩
          rcases Finset.mem_insert.mp this with h | h
          · exact h
          · exact (hne (Finset.mem_singleton.mp h)).elim
        have hge2 : 2 ≤ (Finset.univ.filter fun v : { v : Vertex 2 // v.Nonempty } => fL.1 v = 0).card := by
          have hpair : ({⟨{0}, by decide⟩, ⟨{0, 1}, by decide⟩} : Finset { v : Vertex 2 // v.Nonempty }) ⊆
              Finset.univ.filter (fun v => fL.1 v = 0) := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
            · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval0⟩
          have hne_p : (⟨{0}, by decide⟩ : { v : Vertex 2 // v.Nonempty }) ≠ ⟨{0, 1}, by decide⟩ := by
            decide
          have := Finset.card_le_card hpair
          rwa [Finset.card_pair hne_p] at this
        omega
      apply Subtype.ext; funext ⟨v, hv⟩
      have hcases : v = {0} ∨ v = {1} ∨ v = {0, 1} := by
        by_cases ha : (0 : Fin 2) ∈ v <;> by_cases hb : (1 : Fin 2) ∈ v
        · right; right; ext x; fin_cases x <;> simp [ha, hb]
        · left; ext x; fin_cases x <;> simp [ha, hb]
        · right; left; ext x; fin_cases x <;> simp [ha, hb]
        · exfalso; obtain ⟨x, hx⟩ := hv; fin_cases x <;> contradiction
      rcases hcases with rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h01
    subst hfL_eq
    -- Upper counts: R 0 = 1, R 1 = 0!
    have hR0 : (Finset.univ.filter fun v : { v : Vertex 2 // v.Nonempty } => g.1 v = some 0).card = 1 := by
      have := congrFun hsig (0 : Fin 2).castSucc
      rw [combineUpright_signature_castSucc, hlo] at this
      change 1 + (Finset.univ.filter fun v : { v : Vertex 2 // v.Nonempty } => g.1 v = some 0).card = 2 at this
      omega
    have hR1 : (Finset.univ.filter fun v : { v : Vertex 2 // v.Nonempty } => g.1 v = some 1).card = 0 := by
      have := congrFun hsig (1 : Fin 2).castSucc
      rw [combineUpright_signature_castSucc, hlo] at this
      change 2 + (Finset.univ.filter fun v : { v : Vertex 2 // v.Nonempty } => g.1 v = some 1).card = 2 at this
      omega
    have hno1 : ∀ v : { v : Vertex 2 // v.Nonempty }, g.1 v ≠ some 1 := fun v hv => by
      have hpos : 0 < (Finset.univ.filter fun w : { v : Vertex 2 // v.Nonempty } => g.1 w = some 1).card :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
      omega
    have hg_1 : g.1 ⟨{1}, by decide⟩ = none := by
      cases h : g.1 ⟨{1}, by decide⟩ with
      | none => rfl
      | some d =>
        have hd1 : d = 1 := by have := g.2 ⟨{1}, by decide⟩ d h; simpa using this
        exact (hno1 _ (hd1 ▸ h)).elim
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hR0
    have hgw : g.1 w = some 0 := by
      have hmem : w ∈ Finset.univ.filter (fun v : { v : Vertex 2 // v.Nonempty } => g.1 v = some 0) := by
        rw [hw]; exact Finset.mem_singleton_self w
      exact (Finset.mem_filter.mp hmem).2
    have hg_other : ∀ v : { v : Vertex 2 // v.Nonempty }, v ≠ w → g.1 v = none := by
      intro v hvw
      cases hv : g.1 v with
      | none => rfl
      | some d =>
        fin_cases d
        · have hmem : v ∈ Finset.univ.filter (fun x : { v : Vertex 2 // v.Nonempty } => g.1 x = some 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
          rw [hw, Finset.mem_singleton] at hmem
          exact (hvw hmem).elim
        · exact (hno1 v hv).elim
    have hw_cases : w = ⟨{0}, by decide⟩ ∨ w = ⟨{0, 1}, by decide⟩ := by
      have h0w : (0 : Fin 2) ∈ w.1 := g.2 w 0 hgw
      by_cases h1w : (1 : Fin 2) ∈ w.1
      · right; apply Subtype.ext; ext x; fin_cases x <;> simp [h0w, h1w]
      · left; apply Subtype.ext; ext x; fin_cases x <;> simp [h0w, h1w]
    rcases hw_cases with rfl | rfl
    · have hg_eq : g = g1 := by
        apply Subtype.ext; funext v
        by_cases hv : v.1 = {0}
        · have hv' : v = ⟨{0}, by decide⟩ := Subtype.ext hv
          subst hv'; rw [hgw]; rfl
        · have hv' : v ≠ ⟨{0}, by decide⟩ := fun h => hv (congrArg Subtype.val h)
          rw [hg_other v hv']; simp [g1, hv]
      rw [hg_eq]
    · have hg_eq : g = g2 := by
        apply Subtype.ext; funext v
        by_cases hv : v.1 = {0, 1}
        · have hv' : v = ⟨{0, 1}, by decide⟩ := Subtype.ext hv
          subst hv'; rw [hgw]; rfl
        · have hv' : v ≠ ⟨{0, 1}, by decide⟩ := fun h => hv (congrArg Subtype.val h)
          rw [hg_other v hv']; simp [g2, hv]
      rw [hg_eq]
      -- Single vacancy_descent_step from T_star = (fL12, g1) to (fL12, g2)!
      have hstep := vacancy_descent_step fL12 g1 (V := ({0, 1} : Vertex 2)) (by decide)
        (by decide) (W := ({0} : Vertex 2)) (by decide) (by decide) (c := (0 : Fin 2)) (by decide)
      dsimp only at hstep
      convert hstep.symm using 3
      · apply Subtype.ext; funext ⟨v, hv⟩
        dsimp only [fL12]
        by_cases h0 : v = {0}
        · subst h0; simp
        · simp [h0]
      · apply Subtype.ext; funext ⟨v, hv⟩
        dsimp only [fL12, g1, g2]
        have hcases : v = {0} ∨ v = {1} ∨ v = {0, 1} := by
          by_cases ha : (0 : Fin 2) ∈ v <;> by_cases hb : (1 : Fin 2) ∈ v
          · right; right; ext x; fin_cases x <;> simp [ha, hb]
          · left; ext x; fin_cases x <;> simp [ha, hb]
          · right; left; ext x; fin_cases x <;> simp [ha, hb]
          · exfalso; obtain ⟨x, hx⟩ := hv; fin_cases x <;> contradiction
        rcases hcases with rfl | rfl | rfl
        · simp; decide
        · simp
        · simp; decide
  -- Helper 2: EVERY tree T of signature ![2, 2, 3] reaches T_star!
  have hreach_star : ∀ T : SpanningTree 3, signature T = ![2, 2, 3] → SlideReachable T T_star := by
    intro T hsig
    obtain ⟨f, hup⟩ := exists_upright_slideReachable T
    have hf_sig : signature (uprightTree f) = ![2, 2, 3] := hup.signature_eq.symm.trans hsig
    rw [← combineUpright_eta f] at hup hf_sig
    set fL := lowerPart f
    set g := upperPart f
    have hL_sum : signature (uprightTree fL) 0 + signature (uprightTree fL) 1 = 3 := by
      have h := sum_signature (uprightTree fL); rw [Fin.sum_univ_two] at h; exact h
    have hL0_le : signature (uprightTree fL) 0 ≤ 2 := by
      have := congrFun hf_sig (0 : Fin 2).castSucc
      rw [combineUpright_signature_castSucc] at this; simp at this; omega
    have hL1_le : signature (uprightTree fL) 1 ≤ 2 := by
      have := congrFun hf_sig (1 : Fin 2).castSucc
      rw [combineUpright_signature_castSucc] at this; simp at this; omega
    by_cases hL0 : signature (uprightTree fL) 0 = 1
    · have hlo : signature (uprightTree fL) = ![1, 2] := by
        funext i; fin_cases i
        · simp [hL0]
        · simp; omega
      exact hup.trans (hreach_12 fL g hf_sig hlo)
    · -- L = ![2, 1]: swap to ![1, 2] via vacancy_descent_step (if needed) + exchange_of_reducible_split!
      have hlo : signature (uprightTree fL) = ![2, 1] := by
        funext i; fin_cases i <;> simp <;> omega
      -- fL is uniquely fL21 ({0}↦0, {1}↦1, {0,1}↦0)!
      let fL21 : UprightSection 2 :=
        ⟨fun v => if (0 : Fin 2) ∈ v.1 then 0 else 1, by
          intro ⟨v, hv⟩
          by_cases h0 : (0 : Fin 2) ∈ v
          · simp [h0]
          · simp only [ite_eq_right h0]
            obtain ⟨x, hx⟩ := hv; fin_cases x
            · exact (h0 hx).elim
            · exact hx⟩
      have hfL_eq : fL = fL21 := by
        have h0 : fL.1 ⟨{0}, by decide⟩ = 0 := by
          have := fL.2 ⟨{0}, by decide⟩; simpa using this
        have h1 : fL.1 ⟨{1}, by decide⟩ = 1 := by
          have := fL.2 ⟨{1}, by decide⟩; simpa using this
        have h01 : fL.1 ⟨{0, 1}, by decide⟩ = 0 := by
          have hcnt := congrFun hlo 1
          rw [uprightTree_signature] at hcnt
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hcnt
          by_contra hne
          have hval1 : fL.1 ⟨{0, 1}, by decide⟩ = 1 := by
            have := fL.2 ⟨{0, 1}, by decide⟩
            rcases Finset.mem_insert.mp this with h | h
            · exact (hne h).elim
            · exact Finset.mem_singleton.mp h
          have hge2 : 2 ≤ (Finset.univ.filter fun v : { v : Vertex 2 // v.Nonempty } => fL.1 v = 1).card := by
            have hpair : ({⟨{1}, by decide⟩, ⟨{0, 1}, by decide⟩} : Finset { v : Vertex 2 // v.Nonempty }) ⊆
                Finset.univ.filter (fun v => fL.1 v = 1) := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
              · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval1⟩
            have hne_p : (⟨{1}, by decide⟩ : { v : Vertex 2 // v.Nonempty }) ≠ ⟨{0, 1}, by decide⟩ := by
              decide
            have := Finset.card_le_card hpair
            rwa [Finset.card_pair hne_p] at this
          omega
        apply Subtype.ext; funext ⟨v, hv⟩
        have hcases : v = {0} ∨ v = {1} ∨ v = {0, 1} := by
          by_cases ha : (0 : Fin 2) ∈ v <;> by_cases hb : (1 : Fin 2) ∈ v
          · right; right; ext x; fin_cases x <;> simp [ha, hb]
          · left; ext x; fin_cases x <;> simp [ha, hb]
          · right; left; ext x; fin_cases x <;> simp [ha, hb]
          · exfalso; obtain ⟨x, hx⟩ := hv; fin_cases x <;> contradiction
        rcases hcases with rfl | rfl | rfl
        · exact h0
        · exact h1
        · exact h01
      let g21_top : UpperAssign 2 :=
        ⟨fun v => if v.1 = ({0, 1} : Vertex 2) then some 1 else none, by
          intro v d hd; dsimp only at hd; split_ifs at hd with h
          · rw [h, ← Option.some.inj hd]; decide⟩
      let g21_bot : UpperAssign 2 :=
        ⟨fun v => if v.1 = ({1} : Vertex 2) then some 1 else none, by
          intro v d hd; dsimp only at hd; split_ifs at hd with h
          · rw [h, ← Option.some.inj hd]; decide⟩
      -- First reach (fL21, g21_top)!
      have hreach_top : SlideReachable (uprightTree (combineUpright fL g))
          (uprightTree (combineUpright fL21 g21_top)) := by
        rw [hfL_eq] at hf_sig hlo ⊢
        have hR0 : (Finset.univ.filter fun v : { v : Vertex 2 // v.Nonempty } => g.1 v = some 0).card = 0 := by
          have := congrFun hf_sig (0 : Fin 2).castSucc
          rw [combineUpright_signature_castSucc, hlo] at this
          change 2 + (Finset.univ.filter fun v : { v : Vertex 2 // v.Nonempty } => g.1 v = some 0).card = 2 at this
          omega
        have hR1 : (Finset.univ.filter fun v : { v : Vertex 2 // v.Nonempty } => g.1 v = some 1).card = 1 := by
          have := congrFun hf_sig (1 : Fin 2).castSucc
          rw [combineUpright_signature_castSucc, hlo] at this
          change 1 + (Finset.univ.filter fun v : { v : Vertex 2 // v.Nonempty } => g.1 v = some 1).card = 2 at this
          omega
        have hno0 : ∀ v : { v : Vertex 2 // v.Nonempty }, g.1 v ≠ some 0 := fun v hv => by
          have hpos : 0 < (Finset.univ.filter fun w : { v : Vertex 2 // v.Nonempty } => g.1 w = some 0).card :=
            Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
          omega
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hR1
        have hgw : g.1 w = some 1 := by
          have hmem : w ∈ Finset.univ.filter (fun v : { v : Vertex 2 // v.Nonempty } => g.1 v = some 1) := by
            rw [hw]; exact Finset.mem_singleton_self w
          exact (Finset.mem_filter.mp hmem).2
        have hg_other : ∀ v : { v : Vertex 2 // v.Nonempty }, v ≠ w → g.1 v = none := by
          intro v hvw
          cases hv : g.1 v with
          | none => rfl
          | some d =>
            fin_cases d
            · exact (hno0 v hv).elim
            · have hmem : v ∈ Finset.univ.filter (fun x : { v : Vertex 2 // v.Nonempty } => g.1 x = some 1) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
              rw [hw, Finset.mem_singleton] at hmem
              exact (hvw hmem).elim
        have hw_cases : w = ⟨{1}, by decide⟩ ∨ w = ⟨{0, 1}, by decide⟩ := by
          have h1w : (1 : Fin 2) ∈ w.1 := g.2 w 1 hgw
          by_cases h0w : (0 : Fin 2) ∈ w.1
          · right; apply Subtype.ext; ext x; fin_cases x <;> simp [h0w, h1w]
          · left; apply Subtype.ext; ext x; fin_cases x <;> simp [h0w, h1w]
        rcases hw_cases with rfl | rfl
        · have hg_eq : g = g21_bot := by
            apply Subtype.ext; funext v
            by_cases hv : v.1 = {1}
            · have hv' : v = ⟨{1}, by decide⟩ := Subtype.ext hv
              subst hv'; rw [hgw]; rfl
            · have hv' : v ≠ ⟨{1}, by decide⟩ := fun h => hv (congrArg Subtype.val h)
              rw [hg_other v hv']; simp [g21_bot, hv]
          rw [hg_eq]
          have hstep := vacancy_descent_step fL21 g21_bot (V := ({0, 1} : Vertex 2)) (by decide)
            (by decide) (W := ({1} : Vertex 2)) (by decide) (by decide) (c := (1 : Fin 2)) (by decide)
          dsimp only at hstep
          convert hstep using 3
          · apply Subtype.ext; funext ⟨v, hv⟩
            dsimp only [fL21]
            by_cases h1 : v = {1}
            · subst h1; simp
            · simp [h1]
          · apply Subtype.ext; funext ⟨v, hv⟩
            dsimp only [fL21, g21_bot, g21_top]
            have hcases : v = {0} ∨ v = {1} ∨ v = {0, 1} := by
              by_cases ha : (0 : Fin 2) ∈ v <;> by_cases hb : (1 : Fin 2) ∈ v
              · right; right; ext x; fin_cases x <;> simp [ha, hb]
              · left; ext x; fin_cases x <;> simp [ha, hb]
              · right; left; ext x; fin_cases x <;> simp [ha, hb]
              · exfalso; obtain ⟨x, hx⟩ := hv; fin_cases x <;> contradiction
            rcases hcases with rfl | rfl | rfl
            · simp
            · simp; decide
            · simp
        · have hg_eq : g = g21_top := by
            apply Subtype.ext; funext v
            by_cases hv : v.1 = {0, 1}
            · have hv' : v = ⟨{0, 1}, by decide⟩ := Subtype.ext hv
              subst hv'; rw [hgw]; rfl
            · have hv' : v ≠ ⟨{0, 1}, by decide⟩ := fun h => hv (congrArg Subtype.val h)
              rw [hg_other v hv']; simp [g21_top, hv]
          rw [hg_eq]
      -- From (fL21, g21_top), fire exchange_of_reducible_split for A = {1} at x = {0, 1}, a = 1, b = 0!
      let Ttop := uprightTree (combineUpright fL21 g21_top)
      have hconn_top := combineUpright_lower_connected fL21 g21_top
      have hlo_top := combineUpright_lowerFaceTree fL21 g21_top
      have hfL21_sig : signature (uprightTree fL21) = ![2, 1] := by
        funext i; rw [uprightTree_signature]; fin_cases i <;> decide
      have hA_sum : ∑ d ∈ ({1} : Finset (Fin 2)), signature (uprightTree fL21) d =
          2 ^ ({1} : Finset (Fin 2)).card - 1 := by simp [hfL21_sig]
      obtain ⟨_, hA_in_QA, _⟩ := upright_reducible_props fL21 hA_sum
      have hf0 : (uprightTree fL21).1.Adj ({0, 1} : Vertex 2) (flip ({0, 1} : Vertex 2) 0) := by
        have hfl : flip ({0, 1} : Vertex 2) 0 = ({0, 1} : Vertex 2).erase (fL21.1 ⟨{0, 1}, by decide⟩) := by
          decide
        rw [hfl]; exact uprightGraph_adj_erase fL21 (by decide)
      have he1 : (upperFaceGraph Ttop).Adj ({0, 1} : Vertex 2) (flip ({0, 1} : Vertex 2) 1) := by
        rw [combineUpright_upperFaceGraph_adj]
        exact Or.inl ⟨by decide, 1, by decide, by decide⟩
      have hsplit : ¬ (upperFaceGraph Ttop).Reachable ({0, 1} : Vertex 2) (flip ({0, 1} : Vertex 2) 0) := by
        rw [upperFaceGraph_reachable_iff_uRoot_eq]
        have h1 : uRoot g21_top ({0, 1} : Vertex 2) = ({0} : Vertex 2) := by
          have hg_top : g21_top.1 ⟨{0, 1}, by decide⟩ = some 1 := by decide
          rw [uRoot_of_some g21_top (by decide) hg_top]
          have her : ({0, 1} : Vertex 2).erase 1 = {0} := by decide
          rw [her, uRoot_of_none g21_top (by decide) (by decide)]
        have h2 : uRoot g21_top (flip ({0, 1} : Vertex 2) 0) = ({1} : Vertex 2) := by
          have hfl : flip ({0, 1} : Vertex 2) 0 = {1} := by decide
          rw [hfl, uRoot_of_none g21_top (by decide) (by decide)]
        rw [h1, h2]; decide
      obtain ⟨T', hconn', hslide_ex, hsa', hsb', _⟩ :=
        exchange_of_reducible_split Ttop hconn_top (by rw [hlo_top]; exact hA_sum)
          (by rw [hlo_top]; exact hA_in_QA) (Finset.mem_singleton_self 1) (by decide)
          (by rw [hlo_top]; exact hf0) he1 hsplit
      rw [hlo_top, hfL21_sig] at hsa' hsb'
      obtain ⟨f', hup', hlo_f'⟩ := upright_of_lower_connected T' hconn'
      have hsig_f' : signature (uprightTree f') = ![2, 2, 3] :=
        (SlideReachable.signature_eq (hup.trans (hreach_top.trans (hslide_ex.trans hup')))).symm.trans hsig
      have hlo_12 : signature (uprightTree (lowerPart f')) = ![1, 2] := by
        rw [hlo_f']; funext i; fin_cases i
        · change signature (lowerFaceTree T' hconn') 0 = 1
          change signature (lowerFaceTree T' hconn') 0 + 1 = 2 at hsb'
          omega
        · change signature (lowerFaceTree T' hconn') 1 = 2
          change signature (lowerFaceTree T' hconn') 1 = 1 + 1 at hsa'
          omega
      have hfin := hreach_12 (lowerPart f') (upperPart f')
        (by rwa [combineUpright_eta f']) hlo_12
      rw [combineUpright_eta f'] at hfin
      exact hup.trans (hreach_top.trans (hslide_ex.trans (hup'.trans hfin)))
  intro T₁ T₂ h₁ h₂
  exact (hreach_star T₁ h₁).trans (hreach_star T₂ h₂).symm

/-- Every irreducible signature of `Q_3` has connected edge-slide graph. -/
theorem connected_dim_3 {S : Fin 3 → ℕ} (hS : IsIrreducible S) :
    EdgeSlideGraphConnected S := by
  refine edgeSlideGraphConnected_of_monotone_perm hS fun I hmono hirr => ?_
  obtain ⟨hsum, hstrict⟩ := (isIrreducible_iff I).mp hirr
  rw [Fin.sum_univ_three] at hsum
  have h0 : 2 ≤ I 0 := by
    have := hstrict {0} (Finset.singleton_nonempty _) (by decide); simpa using this
  have h01 : I 0 ≤ I 1 := hmono (by decide)
  have h12 : I 1 ≤ I 2 := hmono (by decide)
  have hI_eq : I = ![2, 2, 3] := by
    funext i; fin_cases i <;> simp <;> omega
  rw [hI_eq]
  exact connected_dim_3_223

/-! ### Dimension 4 (`Q_4`) -/

/-- Every irreducible signature of `Q_4` has connected edge-slide graph. -/
theorem connected_dim_4 {S : Fin 4 → ℕ} (hS : IsIrreducible S) :
    EdgeSlideGraphConnected S := by
  refine edgeSlideGraphConnected_of_monotone_perm hS fun I hmono hirr => ?_
  obtain ⟨D, hD_mono, hD_irr, hD_le, hD_basin, _, _, _⟩ :=
    exists_water_splitting_signature (m := 3) le_rfl hmono hirr
  refine ast19_theorem_8_2 (m := 3) le_rfl hmono hirr hD_mono hD_irr hD_le hD_basin ?_ ?_
  · intro f₁ f₂ hsig₁ hsig₂ hlo₁ hlo₂
    exact basin_class_connected_dim4 hmono hirr hD_mono hD_irr
      (connected_dim_3 hD_irr) hD_le hsig₁ hsig₂ hlo₁ hlo₂
  · intro k hk1 hk3 Tsig hTir
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · exact connected_dim_1 hTir
    · exact (no_irreducible_dim_2 hTir).elim
    · exact connected_dim_3 hTir

end AlFranSimpsonTuffley
