module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Find
public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Basic Definitions for Simple Games, Desirability, and Nakamura Numbers

This module provides the core definitions matching Definitions 1.1 and 2.1 of
Josep Freixas and Sascha Kurz (*Social Choice and Welfare* 52(4), 2019, 607-634;
`arXiv:1711.06611v3`): simple games, omissible coalitions, vetoer-freeness,
null-player-freeness, the desirability preorder and player equivalence classes
(`numTypes`), complete simple games, real-weighted voting games, constructive
natural-number weighted games, the Nakamura number (`nakamuraNum`), the integer
threshold `r(t) = min {r : ℕ | t ≤ 2^r + r}`, and Dedekind numbers `D(k)`.
-/

@[expose] public section

namespace FreixasKurzNakamura

open Finset

/-- A simple game on `n` players (`Fin n`): a monotone family of winning coalitions
excluding `∅` and containing `Finset.univ`. -/
structure SimpleGame (n : ℕ) where
  wins : Finset (Fin n) → Prop
  empty_not_wins : ¬ wins ∅
  univ_wins : wins Finset.univ
  mono : ∀ ⦃S T : Finset (Fin n)⦄, S ⊆ T → wins S → wins T

namespace SimpleGame

variable {n : ℕ} (G : SimpleGame n)

/-- Every simple game has at least one player (since `∅` loses and `univ` wins). -/
lemma one_le_n (_G : SimpleGame n) : 1 ≤ n := by
  by_contra h
  have hn0 : n = 0 := by omega
  subst hn0
  have hEq : (Finset.univ : Finset (Fin 0)) = ∅ := by ext x; exact Fin.elim0 x
  exact _G.empty_not_wins (hEq ▸ _G.univ_wins)

/-- Omissible coalitions `O = {C ⊆ N : N \ C ∈ W}` (complements of winning coalitions). -/
def omissible (C : Finset (Fin n)) : Prop :=
  G.wins Cᶜ

lemma omissible_empty : G.omissible ∅ := by
  simpa [omissible] using G.univ_wins

lemma not_omissible_univ : ¬ G.omissible Finset.univ := by
  simpa [omissible] using G.empty_not_wins

lemma omissible_mono ⦃B C : Finset (Fin n)⦄ (hBC : B ⊆ C) (hC : G.omissible C) :
    G.omissible B :=
  G.mono (Finset.compl_subset_compl.mpr hBC) hC

/-- Construct a simple game directly from its downward-closed family of omissible coalitions. -/
def ofOmissible (O : Finset (Fin n) → Prop)
    (hEmpty : O ∅) (hUniv : ¬ O Finset.univ)
    (hDown : ∀ ⦃B C : Finset (Fin n)⦄, B ⊆ C → O C → O B) : SimpleGame n where
  wins S := O Sᶜ
  empty_not_wins := by simpa using hUniv
  univ_wins := by simpa using hEmpty
  mono _ _ hST hS := hDown (Finset.compl_subset_compl.mpr hST) hS

@[simp]
lemma ofOmissible_omissible (O : Finset (Fin n) → Prop)
    (hEmpty : O ∅) (hUniv : ¬ O Finset.univ)
    (hDown : ∀ ⦃B C : Finset (Fin n)⦄, B ⊆ C → O C → O B) (C : Finset (Fin n)) :
    (ofOmissible O hEmpty hUniv hDown).omissible C ↔ O C := by
  simp [ofOmissible, omissible]

/-- Vetoer-free: no player belongs to every winning coalition. -/
def IsVetoerFree : Prop :=
  ∀ i : Fin n, ¬ (∀ S : Finset (Fin n), G.wins S → i ∈ S)

lemma isVetoerFree_iff_omissible_singleton :
    G.IsVetoerFree ↔ ∀ i : Fin n, G.omissible {i} := by
  constructor
  · intro hvf i
    have hnot := hvf i
    push Not at hnot
    rcases hnot with ⟨S, hS, hiS⟩
    refine G.mono ?_ hS
    intro x hx
    simp only [Finset.mem_compl, Finset.mem_singleton]
    rintro rfl
    exact hiS hx
  · intro h i hall
    have hi : i ∈ ({i} : Finset (Fin n))ᶜ := hall _ (h i)
    simp at hi

lemma isVetoerFree_iff_erase_wins :
    G.IsVetoerFree ↔ ∀ i : Fin n, G.wins (Finset.univ.erase i) := by
  rw [isVetoerFree_iff_omissible_singleton]
  have hEq : ∀ i : Fin n, ({i} : Finset (Fin n))ᶜ = Finset.univ.erase i := by
    intro i; ext x; simp
  simp [omissible, hEq]

/-- Every vetoer-free simple game has at least `2` players. -/
lemma two_le_n_of_isVetoerFree (hvf : G.IsVetoerFree) : 2 ≤ n := by
  have h1 := G.one_le_n
  by_contra h
  have hn1 : n = 1 := by omega
  subst hn1
  have h0 : G.omissible {0} := (G.isVetoerFree_iff_omissible_singleton.mp hvf) 0
  have hEq : ({0} : Finset (Fin 1)) = Finset.univ := by
    ext x
    simp [Subsingleton.elim x 0]
  exact G.not_omissible_univ (hEq ▸ h0)

/-- Null-player-free (dummy-free): every player is pivotal for some coalition. -/
def IsNullFree : Prop :=
  ∀ i : Fin n, ∃ S : Finset (Fin n), i ∉ S ∧ ¬ G.wins S ∧ G.wins (insert i S)

/-- Desirability preorder `i ⊒ j`: swapping `j` for `i` preserves winning. -/
def Desirable (i j : Fin n) : Prop :=
  ∀ S : Finset (Fin n), i ∉ S → j ∉ S → G.wins (insert j S) → G.wins (insert i S)

lemma desirable_refl (i : Fin n) : G.Desirable i i :=
  fun _ _ _ h => h

lemma desirable_trans {i j k : Fin n} (hij : G.Desirable i j) (hjk : G.Desirable j k) :
    G.Desirable i k := by
  intro S hiS hkS hwin
  by_cases hik : i = k
  · subst hik; exact hwin
  by_cases hji : j = i
  · subst hji; exact hjk S hiS hkS hwin
  by_cases hjk_eq : j = k
  · subst hjk_eq; exact hij S hiS hkS hwin
  by_cases hjS : j ∈ S
  · let T := S.erase j
    have hiT : i ∉ T := fun h => hiS (Finset.mem_of_mem_erase h)
    have hjT : j ∉ T := Finset.notMem_erase j S
    have hkT : k ∉ T := fun h => hkS (Finset.mem_of_mem_erase h)
    have hST : insert j T = S := Finset.insert_erase hjS
    have h1 : G.wins (insert j (insert k T)) := by
      rwa [Finset.insert_comm, hST]
    have h2 : G.wins (insert i (insert k T)) := by
      refine hij (insert k T) ?_ ?_ h1
      · simp [hik, hiT]
      · simp [hjk_eq, hjT]
    have h3 : G.wins (insert k (insert i T)) := by rwa [Finset.insert_comm]
    have h4 : G.wins (insert j (insert i T)) := by
      refine hjk (insert i T) ?_ ?_ h3
      · simp [hji, hjT]
      · simp [Ne.symm hik, hkT]
    rwa [Finset.insert_comm, hST] at h4
  · exact hij S hiS hjS (hjk S hjS hkS hwin)

/-- Desirability equivalence `i □ j` (`i ⊒ j ∧ j ⊒ i`). -/
def DesirEquiv (i j : Fin n) : Prop :=
  G.Desirable i j ∧ G.Desirable j i

/-- Canonical setoid on `Fin n` induced by desirability equivalence. -/
def desirSetoid : Setoid (Fin n) where
  r := G.DesirEquiv
  iseqv :=
    ⟨fun i => ⟨G.desirable_refl i, G.desirable_refl i⟩,
     fun h => ⟨h.2, h.1⟩,
     fun h1 h2 => ⟨G.desirable_trans h1.1 h2.1, G.desirable_trans h2.2 h1.2⟩⟩

/-- Exact number `t` of player equivalence classes (types). -/
noncomputable def numTypes : ℕ :=
  Nat.card (Quotient G.desirSetoid)

lemma numTypes_le_n : G.numTypes ≤ n := by
  unfold numTypes
  have h1 : Nat.card (Quotient G.desirSetoid) ≤ Nat.card (Fin n) :=
    Nat.card_le_card_of_surjective (Quotient.mk G.desirSetoid) Quotient.mk_surjective
  simpa using h1

lemma numTypes_pos : 0 < G.numTypes := by
  have h1 := G.one_le_n
  have : Nonempty (Quotient G.desirSetoid) := ⟨Quotient.mk G.desirSetoid ⟨0, by omega⟩⟩
  exact Nat.card_pos

/-- Computing `numTypes` via an invariant `f : Fin n → α` whose fibers are exactly the
desirability equivalence classes. -/
lemma numTypes_eq_card_image {α : Type*} [DecidableEq α] (f : Fin n → α)
    (hf : ∀ i j : Fin n, G.DesirEquiv i j ↔ f i = f j) :
    G.numTypes = (Finset.univ.image f).card := by
  unfold numTypes
  let g : Quotient G.desirSetoid → {a : α // a ∈ Finset.univ.image f} :=
    Quotient.lift (fun i => ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
      (fun i j hij => Subtype.ext ((hf i j).mp hij))
  have hg_bij : Function.Bijective g := by
    constructor
    · intro x y hxy
      induction x using Quotient.inductionOn with
      | _ i =>
        induction y using Quotient.inductionOn with
        | _ j =>
          apply Quotient.sound
          exact (hf i j).mpr (congrArg Subtype.val hxy)
    · rintro ⟨a, ha⟩
      rcases Finset.mem_image.mp ha with ⟨i, -, rfl⟩
      exact ⟨Quotient.mk G.desirSetoid i, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective g hg_bij), Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Bounding `numTypes` from above by an invariant `f : Fin n → α` that refines equivalence. -/
lemma numTypes_le_card_image {α : Type*} [DecidableEq α] (f : Fin n → α)
    (hf : ∀ i j : Fin n, f i = f j → G.DesirEquiv i j) :
    G.numTypes ≤ (Finset.univ.image f).card := by
  unfold numTypes
  let φ : {a : α // a ∈ Finset.univ.image f} → Quotient G.desirSetoid := fun a =>
    Quotient.mk G.desirSetoid (Finset.mem_image.mp a.2).choose
  have hsurj : Function.Surjective φ := by
    intro q
    induction q using Quotient.inductionOn with
    | _ i =>
      refine ⟨⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩, ?_⟩
      change Quotient.mk G.desirSetoid _ = Quotient.mk G.desirSetoid i
      apply Quotient.sound
      apply hf
      exact (Finset.mem_image.mp (Finset.mem_image_of_mem f (Finset.mem_univ i))).choose_spec.2
  have hle := Nat.card_le_card_of_surjective φ hsurj
  have hcard : Nat.card {a : α // a ∈ Finset.univ.image f} = (Finset.univ.image f).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact hcard ▸ hle

/-- Bounding `numTypes` by partitioning `Fin n` into `U` (contributing at most `U.card` classes)
and `Uᶜ` (mapped by an invariant `f : Fin n → α` refining equivalence on `Uᶜ`). -/
lemma numTypes_le_card_add_image_compl {α : Type*} [DecidableEq α]
    (U : Finset (Fin n)) (f : Fin n → α)
    (hf : ∀ i j : Fin n, i ∉ U → j ∉ U → f i = f j → G.DesirEquiv i j) :
    G.numTypes ≤ (Uᶜ.image f).card + U.card := by
  classical
  let g : Fin n → Option (Fin n ⊕ α) := fun i =>
    if i ∈ U then some (Sum.inl i) else some (Sum.inr (f i))
  have hg : ∀ i j : Fin n, g i = g j → G.DesirEquiv i j := by
    intro i j hij
    by_cases hi : i ∈ U <;> by_cases hj : j ∈ U
    · simp only [g, hi, hj, ↓reduceIte, Option.some.injEq, Sum.inl.injEq] at hij
      subst hij
      exact G.desirSetoid.refl i
    · simp [g, hi, hj] at hij
    · simp [g, hi, hj] at hij
    · simp only [g, hi, hj, ↓reduceIte, Option.some.injEq, Sum.inr.injEq] at hij
      exact hf i j hi hj hij
  have hle := G.numTypes_le_card_image g hg
  refine hle.trans ?_
  have hsub : Finset.univ.image g ⊆
      (Uᶜ.image (fun x => some (Sum.inr (f x)))) ∪ (U.image (fun x => some (Sum.inl x))) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, -, rfl⟩
    by_cases hi : i ∈ U
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hi, by simp [g, hi]⟩)
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, ?_, by simp [g, hi]⟩)
      simpa using hi
  calc
    (Finset.univ.image g).card
        ≤ ((Uᶜ.image (fun x => some (Sum.inr (f x)))) ∪
            (U.image (fun x => some (Sum.inl x)))).card := Finset.card_le_card hsub
    _ ≤ (Uᶜ.image (fun x => some (Sum.inr (f x)))).card +
          (U.image (fun x => some (Sum.inl x))).card := Finset.card_union_le _ _
    _ ≤ (Uᶜ.image f).card + U.card := by
      gcongr
      · have hEq : Uᶜ.image (fun x => some (Sum.inr (f x))) =
            (Uᶜ.image f).image (fun a => (some (Sum.inr a) : Option (Fin n ⊕ α))) := by
          ext y; simp
        rw [hEq]
        exact Finset.card_image_le
      · exact Finset.card_image_le

/-- Complete simple game (`G ∈ C`): desirability `⊒` is a total preorder. -/
def IsComplete : Prop :=
  ∀ i j : Fin n, G.Desirable i j ∨ G.Desirable j i

/-- Weighted voting game (`G ∈ T`): exact real-valued threshold representation `[q; w_1, ..., w_n]`
with `q > 0` and `w_i ≥ 0`, matching Definition 2.1 with zero integrality loophole. -/
def IsWeighted : Prop :=
  ∃ (q : ℝ) (w : Fin n → ℝ), 0 < q ∧ (∀ i, 0 ≤ w i) ∧
    ∀ S : Finset (Fin n), G.wins S ↔ q ≤ ∑ i ∈ S, w i

lemma IsWeighted.isComplete (hw : G.IsWeighted) : G.IsComplete := by
  rcases hw with ⟨q, w, _, _, hrep⟩
  intro i j
  rcases le_total (w j) (w i) with h | h
  · left
    intro S hiS hjS hwin
    rw [hrep] at hwin ⊢
    rw [Finset.sum_insert hiS]
    rw [Finset.sum_insert hjS] at hwin
    exact hwin.trans (add_le_add_left h _)
  · right
    intro S hjS hiS hwin
    rw [hrep] at hwin ⊢
    rw [Finset.sum_insert hjS]
    rw [Finset.sum_insert hiS] at hwin
    exact hwin.trans (add_le_add_left h _)

/-- Nakamura number `ν(N, W) ∈ ℕ∞`: minimum `k` such that `k` winning coalitions have empty
intersection (`⊤` when a vetoer exists). -/
noncomputable def nakamuraNum : ℕ∞ :=
  ⨅ (k : ℕ) (_ : ∃ f : Fin k → Finset (Fin n),
    (∀ j, G.wins (f j)) ∧ ∀ x : Fin n, ∃ j, x ∉ f j), (k : ℕ∞)

lemma nakamuraNum_le_iff (k : ℕ) :
    G.nakamuraNum ≤ (k : ℕ∞) ↔
      ∃ f : Fin k → Finset (Fin n),
        (∀ j, G.wins (f j)) ∧ ∀ x : Fin n, ∃ j, x ∉ f j := by
  constructor
  · intro hle
    by_contra hno
    have hge : ((k + 1 : ℕ) : ℕ∞) ≤ G.nakamuraNum := by
      unfold nakamuraNum
      refine le_iInf fun m => le_iInf fun hm => ?_
      by_cases hmk : m ≤ k
      · exfalso
        rcases hm with ⟨f, hfw, hfcov⟩
        let g : Fin k → Finset (Fin n) := fun j =>
          if hj : j.val < m then f ⟨j.val, hj⟩ else Finset.univ
        refine hno ⟨g, ?_, ?_⟩
        · intro j
          by_cases hj : j.val < m
          · simp [g, hj, hfw]
          · simp [g, hj, G.univ_wins]
        · intro x
          rcases hfcov x with ⟨j, hjx⟩
          refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hmk⟩, ?_⟩
          simp [g, j.isLt, hjx]
      · exact Nat.cast_le.mpr (by omega)
    have hlt : ((k + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := hge.trans hle
    have hlt' : k + 1 ≤ k := Nat.cast_le.mp hlt
    omega
  · intro h
    unfold nakamuraNum
    exact iInf_le_of_le k (iInf_le_of_le h le_rfl)

lemma two_le_nakamuraNum : (2 : ℕ∞) ≤ G.nakamuraNum := by
  unfold nakamuraNum
  refine le_iInf fun k => le_iInf fun hk => ?_
  rcases hk with ⟨f, hfw, hfcov⟩
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · have h1 := G.one_le_n
      rcases hfcov ⟨0, by omega⟩ with ⟨j, -⟩
      exact Fin.elim0 j
    · have hempty : f 0 = ∅ := by
        ext x
        simp only [Finset.notMem_empty, iff_false]
        rcases hfcov x with ⟨j, hj⟩
        have hj0 : j = 0 := Subsingleton.elim j 0
        rwa [← hj0]
      exact G.empty_not_wins (hempty ▸ hfw 0)
  exact Nat.cast_le.mpr hk2

lemma nakamuraNum_le_n (hvf : G.IsVetoerFree) : G.nakamuraNum ≤ (n : ℕ∞) := by
  rw [G.nakamuraNum_le_iff]
  have hE := G.isVetoerFree_iff_erase_wins.mp hvf
  refine ⟨fun j => Finset.univ.erase j, fun j => hE j, fun x => ⟨x, by simp⟩⟩

lemma nakamuraNum_eq_top_iff : G.nakamuraNum = ⊤ ↔ ¬ G.IsVetoerFree := by
  constructor
  · intro htop hvf
    have hle := G.nakamuraNum_le_n hvf
    rw [htop] at hle
    exact (ENat.natCast_lt_top n).not_ge hle
  · intro hnvf
    unfold IsVetoerFree at hnvf
    push Not at hnvf
    rcases hnvf with ⟨v, hv⟩
    rw [eq_top_iff]
    unfold nakamuraNum
    refine le_iInf fun k => le_iInf fun hk => ?_
    exfalso
    rcases hk with ⟨f, hfw, hfcov⟩
    rcases hfcov v with ⟨j, hjv⟩
    exact hjv (hv (f j) (hfw j))

lemma exists_nakamuraNum_eq (hvf : G.IsVetoerFree) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ n ∧ G.nakamuraNum = (k : ℕ∞) := by
  have hne : G.nakamuraNum ≠ ⊤ := mt G.nakamuraNum_eq_top_iff.mp (not_not.mpr hvf)
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
  have h2 : (2 : ℕ∞) ≤ (k : ℕ∞) := hk ▸ G.two_le_nakamuraNum
  have hn : (k : ℕ∞) ≤ (n : ℕ∞) := hk ▸ G.nakamuraNum_le_n hvf
  exact ⟨k, Nat.cast_le.mp h2, Nat.cast_le.mp hn, hk.symm⟩

/-- Relabel the players of a simple game along a permutation `e : Fin n ≃ Fin n`. -/
def relabel (e : Fin n ≃ Fin n) : SimpleGame n where
  wins S := G.wins (S.map e.toEmbedding)
  empty_not_wins := by simpa using G.empty_not_wins
  univ_wins := by
    have hEq : (Finset.univ : Finset (Fin n)).map e.toEmbedding = Finset.univ := by
      ext x; simp
    simpa [hEq] using G.univ_wins
  mono _ _ hST hS := G.mono (Finset.map_subset_map.mpr hST) hS

lemma relabel_omissible (e : Fin n ≃ Fin n) (C : Finset (Fin n)) :
    (G.relabel e).omissible C ↔ G.omissible (C.map e.toEmbedding) := by
  have hEq : Cᶜ.map e.toEmbedding = (C.map e.toEmbedding)ᶜ := by
    ext x
    simp only [Finset.mem_map, Finset.mem_compl, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      exact ha (e.injective hab ▸ hb)
    · intro h
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      intro hx
      exact h ⟨e.symm x, hx, e.apply_symm_apply x⟩
  simp [relabel, omissible, hEq]

lemma relabel_desirable (e : Fin n ≃ Fin n) (i j : Fin n) :
    (G.relabel e).Desirable i j ↔ G.Desirable (e i) (e j) := by
  constructor
  · intro h S hei hej hwin
    let T := S.map e.symm.toEmbedding
    have hiT : i ∉ T := by
      intro hmem
      rcases Finset.mem_map.mp hmem with ⟨x, hx, hxe⟩
      simp only [Equiv.toEmbedding_apply] at hxe
      have hx' : e i = x := by rw [← hxe, e.apply_symm_apply]
      exact hei (hx' ▸ hx)
    have hjT : j ∉ T := by
      intro hmem
      rcases Finset.mem_map.mp hmem with ⟨x, hx, hxe⟩
      simp only [Equiv.toEmbedding_apply] at hxe
      have hx' : e j = x := by rw [← hxe, e.apply_symm_apply]
      exact hej (hx' ▸ hx)
    have hmap : ∀ a : Fin n, (insert a T).map e.toEmbedding = insert (e a) S := by
      intro a
      ext x
      simp only [Finset.mem_map, Finset.mem_insert, Equiv.toEmbedding_apply, T]
      constructor
      · rintro ⟨y, rfl | ⟨z, hz, rfl⟩, rfl⟩
        · exact Or.inl rfl
        · right; simpa using hz
      · rintro (rfl | hx)
        · exact ⟨a, Or.inl rfl, rfl⟩
        · exact ⟨e.symm x, Or.inr ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩
    have hwin' : (G.relabel e).wins (insert j T) := by
      change G.wins ((insert j T).map e.toEmbedding)
      rwa [hmap j]
    have hres := h T hiT hjT hwin'
    change G.wins ((insert i T).map e.toEmbedding) at hres
    rwa [hmap i] at hres
  · intro h S hiS hjS hwin
    change G.wins ((insert j S).map e.toEmbedding) at hwin
    change G.wins ((insert i S).map e.toEmbedding)
    rw [Finset.map_insert] at hwin ⊢
    refine h (S.map e.toEmbedding) ?_ ?_ hwin
    · simpa using hiS
    · simpa using hjS

lemma relabel_desirEquiv (e : Fin n ≃ Fin n) (i j : Fin n) :
    (G.relabel e).DesirEquiv i j ↔ G.DesirEquiv (e i) (e j) := by
  simp [DesirEquiv, relabel_desirable]

lemma relabel_isVetoerFree (e : Fin n ≃ Fin n) :
    (G.relabel e).IsVetoerFree ↔ G.IsVetoerFree := by
  rw [isVetoerFree_iff_omissible_singleton, isVetoerFree_iff_omissible_singleton]
  constructor
  · intro h i
    have h1 := (G.relabel_omissible e {e.symm i}).mp (h (e.symm i))
    simpa using h1
  · intro h i
    rw [relabel_omissible]
    simpa using h (e i)

lemma relabel_isComplete (e : Fin n ≃ Fin n) :
    (G.relabel e).IsComplete ↔ G.IsComplete := by
  constructor
  · intro h i j
    simpa [relabel_desirable] using h (e.symm i) (e.symm j)
  · intro h i j
    simpa [relabel_desirable] using h (e i) (e j)

lemma relabel_numTypes (e : Fin n ≃ Fin n) :
    (G.relabel e).numTypes = G.numTypes := by
  unfold numTypes
  refine Nat.card_congr ?_
  let φ : Quotient (G.relabel e).desirSetoid → Quotient G.desirSetoid :=
    Quotient.lift (fun i => Quotient.mk G.desirSetoid (e i))
      (fun i j hij => Quotient.sound ((G.relabel_desirEquiv e i j).mp hij))
  refine Equiv.ofBijective φ ?_
  constructor
  · intro x y hxy
    induction x using Quotient.inductionOn with
    | _ i =>
      induction y using Quotient.inductionOn with
      | _ j =>
        apply Quotient.sound
        exact (G.relabel_desirEquiv e i j).mpr (Quotient.exact hxy)
  · intro q
    induction q using Quotient.inductionOn with
    | _ i =>
      refine ⟨Quotient.mk (G.relabel e).desirSetoid (e.symm i), ?_⟩
      change Quotient.mk G.desirSetoid (e (e.symm i)) = Quotient.mk G.desirSetoid i
      simp

lemma relabel_nakamuraNum (e : Fin n ≃ Fin n) :
    (G.relabel e).nakamuraNum = G.nakamuraNum := by
  apply le_antisymm <;> refine le_iInf fun k => le_iInf fun hk => ?_
  · rcases hk with ⟨f, hfw, hfcov⟩
    refine iInf_le_of_le k (iInf_le_of_le ?_ le_rfl)
    refine ⟨fun j => (f j).map e.symm.toEmbedding, ?_, ?_⟩
    · intro j
      change G.wins (((f j).map e.symm.toEmbedding).map e.toEmbedding)
      have hEq : ((f j).map e.symm.toEmbedding).map e.toEmbedding = f j := by
        ext x; simp
      rw [hEq]
      exact hfw j
    · intro x
      rcases hfcov (e x) with ⟨j, hjx⟩
      refine ⟨j, ?_⟩
      simp [hjx]
  · rcases hk with ⟨f, hfw, hfcov⟩
    refine iInf_le_of_le k (iInf_le_of_le ?_ le_rfl)
    refine ⟨fun j => (f j).map e.toEmbedding, fun j => hfw j, ?_⟩
    intro x
    rcases hfcov (e.symm x) with ⟨j, hjx⟩
    refine ⟨j, ?_⟩
    intro hmem
    rcases Finset.mem_map.mp hmem with ⟨y, hy, hyx⟩
    simp only [Equiv.toEmbedding_apply] at hyx
    have hy' : e.symm x = y := by rw [← hyx, e.symm_apply_apply]
    exact hjx (hy' ▸ hy)

end SimpleGame

/-- Constructive natural-number weighted game `[q; w_1, ..., w_n]` (`0 < q ≤ ∑ w_i`). -/
def weightedGameNat {n : ℕ} (q : ℕ) (w : Fin n → ℕ)
    (hq : 0 < q) (hle : q ≤ ∑ i : Fin n, w i) : SimpleGame n where
  wins S := q ≤ ∑ i ∈ S, w i
  empty_not_wins := by simp; omega
  univ_wins := hle
  mono _ _ hST h := h.trans (Finset.sum_le_sum_of_subset hST)

lemma weightedGameNat_isWeighted {n : ℕ} (q : ℕ) (w : Fin n → ℕ)
    (hq : 0 < q) (hle : q ≤ ∑ i : Fin n, w i) :
    (weightedGameNat q w hq hle).IsWeighted := by
  refine ⟨(q : ℝ), fun i => (w i : ℝ), Nat.cast_pos.mpr hq, fun i => Nat.cast_nonneg _, ?_⟩
  intro S
  change q ≤ ∑ i ∈ S, w i ↔ (q : ℝ) ≤ ∑ i ∈ S, (w i : ℝ)
  rw [← Nat.cast_sum, Nat.cast_le]

lemma weightedGameNat_omissible_iff {n : ℕ} (q : ℕ) (w : Fin n → ℕ)
    (hq : 0 < q) (hle : q ≤ ∑ i : Fin n, w i) (C : Finset (Fin n)) :
    (weightedGameNat q w hq hle).omissible C ↔ ∑ i ∈ C, w i ≤ (∑ i : Fin n, w i) - q := by
  change q ≤ ∑ i ∈ Cᶜ, w i ↔ ∑ i ∈ C, w i ≤ (∑ i : Fin n, w i) - q
  have hsplit : ∑ i ∈ C, w i + ∑ i ∈ Cᶜ, w i = ∑ i : Fin n, w i :=
    Finset.sum_add_sum_compl C w
  omega

lemma weightedGameNat_isVetoerFree_iff {n : ℕ} (q : ℕ) (w : Fin n → ℕ)
    (hq : 0 < q) (hle : q ≤ ∑ i : Fin n, w i) :
    (weightedGameNat q w hq hle).IsVetoerFree ↔ ∀ i : Fin n, w i ≤ (∑ j : Fin n, w j) - q := by
  rw [SimpleGame.isVetoerFree_iff_omissible_singleton]
  simp [weightedGameNat_omissible_iff]

/-- Integer threshold function `r(t) = min {r : ℕ | t ≤ 2^r + r}`. -/
noncomputable def nakThreshold (t : ℕ) : ℕ :=
  Nat.find (⟨t, Nat.le_add_left t (2 ^ t)⟩ : ∃ r : ℕ, t ≤ 2 ^ r + r)

lemma le_two_pow_add_nakThreshold (t : ℕ) :
    t ≤ 2 ^ nakThreshold t + nakThreshold t :=
  Nat.find_spec (⟨t, Nat.le_add_left t (2 ^ t)⟩ : ∃ r : ℕ, t ≤ 2 ^ r + r)

lemma nakThreshold_le_of_le {t r : ℕ} (h : t ≤ 2 ^ r + r) :
    nakThreshold t ≤ r :=
  Nat.find_min' _ h

lemma lt_of_lt_nakThreshold {t r : ℕ} (h : r < nakThreshold t) :
    2 ^ r + r < t :=
  lt_of_not_ge (Nat.find_min (⟨t, Nat.le_add_left t (2 ^ t)⟩ : ∃ r : ℕ, t ≤ 2 ^ r + r) h)

lemma nakThreshold_eq_of_bounds {t r : ℕ} (hhi : t ≤ 2 ^ r + r)
    (hlo : ∀ k < r, 2 ^ k + k < t) : nakThreshold t = r := by
  apply le_antisymm (nakThreshold_le_of_le hhi)
  by_contra hlt
  push Not at hlt
  have h1 := hlo (nakThreshold t) hlt
  have h2 := le_two_pow_add_nakThreshold t
  omega

lemma two_le_nakThreshold {t : ℕ} (ht : 4 ≤ t) : 2 ≤ nakThreshold t := by
  by_contra hlt
  have h1 : nakThreshold t ≤ 1 := by omega
  have h2 : t ≤ 2 ^ nakThreshold t + nakThreshold t := le_two_pow_add_nakThreshold t
  have h3 : 2 ^ nakThreshold t ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) h1
  omega

lemma nakThreshold_eq_two_of_five_six {t : ℕ} (h5 : 5 ≤ t) (h6 : t ≤ 6) :
    nakThreshold t = 2 := by
  apply nakThreshold_eq_of_bounds (by omega)
  intro k hk
  have hcases : k = 0 ∨ k = 1 := by omega
  rcases hcases with rfl | rfl <;> omega

lemma nakThreshold_eq_three_of_seven_to_eleven {t : ℕ} (h7 : 7 ≤ t) (h11 : t ≤ 11) :
    nakThreshold t = 3 := by
  apply nakThreshold_eq_of_bounds (by omega)
  intro k hk
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hcases with rfl | rfl | rfl <;> omega

lemma nakThreshold_le_self (t : ℕ) : nakThreshold t ≤ t :=
  nakThreshold_le_of_le (Nat.le_add_left t (2 ^ t))

lemma nakThreshold_add_two_lt {t : ℕ} (ht : 5 ≤ t) : nakThreshold t + 2 < t := by
  by_cases h6 : t ≤ 6
  · have hr := nakThreshold_eq_two_of_five_six ht h6
    omega
  · have h7 : 7 ≤ t := by omega
    have hpow : t ≤ 2 ^ (t - 3) + (t - 3) := by
      have aux : ∀ k : ℕ, 4 ≤ k → 3 ≤ 2 ^ k := by
        intro k hk
        calc 3 ≤ 2 ^ 4 := by decide
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      have := aux (t - 3) (by omega)
      omega
    have hle := nakThreshold_le_of_le hpow
    omega

/-- Exact `k`-th Dedekind number `D(k)`: number of downward-closed families in `2^(Fin k)`. -/
noncomputable def dedekindNum (k : ℕ) : ℕ :=
  by classical exact
    (Finset.univ.filter fun F : Finset (Finset (Fin k)) =>
      ∀ ⦃A B : Finset (Fin k)⦄, B ⊆ A → A ∈ F → B ∈ F).card

/-- Downward-closed families (lower sets) of subsets of a finite ground set `U`. -/
def IsLowerSet {α : Type*} (F : Finset (Finset α)) : Prop :=
  ∀ ⦃A B : Finset α⦄, B ⊆ A → A ∈ F → B ∈ F

/-- The finset of all downward-closed families of subsets of `U`. -/
noncomputable def lowerSetsFinset {α : Type*} (U : Finset α) : Finset (Finset (Finset α)) :=
  by classical exact U.powerset.powerset.filter IsLowerSet

lemma mem_lowerSetsFinset {α : Type*} (U : Finset α) (F : Finset (Finset α)) :
    F ∈ lowerSetsFinset U ↔ (∀ A ∈ F, A ⊆ U) ∧ IsLowerSet F := by
  classical
  simp [lowerSetsFinset, Finset.mem_powerset, Finset.subset_iff]

lemma card_lowerSetsFinset {α : Type*} [DecidableEq α] (U : Finset α) :
    (lowerSetsFinset U).card = dedekindNum U.card := by
  classical
  let e : Fin U.card ≃ {x : α // x ∈ U} := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let mapSet : Finset (Fin U.card) ↪ Finset α :=
    ⟨fun S => S.map (e.toEmbedding.trans (Function.Embedding.subtype _)), by
      intro S T hST
      ext i
      have h1 := Finset.ext_iff.mp hST (e i).1
      simpa using h1⟩
  let mapFam : Finset (Finset (Fin U.card)) → Finset (Finset α) := fun F => F.map mapSet
  let invFam : Finset (Finset α) → Finset (Finset (Fin U.card)) := fun G =>
    Finset.univ.filter fun S => mapSet S ∈ G
  unfold dedekindNum
  symm
  refine Finset.card_nbij' mapFam invFam ?_ ?_ ?_ ?_
  · intro F hF
    rw [Finset.mem_coe, Finset.mem_filter] at hF
    rw [Finset.mem_coe, mem_lowerSetsFinset]
    refine ⟨?_, ?_⟩
    · intro A hA
      rcases Finset.mem_map.mp hA with ⟨S, -, rfl⟩
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨i, -, rfl⟩
      exact (e i).2
    · intro A B hBA hA
      rcases Finset.mem_map.mp hA with ⟨S, hSF, rfl⟩
      let T : Finset (Fin U.card) := Finset.univ.filter fun i => (e i).1 ∈ B
      have hTS : T ⊆ S := by
        intro i hi
        have hmem : (e i).1 ∈ mapSet S := hBA (Finset.mem_filter.mp hi).2
        rcases Finset.mem_map.mp hmem with ⟨j, hjS, hje⟩
        have hji : j = i := e.injective (Subtype.ext hje)
        exact hji ▸ hjS
      have hEq : mapSet T = B := by
        ext x
        constructor
        · intro hx
          rcases Finset.mem_map.mp hx with ⟨i, hiT, rfl⟩
          exact (Finset.mem_filter.mp hiT).2
        · intro hxB
          have hxU : x ∈ U := by
            have hxS := hBA hxB
            rcases Finset.mem_map.mp hxS with ⟨i, -, rfl⟩
            exact (e i).2
          refine Finset.mem_map.mpr ⟨e.symm ⟨x, hxU⟩, ?_, by simp⟩
          simp [T, hxB]
      exact hEq ▸ Finset.mem_map.mpr ⟨T, hF.2 hTS hSF, rfl⟩
  · intro G hG
    rw [Finset.mem_coe, mem_lowerSetsFinset] at hG
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun A B hBA hA => ?_⟩
    simp only [invFam, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
    exact hG.2 (Finset.map_subset_map.mpr hBA) hA
  · intro F _
    ext S
    simp [mapFam, invFam]
  · intro G hG
    rw [Finset.mem_coe, mem_lowerSetsFinset] at hG
    ext A
    simp only [mapFam, invFam, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨S, hSG, rfl⟩; exact hSG
    · intro hAG
      let S : Finset (Fin U.card) := Finset.univ.filter fun i => (e i).1 ∈ A
      have hEq : mapSet S = A := by
        ext x
        constructor
        · intro hx
          rcases Finset.mem_map.mp hx with ⟨i, hiS, rfl⟩
          exact (Finset.mem_filter.mp hiS).2
        · intro hxA
          have hxU : x ∈ U := hG.1 A hAG hxA
          refine Finset.mem_map.mpr ⟨e.symm ⟨x, hxU⟩, ?_, by simp⟩
          simp [S, hxA]
      exact ⟨S, hEq.symm ▸ hAG, hEq⟩

lemma one_le_dedekindNum (k : ℕ) : 1 ≤ dedekindNum k := by
  classical
  unfold dedekindNum
  have hmem : (∅ : Finset (Finset (Fin k))) ∈
      Finset.univ.filter (fun F : Finset (Finset (Fin k)) =>
        ∀ ⦃A B : Finset (Fin k)⦄, B ⊆ A → A ∈ F → B ∈ F) := by
    simp
  exact Finset.card_pos.mpr ⟨∅, hmem⟩

lemma dedekindNum_mono {j k : ℕ} (hjk : j ≤ k) : dedekindNum j ≤ dedekindNum k := by
  classical
  have hEqJ : (Finset.univ.filter fun x : Fin k => x.val < j).card = j := by
    have hbij : (Finset.univ.filter fun x : Fin k => x.val < j) =
        (Finset.univ : Finset (Fin j)).map ⟨Fin.castLE hjk, Fin.castLE_injective hjk⟩ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · intro hx; exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
      · rintro ⟨y, rfl⟩; exact y.isLt
    rw [hbij, Finset.card_map, Finset.card_fin]
  have hsub : lowerSetsFinset (Finset.univ.filter fun x : Fin k => x.val < j) ⊆
      lowerSetsFinset (Finset.univ : Finset (Fin k)) := by
    intro F hF
    rw [mem_lowerSetsFinset] at hF ⊢
    exact ⟨fun A _ => Finset.subset_univ A, hF.2⟩
  calc
    dedekindNum j = (lowerSetsFinset (Finset.univ.filter fun x : Fin k => x.val < j)).card := by
      rw [card_lowerSetsFinset, hEqJ]
    _ ≤ (lowerSetsFinset (Finset.univ : Finset (Fin k))).card := Finset.card_le_card hsub
    _ = dedekindNum k := by rw [card_lowerSetsFinset, Finset.card_fin]

lemma dedekindNum_le_two_pow_two_pow (k : ℕ) : dedekindNum k ≤ 2 ^ (2 ^ k) := by
  classical
  unfold dedekindNum
  calc
    (Finset.univ.filter fun F : Finset (Finset (Fin k)) =>
        ∀ ⦃A B : Finset (Fin k)⦄, B ⊆ A → A ∈ F → B ∈ F).card
      ≤ (Finset.univ : Finset (Finset (Finset (Fin k)))).card := Finset.card_filter_le _ _
    _ = 2 ^ (2 ^ k) := by simp

end FreixasKurzNakamura
