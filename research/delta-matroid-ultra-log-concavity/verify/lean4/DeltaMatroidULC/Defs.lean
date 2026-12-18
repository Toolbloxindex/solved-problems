module

public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace DeltaMatroidULC

open Finset

/-!
# Finite Matroids, Delta-Matroids, and Multimatroids

This module defines finite matroids (`FinMatroid`), delta-matroids (`DeltaMatroid`), and
Bouchet's multimatroids (`Multimatroid`), proves Lemma 2.1 (every full transversal of a
delta-matroid carries an ordinary matroid rank function), and proves that every delta-matroid
canonically forms a 2-multimatroid satisfying all Bouchet rank axioms.
-/

section FinMatroid

/-- A finite matroid on a finite ground set `α`, specified by its rank function axioms. -/
structure FinMatroid (α : Type*) [Fintype α] [DecidableEq α] where
  rk : Finset α → ℕ
  rk_empty : rk ∅ = 0
  rk_mono : ∀ ⦃S T : Finset α⦄, S ⊆ T → rk S ≤ rk T
  rk_insert_le : ∀ (S : Finset α) (x : α), rk (insert x S) ≤ rk S + 1
  rk_submod : ∀ (S T : Finset α), rk (S ∪ T) + rk (S ∩ T) ≤ rk S + rk T

namespace FinMatroid

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma rk_le_card (M : FinMatroid α) (S : Finset α) : M.rk S ≤ S.card := by
  induction S using Finset.induction_on with
  | empty => simp [M.rk_empty]
  | @insert a s ha ih =>
    calc M.rk (insert a s) ≤ M.rk s + 1 := M.rk_insert_le s a
      _ ≤ s.card + 1 := Nat.add_le_add_right ih 1
      _ = (insert a s).card := (Finset.card_insert_of_notMem ha).symm

/-- A subset is independent iff its rank equals its cardinality. -/
def Indep (M : FinMatroid α) (S : Finset α) : Prop := M.rk S = S.card

instance (M : FinMatroid α) : DecidablePred M.Indep :=
  fun S => inferInstanceAs (Decidable (M.rk S = S.card))

lemma indep_empty (M : FinMatroid α) : M.Indep ∅ := by
  simp [Indep, M.rk_empty]

lemma rk_union_le (M : FinMatroid α) (S T : Finset α) : M.rk (S ∪ T) ≤ M.rk S + T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have h1 : S ∪ insert a t = insert a (S ∪ t) := by ext x; simp
    rw [h1, Finset.card_insert_of_notMem ha]
    exact (M.rk_insert_le (S ∪ t) a).trans (Nat.add_le_add_right ih 1)

lemma rk_le_rk_add_card_sdiff (M : FinMatroid α) {S T : Finset α} (h : S ⊆ T) :
    M.rk T ≤ M.rk S + (T \ S).card := by
  have hU : S ∪ (T \ S) = T := Finset.union_sdiff_of_subset h
  have hle := M.rk_union_le S (T \ S)
  rwa [hU] at hle

lemma indep_subset (M : FinMatroid α) {S T : Finset α} (hT : M.Indep T) (hST : S ⊆ T) :
    M.Indep S := by
  have h1 : M.rk S ≤ S.card := M.rk_le_card S
  have h2 : M.rk T ≤ M.rk S + (T \ S).card := M.rk_le_rk_add_card_sdiff hST
  have h3 : (T \ S).card + S.card = T.card := Finset.card_sdiff_add_card_eq_card hST
  unfold Indep at hT ⊢
  omega

/-- A basis of `M` is an independent set of cardinality equal to `M.rk univ`. -/
def IsBasis (M : FinMatroid α) (B : Finset α) : Prop :=
  M.Indep B ∧ B.card = M.rk Finset.univ

instance (M : FinMatroid α) : DecidablePred M.IsBasis :=
  fun B => inferInstanceAs (Decidable (M.Indep B ∧ B.card = M.rk Finset.univ))

lemma rk_union_eq_of_forall_insert_eq (M : FinMatroid α) {I U : Finset α}
    (hIU : I ⊆ U) (hmax : ∀ x ∈ U \ I, M.rk (insert x I) = M.rk I) :
    M.rk U = M.rk I := by
  have haux : ∀ S : Finset α, S ⊆ U \ I → M.rk (I ∪ S) = M.rk I := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hs : s ⊆ U \ I := (Finset.subset_insert a s).trans hS
      have haU : a ∈ U \ I := hS (Finset.mem_insert_self a s)
      have h1 := ih hs
      have h2 := hmax a haU
      have hsub := M.rk_submod (I ∪ s) (insert a I)
      have hunion : (I ∪ s) ∪ insert a I = I ∪ insert a s := by
        ext x; simp
      have hIsub : I ⊆ (I ∪ s) ∩ insert a I := by
        intro x hx; simp [hx]
      have hmono := M.rk_mono hIsub
      have hmono2 : M.rk I ≤ M.rk (I ∪ insert a s) := M.rk_mono Finset.subset_union_left
      rw [hunion, h1, h2] at hsub
      omega
  have h := haux (U \ I) (Finset.Subset.refl _)
  rwa [Finset.union_sdiff_of_subset hIU] at h

/-- Any independent subset of `U` extends to an independent subset of `U` of size `M.rk U`. -/
lemma exists_indep_subset_card_eq_rk (M : FinMatroid α) {I U : Finset α}
    (hI : M.Indep I) (hIU : I ⊆ U) :
    ∃ J, M.Indep J ∧ I ⊆ J ∧ J ⊆ U ∧ J.card = M.rk U := by
  have hdec : ∀ k, ∀ I : Finset α, M.Indep I → I ⊆ U → (U \ I).card = k →
      ∃ J, M.Indep J ∧ I ⊆ J ∧ J ⊆ U ∧ J.card = M.rk U := by
    intro k
    induction k with
    | zero =>
      intro I hI hIU hcard
      have hEq : I = U := by
        have h0 : U \ I = ∅ := Finset.card_eq_zero.mp hcard
        exact Finset.Subset.antisymm hIU (Finset.sdiff_eq_empty_iff_subset.mp h0)
      subst hEq
      exact ⟨I, hI, Finset.Subset.refl _, Finset.Subset.refl _, hI.symm⟩
    | succ k ih =>
      intro I hI hIU hcard
      by_cases hex : ∃ x ∈ U \ I, M.Indep (insert x I)
      · rcases hex with ⟨x, hx, hIx⟩
        have hxU : x ∈ U := (Finset.mem_sdiff.mp hx).1
        have hxI : x ∉ I := (Finset.mem_sdiff.mp hx).2
        have hIU' : insert x I ⊆ U := Finset.insert_subset_iff.mpr ⟨hxU, hIU⟩
        have hsd : U \ insert x I = (U \ I).erase x := by
          ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]; tauto
        have hcard' : (U \ insert x I).card = k := by
          rw [hsd, Finset.card_erase_of_mem hx, hcard]; simp
        rcases ih (insert x I) hIx hIU' hcard' with ⟨J, hJ, hIJ, hJU, hJc⟩
        exact ⟨J, hJ, (Finset.subset_insert x I).trans hIJ, hJU, hJc⟩
      · push Not at hex
        have hmax : ∀ x ∈ U \ I, M.rk (insert x I) = M.rk I := by
          intro x hx
          have hxI : x ∉ I := (Finset.mem_sdiff.mp hx).2
          have hne : M.rk (insert x I) ≠ (insert x I).card := hex x hx
          have hle := M.rk_insert_le I x
          have hge := M.rk_mono (Finset.subset_insert x I)
          have hc := Finset.card_insert_of_notMem hxI
          unfold Indep at hI
          omega
        have hrk := M.rk_union_eq_of_forall_insert_eq hIU hmax
        exact ⟨I, hI, Finset.Subset.refl _, hIU, by rw [hrk, hI]⟩
  exact hdec (U \ I).card I hI hIU rfl

lemma exists_basis_superset (M : FinMatroid α) {I : Finset α} (hI : M.Indep I) :
    ∃ B, M.IsBasis B ∧ I ⊆ B := by
  rcases M.exists_indep_subset_card_eq_rk hI (Finset.subset_univ I) with ⟨B, hB, hIB, _, hBc⟩
  exact ⟨B, ⟨hB, hBc⟩, hIB⟩

lemma indep_aug (M : FinMatroid α) {I J : Finset α}
    (hI : M.Indep I) (hJ : M.Indep J) (hcard : I.card < J.card) :
    ∃ x ∈ J \ I, M.Indep (insert x I) := by
  by_contra hno
  push Not at hno
  have hmax : ∀ x ∈ (I ∪ J) \ I, M.rk (insert x I) = M.rk I := by
    intro x hx
    have hxJ : x ∈ J \ I := by
      simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
      exact ⟨hx.1.resolve_left hx.2, hx.2⟩
    have hxI : x ∉ I := (Finset.mem_sdiff.mp hxJ).2
    have hne : M.rk (insert x I) ≠ (insert x I).card := hno x hxJ
    have hle := M.rk_insert_le I x
    have hge := M.rk_mono (Finset.subset_insert x I)
    have hc := Finset.card_insert_of_notMem hxI
    unfold Indep at hI
    omega
  have hrk := M.rk_union_eq_of_forall_insert_eq Finset.subset_union_left hmax
  have hJle : M.rk J ≤ M.rk (I ∪ J) := M.rk_mono Finset.subset_union_right
  unfold Indep at hI hJ
  omega

lemma basis_exchange (M : FinMatroid α) {B₁ B₂ : Finset α}
    (hB₁ : M.IsBasis B₁) (hB₂ : M.IsBasis B₂) {x : α} (hx : x ∈ B₁ \ B₂) :
    ∃ y ∈ B₂ \ B₁, M.IsBasis (insert y (B₁.erase x)) := by
  have hx1 : x ∈ B₁ := (Finset.mem_sdiff.mp hx).1
  have hx2 : x ∉ B₂ := (Finset.mem_sdiff.mp hx).2
  have hI : M.Indep (B₁.erase x) := M.indep_subset hB₁.1 (Finset.erase_subset x B₁)
  have hlt : (B₁.erase x).card < B₂.card := by
    have hpos : 0 < B₁.card := Finset.card_pos.mpr ⟨x, hx1⟩
    rw [Finset.card_erase_of_mem hx1, hB₂.2, ← hB₁.2]
    omega
  rcases M.indep_aug hI hB₂.1 hlt with ⟨y, hy, hIy⟩
  have hy2 : y ∈ B₂ := (Finset.mem_sdiff.mp hy).1
  have hy1e : y ∉ B₁.erase x := (Finset.mem_sdiff.mp hy).2
  have hyx : y ≠ x := fun h => hx2 (h ▸ hy2)
  have hy1 : y ∉ B₁ := fun h => hy1e (Finset.mem_erase.mpr ⟨hyx, h⟩)
  refine ⟨y, Finset.mem_sdiff.mpr ⟨hy2, hy1⟩, hIy, ?_⟩
  rw [Finset.card_insert_of_notMem hy1e, Finset.card_erase_add_one hx1, hB₁.2]

/-- Construct a finite matroid from an independence family satisfying the augmentation axiom. -/
def ofIndep (I : Finset α → Prop) [DecidablePred I]
    (h_empty : I ∅)
    (h_sub : ∀ ⦃S T : Finset α⦄, I T → S ⊆ T → I S)
    (h_aug : ∀ ⦃S T : Finset α⦄, I S → I T → S.card < T.card →
      ∃ x ∈ T \ S, I (insert x S)) : FinMatroid α where
  rk S := ((S.powerset.filter I).image Finset.card).max' (by
    refine Finset.Nonempty.image ?_ _
    exact ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset S, h_empty⟩⟩)
  rk_empty := by
    apply le_antisymm
    · apply Finset.max'_le
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨J, hJ, rfl⟩
      have hJ0 : J = ∅ := Finset.subset_empty.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1)
      simp [hJ0]
    · exact Nat.zero_le _
  rk_mono := by
    intro S T hST
    apply Finset.max'_le
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨J, hJ, rfl⟩
    rcases Finset.mem_filter.mp hJ with ⟨hJS, hJI⟩
    apply Finset.le_max'
    exact Finset.mem_image.mpr ⟨J, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hJS).trans hST), hJI⟩, rfl⟩
  rk_insert_le := by
    intro S x
    apply Finset.max'_le
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨J, hJ, rfl⟩
    rcases Finset.mem_filter.mp hJ with ⟨hJS, hJI⟩
    have hJsub : J ⊆ insert x S := Finset.mem_powerset.mp hJS
    have hJe_sub : J.erase x ⊆ S := by
      intro y hy
      rcases Finset.mem_erase.mp hy with ⟨hyx, hyJ⟩
      exact (Finset.mem_insert.mp (hJsub hyJ)).resolve_left hyx
    have hJe_I : I (J.erase x) := h_sub hJI (Finset.erase_subset x J)
    have hle : (J.erase x).card ≤ ((S.powerset.filter I).image Finset.card).max' _ :=
      Finset.le_max' _ _ (Finset.mem_image.mpr ⟨J.erase x,
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hJe_sub, hJe_I⟩, rfl⟩)
    by_cases hxJ : x ∈ J
    · have hc := Finset.card_erase_add_one hxJ
      omega
    · have hc : (J.erase x).card = J.card := by rw [Finset.erase_eq_of_notMem hxJ]
      omega
  rk_submod := by
    intro S T
    -- Pick a maximal independent subset `J_0` of `S ∩ T`, extend it to a maximal independent
    -- subset `J_1` of `S ∪ T`.
    let rkFn : Finset α → ℕ := fun U =>
      ((U.powerset.filter I).image Finset.card).max' (by
        refine Finset.Nonempty.image ?_ _
        exact ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset U, h_empty⟩⟩)
    have hmem_max : ∀ U : Finset α, ∃ J ⊆ U, I J ∧ J.card = rkFn U := by
      intro U
      have hm := Finset.max'_mem ((U.powerset.filter I).image Finset.card) (by
        refine Finset.Nonempty.image ?_ _
        exact ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset U, h_empty⟩⟩)
      rcases Finset.mem_image.mp hm with ⟨J, hJ, hJc⟩
      rcases Finset.mem_filter.mp hJ with ⟨hJU, hJI⟩
      exact ⟨J, Finset.mem_powerset.mp hJU, hJI, hJc⟩
    have hle_rk : ∀ {U J : Finset α}, J ⊆ U → I J → J.card ≤ rkFn U := by
      intro U J hJU hJI
      exact Finset.le_max' _ _ (Finset.mem_image.mpr
        ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hJU, hJI⟩, rfl⟩)
    have hext : ∀ {U J₀ : Finset α}, J₀ ⊆ U → I J₀ →
        ∃ J₁ ⊆ U, I J₁ ∧ J₀ ⊆ J₁ ∧ J₁.card = rkFn U := by
      intro U J₀ hJ₀U hJ₀I
      have hstep : ∀ d, ∀ J ⊆ U, I J → rkFn U - J.card = d →
          ∃ J₁ ⊆ U, I J₁ ∧ J ⊆ J₁ ∧ J₁.card = rkFn U := by
        intro d
        induction d with
        | zero =>
          intro J hJU hJI hd
          have hle := hle_rk hJU hJI
          exact ⟨J, hJU, hJI, Finset.Subset.refl _, by omega⟩
        | succ d ih =>
          intro J hJU hJI hd
          rcases hmem_max U with ⟨K, hKU, hKI, hKc⟩
          have hlt : J.card < K.card := by omega
          rcases h_aug hJI hKI hlt with ⟨x, hx, hJx⟩
          have hxK : x ∈ K := (Finset.mem_sdiff.mp hx).1
          have hxJ : x ∉ J := (Finset.mem_sdiff.mp hx).2
          have hJU' : insert x J ⊆ U := Finset.insert_subset_iff.mpr ⟨hKU hxK, hJU⟩
          have hd' : rkFn U - (insert x J).card = d := by
            rw [Finset.card_insert_of_notMem hxJ]; omega
          rcases ih (insert x J) hJU' hJx hd' with ⟨J₁, hJ₁U, hJ₁I, hJJ₁, hJ₁c⟩
          exact ⟨J₁, hJ₁U, hJ₁I, (Finset.subset_insert x J).trans hJJ₁, hJ₁c⟩
      exact hstep (rkFn U - J₀.card) J₀ hJ₀U hJ₀I rfl
    rcases hmem_max (S ∩ T) with ⟨J₀, hJ₀ST, hJ₀I, hJ₀c⟩
    have hJ₀U : J₀ ⊆ S ∪ T := hJ₀ST.trans (Finset.inter_subset_left.trans Finset.subset_union_left)
    rcases hext hJ₀U hJ₀I with ⟨J₁, hJ₁U, hJ₁I, hJ₀J₁, hJ₁c⟩
    have hS_sub : J₁ ∩ S ⊆ S := Finset.inter_subset_right
    have hT_sub : J₁ ∩ T ⊆ T := Finset.inter_subset_right
    have hS_I : I (J₁ ∩ S) := h_sub hJ₁I Finset.inter_subset_left
    have hT_I : I (J₁ ∩ T) := h_sub hJ₁I Finset.inter_subset_left
    have h1 : (J₁ ∩ S).card ≤ rkFn S := hle_rk hS_sub hS_I
    have h2 : (J₁ ∩ T).card ≤ rkFn T := hle_rk hT_sub hT_I
    have hunion : (J₁ ∩ S) ∪ (J₁ ∩ T) = J₁ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        rcases Finset.mem_union.mp (hJ₁U hx) with hxS | hxT
        · exact Or.inl ⟨hx, hxS⟩
        · exact Or.inr ⟨hx, hxT⟩
    have hinter : J₀ ⊆ (J₁ ∩ S) ∩ (J₁ ∩ T) := by
      intro x hx
      have hx1 : x ∈ J₁ := hJ₀J₁ hx
      rcases Finset.mem_inter.mp (hJ₀ST hx) with ⟨hxS, hxT⟩
      exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hx1, hxS⟩, Finset.mem_inter.mpr ⟨hx1, hxT⟩⟩
    have hcard_ui := Finset.card_union_add_card_inter (J₁ ∩ S) (J₁ ∩ T)
    have hcard_le := Finset.card_le_card hinter
    rw [hunion] at hcard_ui
    change rkFn (S ∪ T) + rkFn (S ∩ T) ≤ rkFn S + rkFn T
    omega

lemma ofIndep_indep_iff (I : Finset α → Prop) [DecidablePred I]
    (h_empty : I ∅)
    (h_sub : ∀ ⦃S T : Finset α⦄, I T → S ⊆ T → I S)
    (h_aug : ∀ ⦃S T : Finset α⦄, I S → I T → S.card < T.card →
      ∃ x ∈ T \ S, I (insert x S))
    (S : Finset α) :
    (ofIndep I h_empty h_sub h_aug).Indep S ↔ I S := by
  constructor
  · intro hS
    have hne : ((S.powerset.filter I).image Finset.card).Nonempty :=
      Finset.Nonempty.image ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset S, h_empty⟩⟩ _
    have hS' : ((S.powerset.filter I).image Finset.card).max' hne = S.card := hS
    have hm := Finset.max'_mem ((S.powerset.filter I).image Finset.card) hne
    rw [hS'] at hm
    rcases Finset.mem_image.mp hm with ⟨J, hJ, hJc⟩
    rcases Finset.mem_filter.mp hJ with ⟨hJS, hJI⟩
    have hEq : J = S := Finset.eq_of_subset_of_card_le (Finset.mem_powerset.mp hJS) (by omega)
    rwa [← hEq]
  · intro hS
    unfold Indep
    apply le_antisymm ((ofIndep I h_empty h_sub h_aug).rk_le_card S)
    exact Finset.le_max' _ _ (Finset.mem_image.mpr
      ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hS⟩, rfl⟩)

/-- Construct a finite matroid from a nonempty basis family satisfying basis exchange. -/
def ofBases (B : Finset (Finset α)) (h_ne : B.Nonempty)
    (h_exch : ∀ B₁ ∈ B, ∀ B₂ ∈ B, ∀ x ∈ B₁ \ B₂,
      ∃ y ∈ B₂ \ B₁, insert y (B₁.erase x) ∈ B) : FinMatroid α := by
  have h_card : ∀ B₁ ∈ B, ∀ B₂ ∈ B, B₁.card = B₂.card := by
    have hle : ∀ d, ∀ B₁ ∈ B, ∀ B₂ ∈ B, (B₁ \ B₂).card = d → B₁.card ≤ B₂.card := by
      intro d
      induction d with
      | zero =>
        intro B₁ _ B₂ _ h0
        have hsub : B₁ ⊆ B₂ := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
        exact Finset.card_le_card hsub
      | succ d ih =>
        intro B₁ hB₁ B₂ hB₂ hd
        have hne : (B₁ \ B₂).Nonempty := Finset.card_pos.mp (by omega)
        rcases hne with ⟨x, hx⟩
        rcases h_exch B₁ hB₁ B₂ hB₂ x hx with ⟨y, hy, hB₁'⟩
        have hx1 : x ∈ B₁ := (Finset.mem_sdiff.mp hx).1
        have hx2 : x ∉ B₂ := (Finset.mem_sdiff.mp hx).2
        have hy2 : y ∈ B₂ := (Finset.mem_sdiff.mp hy).1
        have hy1 : y ∉ B₁ := (Finset.mem_sdiff.mp hy).2
        have hsd : insert y (B₁.erase x) \ B₂ = (B₁ \ B₂).erase x := by
          ext z
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | ⟨hzx, hz1⟩, hz2⟩
            · exact absurd hy2 hz2
            · exact ⟨hzx, hz1, hz2⟩
          · rintro ⟨hzx, hz1, hz2⟩
            exact ⟨Or.inr ⟨hzx, hz1⟩, hz2⟩
        have hd' : (insert y (B₁.erase x) \ B₂).card = d := by
          rw [hsd, Finset.card_erase_of_mem hx, hd]; simp
        have hle' := ih _ hB₁' B₂ hB₂ hd'
        have hy1e : y ∉ B₁.erase x := fun h => hy1 (Finset.mem_erase.mp h).2
        have hc : (insert y (B₁.erase x)).card = B₁.card := by
          rw [Finset.card_insert_of_notMem hy1e, Finset.card_erase_add_one hx1]
        omega
    intro B₁ hB₁ B₂ hB₂
    exact le_antisymm (hle _ B₁ hB₁ B₂ hB₂ rfl) (hle _ B₂ hB₂ B₁ hB₁ rfl)
  let I : Finset α → Prop := fun S => ∃ B' ∈ B, S ⊆ B'
  haveI : DecidablePred I := fun S => inferInstanceAs (Decidable (∃ B' ∈ B, S ⊆ B'))
  refine ofIndep I ?_ ?_ ?_
  · rcases h_ne with ⟨B₀, hB₀⟩
    exact ⟨B₀, hB₀, Finset.empty_subset B₀⟩
  · intro S T ⟨B', hB', hTB'⟩ hST
    exact ⟨B', hB', hST.trans hTB'⟩
  · -- Prove augmentation by minimizing `|B₁ \ B₂|` among bases `B₁ ⊇ S`, `B₂ ⊇ T`.
    intro S T hS hT hlt
    have haux : ∀ d, ∀ B₁ ∈ B, ∀ B₂ ∈ B, S ⊆ B₁ → T ⊆ B₂ → (B₁ \ (B₂ ∪ S)).card = d →
        ∃ x ∈ T \ S, I (insert x S) := by
      intro d
      induction d with
      | zero =>
        intro B₁ hB₁ B₂ hB₂ hSB₁ hTB₂ hd
        have hsub : B₁ ⊆ B₂ ∪ S :=
          Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hd)
        -- Then `B₁ \ S ⊆ B₂ \ S`, and `|B₁| = |B₂|`, `|S| < |T|` forces `∃ x ∈ T \ S`.
        -- Actually if `B₁ \ S ⊆ B₂ \ S` and `B₁ ⊇ S`, `B₁ = S ∪ (B₁ \ S)` so `B₁ \ B₂ ⊆ S`.
        -- Wait: pick `x ∈ T \ S`: if `x ∈ B₁` then `insert x S ⊆ B₁`!
        by_cases h1 : ∃ x ∈ T \ S, x ∈ B₁
        · rcases h1 with ⟨x, hx, hx1⟩
          exact ⟨x, hx, B₁, hB₁, Finset.insert_subset_iff.mpr ⟨hx1, hSB₁⟩⟩
        · -- Then `T \ S` is disjoint from `B₁`, so `B₁ \ B₂` must be nonempty... wait:
          -- `|B₁| = |B₂|`, `B₁ \ B₂ ⊆ S` (since `B₁ ⊆ B₂ ∪ S`), and `T \ S ⊆ B₂ \ B₁`.
          -- In fact `(B₁ \ B₂).card = (B₂ \ B₁).card`!
          -- Better: since `|S| < |T|` and `T ⊆ B₂`, `S.card < T.card` so `(T \ S).card > 0`.
          -- Wait: since `T \ S` is disjoint from `B₁`, `(B₂ \ B₁)` has size `≥ |T \ S|`.
          -- Even simpler: pick any `x ∈ T \ S` (exists since `S.card < T.card`).
          --Wait: if `B₁ ⊆ B₂ ∪ S` and `T \ S` is disjoint from `B₁`:
          -- Then `B₁ ∩ B₂` is disjoint from `T \ S`, and `B₁ \ B₂ ⊆ S \ B₂`,
          -- wait `|B₁ \ B₂| ≤ |S \ B₂| = |S| - |S ∩ B₂| < |T| - |S ∩ B₂| ≤ |T \ S|`?
          -- Not necessarily if `S ∩ T` is smaller than `S ∩ B₂`!
          -- Wait: `(B₁ \ S) ⊆ B₂ \ S` AND `(B₁ \ S)` is disjoint from `T \ S` (since `T \ S` disjoint from `B₁`)!
          -- So `(B₁ \ S) ∪ (T \ S) ⊆ B₂ \ S` (disjoint union!)
          -- Card of LHS: `(|B₁| - |S|) + |T \ S| = |B₂| - |S| + |T \ S|`.
          -- Wait: `|B₂ \ S| = |B₂| - |B₂ ∩ S| ≥ |B₂| - |S|`, NOT `= |B₂| - |S|`!
          -- Oh! Look at `B₁ \ (B₂ ∪ S) = ∅`: that means EVERY element of `B₁ \ S` lies in `B₂`!
          -- And `S \ B₂` has size `|S| - |S ∩ B₂|`, while `T \ S` has size `|T| - |S ∩ T|`.
          -- Check: `|B₁| = |S| + |B₁ \ S|`, and `B₁ \ S` is disjoint from `S ∩ B₂` AND disjoint from `T \ S` AND subset of `B₂`!
          -- Wait: `T` and `B₁ \ S` are subsets of `B₂`!
          -- Are `T` and `B₁ \ S` disjoint?
          -- If `y ∈ T ∩ (B₁ \ S)`, then `y ∈ T \ S` AND `y ∈ B₁`, contradicting `h1`!!
          -- SO `T` AND `B₁ \ S` ARE DISJOINT SUBSETS OF `B₂`!!
          -- THEREFORE `|T| + |B₁ \ S| ≤ |B₂| = |B₁| = |S| + |B₁ \ S|`, SO `|T| ≤ |S|`, CONTRADICTION!!
          push Not at h1
          have hdisj : Disjoint T (B₁ \ S) := by
            rw [Finset.disjoint_left]
            intro x hxT hxB1S
            exact h1 x (Finset.mem_sdiff.mpr ⟨hxT, (Finset.mem_sdiff.mp hxB1S).2⟩)
              (Finset.mem_sdiff.mp hxB1S).1
          have hB1S_sub_B2 : B₁ \ S ⊆ B₂ := by
            intro x hx
            rcases Finset.mem_sdiff.mp hx with ⟨hx1, hxS⟩
            exact (Finset.mem_union.mp (hsub hx1)).resolve_right hxS
          have hunion_sub : T ∪ (B₁ \ S) ⊆ B₂ := Finset.union_subset hTB₂ hB1S_sub_B2
          have hc1 : (T ∪ (B₁ \ S)).card ≤ B₂.card := Finset.card_le_card hunion_sub
          rw [Finset.card_union_of_disjoint hdisj] at hc1
          have hc2 : (B₁ \ S).card + S.card = B₁.card := Finset.card_sdiff_add_card_eq_card hSB₁
          have hc3 : B₁.card = B₂.card := h_card B₁ hB₁ B₂ hB₂
          omega
      | succ d ih =>
        intro B₁ hB₁ B₂ hB₂ hSB₁ hTB₂ hd
        have hne : (B₁ \ (B₂ ∪ S)).Nonempty := Finset.card_pos.mp (by omega)
        rcases hne with ⟨x, hx⟩
        have hx1 : x ∈ B₁ := (Finset.mem_sdiff.mp hx).1
        have hx2S : x ∉ B₂ ∪ S := (Finset.mem_sdiff.mp hx).2
        have hx2 : x ∉ B₂ := fun h => hx2S (Finset.mem_union_left _ h)
        have hxS : x ∉ S := fun h => hx2S (Finset.mem_union_right _ h)
        rcases h_exch B₁ hB₁ B₂ hB₂ x (Finset.mem_sdiff.mpr ⟨hx1, hx2⟩) with ⟨y, hy, hB₁'⟩
        have hy2 : y ∈ B₂ := (Finset.mem_sdiff.mp hy).1
        have hSB₁' : S ⊆ insert y (B₁.erase x) := by
          intro z hz
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hxS (h ▸ hz), hSB₁ hz⟩)
        have hsd : insert y (B₁.erase x) \ (B₂ ∪ S) = (B₁ \ (B₂ ∪ S)).erase x := by
          ext z
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_union]
          constructor
          · rintro ⟨rfl | ⟨hzx, hz1⟩, hz2S⟩
            · exact absurd (Or.inl hy2) hz2S
            · exact ⟨hzx, hz1, hz2S⟩
          · rintro ⟨hzx, hz1, hz2S⟩
            exact ⟨Or.inr ⟨hzx, hz1⟩, hz2S⟩
        have hd' : (insert y (B₁.erase x) \ (B₂ ∪ S)).card = d := by
          rw [hsd, Finset.card_erase_of_mem hx, hd]; simp
        exact ih _ hB₁' B₂ hB₂ hSB₁' hTB₂ hd'
    rcases hS with ⟨B₁, hB₁, hSB₁⟩
    rcases hT with ⟨B₂, hB₂, hTB₂⟩
    exact haux _ B₁ hB₁ B₂ hB₂ hSB₁ hTB₂ rfl

lemma ofBases_isBasis_iff (B : Finset (Finset α)) (h_ne : B.Nonempty)
    (h_exch : ∀ B₁ ∈ B, ∀ B₂ ∈ B, ∀ x ∈ B₁ \ B₂,
      ∃ y ∈ B₂ \ B₁, insert y (B₁.erase x) ∈ B)
    (X : Finset α) :
    (ofBases B h_ne h_exch).IsBasis X ↔ X ∈ B := by
  have h_card : ∀ B₁ ∈ B, ∀ B₂ ∈ B, B₁.card = B₂.card := by
    have hle : ∀ d, ∀ B₁ ∈ B, ∀ B₂ ∈ B, (B₁ \ B₂).card = d → B₁.card ≤ B₂.card := by
      intro d
      induction d with
      | zero =>
        intro B₁ _ B₂ _ h0
        exact Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0))
      | succ d ih =>
        intro B₁ hB₁ B₂ hB₂ hd
        rcases Finset.card_pos.mp (by omega : 0 < (B₁ \ B₂).card) with ⟨x, hx⟩
        rcases h_exch B₁ hB₁ B₂ hB₂ x hx with ⟨y, hy, hB₁'⟩
        have hx1 := (Finset.mem_sdiff.mp hx).1
        have hy2 := (Finset.mem_sdiff.mp hy).1
        have hy1 := (Finset.mem_sdiff.mp hy).2
        have hsd : insert y (B₁.erase x) \ B₂ = (B₁ \ B₂).erase x := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | ⟨h1, h2⟩, h3⟩
            · exact absurd hy2 h3
            · exact ⟨h1, h2, h3⟩
          · rintro ⟨h1, h2, h3⟩; exact ⟨Or.inr ⟨h1, h2⟩, h3⟩
        have hd' : (insert y (B₁.erase x) \ B₂).card = d := by
          rw [hsd, Finset.card_erase_of_mem hx, hd]; simp
        have hle' := ih _ hB₁' B₂ hB₂ hd'
        have hy1e : y ∉ B₁.erase x := fun h => hy1 (Finset.mem_erase.mp h).2
        have hc : (insert y (B₁.erase x)).card = B₁.card := by
          rw [Finset.card_insert_of_notMem hy1e, Finset.card_erase_add_one hx1]
        omega
    intro B₁ hB₁ B₂ hB₂
    exact le_antisymm (hle _ B₁ hB₁ B₂ hB₂ rfl) (hle _ B₂ hB₂ B₁ hB₁ rfl)
  have hB₀_ex := h_ne
  rcases hB₀_ex with ⟨B₀, hB₀⟩
  have hrk_univ : (ofBases B h_ne h_exch).rk Finset.univ = B₀.card := by
    unfold ofBases ofIndep
    dsimp only
    apply le_antisymm
    · apply Finset.max'_le
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨J, hJ, rfl⟩
      rcases (Finset.mem_filter.mp hJ).2 with ⟨B', hB', hJB'⟩
      calc J.card ≤ B'.card := Finset.card_le_card hJB'
        _ = B₀.card := h_card B' hB' B₀ hB₀
    · exact Finset.le_max' _ _ (Finset.mem_image.mpr
        ⟨B₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
          ⟨B₀, hB₀, Finset.Subset.refl _⟩⟩, rfl⟩)
  constructor
  · rintro ⟨hXind, hXcard⟩
    have hXsub : ∃ B' ∈ B, X ⊆ B' := by
      unfold ofBases at hXind
      exact (ofIndep_indep_iff _ _ _ _ X).mp hXind
    rcases hXsub with ⟨B', hB', hXB'⟩
    have hEq : X = B' := Finset.eq_of_subset_of_card_le hXB' (by
      rw [hXcard, hrk_univ, h_card B' hB' B₀ hB₀])
    rwa [hEq]
  · intro hX
    refine ⟨?_, ?_⟩
    · unfold ofBases
      exact (ofIndep_indep_iff _ _ _ _ X).mpr ⟨X, hX, Finset.Subset.refl _⟩
    · rw [hrk_univ, h_card X hX B₀ hB₀]

/-- Edmonds's construction of a matroid from any monotone submodular function `f` with `f ∅ = 0`. -/
def ofSubmodular (f : Finset α → ℕ) (hf0 : f ∅ = 0)
    (hf_mono : ∀ ⦃S T : Finset α⦄, S ⊆ T → f S ≤ f T)
    (hf_submod : ∀ S T : Finset α, f (S ∪ T) + f (S ∩ T) ≤ f S + f T) : FinMatroid α where
  rk S := (S.powerset.image (fun T => f T + (S \ T).card)).min' (by
    refine Finset.Nonempty.image ?_ _
    exact ⟨∅, Finset.empty_mem_powerset S⟩)
  rk_empty := by
    apply le_antisymm
    · refine (Finset.min'_le ((∅ : Finset α).powerset.image (fun T => f T + ((∅ : Finset α) \ T).card))
        (f ∅ + ((∅ : Finset α) \ ∅).card)
        (Finset.mem_image.mpr ⟨∅, Finset.empty_mem_powerset _, rfl⟩)).trans ?_
      simp [hf0]
    · exact Nat.zero_le _
  rk_mono := by
    intro S U hSU
    apply Finset.le_min'
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨T, hTU, rfl⟩
    have hTU' : T ⊆ U := Finset.mem_powerset.mp hTU
    have hTS : T ∩ S ⊆ S := Finset.inter_subset_right
    have hmin := Finset.min'_le (S.powerset.image (fun W => f W + (S \ W).card))
      (f (T ∩ S) + (S \ (T ∩ S)).card)
      (Finset.mem_image.mpr ⟨T ∩ S, Finset.mem_powerset.mpr hTS, rfl⟩)
    have hf1 : f (T ∩ S) ≤ f T := hf_mono Finset.inter_subset_left
    have hsd : S \ (T ∩ S) ⊆ U \ T := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxTS⟩
      exact Finset.mem_sdiff.mpr ⟨hSU hxS, fun hxT => hxTS (Finset.mem_inter.mpr ⟨hxT, hxS⟩)⟩
    have hc1 : (S \ (T ∩ S)).card ≤ (U \ T).card := Finset.card_le_card hsd
    omega
  rk_insert_le := by
    intro S x
    have hm := Finset.min'_mem (S.powerset.image (fun T => f T + (S \ T).card))
      (Finset.Nonempty.image ⟨∅, Finset.empty_mem_powerset S⟩ _)
    rcases Finset.mem_image.mp hm with ⟨T, hTS, hTeq⟩
    have hTS' : T ⊆ S := Finset.mem_powerset.mp hTS
    have hmin := Finset.min'_le ((insert x S).powerset.image (fun W => f W + (insert x S \ W).card))
      (f T + (insert x S \ T).card)
      (Finset.mem_image.mpr ⟨T, Finset.mem_powerset.mpr (hTS'.trans (Finset.subset_insert x S)), rfl⟩)
    have hsd : insert x S \ T ⊆ insert x (S \ T) := by
      intro y hy
      rcases Finset.mem_sdiff.mp hy with ⟨hyS, hyT⟩
      rcases Finset.mem_insert.mp hyS with rfl | hyS'
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hyS', hyT⟩)
    have hc : (insert x S \ T).card ≤ (S \ T).card + 1 :=
      (Finset.card_le_card hsd).trans (Finset.card_insert_le x (S \ T))
    omega
  rk_submod := by
    intro A B
    have hmA := Finset.min'_mem (A.powerset.image (fun T => f T + (A \ T).card))
      (Finset.Nonempty.image ⟨∅, Finset.empty_mem_powerset A⟩ _)
    rcases Finset.mem_image.mp hmA with ⟨T₁, hT₁A, hT₁eq⟩
    have hmB := Finset.min'_mem (B.powerset.image (fun T => f T + (B \ T).card))
      (Finset.Nonempty.image ⟨∅, Finset.empty_mem_powerset B⟩ _)
    rcases Finset.mem_image.mp hmB with ⟨T₂, hT₂B, hT₂eq⟩
    have hT₁ : T₁ ⊆ A := Finset.mem_powerset.mp hT₁A
    have hT₂ : T₂ ⊆ B := Finset.mem_powerset.mp hT₂B
    have hminU := Finset.min'_le
      ((A ∪ B).powerset.image (fun T => f T + ((A ∪ B) \ T).card))
      (f (T₁ ∪ T₂) + ((A ∪ B) \ (T₁ ∪ T₂)).card)
      (Finset.mem_image.mpr ⟨T₁ ∪ T₂, Finset.mem_powerset.mpr (Finset.union_subset_union hT₁ hT₂), rfl⟩)
    have hminI := Finset.min'_le
      ((A ∩ B).powerset.image (fun T => f T + ((A ∩ B) \ T).card))
      (f (T₁ ∩ T₂) + ((A ∩ B) \ (T₁ ∩ T₂)).card)
      (Finset.mem_image.mpr ⟨T₁ ∩ T₂, Finset.mem_powerset.mpr (Finset.inter_subset_inter hT₁ hT₂), rfl⟩)
    -- Cardinality identity: `|(A ∪ B) \ (T₁ ∪ T₂)| + |(A ∩ B) \ (T₁ ∩ T₂)| = |A \ T₁| + |B \ T₂|`
    have hcard_eq : ((A ∪ B) \ (T₁ ∪ T₂)).card + ((A ∩ B) \ (T₁ ∩ T₂)).card =
        (A \ T₁).card + (B \ T₂).card := by
      have hsum : ∀ U : Finset α, U.card = ∑ e : α, if e ∈ U then 1 else 0 := by
        intro U; simp
      rw [hsum, hsum, hsum, hsum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases heT1 : e ∈ T₁ <;> by_cases heT2 : e ∈ T₂
      · simp [heT1, heT2]
      · have heA : e ∈ A := hT₁ heT1
        by_cases heB : e ∈ B <;> simp [heT1, heT2, heA, heB]
      · have heB : e ∈ B := hT₂ heT2
        by_cases heA : e ∈ A <;> simp [heT1, heT2, heA, heB]
      · by_cases heA : e ∈ A <;> by_cases heB : e ∈ B <;> simp [heT1, heT2, heA, heB]
    have hfs := hf_submod T₁ T₂
    omega

lemma ofSubmodular_indep_iff (f : Finset α → ℕ) (hf0 : f ∅ = 0)
    (hf_mono : ∀ ⦃S T : Finset α⦄, S ⊆ T → f S ≤ f T)
    (hf_submod : ∀ S T : Finset α, f (S ∪ T) + f (S ∩ T) ≤ f S + f T)
    (S : Finset α) :
    (ofSubmodular f hf0 hf_mono hf_submod).Indep S ↔ ∀ T ⊆ S, T.card ≤ f T := by
  unfold Indep ofSubmodular
  dsimp only
  constructor
  · intro hS T hTS
    have hle := Finset.min'_le (S.powerset.image (fun W => f W + (S \ W).card))
      (f T + (S \ T).card) (Finset.mem_image.mpr ⟨T, Finset.mem_powerset.mpr hTS, rfl⟩)
    have hc := Finset.card_sdiff_add_card_eq_card hTS
    omega
  · intro h
    apply le_antisymm
    · exact Finset.min'_le _ (f ∅ + (S \ ∅).card)
        (Finset.mem_image.mpr ⟨∅, Finset.empty_mem_powerset S, rfl⟩) |>.trans (by simp [hf0])
    · apply Finset.le_min'
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨T, hTS, rfl⟩
      have hTS' : T ⊆ S := Finset.mem_powerset.mp hTS
      have hT := h T hTS'
      have hc := Finset.card_sdiff_add_card_eq_card hTS'
      omega

/-- The dual matroid `M*` with rank function `r*(B) = |B| + r(E \ B) - r(E)`. -/
def dual (M : FinMatroid α) : FinMatroid α where
  rk B := B.card + M.rk (Finset.univ \ B) - M.rk Finset.univ
  rk_empty := by simp
  rk_mono := by
    intro S T hST
    have hsub : Finset.univ \ T ⊆ Finset.univ \ S := Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hST
    have hrk := M.rk_le_rk_add_card_sdiff hsub
    have hsd : (Finset.univ \ S) \ (Finset.univ \ T) = T \ S := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]; tauto
    rw [hsd] at hrk
    have hc := Finset.card_sdiff_add_card_eq_card hST
    omega
  rk_insert_le := by
    intro S x
    have hsub : Finset.univ \ insert x S ⊆ Finset.univ \ S :=
      Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Finset.subset_insert x S)
    have hmono := M.rk_mono hsub
    have hc := Finset.card_insert_le x S
    have hge : M.rk Finset.univ ≤ S.card + M.rk (Finset.univ \ S) := by
      have h := M.rk_union_le (Finset.univ \ S) S
      rw [Finset.sdiff_union_of_subset (Finset.subset_univ S)] at h
      omega
    omega
  rk_submod := by
    intro S T
    have hge : ∀ U : Finset α, M.rk Finset.univ ≤ U.card + M.rk (Finset.univ \ U) := by
      intro U
      have h := M.rk_union_le (Finset.univ \ U) U
      rw [Finset.sdiff_union_of_subset (Finset.subset_univ U)] at h
      omega
    have h1 := hge (S ∪ T)
    have h2 := hge (S ∩ T)
    have h3 := hge S
    have h4 := hge T
    have hcu := Finset.card_union_add_card_inter S T
    have hs1 : Finset.univ \ (S ∪ T) = (Finset.univ \ S) ∩ (Finset.univ \ T) := by
      ext x; simp [not_or]
    have hs2 : Finset.univ \ (S ∩ T) = (Finset.univ \ S) ∪ (Finset.univ \ T) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_inter,
        Finset.mem_union]; tauto
    have hsub := M.rk_submod (Finset.univ \ S) (Finset.univ \ T)
    rw [hs1] at h1 ⊢
    rw [hs2] at h2 ⊢
    omega

lemma dual_rk_add (M : FinMatroid α) (B : Finset α) :
    M.dual.rk B + M.rk Finset.univ = B.card + M.rk (Finset.univ \ B) := by
  have hge : M.rk Finset.univ ≤ B.card + M.rk (Finset.univ \ B) := by
    have h := M.rk_union_le (Finset.univ \ B) B
    rw [Finset.sdiff_union_of_subset (Finset.subset_univ B)] at h
    omega
  show (B.card + M.rk (Finset.univ \ B) - M.rk Finset.univ) + M.rk Finset.univ =
    B.card + M.rk (Finset.univ \ B)
  omega

/-- Restriction of a finite matroid `M` to a subset `T` (as a matroid on the subtype `{i // i ∈ T}`). -/
def restrict (M : FinMatroid α) (T : Finset α) : FinMatroid {i : α // i ∈ T} where
  rk S := M.rk (S.image Subtype.val)
  rk_empty := by simp [M.rk_empty]
  rk_mono := fun _ _ h => M.rk_mono (Finset.image_subset_image h)
  rk_insert_le := fun S x => by rw [Finset.image_insert]; exact M.rk_insert_le _ _
  rk_submod := fun S₁ S₂ => by
    rw [Finset.image_union, Finset.image_inter _ _ Subtype.val_injective]
    exact M.rk_submod _ _

/-- Parallel equivalence relation on a finite matroid: loops are singleton classes, and
nonloops `i, j` are equivalent iff `rk {i, j} = 1`. -/
def parallelRel (N : FinMatroid α) (i j : α) : Prop :=
  i = j ∨ (N.rk {i} = 1 ∧ N.rk {j} = 1 ∧ N.rk {i, j} = 1)

instance (N : FinMatroid α) : DecidableRel N.parallelRel :=
  fun i j => inferInstanceAs (Decidable (i = j ∨ (N.rk {i} = 1 ∧ N.rk {j} = 1 ∧ N.rk {i, j} = 1)))

lemma parallelRel_equivalence (N : FinMatroid α) : Equivalence N.parallelRel where
  refl _ := Or.inl rfl
  symm := by
    intro i j h
    rcases h with rfl | ⟨hi, hj, hij⟩
    · exact Or.inl rfl
    · right
      refine ⟨hj, hi, ?_⟩
      rwa [Finset.pair_comm]
  trans := by
    intro i j k hij hjk
    rcases hij with rfl | ⟨hi, hj, hij⟩
    · exact hjk
    · rcases hjk with rfl | ⟨_, hk, hjk⟩
      · exact Or.inr ⟨hi, hj, hij⟩
      · right
        refine ⟨hi, hk, ?_⟩
        have hsub := N.rk_submod ({i, j} : Finset α) ({j, k} : Finset α)
        have hjm : ({j} : Finset α) ⊆ ({i, j} : Finset α) ∩ ({j, k} : Finset α) := by
          intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; simp
        have hik : ({i, k} : Finset α) ⊆ ({i, j} : Finset α) ∪ ({j, k} : Finset α) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp
        have h1 := N.rk_mono hjm
        have h2 := N.rk_mono hik
        have h3 : N.rk {i} ≤ N.rk {i, k} := N.rk_mono (by intro x hx; simp_all)
        omega

lemma rk_singleton_add_sub_pair (N : FinMatroid α) {i j : α} (hij : i ≠ j) :
    N.rk {i} + N.rk {j} - N.rk {i, j} = if N.parallelRel i j then 1 else 0 := by
  have hi_le : N.rk {i} ≤ 1 := by simpa using N.rk_le_card ({i} : Finset α)
  have hj_le : N.rk {j} ≤ 1 := by simpa using N.rk_le_card ({j} : Finset α)
  have hij_le : N.rk {i, j} ≤ N.rk {i} + N.rk {j} := by
    have h := N.rk_submod ({i} : Finset α) ({j} : Finset α)
    have hunion : ({i} : Finset α) ∪ {j} = {i, j} := by ext x; simp
    have hinter : ({i} : Finset α) ∩ {j} = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, rfl⟩; exact hij rfl
    rw [hunion, hinter, N.rk_empty] at h
    omega
  have hi_ge : N.rk {i} ≤ N.rk {i, j} := N.rk_mono (by intro x hx; simp_all)
  have hj_ge : N.rk {j} ≤ N.rk {i, j} := N.rk_mono (by intro x hx; simp_all)
  split_ifs with hrel
  · rcases hrel with rfl | ⟨hi, hj, hp⟩
    · exact absurd rfl hij
    · omega
  · unfold parallelRel at hrel
    push Not at hrel
    by_cases hi0 : N.rk {i} = 0
    · omega
    · by_cases hj0 : N.rk {j} = 0
      · omega
      · have hi1 : N.rk {i} = 1 := by omega
        have hj1 : N.rk {j} = 1 := by omega
        have hne1 : N.rk {i, j} ≠ 1 := hrel.2 hi1 hj1
        omega

end FinMatroid

end FinMatroid

/-! ## Signed ground set and Delta-matroids -/

/-- The signed ground set `[n, \bar{n}]` represented as `Fin n × Bool`,
where `(i, true)` is `i` and `(i, false)` is `\bar{i}`. -/
abbrev SignedElem (n : ℕ) := Fin n × Bool

/-- Involution swapping `i` and `\bar{i}` within each skew pair. -/
def SignedElem.flip {n : ℕ} (s : SignedElem n) : SignedElem n := (s.1, !s.2)

@[simp] lemma SignedElem.flip_flip {n : ℕ} (s : SignedElem n) : s.flip.flip = s := by
  cases s; simp [SignedElem.flip]

@[simp] lemma SignedElem.flip_fst {n : ℕ} (s : SignedElem n) : s.flip.1 = s.1 := rfl

lemma SignedElem.flip_ne {n : ℕ} (s : SignedElem n) : s.flip ≠ s := by
  cases s with | mk i b => cases b <;> simp [SignedElem.flip]

lemma SignedElem.flip_injective {n : ℕ} : Function.Injective (@SignedElem.flip n) :=
  Function.LeftInverse.injective SignedElem.flip_flip

/-- Full transversal `\widehat{X} = X ∪ {\bar{i} : i ∉ X}` associated to `X ⊆ Fin n`. -/
def fullTransversal {n : ℕ} (X : Finset (Fin n)) : Finset (SignedElem n) :=
  Finset.univ.image (fun i => (i, decide (i ∈ X)))

lemma mem_fullTransversal {n : ℕ} {X : Finset (Fin n)} {s : SignedElem n} :
    s ∈ fullTransversal X ↔ s.2 = decide (s.1 ∈ X) := by
  unfold fullTransversal
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    cases s
    simp only [Prod.mk.injEq] at hi
    rw [← hi.1, ← hi.2]
  · intro h
    exact ⟨s.1, Prod.ext rfl h.symm⟩

lemma card_fullTransversal {n : ℕ} (X : Finset (Fin n)) : (fullTransversal X).card = n := by
  unfold fullTransversal
  rw [Finset.card_image_of_injective _ (fun i j h => by simpa using congrArg Prod.fst h),
    Finset.card_univ, Fintype.card_fin]

/-- A subset `S ⊆ [n, \bar{n}]` is admissible if it contains at most one element from each pair. -/
def IsAdmissible {n : ℕ} (S : Finset (SignedElem n)) : Prop :=
  ∀ i : Fin n, ¬((i, true) ∈ S ∧ (i, false) ∈ S)

instance {n : ℕ} : DecidablePred (@IsAdmissible n) :=
  fun S => inferInstanceAs (Decidable (∀ i : Fin n, ¬((i, true) ∈ S ∧ (i, false) ∈ S)))

/-- The finset `AdS_n` of all admissible subsets of `[n, \bar{n}]`. -/
def admissibleSets (n : ℕ) : Finset (Finset (SignedElem n)) :=
  Finset.univ.filter IsAdmissible

/-- Coordinate projection `π S ⊆ Fin n` of a subset `S ⊆ [n, \bar{n}]`. -/
def pi {n : ℕ} (S : Finset (SignedElem n)) : Finset (Fin n) := S.image Prod.fst

lemma isAdmissible_iff_inj {n : ℕ} (S : Finset (SignedElem n)) :
    IsAdmissible S ↔ ∀ x ∈ S, ∀ y ∈ S, x.1 = y.1 → x = y := by
  constructor
  · intro h x hx y hy hxy
    rcases x with ⟨i, bx⟩
    rcases y with ⟨j, by_⟩
    dsimp only at hxy
    subst hxy
    cases bx <;> cases by_
    · rfl
    · exact absurd ⟨hy, hx⟩ (h i)
    · exact absurd ⟨hx, hy⟩ (h i)
    · rfl
  · intro h i ⟨ht, hf⟩
    have hEq := h (i, true) ht (i, false) hf rfl
    simp at hEq

lemma isAdmissible_iff_filter_card_le_one {n : ℕ} (S : Finset (SignedElem n)) :
    IsAdmissible S ↔ ∀ i : Fin n, (S.filter (fun s => s.1 = i)).card ≤ 1 := by
  rw [isAdmissible_iff_inj]
  constructor
  · intro h i
    refine Finset.card_le_one.mpr ?_
    intro x hx y hy
    exact h x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
      ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  · intro h x hx y hy hxy
    exact Finset.card_le_one.mp (h x.1) x (Finset.mem_filter.mpr ⟨hx, rfl⟩)
      y (Finset.mem_filter.mpr ⟨hy, hxy.symm⟩)

lemma isAdmissible_fullTransversal {n : ℕ} (X : Finset (Fin n)) :
    IsAdmissible (fullTransversal X) := by
  intro i ⟨ht, hf⟩
  rw [mem_fullTransversal] at ht hf
  simp at ht hf
  exact hf ht

lemma card_pi_of_isAdmissible {n : ℕ} {S : Finset (SignedElem n)} (hS : IsAdmissible S) :
    (pi S).card = S.card := by
  unfold pi
  rw [Finset.card_image_of_injOn]
  intro x hx y hy hxy
  exact (isAdmissible_iff_inj S).mp hS x hx y hy hxy

/-- A delta-matroid `D = (Fin n, F)` defined by Bouchet's exact symmetric exchange axiom (1.1),
where `j = i` is permitted (since `({i, i} : Finset _) = {i}`). -/
structure DeltaMatroid (n : ℕ) where
  feasible : Finset (Finset (Fin n))
  nonempty : feasible.Nonempty
  symm_exchange : ∀ X ∈ feasible, ∀ Y ∈ feasible, ∀ i ∈ symmDiff X Y,
    ∃ j ∈ symmDiff X Y, symmDiff X ({i, j} : Finset (Fin n)) ∈ feasible

namespace DeltaMatroid

variable {n : ℕ}

/-- The intersection-maximum rank function `h(S) = max_{X ∈ F} |S ∩ \widehat{X}|`. -/
def h (D : DeltaMatroid n) (S : Finset (SignedElem n)) : ℕ :=
  (D.feasible.image (fun X => (S ∩ fullTransversal X).card)).max'
    (D.nonempty.image _)

/-- The signed rank function `g_D(S) = 2 h(S) - |S|`. -/
def g (D : DeltaMatroid n) (S : Finset (SignedElem n)) : ℤ :=
  2 * (D.h S : ℤ) - (S.card : ℤ)

/-- The nullity `ν(S) = |S| - h(S)`. -/
def nu (D : DeltaMatroid n) (S : Finset (SignedElem n)) : ℕ :=
  S.card - D.h S

lemma h_le_card (D : DeltaMatroid n) (S : Finset (SignedElem n)) : D.h S ≤ S.card := by
  apply Finset.max'_le
  intro k hk
  rcases Finset.mem_image.mp hk with ⟨X, _, rfl⟩
  exact Finset.card_le_card Finset.inter_subset_left

lemma exists_feasible_h_eq (D : DeltaMatroid n) (S : Finset (SignedElem n)) :
    ∃ X ∈ D.feasible, (S ∩ fullTransversal X).card = D.h S := by
  have hm := Finset.max'_mem _ (D.nonempty.image (fun X => (S ∩ fullTransversal X).card))
  exact Finset.mem_image.mp hm

lemma card_inter_le_h (D : DeltaMatroid n) {X : Finset (Fin n)} (hX : X ∈ D.feasible)
    (S : Finset (SignedElem n)) :
    (S ∩ fullTransversal X).card ≤ D.h S := by
  unfold h
  exact Finset.le_max' (D.feasible.image (fun Y => (S ∩ fullTransversal Y).card)) _
    (Finset.mem_image.mpr ⟨X, hX, rfl⟩)

lemma two_mul_nu_eq (D : DeltaMatroid n) (S : Finset (SignedElem n)) :
    2 * (D.nu S : ℤ) = (S.card : ℤ) - D.g S := by
  have hle := D.h_le_card S
  unfold nu g
  omega

/-- An admissible set `S` is independent in `D` iff `ν(S) = 0`. -/
def IsIndep (D : DeltaMatroid n) (S : Finset (SignedElem n)) : Prop :=
  IsAdmissible S ∧ D.nu S = 0

instance (D : DeltaMatroid n) : DecidablePred D.IsIndep :=
  fun S => inferInstanceAs (Decidable (IsAdmissible S ∧ D.nu S = 0))

lemma isIndep_iff_exists_feasible (D : DeltaMatroid n) (S : Finset (SignedElem n)) :
    D.IsIndep S ↔ ∃ X ∈ D.feasible, S ⊆ fullTransversal X := by
  constructor
  · rintro ⟨_, hnu⟩
    have hle := D.h_le_card S
    have heq : D.h S = S.card := by unfold nu at hnu; omega
    rcases D.exists_feasible_h_eq S with ⟨X, hX, hcard⟩
    rw [heq] at hcard
    have hsub : S ∩ fullTransversal X = S :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    exact ⟨X, hX, Finset.inter_eq_left.mp hsub⟩
  · rintro ⟨X, hX, hsub⟩
    refine ⟨?_, ?_⟩
    · intro i ⟨ht, hf⟩
      exact isAdmissible_fullTransversal X i ⟨hsub ht, hsub hf⟩
    · have hle := D.h_le_card S
      have hge := D.card_inter_le_h hX S
      rw [Finset.inter_eq_left.mpr hsub] at hge
      unfold nu; omega

/-- The trace count `b_A = |{X ∩ A : X ∈ F}|`. -/
def traceCount (D : DeltaMatroid n) (A : Finset (Fin n)) : ℕ :=
  (D.feasible.image (fun X => X ∩ A)).card

lemma traceCount_pos (D : DeltaMatroid n) (A : Finset (Fin n)) : 0 < D.traceCount A :=
  Finset.card_pos.mpr (D.nonempty.image _)

/-- The count `a_k` of independent admissible sets of cardinality `k`. -/
def indepCount (D : DeltaMatroid n) (k : ℕ) : ℕ :=
  ((admissibleSets n).filter (fun S => S.card = k ∧ D.IsIndep S)).card

/-- Bijection between independent admissible sets with `π S = A` and traces `X ∩ A` (`X ∈ F`). -/
lemma card_indep_with_pi_eq_traceCount (D : DeltaMatroid n) (A : Finset (Fin n)) :
    ((admissibleSets n).filter (fun S => pi S = A ∧ D.IsIndep S)).card = D.traceCount A := by
  unfold traceCount
  refine Finset.card_bij (fun S _ => (S.filter (fun s => s.2 = true)).image Prod.fst) ?_ ?_ ?_
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨_, hpi, hind⟩
    rcases (D.isIndep_iff_exists_feasible S).mp hind with ⟨X, hX, hSX⟩
    refine Finset.mem_image.mpr ⟨X, hX, ?_⟩
    ext i
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Prod.exists]
    constructor
    · rintro ⟨hiX, hiA⟩
      rw [← hpi] at hiA
      rcases Finset.mem_image.mp hiA with ⟨⟨j, b⟩, hjbS, rfl⟩
      have hb : b = true := by
        have := mem_fullTransversal.mp (hSX hjbS)
        simpa [hiX] using this
      subst hb
      exact ⟨j, true, ⟨hjbS, rfl⟩, rfl⟩
    · rintro ⟨j, b, ⟨hjbS, rfl⟩, rfl⟩
      have hmem := mem_fullTransversal.mp (hSX hjbS)
      have hjX : j ∈ X := by simpa using hmem
      have hjA : j ∈ A := by
        rw [← hpi]
        exact Finset.mem_image.mpr ⟨(j, true), hjbS, rfl⟩
      exact ⟨hjX, hjA⟩
  · intro S₁ hS₁ S₂ hS₂ heq
    rcases Finset.mem_filter.mp hS₁ with ⟨hA1, hpi1, _⟩
    rcases Finset.mem_filter.mp hS₂ with ⟨hA2, hpi2, _⟩
    have hadm1 : IsAdmissible S₁ := (Finset.mem_filter.mp hA1).2
    have hadm2 : IsAdmissible S₂ := (Finset.mem_filter.mp hA2).2
    have hmem_true : ∀ {S : Finset (SignedElem n)} (i : Fin n),
        i ∈ (S.filter (fun s => s.2 = true)).image Prod.fst ↔ (i, true) ∈ S := by
      intro S i
      simp only [Finset.mem_image, Finset.mem_filter, Prod.exists]
      constructor
      · rintro ⟨j, b, ⟨hjb, rfl⟩, rfl⟩; exact hjb
      · intro h; exact ⟨i, true, ⟨h, rfl⟩, rfl⟩
    ext ⟨i, b⟩
    cases b
    · -- `(i, false) ∈ S₁ ↔ (i, false) ∈ S₂`
      have hiff : ∀ {S : Finset (SignedElem n)}, IsAdmissible S → pi S = A →
          ((i, false) ∈ S ↔ i ∈ A ∧ (i, true) ∉ S) := by
        intro S hadm hpi
        constructor
        · intro hf
          refine ⟨?_, fun ht => hadm i ⟨ht, hf⟩⟩
          rw [← hpi]; exact Finset.mem_image.mpr ⟨(i, false), hf, rfl⟩
        · rintro ⟨hiA, hnt⟩
          rw [← hpi] at hiA
          rcases Finset.mem_image.mp hiA with ⟨⟨j, bj⟩, hjb, rfl⟩
          cases bj
          · exact hjb
          · exact absurd hjb hnt
      rw [hiff hadm1 hpi1, hiff hadm2 hpi2]
      have h12 : (i, true) ∈ S₁ ↔ (i, true) ∈ S₂ := by
        rw [← hmem_true, ← hmem_true, heq]
      rw [h12]
    · rw [← hmem_true, ← hmem_true, heq]
  · intro T hT
    rcases Finset.mem_image.mp hT with ⟨X, hX, rfl⟩
    let S : Finset (SignedElem n) := A.image (fun i => (i, decide (i ∈ X)))
    have hSsub : S ⊆ fullTransversal X := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
      exact mem_fullTransversal.mpr rfl
    have hSind : D.IsIndep S := (D.isIndep_iff_exists_feasible S).mpr ⟨X, hX, hSsub⟩
    have hSpi : pi S = A := by
      ext i
      simp only [pi, S, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨j, hjA, rfl⟩, rfl⟩; exact hjA
      · intro hiA; exact ⟨(i, decide (i ∈ X)), ⟨i, hiA, rfl⟩, rfl⟩
    refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSind.1⟩,
      hSpi, hSind⟩, ?_⟩
    ext i
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨_, ⟨⟨j, hjA, rfl⟩, htrue⟩, rfl⟩
      have hjX : j ∈ X := by simpa using htrue
      exact ⟨hjX, hjA⟩
    · rintro ⟨hiX, hiA⟩
      exact ⟨(i, decide (i ∈ X)), ⟨⟨i, hiA, rfl⟩, by simp [hiX]⟩, rfl⟩

/-- Equation (1.3): `a_k = ∑_{|A| = k} b_A`. -/
theorem indepCount_eq_sum_traceCount (D : DeltaMatroid n) (k : ℕ) :
    D.indepCount k = ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = k),
      D.traceCount A := by
  unfold indepCount
  have hpart :
      ((admissibleSets n).filter (fun S => S.card = k ∧ D.IsIndep S)).card =
      ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = k),
        ((admissibleSets n).filter (fun S => pi S = A ∧ D.IsIndep S)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext S
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hSadm, hScard, hSind⟩
        refine ⟨pi S, ?_, hSadm, rfl, hSind⟩
        rw [card_pi_of_isAdmissible hSind.1, hScard]
      · rintro ⟨A, hAcard, hSadm, rfl, hSind⟩
        refine ⟨hSadm, ?_, hSind⟩
        rw [← card_pi_of_isAdmissible hSind.1, hAcard]
    · intro A₁ _ A₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro S h1 h2
      have hp1 := (Finset.mem_filter.mp h1).2.1
      have hp2 := (Finset.mem_filter.mp h2).2.1
      exact hne (hp1.symm.trans hp2)
  rw [hpart]
  refine Finset.sum_congr rfl fun A _ => D.card_indep_with_pi_eq_traceCount A

lemma indepCount_zero (D : DeltaMatroid n) : D.indepCount 0 = 1 := by
  rw [D.indepCount_eq_sum_traceCount]
  have hf : Finset.univ.filter (fun A : Finset (Fin n) => A.card = 0) = {∅} := by
    ext A; simp [Finset.card_eq_zero]
  rw [hf, Finset.sum_singleton]
  unfold traceCount
  have himg : D.feasible.image (fun X => X ∩ ∅) = {∅} := by
    ext Y
    simp only [Finset.inter_empty, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨_, _, rfl⟩; rfl
    · rintro rfl; rcases D.nonempty with ⟨X, hX⟩; exact ⟨X, hX, rfl⟩
  rw [himg, Finset.card_singleton]

lemma indepCount_top (D : DeltaMatroid n) : D.indepCount n = D.feasible.card := by
  rw [D.indepCount_eq_sum_traceCount]
  have hf : Finset.univ.filter (fun A : Finset (Fin n) => A.card = n) = {Finset.univ} := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      exact Finset.eq_univ_of_card A (by simpa using h)
    · rintro rfl; simp
  rw [hf, Finset.sum_singleton]
  unfold traceCount
  simp

/-- Twisting a delta-matroid by a subset `T ⊆ Fin n`: `F △ T = {X △ T : X ∈ F}`. -/
def twist (D : DeltaMatroid n) (T : Finset (Fin n)) : DeltaMatroid n where
  feasible := D.feasible.image (fun X => symmDiff X T)
  nonempty := D.nonempty.image _
  symm_exchange := by
    intro X' hX' Y' hY' i hi
    rcases Finset.mem_image.mp hX' with ⟨X, hX, rfl⟩
    rcases Finset.mem_image.mp hY' with ⟨Y, hY, rfl⟩
    have hsd : symmDiff (symmDiff X T) (symmDiff Y T) = symmDiff X Y := by
      ext a
      simp only [Finset.mem_symmDiff]
      tauto
    rw [hsd] at hi ⊢
    rcases D.symm_exchange X hX Y hY i hi with ⟨j, hj, hXnew⟩
    refine ⟨j, hj, Finset.mem_image.mpr ⟨symmDiff X ({i, j} : Finset (Fin n)), hXnew, ?_⟩⟩
    ext a
    simp only [Finset.mem_symmDiff]
    tauto

/-- Direct sum of two delta-matroids on `Fin n₁` and `Fin n₂`, yielding a delta-matroid on
`Fin (n₁ + n₂)`. -/
def directSum {n₁ n₂ : ℕ} (D₁ : DeltaMatroid n₁) (D₂ : DeltaMatroid n₂) :
    DeltaMatroid (n₁ + n₂) where
  feasible := (D₁.feasible ×ˢ D₂.feasible).image (fun p =>
    p.1.map ⟨Fin.castAdd n₂, Fin.castAdd_injective n₁ n₂⟩ ∪
    p.2.map ⟨Fin.natAdd n₁, Fin.natAdd_injective n₂ n₁⟩)
  nonempty := (D₁.nonempty.product D₂.nonempty).image _
  symm_exchange := by
    let f1 : Fin n₁ ↪ Fin (n₁ + n₂) := ⟨Fin.castAdd n₂, Fin.castAdd_injective n₁ n₂⟩
    let f2 : Fin n₂ ↪ Fin (n₁ + n₂) := ⟨Fin.natAdd n₁, Fin.natAdd_injective n₂ n₁⟩
    let join : Finset (Fin n₁) × Finset (Fin n₂) → Finset (Fin (n₁ + n₂)) :=
      fun p => p.1.map f1 ∪ p.2.map f2
    have hdisj : ∀ (a : Fin n₁) (b : Fin n₂), f1 a ≠ f2 b := by
      intro a b h
      have hval := congrArg Fin.val h
      dsimp [f1, f2] at hval
      omega
    have hmem_join_1 : ∀ p (a : Fin n₁), f1 a ∈ join p ↔ a ∈ p.1 := by
      intro p a
      simp only [join, Finset.mem_union, Finset.mem_map]
      constructor
      · rintro (⟨x, hx, hxa⟩ | ⟨y, _, hya⟩)
        · exact f1.injective hxa ▸ hx
        · exact absurd hya.symm (hdisj a y)
      · intro ha; exact Or.inl ⟨a, ha, rfl⟩
    have hmem_join_2 : ∀ p (b : Fin n₂), f2 b ∈ join p ↔ b ∈ p.2 := by
      intro p b
      simp only [join, Finset.mem_union, Finset.mem_map]
      constructor
      · rintro (⟨x, _, hxb⟩ | ⟨y, hy, hyb⟩)
        · exact absurd hxb (hdisj x b)
        · exact f2.injective hyb ▸ hy
      · intro hb; exact Or.inr ⟨b, hb, rfl⟩
    intro X hX Y hY i hi
    rcases Finset.mem_image.mp hX with ⟨⟨X₁, X₂⟩, hX12, rfl⟩
    rcases Finset.mem_image.mp hY with ⟨⟨Y₁, Y₂⟩, hY12, rfl⟩
    rcases Finset.mem_product.mp hX12 with ⟨hX₁, hX₂⟩
    rcases Finset.mem_product.mp hY12 with ⟨hY₁, hY₂⟩
    refine Fin.addCases (m := n₁) (n := n₂) (fun a => ?_) (fun b => ?_) i hi
    · intro ha
      have ha' : a ∈ symmDiff X₁ Y₁ := by
        change f1 a ∈ symmDiff (join (X₁, X₂)) (join (Y₁, Y₂)) at ha
        simp only [Finset.mem_symmDiff, hmem_join_1] at ha ⊢
        exact ha
      rcases D₁.symm_exchange X₁ hX₁ Y₁ hY₁ a ha' with ⟨j₁, hj₁, hX₁'⟩
      refine ⟨f1 j₁, ?_, Finset.mem_image.mpr ⟨(symmDiff X₁ {a, j₁}, X₂),
        Finset.mem_product.mpr ⟨hX₁', hX₂⟩, ?_⟩⟩
      · change f1 j₁ ∈ symmDiff (join (X₁, X₂)) (join (Y₁, Y₂))
        simp only [Finset.mem_symmDiff, hmem_join_1] at hj₁ ⊢
        exact hj₁
      · ext k
        change k ∈ join (symmDiff X₁ {a, j₁}, X₂) ↔ k ∈ symmDiff (join (X₁, X₂)) {f1 a, f1 j₁}
        refine Fin.addCases (m := n₁) (n := n₂) (fun c => ?_) (fun d => ?_) k
        · change f1 c ∈ join (symmDiff X₁ {a, j₁}, X₂) ↔ f1 c ∈ symmDiff (join (X₁, X₂)) {f1 a, f1 j₁}
          simp only [Finset.mem_symmDiff, hmem_join_1, Finset.mem_insert, Finset.mem_singleton,
            f1.injective.eq_iff]
        · change f2 d ∈ join (symmDiff X₁ {a, j₁}, X₂) ↔ f2 d ∈ symmDiff (join (X₁, X₂)) {f1 a, f1 j₁}
          have hne1 : f2 d ≠ f1 a := (hdisj a d).symm
          have hne2 : f2 d ≠ f1 j₁ := (hdisj j₁ d).symm
          simp only [Finset.mem_symmDiff, hmem_join_2, Finset.mem_insert, Finset.mem_singleton,
            hne1, hne2, or_self, not_false_eq_true, and_true, false_and, or_false]
    · intro hb
      have hb' : b ∈ symmDiff X₂ Y₂ := by
        change f2 b ∈ symmDiff (join (X₁, X₂)) (join (Y₁, Y₂)) at hb
        simp only [Finset.mem_symmDiff, hmem_join_2] at hb ⊢
        exact hb
      rcases D₂.symm_exchange X₂ hX₂ Y₂ hY₂ b hb' with ⟨j₂, hj₂, hX₂'⟩
      refine ⟨f2 j₂, ?_, Finset.mem_image.mpr ⟨(X₁, symmDiff X₂ {b, j₂}),
        Finset.mem_product.mpr ⟨hX₁, hX₂'⟩, ?_⟩⟩
      · change f2 j₂ ∈ symmDiff (join (X₁, X₂)) (join (Y₁, Y₂))
        simp only [Finset.mem_symmDiff, hmem_join_2] at hj₂ ⊢
        exact hj₂
      · ext k
        change k ∈ join (X₁, symmDiff X₂ {b, j₂}) ↔ k ∈ symmDiff (join (X₁, X₂)) {f2 b, f2 j₂}
        refine Fin.addCases (m := n₁) (n := n₂) (fun c => ?_) (fun d => ?_) k
        · change f1 c ∈ join (X₁, symmDiff X₂ {b, j₂}) ↔ f1 c ∈ symmDiff (join (X₁, X₂)) {f2 b, f2 j₂}
          have hne1 : f1 c ≠ f2 b := hdisj c b
          have hne2 : f1 c ≠ f2 j₂ := hdisj c j₂
          simp only [Finset.mem_symmDiff, hmem_join_1, Finset.mem_insert, Finset.mem_singleton,
            hne1, hne2, or_self, not_false_eq_true, and_true, false_and, or_false]
        · change f2 d ∈ join (X₁, symmDiff X₂ {b, j₂}) ↔ f2 d ∈ symmDiff (join (X₁, X₂)) {f2 b, f2 j₂}
          simp only [Finset.mem_symmDiff, hmem_join_2, Finset.mem_insert, Finset.mem_singleton,
            f2.injective.eq_iff]

/-- Trace of a delta-matroid on a subset `A`: `{X ∩ A : X ∈ F}` still obeys symmetric exchange. -/
lemma trace_symm_exchange (D : DeltaMatroid n) (A : Finset (Fin n)) :
    let G := D.feasible.image (fun X => X ∩ A)
    ∀ U ∈ G, ∀ V ∈ G, ∀ i ∈ symmDiff U V,
      ∃ j ∈ symmDiff U V, symmDiff U ({i, j} : Finset (Fin n)) ∈ G := by
  intro G U hU V hV i hi
  rcases Finset.mem_image.mp hU with ⟨X, hX, rfl⟩
  rcases Finset.mem_image.mp hV with ⟨Y, hY, rfl⟩
  have hiA : i ∈ A := by
    simp only [Finset.mem_symmDiff, Finset.mem_inter] at hi
    tauto
  have hiXY : i ∈ symmDiff X Y := by
    simp only [Finset.mem_symmDiff, Finset.mem_inter] at hi ⊢
    tauto
  rcases D.symm_exchange X hX Y hY i hiXY with ⟨j, hjXY, hX'⟩
  by_cases hjA : j ∈ A
  · have hjUV : j ∈ symmDiff (X ∩ A) (Y ∩ A) := by
      simp only [Finset.mem_symmDiff, Finset.mem_inter] at hjXY ⊢
      tauto
    refine ⟨j, hjUV, Finset.mem_image.mpr ⟨symmDiff X ({i, j} : Finset (Fin n)), hX', ?_⟩⟩
    ext a
    simp only [Finset.mem_symmDiff, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    by_cases ha : a ∈ A
    · simp [ha]
    · have hai : a ≠ i := fun h => ha (h ▸ hiA)
      have haj : a ≠ j := fun h => ha (h ▸ hjA)
      simp [ha, hai, haj]
  · refine ⟨i, hi, Finset.mem_image.mpr ⟨symmDiff X ({i, j} : Finset (Fin n)), hX', ?_⟩⟩
    ext a
    simp only [Finset.mem_symmDiff, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    by_cases ha : a ∈ A
    · have haj : a ≠ j := fun h => hjA (h ▸ ha)
      simp [ha, haj]
    · have hai : a ≠ i := fun h => ha (h ▸ hiA)
      simp [ha, hai]

/-- In any nonempty family obeying symmetric exchange, every inclusion-maximal member has
maximum cardinality. -/
lemma maximal_has_max_card {G : Finset (Finset (Fin n))} (hne : G.Nonempty)
    (hexch : ∀ X ∈ G, ∀ Y ∈ G, ∀ i ∈ symmDiff X Y,
      ∃ j ∈ symmDiff X Y, symmDiff X ({i, j} : Finset (Fin n)) ∈ G)
    {X : Finset (Fin n)} (hX : X ∈ G)
    (hmax : ∀ Z ∈ G, X ⊆ Z → Z = X) :
    ∀ Y ∈ G, Y.card ≤ X.card := by
  let M : ℕ := (G.image Finset.card).max' (hne.image _)
  let maxSet := G.filter (fun Y => Y.card = M)
  have hmaxSet_ne : maxSet.Nonempty := by
    have hm := Finset.max'_mem (G.image Finset.card) (hne.image _)
    rcases Finset.mem_image.mp hm with ⟨Y, hY, hYc⟩
    exact ⟨Y, Finset.mem_filter.mpr ⟨hY, hYc⟩⟩
  -- Pick `Y ∈ maxSet` minimizing `|symmDiff X Y|`.
  have hmin_mem := Finset.min'_mem (maxSet.image (fun Y => (symmDiff X Y).card))
    (hmaxSet_ne.image _)
  rcases Finset.mem_image.mp hmin_mem with ⟨Y, hYmem, hYmin⟩
  rcases Finset.mem_filter.mp hYmem with ⟨hYG, hYcard⟩
  have hXsubY : X ⊆ Y := by
    by_contra hnot
    rcases Finset.not_subset.mp hnot with ⟨i, hiX, hiY⟩
    have hiXY : i ∈ symmDiff Y X := Finset.mem_symmDiff.mpr (Or.inr ⟨hiX, hiY⟩)
    rcases hexch Y hYG X hX i hiXY with ⟨j, hjYX, hY'G⟩
    -- Maximality of `|Y|` excludes `j = i` and `j ∈ X \ Y`, forcing `j ∈ Y \ X`.
    have hY'le : (symmDiff Y ({i, j} : Finset (Fin n))).card ≤ M :=
      Finset.le_max' _ _ (Finset.mem_image.mpr ⟨_, hY'G, rfl⟩)
    rcases Finset.mem_symmDiff.mp hjYX with ⟨hjY, hjX⟩ | ⟨hjX, hjY⟩
    · -- `j ∈ Y \ X`, so `Y' = insert i (Y.erase j)` has `|Y'| = M` and `|X △ Y'| = |X △ Y| - 2`.
      have hij : i ≠ j := fun h => hiY (h ▸ hjY)
      have hY'eq : symmDiff Y ({i, j} : Finset (Fin n)) = insert i (Y.erase j) := by
        ext a
        simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
        by_cases hai : a = i
        · subst hai; simp [hiY, hij]
        · by_cases haj : a = j
          · subst haj; simp [hjY, hai]
          · simp [hai, haj]
      have hY'card : (symmDiff Y ({i, j} : Finset (Fin n))).card = M := by
        rw [hY'eq, Finset.card_insert_of_notMem (fun h => hiY (Finset.mem_erase.mp h).2),
          Finset.card_erase_add_one hjY, hYcard]
      have hY'mem : symmDiff Y ({i, j} : Finset (Fin n)) ∈ maxSet :=
        Finset.mem_filter.mpr ⟨hY'G, hY'card⟩
      have hsd_sub : symmDiff X (symmDiff Y ({i, j} : Finset (Fin n))) =
          ((symmDiff X Y).erase i).erase j := by
        ext a
        simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
        by_cases hai : a = i
        · subst hai; simp [hiX, hiY, hij]
        · by_cases haj : a = j
          · subst haj; simp [hjX, hjY, hai]
          · simp [hai, haj]
      have hi_in : i ∈ symmDiff X Y := Finset.mem_symmDiff.mpr (Or.inl ⟨hiX, hiY⟩)
      have hj_in : j ∈ (symmDiff X Y).erase i :=
        Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_symmDiff.mpr (Or.inr ⟨hjY, hjX⟩)⟩
      have hlt : (symmDiff X (symmDiff Y ({i, j} : Finset (Fin n)))).card < (symmDiff X Y).card := by
        rw [hsd_sub, Finset.card_erase_of_mem hj_in, Finset.card_erase_of_mem hi_in]
        have hpos : 1 ≤ ((symmDiff X Y).erase i).card := Finset.card_pos.mpr ⟨j, hj_in⟩
        have hpos2 : 1 ≤ (symmDiff X Y).card := Finset.card_pos.mpr ⟨i, hi_in⟩
        omega
      have hle_min := Finset.min'_le (maxSet.image (fun Z => (symmDiff X Z).card))
        (symmDiff X (symmDiff Y ({i, j} : Finset (Fin n)))).card
        (Finset.mem_image.mpr ⟨_, hY'mem, rfl⟩)
      omega
    · -- `j ∈ X \ Y`: adding `{i, j}` strictly increases `|Y|`, contradicting `|Y| = M`.
      have hY'eq : symmDiff Y ({i, j} : Finset (Fin n)) = Y ∪ {i, j} := by
        ext a
        simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        by_cases hai : a = i
        · subst hai; simp [hiY]
        · by_cases haj : a = j
          · subst haj; simp [hjY]
          · simp [hai, haj]
      have hsub : insert i Y ⊆ symmDiff Y ({i, j} : Finset (Fin n)) := by
        rw [hY'eq]
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | haY
        · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
        · exact Finset.mem_union_left _ haY
      have hc : (insert i Y).card ≤ (symmDiff Y ({i, j} : Finset (Fin n))).card :=
        Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hiY] at hc
      omega
  have hXY : Y = X := hmax Y hYG hXsubY
  intro Z hZ
  have hZle : Z.card ≤ M := Finset.le_max' _ _ (Finset.mem_image.mpr ⟨Z, hZ, rfl⟩)
  rw [← hXY, hYcard]
  exact hZle

/-- Downward closure of a delta-matroid forms an ordinary matroid (`σ = all true`). -/
def posMatroid (D : DeltaMatroid n) : FinMatroid (Fin n) :=
  FinMatroid.ofIndep
    (fun I => ∃ X ∈ D.feasible, I ⊆ X)
    (by rcases D.nonempty with ⟨X, hX⟩; exact ⟨X, hX, Finset.empty_subset X⟩)
    (fun _ _ ⟨X, hX, hTX⟩ hST => ⟨X, hX, hST.trans hTX⟩)
    (by
      intro I₁ I₂ ⟨X₁, hX₁, hI₁X₁⟩ ⟨X₂, hX₂, hI₂X₂⟩ hlt
      let A := I₁ ∪ I₂
      let G := D.feasible.image (fun X => X ∩ A)
      have hGne : G.Nonempty := D.nonempty.image _
      have hGexch := D.trace_symm_exchange A
      -- Extend `I₁` to a maximal independent subset `U` of `A` (i.e., maximal element of `G`? No,
      -- if no `x ∈ I₂ \ I₁` keeps `insert x I₁` independent, then `I₁` is inclusion-maximal in `G`!)
      by_contra hno
      push Not at hno
      have hI₁_mem : I₁ ∈ G := by
        refine Finset.mem_image.mpr ⟨X₁, hX₁, ?_⟩
        ext a
        simp only [A, Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨haX₁, ha1 | ha2⟩
          · exact ha1
          · by_contra ha1'
            exact hno a (Finset.mem_sdiff.mpr ⟨ha2, ha1'⟩) X₁ hX₁
              (Finset.insert_subset_iff.mpr ⟨haX₁, hI₁X₁⟩)
        · intro ha1
          exact ⟨hI₁X₁ ha1, Or.inl ha1⟩
      have hI₁_max : ∀ Z ∈ G, I₁ ⊆ Z → Z = I₁ := by
        intro Z hZ hI₁Z
        rcases Finset.mem_image.mp hZ with ⟨X, hX, rfl⟩
        apply Finset.Subset.antisymm _ hI₁Z
        intro a ha
        rcases Finset.mem_inter.mp ha with ⟨haX, haA⟩
        rcases Finset.mem_union.mp haA with ha1 | ha2
        · exact ha1
        · by_contra ha1
          have hI₁X : I₁ ⊆ X := hI₁Z.trans Finset.inter_subset_left
          exact hno a (Finset.mem_sdiff.mpr ⟨ha2, ha1⟩) X hX
            (Finset.insert_subset_iff.mpr ⟨haX, hI₁X⟩)
      have hI₂_sub : I₂ ⊆ X₂ ∩ A := Finset.subset_inter hI₂X₂ Finset.subset_union_right
      have hcard_le : (X₂ ∩ A).card ≤ I₁.card :=
        maximal_has_max_card hGne hGexch hI₁_mem hI₁_max (X₂ ∩ A)
          (Finset.mem_image.mpr ⟨X₂, hX₂, rfl⟩)
      have hI₂_le : I₂.card ≤ (X₂ ∩ A).card := Finset.card_le_card hI₂_sub
      omega)

lemma posMatroid_rk (D : DeltaMatroid n) (A : Finset (Fin n)) :
    (D.posMatroid).rk A = D.h (A.image (fun i => (i, true))) := by
  unfold posMatroid FinMatroid.ofIndep
  dsimp only
  apply le_antisymm
  · apply Finset.max'_le
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨J, hJ, rfl⟩
    rcases Finset.mem_filter.mp hJ with ⟨hJA, ⟨X, hX, hJX⟩⟩
    have hJA' : J ⊆ A := Finset.mem_powerset.mp hJA
    have hsub : J.image (fun i => (i, true)) ⊆
        A.image (fun i => (i, true)) ∩ fullTransversal X := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨i, hiJ, rfl⟩
      refine Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨i, hJA' hiJ, rfl⟩, ?_⟩
      exact mem_fullTransversal.mpr (by simp [hJX hiJ])
    have hc : J.card = (J.image (fun i => (i, true))).card :=
      (Finset.card_image_of_injective J (fun i j h => by simpa using congrArg Prod.fst h)).symm
    rw [hc]
    exact (Finset.card_le_card hsub).trans (D.card_inter_le_h hX _)
  · rcases D.exists_feasible_h_eq (A.image (fun i => (i, true))) with ⟨X, hX, hcard⟩
    rw [← hcard]
    have heq : A.image (fun i => (i, true)) ∩ fullTransversal X =
        (X ∩ A).image (fun i => (i, true)) := by
      ext ⟨i, b⟩
      simp only [Finset.mem_inter, Finset.mem_image, mem_fullTransversal, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨j, hjA, rfl, rfl⟩, hb⟩
        have hjX : j ∈ X := by simpa using hb
        exact ⟨j, ⟨hjX, hjA⟩, rfl, rfl⟩
      · rintro ⟨j, ⟨hjX, hjA⟩, rfl, rfl⟩
        exact ⟨⟨j, hjA, rfl, rfl⟩, by simp [hjX]⟩
    rw [heq, Finset.card_image_of_injective _ (fun i j h => by simpa using congrArg Prod.fst h)]
    exact Finset.le_max' _ _ (Finset.mem_image.mpr
      ⟨X ∩ A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
        ⟨X, hX, Finset.inter_subset_left⟩⟩, rfl⟩)

/-- **Lemma 2.1 (`lem:transversal-matroid`):** For every full transversal `σ : Fin n → Bool`,
`A ↦ h(σ_A)` is the rank function of an ordinary matroid `M_σ` on `Fin n`. -/
def transversalMatroid (D : DeltaMatroid n) (σ : Fin n → Bool) : FinMatroid (Fin n) :=
  (D.twist (Finset.univ.filter (fun i => σ i = false))).posMatroid

theorem transversalMatroid_rk (D : DeltaMatroid n) (σ : Fin n → Bool) (A : Finset (Fin n)) :
    (D.transversalMatroid σ).rk A = D.h (A.image (fun i => (i, σ i))) := by
  let T := Finset.univ.filter (fun i => σ i = false)
  change (D.twist T).posMatroid.rk A = D.h (A.image (fun i => (i, σ i)))
  rw [posMatroid_rk]
  unfold h
  congr 1
  ext k
  simp only [twist, Finset.mem_image]
  constructor
  · rintro ⟨X', ⟨X, hX, rfl⟩, rfl⟩
    refine ⟨X, hX, ?_⟩
    have hcard_eq : (A.image (fun i => (i, σ i)) ∩ fullTransversal X).card =
        (A.image (fun i => (i, true)) ∩ fullTransversal (symmDiff X T)).card := by
      refine Finset.card_bij (fun s _ => (s.1, true)) ?_ ?_ ?_
      · intro s hs
        rcases Finset.mem_inter.mp hs with ⟨hsA, hsX⟩
        rcases Finset.mem_image.mp hsA with ⟨i, hiA, rfl⟩
        rw [mem_fullTransversal] at hsX
        refine Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨i, hiA, rfl⟩, ?_⟩
        rw [mem_fullTransversal]
        dsimp only at hsX ⊢
        by_cases hiX : i ∈ X <;> cases hσ : σ i <;>
          simp [T, Finset.mem_symmDiff, hiX, hσ] at hsX ⊢
      · intro s₁ hs₁ s₂ hs₂ heq
        rcases Finset.mem_image.mp (Finset.mem_inter.mp hs₁).1 with ⟨i₁, _, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_inter.mp hs₂).1 with ⟨i₂, _, rfl⟩
        have h12 : i₁ = i₂ := by simpa using congrArg Prod.fst heq
        subst h12; rfl
      · intro s hs
        rcases Finset.mem_inter.mp hs with ⟨hsA, hsX⟩
        rcases Finset.mem_image.mp hsA with ⟨i, hiA, rfl⟩
        rw [mem_fullTransversal] at hsX
        refine ⟨(i, σ i), Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨i, hiA, rfl⟩, ?_⟩, rfl⟩
        rw [mem_fullTransversal]
        dsimp only at hsX ⊢
        by_cases hiX : i ∈ X <;> cases hσ : σ i <;>
          simp [T, Finset.mem_symmDiff, hiX, hσ] at hsX ⊢
    exact hcard_eq
  · rintro ⟨X, hX, rfl⟩
    refine ⟨symmDiff X T, ⟨X, hX, rfl⟩, ?_⟩
    refine Finset.card_bij (fun s _ => (s.1, σ s.1)) ?_ ?_ ?_
    · intro s hs
      rcases Finset.mem_inter.mp hs with ⟨hsA, hsX⟩
      rcases Finset.mem_image.mp hsA with ⟨i, hiA, rfl⟩
      rw [mem_fullTransversal] at hsX
      refine Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨i, hiA, rfl⟩, ?_⟩
      rw [mem_fullTransversal]
      dsimp only at hsX ⊢
      by_cases hiX : i ∈ X <;> cases hσ : σ i <;>
        simp [T, Finset.mem_symmDiff, hiX, hσ] at hsX ⊢
    · intro s₁ hs₁ s₂ hs₂ heq
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hs₁).1 with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hs₂).1 with ⟨i₂, _, rfl⟩
      have h12 : i₁ = i₂ := by simpa using congrArg Prod.fst heq
      subst h12; rfl
    · intro s hs
      rcases Finset.mem_inter.mp hs with ⟨hsA, hsX⟩
      rcases Finset.mem_image.mp hsA with ⟨i, hiA, rfl⟩
      rw [mem_fullTransversal] at hsX
      refine ⟨(i, true), Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨i, hiA, rfl⟩, ?_⟩, rfl⟩
      rw [mem_fullTransversal]
      dsimp only at hsX ⊢
      by_cases hiX : i ∈ X <;> cases hσ : σ i <;>
        simp [T, Finset.mem_symmDiff, hiX, hσ] at hsX ⊢

end DeltaMatroid

/-! ## Multimatroids (Bouchet 1997) -/

/-- A subset `S ⊆ Ω` is a subtransversal with respect to `classOf : Ω → Fin n` if it meets
each skew class in at most one element. -/
def IsSubtransversal {n : ℕ} {Ω : Type*} (classOf : Ω → Fin n) (S : Finset Ω) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, classOf x = classOf y → x = y

instance {n : ℕ} {Ω : Type*} [DecidableEq Ω] (classOf : Ω → Fin n) :
    DecidablePred (IsSubtransversal classOf) :=
  fun S => inferInstanceAs (Decidable (∀ x ∈ S, ∀ y ∈ S, classOf x = classOf y → x = y))

/-- A multimatroid on a finite ground set `Ω` partitioned into `n` nonempty skew classes
`U_i = classOf⁻¹(i)`, satisfying Bouchet's exact rank axioms (empty, monotonicity, unit
increase, submodularity on subtransversals, and the skew-pair axiom). -/
structure Multimatroid (n : ℕ) (Ω : Type*) [Fintype Ω] [DecidableEq Ω] where
  classOf : Ω → Fin n
  classOf_surj : Function.Surjective classOf
  rk : Finset Ω → ℕ
  rk_empty : rk ∅ = 0
  rk_mono : ∀ ⦃S T : Finset Ω⦄, IsSubtransversal classOf T → S ⊆ T → rk S ≤ rk T
  rk_insert_le : ∀ ⦃S : Finset Ω⦄ ⦃x : Ω⦄,
    IsSubtransversal classOf (insert x S) → rk (insert x S) ≤ rk S + 1
  rk_submod : ∀ ⦃S T : Finset Ω⦄,
    IsSubtransversal classOf (S ∪ T) → rk (S ∪ T) + rk (S ∩ T) ≤ rk S + rk T
  rk_skew_pair : ∀ ⦃S : Finset Ω⦄ ⦃x y : Ω⦄,
    IsSubtransversal classOf S → classOf x = classOf y → x ≠ y →
    (∀ s ∈ S, classOf s ≠ classOf x) →
    2 * rk S + 1 ≤ rk (insert x S) + rk (insert y S)

namespace Multimatroid

variable {n : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

omit [Fintype Ω] [DecidableEq Ω] in
lemma isSubtransversal_subset {classOf : Ω → Fin n} {S T : Finset Ω}
    (hT : IsSubtransversal classOf T) (hST : S ⊆ T) : IsSubtransversal classOf S :=
  fun x hx y hy => hT x (hST hx) y (hST hy)

lemma rk_le_card (M : Multimatroid n Ω) {S : Finset Ω} (hS : IsSubtransversal M.classOf S) :
    M.rk S ≤ S.card := by
  induction S using Finset.induction_on with
  | empty => simp [M.rk_empty]
  | @insert a s ha ih =>
    have hs : IsSubtransversal M.classOf s := isSubtransversal_subset hS (Finset.subset_insert a s)
    calc M.rk (insert a s) ≤ M.rk s + 1 := M.rk_insert_le hS
      _ ≤ s.card + 1 := Nat.add_le_add_right (ih hs) 1
      _ = (insert a s).card := (Finset.card_insert_of_notMem ha).symm

/-- Nullity `ν(S) = |S| - r(S)` on subtransversals. -/
def nu (M : Multimatroid n Ω) (S : Finset Ω) : ℕ := S.card - M.rk S

/-- A subtransversal `S` is independent iff `ν(S) = 0` (i.e. `r(S) = |S|`). -/
def IsIndep (M : Multimatroid n Ω) (S : Finset Ω) : Prop :=
  IsSubtransversal M.classOf S ∧ M.nu S = 0

instance (M : Multimatroid n Ω) : DecidablePred M.IsIndep :=
  fun S => inferInstanceAs (Decidable (IsSubtransversal M.classOf S ∧ M.nu S = 0))

lemma isIndep_iff_rk_eq_card (M : Multimatroid n Ω) {S : Finset Ω}
    (hS : IsSubtransversal M.classOf S) :
    M.IsIndep S ↔ M.rk S = S.card := by
  have hle := M.rk_le_card hS
  unfold IsIndep nu
  constructor
  · intro ⟨_, h0⟩; omega
  · intro h; exact ⟨hS, by omega⟩

/-- The finset of all subtransversals of `M`. -/
def subtransversals (M : Multimatroid n Ω) : Finset (Finset Ω) :=
  Finset.univ.filter (IsSubtransversal M.classOf)

/-- The `i`-th skew class `U_i = {s ∈ Ω : classOf s = i}`. -/
def skewClass (M : Multimatroid n Ω) (i : Fin n) : Finset Ω :=
  Finset.univ.filter (fun s => M.classOf s = i)

lemma skewClass_nonempty (M : Multimatroid n Ω) (i : Fin n) : (M.skewClass i).Nonempty := by
  rcases M.classOf_surj i with ⟨s, hs⟩
  exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩

/-- For any full transversal `σ : Fin n → Ω` (`∀ i, classOf (σ i) = i`), the restriction
`A ↦ r(σ(A))` is an ordinary matroid on `Fin n`. -/
def transversalMatroid (M : Multimatroid n Ω) (σ : Fin n → Ω)
    (hσ : ∀ i : Fin n, M.classOf (σ i) = i) : FinMatroid (Fin n) :=
  have hinj : Function.Injective σ := fun i j h => by
    have := congrArg M.classOf h
    rwa [hσ i, hσ j] at this
  have hsubt : ∀ A : Finset (Fin n), IsSubtransversal M.classOf (A.image σ) := by
    intro A x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    rw [hσ i, hσ j] at hxy
    rw [hxy]
  { rk := fun A => M.rk (A.image σ)
    rk_empty := by simp [M.rk_empty]
    rk_mono := fun _ _ h => M.rk_mono (hsubt _) (Finset.image_subset_image h)
    rk_insert_le := fun S x => by
      have hi : (insert x S).image σ = insert (σ x) (S.image σ) := Finset.image_insert _ _ _
      rw [hi]
      exact M.rk_insert_le (hi ▸ hsubt (insert x S))
    rk_submod := fun S T => by
      have hu : (S ∪ T).image σ = S.image σ ∪ T.image σ := Finset.image_union _ _
      have hi : (S ∩ T).image σ = S.image σ ∩ T.image σ := Finset.image_inter _ _ hinj
      rw [hu, hi]
      exact M.rk_submod (hu ▸ hsubt (S ∪ T)) }

/-- Independent-set count `a_k` for a multimatroid. -/
def indepCount (M : Multimatroid n Ω) (k : ℕ) : ℕ :=
  (M.subtransversals.filter (fun S => S.card = k ∧ M.IsIndep S)).card

end Multimatroid

/-- Canonical embedding of every delta-matroid `D` on `Fin n` as a 2-multimatroid on `SignedElem n`,
satisfying all Bouchet axioms with `rk = D.h` and identical nullity and independent sets. -/
def DeltaMatroid.toMultimatroid {n : ℕ} (D : DeltaMatroid n) :
    Multimatroid n (SignedElem n) where
  classOf := Prod.fst
  classOf_surj := fun i => ⟨(i, true), rfl⟩
  rk := D.h
  rk_empty := by
    apply le_antisymm
    · apply Finset.max'_le
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨X, _, rfl⟩
      simp
    · exact Nat.zero_le _
  rk_mono := by
    intro S T _ hST
    apply Finset.max'_le
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨X, hX, rfl⟩
    exact (Finset.card_le_card (Finset.inter_subset_inter_right hST)).trans (D.card_inter_le_h hX T)
  rk_insert_le := by
    intro S x _
    apply Finset.max'_le
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨X, hX, rfl⟩
    have hsub : insert x S ∩ fullTransversal X ⊆ insert x (S ∩ fullTransversal X) := by
      intro y hy
      rcases Finset.mem_inter.mp hy with ⟨hy1, hy2⟩
      rcases Finset.mem_insert.mp hy1 with rfl | hyS
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hyS, hy2⟩)
    calc (insert x S ∩ fullTransversal X).card
        ≤ (insert x (S ∩ fullTransversal X)).card := Finset.card_le_card hsub
      _ ≤ (S ∩ fullTransversal X).card + 1 := Finset.card_insert_le _ _
      _ ≤ D.h S + 1 := Nat.add_le_add_right (D.card_inter_le_h hX S) 1
  rk_submod := by
    intro S T hST
    -- Extend the subtransversal `S ∪ T` to a full transversal `σ : Fin n → Bool`.
    let σ : Fin n → Bool := fun i => decide ((i, true) ∈ S ∪ T)
    have himg : ∀ U : Finset (SignedElem n), U ⊆ S ∪ T →
        U = (pi U).image (fun i => (i, σ i)) := by
      intro U hU
      ext ⟨i, b⟩
      simp only [pi, Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro h
        refine ⟨i, ⟨(i, b), h, rfl⟩, rfl, ?_⟩
        dsimp only [σ]
        cases b
        · simp only [decide_eq_false_iff_not]
          intro ht
          have hEq := hST (i, true) ht (i, false) (hU h) rfl
          simp at hEq
        · simp [hU h]
      · rintro ⟨j, ⟨⟨k, bk⟩, hkU, rfl⟩, rfl, rfl⟩
        have hEq : bk = σ k := by
          dsimp only [σ]
          cases bk
          · symm
            rw [decide_eq_false_iff_not]
            intro ht
            have := hST (k, true) ht (k, false) (hU hkU) rfl
            simp at this
          · simp [hU hkU]
        rwa [← hEq]
    have hpi_union : pi (S ∪ T) = pi S ∪ pi T := Finset.image_union _ _
    have hpi_inter : pi (S ∩ T) = pi S ∩ pi T := by
      ext i
      simp only [pi, Finset.mem_image, Finset.mem_inter]
      constructor
      · rintro ⟨s, ⟨hsS, hsT⟩, rfl⟩
        exact ⟨⟨s, hsS, rfl⟩, ⟨s, hsT, rfl⟩⟩
      · rintro ⟨⟨s₁, hs₁, rfl⟩, ⟨s₂, hs₂, h12⟩⟩
        have heq := hST s₁ (Finset.mem_union_left _ hs₁) s₂ (Finset.mem_union_right _ hs₂) h12.symm
        subst heq
        exact ⟨s₁, ⟨hs₁, hs₂⟩, rfl⟩
    have hsub := (D.transversalMatroid σ).rk_submod (pi S) (pi T)
    rw [D.transversalMatroid_rk, D.transversalMatroid_rk,
      D.transversalMatroid_rk, D.transversalMatroid_rk] at hsub
    rw [← hpi_union, ← hpi_inter] at hsub
    rw [← himg (S ∪ T) (Finset.Subset.refl _),
      ← himg (S ∩ T) (Finset.inter_subset_left.trans Finset.subset_union_left),
      ← himg S Finset.subset_union_left,
      ← himg T Finset.subset_union_right] at hsub
    exact hsub
  rk_skew_pair := by
    intro S x y _ hxy hne hdisj
    rcases D.exists_feasible_h_eq S with ⟨X, hX, hcard⟩
    rcases x with ⟨i, bx⟩
    rcases y with ⟨j, by_⟩
    dsimp only at hxy hdisj
    subst hxy
    have hbxby : bx ≠ by_ := fun h => hne (Prod.ext rfl h)
    have hnotin_x : (i, bx) ∉ S := fun h => hdisj _ h rfl
    have hnotin_y : (i, by_) ∉ S := fun h => hdisj _ h rfl
    have hmono : ∀ u : SignedElem n, D.h S ≤ D.h (insert u S) := by
      intro u
      calc D.h S = (S ∩ fullTransversal X).card := hcard.symm
        _ ≤ (insert u S ∩ fullTransversal X).card :=
          Finset.card_le_card (Finset.inter_subset_inter_right (Finset.subset_insert u S))
        _ ≤ D.h (insert u S) := D.card_inter_le_h hX _
    have hinc : ∀ u : SignedElem n, u ∉ S → u ∈ fullTransversal X →
        D.h S + 1 ≤ D.h (insert u S) := by
      intro u huS huX
      have heq : insert u S ∩ fullTransversal X = insert u (S ∩ fullTransversal X) := by
        ext v; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
        · rintro ⟨rfl | hvS, hvX⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hvS, hvX⟩
        · rintro (rfl | ⟨hvS, hvX⟩)
          · exact ⟨Or.inl rfl, huX⟩
          · exact ⟨Or.inr hvS, hvX⟩
      calc D.h S + 1 = (S ∩ fullTransversal X).card + 1 := by rw [hcard]
        _ = (insert u (S ∩ fullTransversal X)).card :=
          (Finset.card_insert_of_notMem (fun h => huS (Finset.mem_inter.mp h).1)).symm
        _ = (insert u S ∩ fullTransversal X).card := by rw [heq]
        _ ≤ D.h (insert u S) := D.card_inter_le_h hX _
    by_cases hbx : bx = decide (i ∈ X)
    · have h1 := hinc (i, bx) hnotin_x (mem_fullTransversal.mpr hbx)
      have h2 := hmono (i, by_)
      omega
    · have hby : by_ = decide (i ∈ X) := by
        cases bx <;> cases by_ <;> cases h : decide (i ∈ X) <;> simp_all
      have h1 := hmono (i, bx)
      have h2 := hinc (i, by_) hnotin_y (mem_fullTransversal.mpr hby)
      omega

lemma DeltaMatroid.toMultimatroid_subtransversals {n : ℕ} (D : DeltaMatroid n) :
    D.toMultimatroid.subtransversals = admissibleSets n := by
  ext S
  simp only [Multimatroid.subtransversals, admissibleSets, Finset.mem_filter, Finset.mem_univ,
    true_and]
  exact (isAdmissible_iff_inj S).symm

lemma DeltaMatroid.toMultimatroid_isIndep {n : ℕ} (D : DeltaMatroid n) (S : Finset (SignedElem n)) :
    D.toMultimatroid.IsIndep S ↔ D.IsIndep S := by
  unfold Multimatroid.IsIndep DeltaMatroid.IsIndep Multimatroid.nu DeltaMatroid.nu
  change (IsSubtransversal Prod.fst S ∧ S.card - D.h S = 0) ↔ (IsAdmissible S ∧ S.card - D.h S = 0)
  rw [isAdmissible_iff_inj]
  rfl

lemma DeltaMatroid.toMultimatroid_indepCount {n : ℕ} (D : DeltaMatroid n) (k : ℕ) :
    D.toMultimatroid.indepCount k = D.indepCount k := by
  unfold Multimatroid.indepCount DeltaMatroid.indepCount
  rw [D.toMultimatroid_subtransversals]
  congr 1
  ext S
  simp [D.toMultimatroid_isIndep]

end DeltaMatroidULC

end
