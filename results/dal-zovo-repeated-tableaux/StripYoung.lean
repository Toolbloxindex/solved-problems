/-
Copyright (c) 2026 Tomás Correia
SPDX-License-Identifier: MIT
Toolbloxindex lab (AI-assisted; Codex/GPT and Claude)
-/
import DominantPole
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.DeriveFintype

namespace RepeatedTableaux.Strip
open Finset
variable {r N : ℕ}

structure Cell (r N : ℕ) where
  row : Fin r
  level : Fin (N+1)
deriving DecidableEq, Fintype

/-- Translation of the printed two integer coordinates, with rows starting at zero. -/
def coord (p : Cell r N) : ℤ × ℤ := (p.row.val, (p.level.val : ℤ) - p.row.val)

private theorem coord_injective : Function.Injective (coord (r := r) (N := N)) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ he
  have h := congrArg Prod.fst he
  have h' := congrArg Prod.snd he
  change (i.val : ℤ) = j.val at h
  change (k.val : ℤ) - i.val = l.val - j.val at h'
  have e : i = j := Fin.ext (by omega)
  have f : k = l := Fin.ext (by omega)
  simp [e,f]

instance : PartialOrder (Cell r N) := PartialOrder.lift coord coord_injective

theorem le_iff (p q : Cell r N) : p ≤ q ↔ p.row ≤ q.row ∧
    (p.level.val : ℤ) - p.row.val ≤ q.level.val - q.row.val := by
  change (_ ∧ _) ↔ _
  apply and_congr_left'
  change ((p.row.val : ℤ) ≤ q.row.val) ↔ p.row.val ≤ q.row.val
  exact_mod_cast (Iff.rfl : p.row.val ≤ q.row.val ↔ _)

def frontier (f : Fin r → Fin (N+1)) : Finset (Cell r N) := univ.image fun i => ⟨i,f i⟩

@[simp] theorem mem_frontier (p : Cell r N) (f : Fin r → Fin (N+1)) :
    p ∈ frontier f ↔ p.level = f p.row := by
  cases p with
  | mk i k => simp [frontier, eq_comm]

@[simp] theorem card_frontier (f : Fin r → Fin (N+1)) : (frontier f).card = r := by
  rw [frontier,Finset.card_image_of_injective]
  · simp
  · intro i j h
    exact congrArg Cell.row h

private theorem row_injective {a : Finset (Cell r N)} (ha : Incomparable a) :
    Set.InjOn Cell.row (a : Set (Cell r N)) := by
  rintro ⟨i,k⟩ hx ⟨j,l⟩ hy e
  change i = j at e
  subst j
  rcases lt_trichotomy k l with h | h | h
  · exfalso
    apply ha _ hx _ hy
    apply lt_of_le_of_ne
    · rw [le_iff]
      exact ⟨le_rfl,by dsimp; omega⟩
    · intro he
      exact h.ne (congrArg Cell.level he)
  · simp [h]
  · exfalso
    apply ha _ hy _ hx
    apply lt_of_le_of_ne
    · rw [le_iff]
      exact ⟨le_rfl,by dsimp; omega⟩
    · intro he
      exact h.ne (congrArg Cell.level he)

theorem card_le_rows {a : Finset (Cell r N)} (ha : Incomparable a) : a.card ≤ r := by
  rw [← Finset.card_image_of_injOn (row_injective ha)]
  simpa using (Finset.card_le_univ (a.image Cell.row))

theorem incomparable_frontier (f : Fin r → Fin (N+1)) :
    Incomparable (frontier f) ↔ Antitone f := by
  constructor
  · intro ha
    cases r with
    | zero => intro i; exact Fin.elim0 i
    | succ r =>
      apply Fin.antitone_iff_succ_le.mpr
      intro i
      by_contra! h
      let x : Cell (r+1) N := ⟨i.castSucc,f i.castSucc⟩
      let y : Cell (r+1) N := ⟨i.succ,f i.succ⟩
      apply ha x ((mem_frontier _ _).mpr rfl) y ((mem_frontier _ _).mpr rfl)
      apply lt_of_le_of_ne
      · rw [le_iff]
        change i.castSucc ≤ i.succ ∧ (↑(f i.castSucc).val : ℤ) - i.val ≤
          ↑(f i.succ).val - (↑(i.val+1) : ℤ)
        exact ⟨Fin.castSucc_lt_succ.le,by omega⟩
      · intro he
        have hrow := congrArg Cell.row he
        change i.castSucc = i.succ at hrow
        exact Fin.castSucc_lt_succ.ne hrow
  · intro hf x hx y hy hlt
    have h := (le_iff x y).mp hlt.le
    have hv := hf h.1
    have h1 := (mem_frontier _ _).mp hx
    have h2 := (mem_frontier _ _).mp hy
    have ei : x.row = y.row := Fin.ext (by omega)
    have ek : x.level = y.level := by rw [h1,h2,ei]
    exact hlt.ne (by cases x; cases y; simp_all)

theorem max_antichain_iff (a : Finset (Cell r N)) :
    Incomparable a ∧ a.card = r ↔ ∃ f : Fin r → Fin (N+1), Antitone f ∧ a = frontier f := by
  constructor
  · rintro ⟨ha,hc⟩
    have eq : a.image Cell.row = univ := Finset.eq_univ_of_card _ (by
      rw [Finset.card_image_of_injOn (row_injective ha),hc,Fintype.card_fin])
    have hex (i : Fin r) : ∃ k : Fin (N+1), (⟨i,k⟩ : Cell r N) ∈ a := by
      have hm : i ∈ a.image Cell.row := eq ▸ Finset.mem_univ i
      obtain ⟨⟨j,k⟩,hp,h⟩ := Finset.mem_image.mp hm
      exact ⟨k,by simpa [← h] using hp⟩
    choose f hf using hex
    have he : a = frontier f := by
      apply Finset.eq_of_subset_of_card_le _ (by simp [hc])
      intro p hp
      have e := row_injective ha hp (hf p.row) rfl
      exact (mem_frontier _ _).mpr (congrArg Cell.level e)
    exact ⟨f,(incomparable_frontier f).mp (he ▸ ha),he⟩
  · rintro ⟨f,hf,rfl⟩
    exact ⟨(incomparable_frontier f).mpr hf,card_frontier f⟩

def rowIdeal (f : Fin r → Fin (N+1)) : Finset (Cell r N) := univ.filter (fun p => p.level ≤ f p.row)

@[simp] theorem mem_rowIdeal (p : Cell r N) (f : Fin r → Fin (N+1)) :
    p ∈ rowIdeal f ↔ p.level ≤ f p.row := by simp [rowIdeal]

theorem rowIdeal_lower {f : Fin r → Fin (N+1)} (hf : Antitone f) : IdealWithin univ (rowIdeal f) := by
  refine ⟨Finset.subset_univ _,?_⟩
  intro x hx y _ hy
  have hh := (le_iff _ _).mp hy
  have hk : y.level ≤ x.level := by omega
  exact (mem_rowIdeal _ _).mpr ((hk.trans ((mem_rowIdeal _ _).mp hx)).trans (hf hh.1))

theorem corners_rowIdeal {f : Fin r → Fin (N+1)} (hf : Antitone f) :
    corners (rowIdeal f) = frontier f := by
  classical
  ext p
  have top : (⟨p.row,f p.row⟩ : Cell r N) ∈ rowIdeal f := (mem_rowIdeal _ _).mpr le_rfl
  constructor
  · intro hp
    obtain ⟨hi,hm⟩ := Finset.mem_filter.mp (show p ∈ (rowIdeal f).filter _ from hp)
    apply (mem_frontier _ _).mpr
    have hk := (mem_rowIdeal _ _).mp hi
    by_contra he
    apply hm _ top
    apply lt_of_le_of_ne
    · rw [le_iff]; exact ⟨le_rfl,by dsimp; omega⟩
    · exact fun e => he (congrArg Cell.level e)
  · intro hp
    have hpk := (mem_frontier _ _).mp hp
    apply Finset.mem_filter.mpr
    refine ⟨(mem_rowIdeal _ _).mpr hpk.le,?_⟩
    intro q hq hlt
    have hu := (mem_rowIdeal _ _).mp hq
    have hh := (le_iff _ _).mp hlt.le
    have hv := hf hh.1
    have ei : p.row = q.row := Fin.ext (by omega)
    have ek : p.level = q.level := Fin.ext (by omega)
    exact hlt.ne (by cases p; cases q; simp_all)

theorem rowIdeal_subset_iff (f g : Fin r → Fin (N+1)) :
    rowIdeal f ⊆ rowIdeal g ↔ f ≤ g := by
  refine ⟨fun h i => (mem_rowIdeal (⟨i,f i⟩ : Cell r N) _).mp (h ((mem_rowIdeal _ _).mpr le_rfl)),?_⟩
  intro h x hx
  exact (mem_rowIdeal _ _).mpr (((mem_rowIdeal _ _).mp hx).trans (h x.row))

abbrev Profile (r N : ℕ) := {f : Fin r → Fin (N+1) // Antitone f}

abbrev WideIdeal (r N : ℕ) := {u : Finset (Cell r N) // IdealWithin univ u ∧ (corners u).card = r}

private def profileIdeal (f : Profile r N) : WideIdeal r N :=
  ⟨rowIdeal f.val,rowIdeal_lower f.property,by rw [corners_rowIdeal f.property,card_frontier]⟩

/-- The order on maximum-frontier ideals is exactly the componentwise order on partitions
inside a rectangle with r rows and N columns. -/
noncomputable def rectangularIdealIso (r N : ℕ) : Profile r N ≃o WideIdeal r N := by
  classical
  have hinj : Function.Injective (profileIdeal (r := r) (N := N)) := by
    intro f g h
    have e : rowIdeal f.val = rowIdeal g.val := congrArg Subtype.val h
    exact Subtype.ext (le_antisymm ((rowIdeal_subset_iff _ _).mp e.le)
      ((rowIdeal_subset_iff _ _).mp e.ge))
  have hsurj : Function.Surjective (profileIdeal (r := r) (N := N)) := by
    rintro ⟨u,hu,hw⟩
    have hinc : Incomparable (corners u) := by
      intro x hx y hy
      exact (Finset.mem_filter.mp (show x ∈ u.filter _ from hx)).2 y
        (Finset.mem_filter.mp (show y ∈ u.filter _ from hy)).1
    obtain ⟨f,hf,he⟩ := (max_antichain_iff _).mp ⟨hinc,hw⟩
    obtain ⟨v,_,uniq⟩ := unique_ideal_of_antichain (Finset.subset_univ _) hinc
    have huv := uniq u ⟨hu,rfl⟩
    have hfv := uniq (rowIdeal f) ⟨rowIdeal_lower hf,(corners_rowIdeal hf).trans he.symm⟩
    exact ⟨⟨f,hf⟩,Subtype.ext (hfv.trans huv.symm)⟩
  exact { toEquiv := Equiv.ofBijective _ ⟨hinj,hsurj⟩
          map_rel_iff' := fun {f g} => rowIdeal_subset_iff f.val g.val }

def printedDiagram (r N : ℕ) : Finset (ℤ × ℤ) := (univ : Finset (Cell r N)).image coord

/-- Bind the typed cells to the literal product order on the printed finite diagram. -/
noncomputable def printedCellIso (r N : ℕ) : Cell r N ≃o (printedDiagram r N) := by
  let e (x : Cell r N) : printedDiagram r N := ⟨coord x,mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩
  refine { toEquiv := Equiv.ofBijective e ⟨fun _ _ h => coord_injective (congrArg Subtype.val h),?_⟩
           map_rel_iff' := Iff.rfl }
  rintro ⟨p,hp⟩
  obtain ⟨x,_,hx⟩ := mem_image.mp hp
  exact ⟨x,Subtype.ext hx⟩

end RepeatedTableaux.Strip
#print axioms RepeatedTableaux.Strip.printedCellIso
#print axioms RepeatedTableaux.Strip.rectangularIdealIso
