/-
Copyright (c) 2026 Tomás Correia
SPDX-License-Identifier: MIT
Toolbloxindex lab (AI-assisted; Codex/GPT and Claude)
-/
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.SplitIfs
import Aesop

namespace RepeatedTableaux

open Finset
variable {α : Type*} [Fintype α] [PartialOrder α] [DecidableEq α]

/-- No strict inversion between any two labels, including nonconsecutive ones. -/
def Ordered {n : ℕ} (w : Fin n → α) : Prop :=
  ∀ i j, i < j → ¬ w j < w i

noncomputable def corners (s : Finset α) : Finset α := by
  classical exact s.filter fun x => ∀ y ∈ s, ¬ x < y

def Legal (s : Finset α) {n : ℕ} (w : Fin n → α) : Prop :=
  Set.range w = (s : Set α) ∧ Ordered w

noncomputable def count (s : Finset α) (n : ℕ) : ℕ := by
  classical exact ∑ w : Fin n → α, if Legal s w then 1 else 0

omit [Fintype α] [DecidableEq α] in
theorem ordered_snoc {n : ℕ} (w : Fin n → α) (x : α) :
    Ordered (Fin.snoc w x) ↔ Ordered w ∧ ∀ i, ¬ x < w i := by
  constructor
  · intro h
    exact ⟨fun i j hij => by simpa using h i.castSucc j.castSucc (by simpa using hij),
      fun i => by simpa using h i.castSucc (Fin.last n) (Fin.castSucc_lt_last i)⟩
  · rintro ⟨h, hx⟩ i j
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp_all [Ordered]
    intro hlt
    exact (not_lt_of_ge (Fin.le_last _) hlt).elim

theorem legal_snoc {n : ℕ} (s : Finset α) (w : Fin n → α) (x : α) :
    Legal s (Fin.snoc w x) ↔ x ∈ corners s ∧ (Legal s w ∨ Legal (s.erase x) w) := by
  classical
  simp only [Legal, Fin.range_snoc, ordered_snoc, corners, Finset.mem_filter]
  constructor
  · rintro ⟨he, hw, hx⟩
    have hxmem : x ∈ s := by change x ∈ (s : Set α); rw [← he]; exact Set.mem_insert .. 
    refine ⟨⟨hxmem, ?_⟩, ?_⟩
    · intro y hy
      have : y ∈ insert x (Set.range w) := he.symm ▸ (show y ∈ (s : Set α) from hy)
      rcases this with rfl | ⟨i, rfl⟩
      · exact lt_irrefl _
      · exact hx i
    · by_cases h : x ∈ Set.range w
      · left
        exact ⟨(Set.insert_eq_of_mem h).symm.trans he, hw⟩
      · right
        refine ⟨?_, hw⟩
        ext y
        have hy := Set.ext_iff.mp he y
        change y ∈ Set.range w ↔ y ∈ s.erase x
        change (y = x ∨ y ∈ Set.range w) ↔ y ∈ s at hy
        rw [Finset.mem_erase]
        constructor
        · intro hyw
          exact ⟨fun e => h (e ▸ hyw), hy.mp (Or.inr hyw)⟩
        · rintro ⟨hne, hys⟩
          exact (hy.mpr hys).resolve_left hne
  · rintro ⟨⟨hxs, hmax⟩, (⟨hr, ho⟩ | ⟨hr, ho⟩)⟩
    · exact ⟨by rw [hr, Set.insert_eq_of_mem hxs], ho,
        fun i => hmax _ (show w i ∈ (s : Set α) by rw [← hr]; exact ⟨i,rfl⟩)⟩
    · refine ⟨?_, ho, ?_⟩
      · rw [hr, ← Finset.coe_insert, Finset.insert_erase hxs]
      · intro i
        have : w i ∈ (s.erase x : Finset α) := by change w i ∈ (↑(s.erase x) : Set α); rw [← hr]; exact ⟨i,rfl⟩
        exact hmax _ (Finset.mem_of_mem_erase this)

/-- Orbit-free last-letter recurrence for surjective order-respecting words. -/
theorem count_succ (s : Finset α) (n : ℕ) :
    count s (n+1) = (corners s).card * count s n + ∑ x ∈ corners s, count (s.erase x) n := by
  classical
  unfold count
  rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => α)).sum_comp, Fintype.sum_prod_type]
  change (∑ x : α, ∑ w : Fin n → α, if Legal s (Fin.snoc w x) then 1 else 0) = _
  simp only [legal_snoc]
  have sep (x : α) (hx : x ∈ corners s) (w : Fin n → α) : ¬ (Legal s w ∧ Legal (s.erase x) w) := by
    rintro ⟨h, he⟩
    have hxs : x ∈ s := (Finset.mem_filter.mp (show x ∈ s.filter _ from hx)).1
    have hxr : x ∈ Set.range w := h.1.symm ▸ (show x ∈ (s : Set α) from hxs)
    rw [he.1] at hxr
    simp at hxr
  calc
    _ = ∑ x ∈ corners s, ∑ w : Fin n → α,
          ((if Legal s w then 1 else 0) + (if Legal (s.erase x) w then 1 else 0) : ℕ) := by
        rw [← Finset.sum_subset (Finset.subset_univ (corners s)) (f := fun x => ∑ w : Fin n → α, if x ∈ corners s ∧ (Legal s w ∨ Legal (s.erase x) w) then 1 else 0)]
        · apply Finset.sum_congr rfl
          intro x hx
          apply Finset.sum_congr rfl
          intro w _
          have := sep x hx w
          split_ifs <;> simp_all
        · intro x _ hx
          simp [hx]
    _ = _ := by simp [Finset.sum_add_distrib]

end RepeatedTableaux

#print axioms RepeatedTableaux.count_succ
