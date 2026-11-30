/-
Copyright (c) 2026 Tomás Correia
SPDX-License-Identifier: MIT
Toolbloxindex lab (AI-assisted; Codex/GPT and Claude)
-/
import LastLetter
import Mathlib.Data.List.Permutation
import Mathlib.RingTheory.PowerSeries.Basic

namespace RepeatedTableaux
open Finset PowerSeries

variable {α : Type*} [DecidableEq α] [PartialOrder α]

/-- Linear extensions written backwards, starting with the last discovery. -/
noncomputable def extensions (s : Finset α) : Finset (List α) := by
  classical exact s.toList.permutations.toFinset.filter (List.Pairwise (fun x y => ¬ x < y))

theorem mem_extensions (s : Finset α) (l : List α) :
    l ∈ extensions s ↔ l.Nodup ∧ l.toFinset = s ∧ l.Pairwise (fun x y => ¬ x < y) := by
  classical
  simp only [extensions, mem_filter, List.mem_toFinset, List.mem_permutations]
  constructor
  · rintro ⟨hp, ho⟩
    refine ⟨hp.nodup_iff.mpr s.nodup_toList, ?_, ho⟩
    ext z
    simpa using hp.mem_iff (a := z)
  · rintro ⟨hn, hs, ho⟩
    refine ⟨(List.perm_ext_iff_of_nodup hn s.nodup_toList).mpr ?_, ho⟩
    intro z
    simp [← hs]

variable [Fintype α]

theorem mem_extensions_cons (s : Finset α) (x : α) (l : List α) :
    x :: l ∈ extensions s ↔ x ∈ corners s ∧ l ∈ extensions (s.erase x) := by
  classical
  rw [mem_extensions, mem_extensions]
  simp only [List.nodup_cons, List.toFinset_cons, List.pairwise_cons]
  constructor
  · rintro ⟨⟨hx, hn⟩, rfl, ha, ho⟩
    refine ⟨Finset.mem_filter.mpr ⟨by simp, ?_⟩, hn, ?_, ho⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact lt_irrefl _
      · exact ha y (List.mem_toFinset.mp hy)
    · simp [hx]
  · rintro ⟨hmax, hn, hl, ho⟩
    have hm := Finset.mem_filter.mp (show x ∈ s.filter _ from hmax)
    have hi (y : α) (hy : y ∈ l) : y ∈ s.erase x := hl ▸ List.mem_toFinset.mpr hy
    refine ⟨⟨fun hx => (Finset.mem_erase.mp (hi x hx)).1 rfl, hn⟩, ?_, ?_, ho⟩
    · rw [hl, Finset.insert_erase hm.1]
    · exact fun y hy => hm.2 y (Finset.mem_of_mem_erase (hi y hy))

private theorem extensions_split {s : Finset α} (hs : s.Nonempty) :
    extensions s = (corners s).biUnion (fun x => (extensions (s.erase x)).image (List.cons x)) := by
  classical
  ext l
  cases l with
  | nil => simp [mem_extensions, hs.ne_empty.symm]
  | cons x l => simp [mem_extensions_cons]

private theorem sum_extensions {β : Type*} [AddCommMonoid β] {s : Finset α}
    (hs : s.Nonempty) (f : List α → β) :
    ∑ l ∈ extensions s, f l =
      ∑ x ∈ corners s, ∑ l ∈ extensions (s.erase x), f (x :: l) := by
  classical
  rw [extensions_split hs, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro x _
    exact Finset.sum_image (by intro a _ b _ h; exact (List.cons.inj h).2)
  · intro x _ y _ hxy
    apply Finset.disjoint_left.mpr
    intro l hx hy
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, _, e⟩
    exact hxy (List.cons.inj e).1.symm

/-- One free repeat at each tick can choose any of the available maximal cells. -/
noncomputable def repeatSeries (a : ℕ) : PowerSeries ℚ := mk fun n => (a : ℚ)^n

theorem repeatSeries_inverse (a : ℕ) :
    (1 - X * C (a : ℚ)) * repeatSeries a = 1 := by
  rw [sub_mul, one_mul, mul_assoc]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [repeatSeries, coeff_zero_eq_constantCoeff]
  | succ n => simp only [map_sub, coeff_succ_X_mul, coeff_C_mul, repeatSeries, coeff_mk, coeff_one]
              simp [pow_succ, mul_comm]

/-- Each suffix is a discovery prefix in forward time. Its first label is compulsory. -/
noncomputable def discoveryTerm : List α → PowerSeries ℚ
  | [] => 1
  | x :: l => (X * repeatSeries (corners (x :: l).toFinset).card) * discoveryTerm l

noncomputable def ordinarySeries (s : Finset α) : PowerSeries ℚ := mk fun n => (count s n : ℚ)

private theorem count_zero (s : Finset α) : count s 0 = if s = ∅ then 1 else 0 := by
  classical
  by_cases h : s = ∅
  · simp [count, Legal, Ordered, h]
  · have hset : (∅ : Set α) ≠ ↑s := by
      intro he
      exact h (Finset.coe_injective (he.symm.trans Finset.coe_empty.symm))
    simp [count, Legal, Ordered, h, hset]

private theorem ordinary_empty : ordinarySeries (∅ : Finset α) = 1 := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [ordinarySeries, count_zero, coeff_one]
  | succ n => simp [ordinarySeries, count_succ, corners, coeff_one]

private theorem ordinary_step {s : Finset α} (hs : s.Nonempty) :
    ordinarySeries s =
      X * (C ((corners s).card : ℚ) * ordinarySeries s +
           ∑ x ∈ corners s, ordinarySeries (s.erase x)) := by
  classical
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [ordinarySeries, coeff_zero_eq_constantCoeff, count_zero, hs.ne_empty]
  | succ n => simp only [coeff_succ_X_mul, map_add, coeff_C_mul, map_sum, ordinarySeries, coeff_mk]
              simp [count_succ]

/-- Dal Zovo's ordinary generating function for all onto words with no strict inversion.
The summands range over every reverse linear extension exactly once. -/
theorem ordinarySeries_first_discovery (s : Finset α) :
    ordinarySeries s = ∑ l ∈ extensions s, discoveryTerm l := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · have h : extensions (∅ : Finset α) = {[]} := by
        ext l
        cases l <;> simp [mem_extensions]
      rw [ordinary_empty, h]
      simp [discoveryTerm]
    · let a := (corners s).card
      let T := ∑ x ∈ corners s, ordinarySeries (s.erase x)
      have step : (1 - X * C (a : ℚ)) * ordinarySeries s = X * T := by
        rw [sub_mul, one_mul, mul_assoc, sub_eq_iff_eq_add]
        simpa [a, T, mul_add, add_comm] using ordinary_step hs
      have solve : ordinarySeries s = (X * repeatSeries a) * T := by
        calc
          ordinarySeries s = ((1 - X * C (a : ℚ)) * repeatSeries a) * ordinarySeries s := by
            rw [repeatSeries_inverse, one_mul]
          _ = repeatSeries a * ((1 - X * C (a : ℚ)) * ordinarySeries s) := by ac_rfl
          _ = _ := by rw [step]; ac_rfl
      rw [solve, sum_extensions hs, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      have hxs := (Finset.mem_filter.mp (show x ∈ s.filter _ from hx)).1
      rw [ih (s.erase x) (Finset.erase_ssubset hxs), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l hl
      have he := (mem_extensions _ _ |>.mp hl).2.1
      simp [discoveryTerm, he, Finset.insert_erase hxs, a]

end RepeatedTableaux

#print axioms RepeatedTableaux.ordinarySeries_first_discovery
#print axioms RepeatedTableaux.repeatSeries_inverse
