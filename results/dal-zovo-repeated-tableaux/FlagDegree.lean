/-
Copyright (c) 2026 Tomás Correia
SPDX-License-Identifier: MIT
Toolbloxindex lab (AI-assisted; Codex/GPT and Claude)
-/
import IdealFlags
import TopPole

namespace RepeatedTableaux
open Finset
variable {α : Type*} [DecidableEq α] [PartialOrder α] [Fintype α]

/-- Discovery prefixes with exactly the specified number of maximal elements, largest first. -/
noncomputable def wideFlag (w : ℕ) : List α → List (Finset α)
  | [] => []
  | x :: l => if (corners (x :: l).toFinset).card = w then
      (x :: l).toFinset :: wideFlag w l else wideFlag w l

private theorem wide_length (w : ℕ) (l : List α) :
    (wideFlag w l).length = (cornerRates l).count w := by
  induction l with
  | nil => simp [wideFlag, cornerRates]
  | cons x l ih =>
    by_cases h : (corners (insert x l.toFinset)).card = w <;> simp [wideFlag, cornerRates, h, ih]

private theorem wide_subset (w : ℕ) (l : List α) {v : Finset α} (hv : v ∈ wideFlag w l) :
    v ⊆ l.toFinset ∧ v.Nonempty ∧ (corners v).card = w := by
  induction l with
  | nil => simp [wideFlag] at hv
  | cons x l ih =>
    rw [wideFlag] at hv
    split_ifs at hv with h
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨Subset.rfl, ⟨x, by simp⟩, h⟩
      · obtain ⟨hs,hn,hw⟩ := ih hv
        exact ⟨hs.trans (by simp),hn,hw⟩
    · obtain ⟨hs,hn,hw⟩ := ih hv
      exact ⟨hs.trans (by simp),hn,hw⟩

omit [DecidableEq α] [Fintype α] in
private theorem ideal_trans {u v s : Finset α} (h : IdealWithin s u) (k : IdealWithin u v) :
    IdealWithin s v := ⟨k.1.trans h.1, fun x hx y hy hyx =>
      k.2 x hx y (h.2 x (k.1 hx) y hy hyx) hyx⟩

omit [DecidableEq α] [Fintype α] in
private theorem flag_trans {u s : Finset α} (hu : IdealWithin s u) (vs : List (Finset α))
    (hf : IdealFlag u vs) : IdealFlag s vs := by
  cases vs with
  | nil => trivial
  | cons v vs => exact ⟨ideal_trans hu hf.1,hf.2⟩

private theorem wide_is_flag (w : ℕ) {s : Finset α} {l : List α} (hl : l ∈ extensions s) :
    IdealFlag s (wideFlag w l) ∧ (wideFlag w l).Nodup := by
  classical
  induction l generalizing s with
  | nil => simp [wideFlag, IdealFlag]
  | cons x l ih =>
    have ⟨hc,he⟩ := (mem_extensions_cons _ _ _).mp hl
    have ⟨hf,hn⟩ := ih he
    have hs := ((mem_extensions _ _).mp hl).2.1
    have ht := ((mem_extensions _ _).mp he).2.1
    have hm := Finset.mem_filter.mp (show x ∈ s.filter _ from hc)
    have hi : IdealWithin s (s.erase x) := by
      refine ⟨Finset.erase_subset _ _, ?_⟩
      intro z hz y hy hle
      refine Finset.mem_erase.mpr ⟨?_,hy⟩
      intro eq
      subst y
      exact hm.2 z (Finset.mem_of_mem_erase hz) (lt_of_le_of_ne hle (Finset.mem_erase.mp hz).1.symm)
    have hfs := flag_trans hi _ hf
    rw [wideFlag, hs]
    split_ifs
    · refine ⟨⟨⟨Subset.rfl, fun _ _ _ hy _ => hy⟩,hfs⟩, List.nodup_cons.mpr ⟨?_,hn⟩⟩
      intro hv
      have hsub := (wide_subset w l hv).1
      rw [ht] at hsub
      exact Finset.notMem_erase x s (hsub hm.1)
    · exact ⟨hfs,hn⟩

private theorem visited_wide {w : ℕ} {u : Finset α} (hn : u.Nonempty) (hw : (corners u).card = w)
    {l : List α} (hv : Visits l u) : u ∈ wideFlag w l := by
  obtain ⟨p,q,rfl,rfl⟩ := hv
  induction p with
  | nil =>
    cases q with
    | nil => simp at hn
    | cons x q => simp only [List.toFinset_cons] at hw; simp [wideFlag,hw]
  | cons x p ih =>
    simp only [List.cons_append,wideFlag]
    split_ifs <;> simp [ih]

/-- A flag with distinct ideals of the specified width has at most as many members as
the visits of some discovery order, and every order attains its visit count by such a flag. -/
theorem flag_degree_iff (s : Finset α) (w h : ℕ) :
    (∃ l ∈ extensions s, h ≤ (cornerRates l).count w) ↔
    ∃ us : List (Finset α), IdealFlag s us ∧ us.Nodup ∧
      (∀ u ∈ us, u.Nonempty ∧ (corners u).card = w) ∧ h ≤ us.length := by
  constructor
  · rintro ⟨l,hl,hh⟩
    obtain ⟨hf,hn⟩ := wide_is_flag w hl
    exact ⟨wideFlag w l,hf,hn,fun _ hu => (wide_subset w l hu).2,by rwa [wide_length]⟩
  · rintro ⟨us,hf,hn,hw,hh⟩
    obtain ⟨l,hl,hv⟩ := realize_ideal_flag s us hf
    refine ⟨l,hl,hh.trans ?_⟩
    rw [← wide_length, ← List.toFinset_card_of_nodup hn, ← List.toFinset_card_of_nodup (wide_is_flag w hl).2]
    apply Finset.card_le_card
    intro u hu
    have hmem := List.mem_toFinset.mp hu
    exact List.mem_toFinset.mpr (visited_wide (hw _ hmem).1 (hw _ hmem).2 (hv _ hmem))

end RepeatedTableaux
#print axioms RepeatedTableaux.flag_degree_iff
