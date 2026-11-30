/-
Copyright (c) 2026 Tomás Correia
SPDX-License-Identifier: MIT
Toolbloxindex lab (AI-assisted; Codex/GPT and Claude)
-/
import FirstDiscovery
import Mathlib.Order.Preorder.Finite

namespace RepeatedTableaux
open Finset
variable {α : Type*} [DecidableEq α] [PartialOrder α] [Fintype α]

/-- A lower ideal in the induced order on a finite support. -/
def IdealWithin (s u : Finset α) : Prop :=
  u ⊆ s ∧ ∀ x ∈ u, ∀ y ∈ s, y ≤ x → y ∈ u

/-- Extend an already prescribed discovery order of a lower ideal. Lists are in reverse time. -/
theorem extend_ideal_order {s u : Finset α} (hu : IdealWithin s u)
    {l : List α} (hl : l ∈ extensions u) : ∃ p, p ++ l ∈ extensions s := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s = u
    · exact ⟨[], by simpa [h] using hl⟩
    · have hdiff : (s \ u).Nonempty := Finset.sdiff_nonempty.mpr fun hs => h (Finset.Subset.antisymm hs hu.1)
      obtain ⟨x, hx, hm⟩ := Finset.exists_maximal hdiff
      obtain ⟨hxs, hxu⟩ := Finset.mem_sdiff.mp hx
      have hcorner : x ∈ corners s := by
        apply Finset.mem_filter.mpr
        refine ⟨hxs, ?_⟩
        intro y hys hxy
        have hyu : y ∉ u := fun hy => hxu (hu.2 y hy x hxs hxy.le)
        exact hxy.not_ge (hm (Finset.mem_sdiff.mpr ⟨hys,hyu⟩) hxy.le)
      have herase : IdealWithin (s.erase x) u := by
        refine ⟨?_, fun z hz y hy hle => hu.2 z hz y (Finset.mem_of_mem_erase hy) hle⟩
        intro y hy
        exact Finset.mem_erase.mpr ⟨fun h => hxu (h ▸ hy), hu.1 hy⟩
      obtain ⟨p, hp⟩ := ih (s.erase x) (Finset.erase_ssubset hxs) herase
      exact ⟨x :: p, (mem_extensions_cons s x (p ++ l)).mpr ⟨hcorner,hp⟩⟩

def Visits (l : List α) (u : Finset α) : Prop :=
  ∃ p q : List α, l = p ++ q ∧ q.toFinset = u

/-- Weak inclusion is sufficient when a repeated ideal only needs one visit. -/
def IdealFlag (s : Finset α) : List (Finset α) → Prop
  | [] => True
  | u :: us => IdealWithin s u ∧ IdealFlag u us

theorem realize_ideal_flag (s : Finset α) (us : List (Finset α)) (hf : IdealFlag s us) :
    ∃ l ∈ extensions s, ∀ u ∈ us, Visits l u := by
  classical
  induction us generalizing s with
  | nil =>
    have he : IdealWithin s ∅ := ⟨Finset.empty_subset _, by simp⟩
    have hl : ([] : List α) ∈ extensions ∅ := by simp [mem_extensions]
    obtain ⟨p, hp⟩ := extend_ideal_order he hl
    exact ⟨p, by simpa using hp, by simp⟩
  | cons u us ih =>
    obtain ⟨l,hl,hvis⟩ := ih u hf.2
    obtain ⟨p, hp⟩ := extend_ideal_order hf.1 hl
    refine ⟨p ++ l, hp, ?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨p,l,rfl,((mem_extensions _ _).mp hl).2.1⟩
    · obtain ⟨b,c,hbc,hc⟩ := hvis _ hv
      exact ⟨p++b,c,by simp [hbc],hc⟩

end RepeatedTableaux
#print axioms RepeatedTableaux.realize_ideal_flag
