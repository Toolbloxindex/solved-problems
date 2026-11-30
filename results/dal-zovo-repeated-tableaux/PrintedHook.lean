/-
Copyright (c) 2026 Tomás Correia
SPDX-License-Identifier: MIT
Toolbloxindex lab (AI-assisted; Codex/GPT and Claude)
-/
import StripHook
import DiagramEnumeration

namespace RepeatedTableaux.Strip
open Finset PowerSeries

private theorem count_congr {α β : Type*} [Fintype α] [Fintype β] [PartialOrder α] [PartialOrder β]
    [DecidableEq α] [DecidableEq β] (e : α ≃o β) (n : ℕ) :
    count (univ : Finset α) n = count (univ : Finset β) n := by
  classical
  let E : (Fin n → α) ≃ (Fin n → β) := Equiv.arrowCongr (Equiv.refl _) e.toEquiv
  unfold count
  apply Finset.sum_equiv E (by simp) (fun v _ => ?_)
  have h : Legal univ v ↔ Legal univ (E v) := by
    simp only [Legal,Finset.coe_univ,Set.range_eq_univ,Ordered]
    have hm : Function.Surjective v ↔ Function.Surjective (E v) := by
      change Function.Surjective v ↔ Function.Surjective (e ∘ v)
      constructor
      · exact fun h => e.surjective.comp h
      · intro h a
        obtain ⟨i,hi⟩ := h (e a)
        exact ⟨i,e.injective hi⟩
    rw [hm]
    simp [E]
  simp [h]

theorem literal_rectangular_hook (r N : ℕ) (hr : 0 < r) :
    RegularValue (r : ℚ)⁻¹
      ((mk fun n => (diagramCount (printedDiagram r N) n : ℚ)) *
        (linearFactor r : PowerSeries ℚ)^(r*N+1))
      (((r*N).factorial : ℚ) * ((∏ i : Fin r, (i.val.factorial : ℚ)) /
        ∏ i : Fin r, ((N+i.val).factorial : ℚ)) / r^(r*N)) := by
  have he (n : ℕ) : diagramCount (printedDiagram r N) n = count (univ : Finset (Cell r N)) n := by
    rw [diagramCount_eq]
    exact (count_congr (printedCellIso r N) n).symm
  simp only [he]
  exact rectangular_hook_residue r N hr

end RepeatedTableaux.Strip
#print axioms RepeatedTableaux.Strip.literal_rectangular_hook
