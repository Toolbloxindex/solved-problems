/-
Copyright (c) 2026 Tomás Correia
SPDX-License-Identifier: MIT
Toolbloxindex lab (AI-assisted; Codex/GPT and Claude)
-/
import StripHeight

namespace RepeatedTableaux.Strip
open Finset
variable {r N : ℕ}

def removeBox (f : Fin r → Fin (N+1)) (i : Fin r) : Fin r → Fin (N+1) :=
  Function.update f i ⟨(f i).val - 1,by have := (f i).isLt; omega⟩

private theorem erase_profile (f : Fin r → Fin (N+1)) (i : Fin r) (hp : 0 < (f i).val) :
    (rowIdeal f).erase ⟨i,f i⟩ = rowIdeal (removeBox f i) := by
  ext p
  rcases p with ⟨j,k⟩
  by_cases e : j = i
  · subst j
    simp only [Finset.mem_erase,mem_rowIdeal,removeBox,Function.update_self]
    constructor
    · rintro ⟨hne,hk⟩
      have hh : k ≠ f i := fun e => hne (by rw [e])
      change k.val ≤ (f i).val - 1
      omega
    · intro hk
      change k.val ≤ (f i).val - 1 at hk
      have hh : k < f i := by omega
      exact ⟨fun e => hh.ne (congrArg Cell.level e),hh.le⟩
  · simp [Finset.mem_erase,removeBox,e]

/-- At a wide ideal, a last-letter deletion keeps r maximal cells exactly for removable
positive boxes in its partition. -/
theorem wide_deletion_iff {f : Fin r → Fin (N+1)} (hf : Antitone f) (i : Fin r) :
    (corners ((rowIdeal f).erase ⟨i,f i⟩)).card = r ↔
      0 < (f i).val ∧ Antitone (removeBox f i) := by
  classical
  let p : Cell r N := ⟨i,f i⟩
  let v := (rowIdeal f).erase p
  have hp : p ∈ corners (rowIdeal f) := by rw [corners_rowIdeal hf]; exact (mem_frontier _ _).mpr rfl
  have ideal : IdealWithin univ v := by
    refine ⟨subset_univ _,?_⟩
    intro x hx y hy hyx
    obtain ⟨hne,hx'⟩ := Finset.mem_erase.mp hx
    apply Finset.mem_erase.mpr
    refine ⟨?_,(rowIdeal_lower hf).2 _ hx' _ hy hyx⟩
    rintro rfl
    exact (Finset.mem_filter.mp (show p ∈ (rowIdeal f).filter _ from hp)).2 x hx' (lt_of_le_of_ne hyx hne.symm)
  constructor
  · intro hc
    let V : WideIdeal r N := ⟨v,ideal,hc⟩
    obtain ⟨g,hg⟩ := (rectangularIdealIso r N).surjective V
    have e : rowIdeal g.val = v := congrArg Subtype.val hg
    have hmem : (⟨i,g.val i⟩ : Cell r N) ∈ v := e ▸ (mem_rowIdeal _ _).mpr le_rfl
    obtain ⟨hn,hs⟩ := Finset.mem_erase.mp hmem
    have hk : g.val i < f i := lt_of_le_of_ne ((mem_rowIdeal _ _).mp hs) (fun h => hn (by simp [p,h]))
    have hpos : 0 < (f i).val := by omega
    refine ⟨hpos,?_⟩
    have hev : v = rowIdeal (removeBox f i) := erase_profile _ _ hpos
    have he := e.trans hev
    have heq := le_antisymm ((rowIdeal_subset_iff _ _).mp he.le) ((rowIdeal_subset_iff _ _).mp he.ge)
    exact heq ▸ g.property
  · rintro ⟨hp',ha⟩
    rw [erase_profile _ _ hp',corners_rowIdeal ha,card_frontier]

/-- Exact positive pole order for the actual chronological-word series of the strip. -/
theorem strip_dominant_pole (hr : 0 < r) :
    let s : Finset (Cell r N) := univ
    ordinarySeries s * (↑(linearFactor r ^ (r*N+1) * poleRest (extensions s) r) : PowerSeries ℚ) =
      ↑(poleNumerator (extensions s) r (r*N+1)) ∧
    0 < (poleRest (extensions s) r).eval (r : ℚ)⁻¹ ∧
    0 < (poleNumerator (extensions s) r (r*N+1)).eval (r : ℚ)⁻¹ := by
  have h := dominant_pole_of_width (univ : Finset (Cell r N)) r hr
    (fun a _ hi => card_le_rows (a := a) hi)
    ⟨frontier (fun _ => 0), subset_univ _, (incomparable_frontier _).2 antitone_const, card_frontier _⟩
  simpa only [strip_flag_height hr] using h.2

end RepeatedTableaux.Strip
#print axioms RepeatedTableaux.Strip.wide_deletion_iff
#print axioms RepeatedTableaux.Strip.strip_dominant_pole
