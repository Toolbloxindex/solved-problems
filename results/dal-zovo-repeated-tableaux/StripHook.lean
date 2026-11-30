/-
Copyright (c) 2026 Tomás Correia
SPDX-License-Identifier: MIT
Toolbloxindex lab (AI-assisted; Codex/GPT and Claude)
-/
import HookEvaluation

namespace RepeatedTableaux.Strip
open Finset
variable {r N : ℕ}

open private erase_profile from StripDeletion in
theorem profile_history_det (k : ℕ) (f : Fin r → Fin (N+1)) (hf : Antitone f) (hw : weight f = k) :
    (topHistories r (rowIdeal f) k : ℚ) = (k.factorial : ℚ) * factorialDet (nodes f) := by
  classical
  induction k generalizing f with
  | zero =>
    have hz (i : Fin r) : (f i).val = 0 := by
      have hh := Finset.single_le_sum (f := fun j : Fin r => (f j).val) (fun _ _ => Nat.zero_le _) (mem_univ i)
      change (f i).val ≤ weight f at hh
      omega
    have H : nodes f = (fun i : Fin r => (i.val : ℤ)) := funext (fun i => by simp [nodes,hz])
    simp [topHistories,corners_rowIdeal hf,H,base_det]
  | succ k ih =>
    have hc : (corners (rowIdeal f)).card = r := by rw [corners_rowIdeal hf,card_frontier]
    rw [topHistories,if_pos hc,corners_rowIdeal hf,frontier,Finset.sum_image]
    · push_cast
      have one (i : Fin r) : (topHistories r ((rowIdeal f).erase ⟨i,f i⟩) k : ℚ) =
          k.factorial * factorialDet (lowerNode (nodes f) i.rev) := by
        by_cases ok : 0 < (f i).val ∧ Antitone (removeBox f i)
        · rw [erase_profile _ _ ok.1,← nodes_remove _ _ ok.1]
          apply ih _ ok.2
          have hm : (⟨i,f i⟩ : Cell r N) ∈ rowIdeal f := (mem_rowIdeal _ _).mpr le_rfl
          have hh := Finset.card_erase_of_mem hm
          rw [erase_profile _ _ ok.1,rowIdeal_card,rowIdeal_card,hw] at hh
          omega
        · have hn := mt (wide_deletion_iff hf i).mp ok
          have hd := invalid_node_zero f hf i (by by_cases hp : (f i).val = 0
                                                  · exact Or.inl hp
                                                  · exact Or.inr fun ha => ok ⟨by omega,ha⟩)
          rw [hd,mul_zero]
          cases k <;> simp [topHistories,hn]
      change (∑ i : Fin r, (topHistories r _ k : ℚ)) = _
      simp_rw [one]
      rw [← Finset.mul_sum,det_recursion,hw,Nat.factorial_succ]
      push_cast
      ring
    · intro i _ j _ e
      exact congrArg Cell.row e

theorem profile_hook_residue {f : Fin r → Fin (N+1)} (hr : 0 < r) (hf : Antitone f) :
    RegularValue (r : ℚ)⁻¹ (ordinarySeries (rowIdeal f) * (linearFactor r : PowerSeries ℚ)^(weight f+1))
      (((weight f).factorial : ℚ) * factorialDet (nodes f) / r^(weight f)) := by
  have hh := topHistories_residue r (weight f) hr (rowIdeal f) (rowIdeal_card f)
  rwa [profile_history_det _ f hf rfl] at hh

/-- The normalized principal coefficient of the word-count series for the complete strip. -/
theorem rectangular_hook_residue (r N : ℕ) (hr : 0 < r) :
    RegularValue (r : ℚ)⁻¹
      (ordinarySeries (univ : Finset (Cell r N)) * (linearFactor r : PowerSeries ℚ)^(r*N+1))
      (((r*N).factorial : ℚ) * ((∏ i : Fin r, (i.val.factorial : ℚ)) /
        ∏ i : Fin r, ((N+i.val).factorial : ℚ)) / r^(r*N)) := by
  let f : Fin r → Fin (N+1) := fun _ => Fin.last N
  have hf : Antitone f := antitone_const
  have eq : rowIdeal f = univ := by ext x; simp [f,Fin.le_last]
  have hw : weight f = r*N := by simp [weight,f]
  have hn : nodes f = (fun i : Fin r => (N : ℤ)+i.val) := by ext; simp [nodes,f]
  simpa only [eq,hw,hn,rectangle_det] using profile_hook_residue hr hf

end RepeatedTableaux.Strip
#print axioms RepeatedTableaux.Strip.profile_hook_residue
#print axioms RepeatedTableaux.Strip.rectangular_hook_residue
