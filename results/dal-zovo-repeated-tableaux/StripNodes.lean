/-
Copyright (c) 2026 Tomás Correia
SPDX-License-Identifier: MIT
Toolbloxindex lab (AI-assisted; Codex/GPT and Claude)
-/
import TopDeletionCount
import FactorialDeterminant

namespace RepeatedTableaux.Strip
open Finset
variable {r N : ℕ}

def weight (f : Fin r → Fin (N+1)) : ℕ := ∑ i, (f i).val

theorem rowIdeal_card (f : Fin r → Fin (N+1)) : (rowIdeal f).card = r + weight f := by
  let e : (rowIdeal f) ≃ (Σ i : Fin r, Fin ((f i).val+1)) := {
    toFun := fun p => ⟨p.val.row,⟨p.val.level.val,Nat.lt_succ_of_le ((mem_rowIdeal _ _).mp p.property)⟩⟩
    invFun := fun ⟨i,k⟩ => ⟨⟨i,⟨k.val,by have := (f i).isLt; omega⟩⟩,
      (mem_rowIdeal _ _).mpr (Nat.le_of_lt_succ k.isLt)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have h := Fintype.card_congr e
  rw [Fintype.card_coe] at h
  simpa [weight,Finset.sum_add_distrib,add_comm] using h

def nodes (f : Fin r → Fin (N+1)) (j : Fin r) : ℤ := (f j.rev).val + (j.val : ℤ)

private theorem nodes_identity (f : Fin r → Fin (N+1)) :
    (∑ i, (((nodes f i) : ℚ) - i.val)) = (weight f : ℚ) := by
  simp only [nodes,Int.cast_add,Int.cast_natCast,add_sub_cancel_right,weight,Nat.cast_sum]
  exact Equiv.sum_comp Fin.revPerm (fun j : Fin r => ((f j).val : ℚ))

theorem det_recursion (f : Fin r → Fin (N+1)) :
    ∑ i : Fin r, factorialDet (lowerNode (nodes f) i.rev) = (weight f : ℚ) * factorialDet (nodes f) := by
  rw [← nodes_identity,← sum_lower_det]
  exact Equiv.sum_comp Fin.revPerm (fun j : Fin r => factorialDet (lowerNode (nodes f) j))

theorem nodes_remove (f : Fin r → Fin (N+1)) (i : Fin r) (hp : 0 < (f i).val) :
    nodes (removeBox f i) = lowerNode (nodes f) i.rev := by
  funext j
  by_cases e : j = i.rev
  · subst j
    simp [nodes,removeBox,lowerNode]
    omega
  · have hh : j.rev ≠ i := fun e' => e (by simpa using congrArg Fin.rev e')
    simp [nodes,removeBox,lowerNode,e,hh]

private theorem lower_away {x : Fin r → ℤ} {i j : Fin r} (h : j ≠ i) :
    lowerNode x i j = x j := Function.update_of_ne h _ _

/-- A forbidden deletion gives a zero column or two equal columns of the factorial matrix. -/
theorem invalid_node_zero (f : Fin r → Fin (N+1)) (hf : Antitone f) (i : Fin r)
    (bad : (f i).val = 0 ∨ ¬ Antitone (removeBox f i)) :
    factorialDet (lowerNode (nodes f) i.rev) = 0 := by
  cases r with
  | zero => exact Fin.elim0 i
  | succ r =>
    by_contra hn
    let x := lowerNode (nodes f) i.rev
    have nonneg (j : Fin (r+1)) : 0 ≤ x j := le_of_not_gt (fun h => hn (factorialDet_zero_column h))
    have inj : Function.Injective x := fun a b he => by
      by_contra ne
      exact hn (factorialDet_collision ne he)
    have mono : StrictMono x := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro j
      have hrev : j.succ.rev ≤ j.castSucc.rev := Fin.rev_le_rev.mpr Fin.castSucc_lt_succ.le
      have hj := hf hrev
      have hbase : nodes f j.castSucc < nodes f j.succ := by
        simp only [nodes,Fin.val_castSucc,Fin.val_succ]
        omega
      have bounds (a : Fin (r+1)) : nodes f a - 1 ≤ x a ∧ x a ≤ nodes f a := by
        by_cases e : a = i.rev
        · subst a
          simp [x,lowerNode]
        · simp [x,lower_away e]
      have h1 := (bounds j.castSucc).2
      have h2 := (bounds j.succ).1
      have H : x j.castSucc ≤ x j.succ := by omega
      exact lt_of_le_of_ne H (fun he => Fin.castSucc_lt_succ.ne (inj he))
    have rank (j : Fin (r+1)) : (j.val : ℤ) ≤ x j := by
      induction j using Fin.induction with
      | zero => exact nonneg 0
      | succ j ih =>
        have hh := mono (Fin.castSucc_lt_succ (i := j))
        simp only [Fin.val_succ,Fin.val_castSucc] at *
        omega
    have hp : 0 < (f i).val := by
      have hh := rank i.rev
      simp only [x,lowerNode,Function.update_self,nodes,Fin.rev_rev] at hh
      omega
    have ha : Antitone (removeBox f i) := by
      apply Fin.antitone_iff_succ_le.mpr
      intro j
      have hh := mono ((Fin.rev_lt_rev).mpr (Fin.castSucc_lt_succ (i := j)))
      change lowerNode (nodes f) i.rev _ < lowerNode (nodes f) i.rev _ at hh
      rw [← nodes_remove f i hp] at hh
      simp only [nodes,Fin.rev_rev,Fin.val_rev,Fin.val_succ,Fin.val_castSucc] at hh
      have := j.isLt
      omega
    exact bad.elim (fun h => hp.ne' h) (fun h => h ha)

end RepeatedTableaux.Strip
#print axioms RepeatedTableaux.Strip.invalid_node_zero
