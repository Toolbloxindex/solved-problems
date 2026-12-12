module

public import EvoMoranAsymptotics.Stationary

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

abbrev Marks (n : ℕ) := {A : State n // A.Nonempty}

def hit (A : Marks n) (S : State n) : ℝ := if ∃ v ∈ A.val, v ∈ S then 1 else 0

def replaceMark (A : Marks n) (v w : Fin n) : Marks n :=
  if w ∈ A.val then ⟨insert v (A.val.erase w),insert_nonempty _ _⟩ else A

def branchMark (A : Marks n) (v w : Fin n) : Marks n :=
  if w ∈ A.val then ⟨insert v A.val,insert_nonempty _ _⟩ else A

lemma neutral_arrow (A : Marks n) (S : State n) (v w : Fin n) :
    hit (replaceMark A v w) S = hit A (copySite S v w) := by
  have eq : (∃ x ∈ (replaceMark A v w).val, x ∈ S) ↔ ∃ x ∈ A.val, x ∈ copySite S v w := by
    by_cases hw : w ∈ A.val <;> by_cases hv : v ∈ S <;>
      simp only [replaceMark,copySite,hw,hv,ite_true,ite_false,mem_insert,mem_erase]
    · exact iff_of_true ⟨v,Or.inl rfl,hv⟩ ⟨w,hw,Or.inl rfl⟩
    · constructor
      · rintro ⟨x,hx,hs⟩
        obtain rfl|⟨he,hx⟩ := hx
        · contradiction
        exact ⟨x,hx,he,hs⟩
      · rintro ⟨x,hx,he,hs⟩
        exact ⟨x,Or.inr ⟨he,hx⟩,hs⟩
    · constructor
      · rintro ⟨x,hx,hs⟩
        exact ⟨x,hx,Or.inr hs⟩
      · rintro ⟨x,hx,rfl|hs⟩
        · contradiction
        exact ⟨x,hx,hs⟩
    · constructor
      · rintro ⟨x,hx,hs⟩
        exact ⟨x,hx,fun e => hw (e ▸ hx),hs⟩
      · rintro ⟨x,hx,_,hs⟩
        exact ⟨x,hx,hs⟩
  exact if_congr eq rfl rfl

lemma selective_arrow (A : Marks n) (S : State n) (v w : Fin n) :
    hit (branchMark A v w) S = if v ∈ S then hit A (copySite S v w) else hit A S := by
  by_cases hw : w ∈ A.val
  · by_cases hv : v ∈ S
    · rw [ite_eq_left hv, hit, hit, ite_eq_left, ite_eq_left]
      · simp only [copySite,ite_eq_left hv]
        exact ⟨w,hw,mem_insert_self _ _⟩
      · simp only [branchMark,ite_eq_left hw]
        exact ⟨v,mem_insert_self _ _,hv⟩
    · rw [ite_eq_right hv]
      have eq : (∃ x ∈ (branchMark A v w).val, x ∈ S) ↔ ∃ x ∈ A.val, x ∈ S := by
        simp [branchMark,hw,or_and_right,exists_or,hv]
      exact if_congr eq rfl rfl
  · rw [branchMark,ite_eq_right hw]
    split
    · rw [← neutral_arrow,replaceMark,ite_eq_right hw]
    · rfl

def markedStep (G : Graph n) (r : ℝ) (A B : Marks n) : ℝ :=
  ∑ v, ∑ w, arrow G v w * ((if replaceMark A v w = B then 1 else 0) +
    (r-1) * (if branchMark A v w = B then 1 else 0))

lemma marked_mean (G : Graph n) (r : ℝ) (A : Marks n) (f : Marks n → ℝ) :
    (∑ B, markedStep G r A B * f B) =
    ∑ v, ∑ w, arrow G v w * (f (replaceMark A v w) + (r-1) * f (branchMark A v w)) := by
  simp only [markedStep,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  simp only [mul_assoc,add_mul,ite_mul,one_mul,zero_mul,← mul_sum,sum_add_distrib]
  simp

def ancestorRates (h : Valid G) (hr : 1 ≤ r) : Rates (Marks n) where
  rate := markedStep G r
  mass := n * r
  pos A B := sum_nonneg fun v _ => sum_nonneg fun w _ =>
    mul_nonneg (arrow_nonneg _ _ _) (add_nonneg (by split <;> simp)
      (mul_nonneg (sub_nonneg.mpr hr) (by split <;> simp)))
  rows A := by
    have e := marked_mean G r A (fun _ => 1)
    simpa [← sum_mul,h.arrow_sum] using e

theorem dual_step (G : Graph n) (r : ℝ) (S : State n) (A : Marks n) :
    (∑ B, markedStep G r A B * (hit B S - hit A S)) = gen G r S (hit A) := by
  rw [marked_mean G r A (fun B => hit B S - hit A S)]
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  rw [neutral_arrow,selective_arrow,fit]
  split <;> ring

end EvoMoranAsymptotics
