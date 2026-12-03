import OMAStatements.S_mo_381732

namespace OMA.S_mo_381732

def orthantAxis {n : ℕ} (a : Fin n) (i : Fin n) : ℝ :=
  if i = a then 1 else 0

lemma orthantAxis_mem {n : ℕ} (a : Fin n) : cone n (orthantAxis a) := by
  intro i
  unfold orthantAxis
  split <;> norm_num

lemma orthantAxis_dot {n : ℕ} (a b : Fin n) :
    dot n (orthantAxis a) (orthantAxis b) = if a = b then 1 else 0 := by
  unfold dot
  rw [Finset.sum_eq_single a]
  · simp [orthantAxis]
  · intro i _ hi
    simp [orthantAxis, hi]
  · simp

end OMA.S_mo_381732

open OMA.S_mo_381732

theorem OMA.solution : type_of% @OMA.S_mo_381732.main := by
  intro n hn
  constructor
  · intro x y hx hy
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (hy i)
  · let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    have hab : a ≠ b := by
      intro h
      have hv := congrArg Fin.val h
      change (0 : ℕ) = 1 at hv
      omega
    refine ⟨orthantAxis a, orthantAxis b, orthantAxis_mem a, orthantAxis_mem b,
      ?_, ?_, ?_⟩ <;> simp [orthantAxis_dot, hab]
