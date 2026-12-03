import OMAStatements.S_mo_176020

-- Problem: Blow-up and tangent cone
-- Upstream: formal-conjectures statements/mo-176020.lean:0 (declaration OMA.S_mo_176020.main)
-- Credit: @Toolbloxindex

open OMA.S_mo_176020

theorem OMA.solution : type_of% @OMA.S_mo_176020.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    refine ⟨?_, ?_, ?_, ?_⟩
    · funext i
      fin_cases i <;> simp [F]
    · change HasDerivAt (fun u : ℂ => u) 1 0
      exact hasDerivAt_id 0
    · change HasDerivAt (fun u : ℂ => u * t) t 0
      have h := (hasDerivAt_id (0 : ℂ)).mul_const t
      rw [one_mul] at h
      exact h
    · change HasDerivAt (fun u : ℂ => u * t^2) (t^2) 0
      have h := (hasDerivAt_id (0 : ℂ)).mul_const (t^2)
      rw [one_mul] at h
      exact h
  · intro u t
    change u * (u * t^2) = (u * t)^2
    ring
  · intro x y z
    refine ⟨(z - y) / 2, x - z, (z + y) / 2, ?_, ?_, ?_⟩ <;> ring
