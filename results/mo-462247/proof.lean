import OMAStatements.S_mo_462247

theorem OMA.solution : type_of% @OMA.S_mo_462247.main := by
  intro n
  have recurrence :
      (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) =
        2 * (2 * n + 1) * Nat.choose (2 * n) n := by
    simpa only [Nat.centralBinom] using Nat.succ_mul_centralBinom_succ n
  refine ⟨recurrence, ?_⟩
  calc
    (n + 1)^2 * (Nat.choose (2 * (n + 1)) (n + 1))^2 =
        ((n + 1) * Nat.choose (2 * (n + 1)) (n + 1))^2 := by rw [mul_pow]
    _ = (2 * (2 * n + 1) * Nat.choose (2 * n) n)^2 := by rw [recurrence]
    _ = 4 * (2 * n + 1)^2 * (Nat.choose (2 * n) n)^2 := by ring
