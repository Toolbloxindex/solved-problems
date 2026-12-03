import OMAStatements.S_mo_301315

open OMA.S_mo_301315

theorem OMA.solution : type_of% @OMA.S_mo_301315.main := by
  constructor
  · have hd : (9 : ℕ).divisors = {1, 3, 9} := by decide
    have hp : (9 : ℕ).primeFactors = {3} := by
      rw [show (9 : ℕ) = 3 ^ 2 by decide,
        Nat.primeFactors_pow 3 (by decide : (2 : ℕ) ≠ 0)]
      exact Nat.Prime.primeFactors (by norm_num)
    unfold psi
    rw [hd, hp]
    norm_num [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton]
  · decide
