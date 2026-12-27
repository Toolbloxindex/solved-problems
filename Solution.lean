module

public import RandomizedMakespan1913

@[expose] public section

open RandomizedMakespan1913

/-- Theorem 1: For every `m ≥ 10,000`, the optimal randomized competitive ratio for
non-preemptive online makespan minimization on `m` identical parallel machines satisfies
`R_m ≤ 1913 / 1000 = 1.913`, witnessed by an explicit `(11/20, 9/20)` mixture of two
deterministic online schedules. -/
theorem randomized_makespan_upper_1913 (m : ℕ) (hm : 10000 ≤ m) :
    R_m m ≤ 1913 / 1000 ∧
    ∃ D₀ D₁ : DetAlg m, ∀ σ : List ℝ, ValidJobs σ →
      (11 / 20 : ℝ) * makespan (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 9999) hm) D₀ σ +
        (9 / 20 : ℝ) * makespan (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 9999) hm) D₁ σ ≤
        (1913 / 1000 : ℝ) * OPT (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 9999) hm) σ := by
  refine ⟨thm_upper_1913 m hm, schedA m hm, schedB m hm, fun σ hσ => ?_⟩
  have h := alg1913_competitive m hm σ hσ
  have hexp : expectedMakespan (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 9999) hm) (alg1913 m hm) σ =
      (11 / 20 : ℝ) * makespan (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 9999) hm) (schedA m hm) σ +
      (9 / 20 : ℝ) * makespan (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 9999) hm) (schedB m hm) σ := by
    unfold expectedMakespan alg1913
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, w_val]
    norm_num
  linarith

/-- Theorem 2: For every `m ≥ 10,000`, the optimal randomized competitive ratio satisfies
the explicit finite-rounding lower bound `R_m ≥ 9896104151 / 6250000000 - 1 / m`. -/
theorem randomized_makespan_lower_158337 (m : ℕ) (hm : 10000 ≤ m) :
    (9896104151 : ℝ) / 6250000000 - 1 / (m : ℝ) ≤ R_m m :=
  thm_lower_158337 m hm

/-- Asymptotic corollary of Theorems 1 and 2:
`1.58337666416 ≤ liminf_{m → ∞} R_m ≤ limsup_{m → ∞} R_m ≤ 1.913`. -/
theorem randomized_makespan_asymptotic_bounds :
    (9896104151 : ℝ) / 6250000000 ≤ Filter.liminf R_m Filter.atTop ∧
    Filter.liminf R_m Filter.atTop ≤ Filter.limsup R_m Filter.atTop ∧
    Filter.limsup R_m Filter.atTop ≤ 1913 / 1000 :=
  cor_asymptotic_bounds

#print axioms randomized_makespan_upper_1913
#print axioms randomized_makespan_lower_158337
#print axioms randomized_makespan_asymptotic_bounds
