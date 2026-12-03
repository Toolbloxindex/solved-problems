import OMAStatements.S_mo_369262

lemma mo369262_deriv (y : ℝ) : deriv (fun z : ℝ => 2 * z ^ 2) y = 4 * y := by
  convert (((hasDerivAt_id y).pow 2).const_mul (2 : ℝ)).deriv using 1 <;>
    norm_num <;> ring

lemma mo369262_pow_bound (n : ℕ) : (n : ℝ) + 1 ≤ (3 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_369262.main := by
  change (∀ y : ℝ, 2 * 0 ^ 2 ≤ 2 * y ^ 2) ∧ ((-3 : ℝ) ^ (0 : ℕ) = 1) ∧
    (∀ n : ℕ, (-3 : ℝ) ^ (n + 1) = (-3 : ℝ) ^ n -
      deriv (fun z : ℝ => 2 * z ^ 2) ((-3 : ℝ) ^ n)) ∧
    (∀ C : ℝ, 0 < C → ∃ n : ℕ, C * Real.sqrt ((n : ℝ) + 1) < |(-3 : ℝ) ^ n|)
  refine ⟨?_, by norm_num, ?_, ?_⟩
  · intro y
    nlinarith [sq_nonneg y]
  · intro n
    rw [mo369262_deriv, pow_succ]
    ring
  · intro C hC
    obtain ⟨n, hn⟩ := exists_nat_gt (C ^ 2)
    have harg : 0 ≤ (n : ℝ) + 1 := by positivity
    have hsquare := Real.sq_sqrt harg
    have hsqrt : C < Real.sqrt ((n : ℝ) + 1) := by
      by_contra! h
      have hsum : 0 ≤ C + Real.sqrt ((n : ℝ) + 1) := by positivity
      nlinarith [mul_nonneg (sub_nonneg.mpr h) hsum]
    refine ⟨n, ?_⟩
    rw [abs_pow, show |(-3 : ℝ)| = 3 by norm_num]
    calc
      C * Real.sqrt ((n : ℝ) + 1) < Real.sqrt ((n : ℝ) + 1) ^ 2 := by
        simpa only [pow_two] using mul_lt_mul_of_pos_right hsqrt (hC.trans hsqrt)
      _ = (n : ℝ) + 1 := hsquare
      _ ≤ (3 : ℝ) ^ n := mo369262_pow_bound n
