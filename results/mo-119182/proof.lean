import OMAStatements.S_mo_119182

open OMA.S_mo_119182

lemma OMA.mo119182_coeff_pos {q : ℝ} (hq : 0 < q) (p : ℕ) :
    0 < a q p ∧ 0 < b q p := by
  induction p with
  | zero =>
    simp only [a, b]
    exact ⟨zero_lt_one, by positivity⟩
  | succ p ih =>
    have ha : 0 < a q (p + 1) := by
      rw [a]
      exact add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg (by positivity) ih.1.le)
    refine ⟨ha, ?_⟩
    rw [b]
    exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) ha)
      (mul_nonneg (by positivity) ih.2.le)

theorem OMA.solution : type_of% @OMA.S_mo_119182.main := by
  intro n M N hn hN0 hM1 hN hM
  have hq : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  generalize hx : M (n - 1) = x at hN0 hM1 hN hM ⊢
  have shifted : ∀ p : ℕ, p ≤ n - 2 →
      N p = x + a n p * (1 - x / n) ∧
      M (p + 1) = x + a n p + b n p * (1 - x / n) := by
    intro p hp
    induction p with
    | zero =>
      have hNbase : N 0 = x + a n 0 * (1 - x / n) := by
        rw [hN0, a]
        field_simp [hq.ne'] <;> ring
      refine ⟨hNbase, ?_⟩
      rw [hM1, hNbase]
      simp only [a, b]
      field_simp [hq.ne'] <;> ring
    | succ p ih =>
      obtain ⟨hNp, hMp⟩ := ih (by omega)
      have hNrec := hN (p + 1) (by omega) hp
      rw [show p + 1 - 1 = p by omega] at hNrec
      have hNnext : N (p + 1) = x + a n (p + 1) * (1 - x / n) := by
        rw [hNrec, hNp]
        simp only [a, Nat.cast_add, Nat.cast_one]
        field_simp [hq.ne'] <;> ring
      refine ⟨hNnext, ?_⟩
      have hMrec := hM (p + 1 + 1) (by omega) (by omega)
      rw [show p + 1 + 1 - 1 = p + 1 by omega] at hMrec
      rw [hMrec, hNnext, hMp]
      simp only [b, a, Nat.cast_add, Nat.cast_one]
      field_simp [hq.ne'] <;> ring
  have hterminal := (shifted (n - 2) le_rfl).2
  rw [show n - 2 + 1 = n - 1 by omega, hx] at hterminal
  have hb := (OMA.mo119182_coeff_pos hq (n - 2)).2.ne'
  field_simp [hq.ne'] at hterminal
  field_simp [hb]
  linear_combination hterminal
