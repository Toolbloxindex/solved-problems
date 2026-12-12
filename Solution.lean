module

public import ErdosSzekeresFourthRoot

/-! The three forms of the fourth-root upper bound. -/

@[expose] public section

theorem erdos_szekeres_fourth_root_log_bound
    (P : Finset (ℝ × ℝ)) (hP : P.Nonempty) (hgen : InGeneralPosition P)
    (χ : ℕ) (hχ : 1 ≤ χ) (hmax : ∀ S ⊆ P, InConvexPosition S → S.card ≤ χ) :
    Real.logb 2 (P.card : ℝ) ≤
      (χ : ℝ) + 1200 * (χ : ℝ) ^ ((1 : ℝ) / 4) +
        170000 * (Nat.ceil (Real.logb 2 (4 * (χ : ℝ))) : ℝ) ^ 4 := by
  exact ES.log_bound hP hgen hχ hmax

theorem erdos_szekeres_fourth_root_explicit
    (n : ℕ) (hn : 3 ≤ n) (P : Finset (ℝ × ℝ)) (hgen : InGeneralPosition P)
    (hsize : Nat.floor ((2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) +
      1200 * ((n - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) +
      170000 * (Nat.ceil (Real.logb 2 (4 * ((n - 1 : ℕ) : ℝ))) : ℝ) ^ 4)) + 1 ≤ P.card) :
    ∃ S ⊆ P, InConvexPosition S ∧ S.card = n := by
  exact ES.polygon n P (fun hp hm => ES.log_bound hp hgen (by omega) hm) hsize

theorem erdos_szekeres_fourth_root_asymptotic :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n → ∀ P : Finset (ℝ × ℝ), InGeneralPosition P →
      (2 : ℝ) ^ ((n : ℝ) + C * (n : ℝ) ^ ((1 : ℝ) / 4)) ≤ (P.card : ℝ) →
      ∃ S ⊆ P, InConvexPosition S ∧ S.card = n := by
  obtain ⟨C,hC,h⟩ := ES.uniform_constant
  refine ⟨C,hC,?_⟩
  intro n hn P hgen hsize
  exact erdos_szekeres_fourth_root_explicit n hn P hgen (ES.floor_threshold (h n hn) hsize)
