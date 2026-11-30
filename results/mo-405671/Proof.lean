import Claim

open OMA.S_mo_405671

theorem OMA.solution : OMA.S_mo_405671.claim := by
  classical
  let p₀ : MvPolynomial (Fin 1) ℤ := MvPolynomial.X 0
  let p₁ : MvPolynomial (Fin 1) ℤ := 2 * MvPolynomial.X 0 + 1
  refine ⟨fun _ => max (equationBits p₀) (equationBits p₁), ?_⟩
  intro lastState P _
  by_cases h : ∃ (x : ℤ) (fuel : ℕ), result P x fuel = some true
  · refine ⟨1, p₀, le_max_left _ _, ?_⟩
    exact ⟨fun _ => h, fun _ => ⟨fun _ => 0, by simp [p₀]⟩⟩
  · refine ⟨1, p₁, le_max_right _ _, ?_⟩
    refine ⟨?_, fun ha => (h ha).elim⟩
    rintro ⟨assignment, heval⟩
    simp [p₁] at heval
    omega
