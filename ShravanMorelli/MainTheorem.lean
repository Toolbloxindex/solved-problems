module

public import ShravanMorelli.Attainment

/-!
# Theorem 1: Full Characterization of the Three-Qubit Two-Body Sector-Length Region

This module combines the necessity proof (`ShravanMorelli.MixedStates`) and the attainment proof
(`ShravanMorelli.Attainment`) into the verbatim headline characterization theorem settling
Conjecture 3 of Shravan, Morelli, Gühne, and Imai (`arXiv:2309.09549v1`; Conjecture 1 in
*Phys. Rev. A* 110, 062419, 2024).
-/

@[expose] public section


namespace ShravanMorelli

/-- **Theorem 1 (Necessity)**: Every three-qubit density matrix `ρ` (an `8 × 8` complex positive
semidefinite trace-1 matrix) has two-body Pauli correlation Frobenius norms `(a, b, c)`
satisfying `a, b, c ≥ 0`, `a^2 + b^2 + c^2 ≤ 3`, and the three sharp signed bounds
`a + b - c ≤ √3`, `a + c - b ≤ √3`, `b + c - a ≤ √3`. -/
theorem three_qubit_sector_length_necessity (ρ : Mat8) (hρ : IsDensityMatrix ρ) :
    let (a, b, c) := sectorLengths ρ
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
      a ^ 2 + b ^ 2 + c ^ 2 ≤ 3 ∧
      a + b - c ≤ Real.sqrt 3 ∧
      a + c - b ≤ Real.sqrt 3 ∧
      b + c - a ≤ Real.sqrt 3 :=
  mixedState_necessity hρ

/-- **Theorem 1 (Sufficiency / Attainment)**: Every triple `(a, b, c) ∈ ℝ^3` satisfying
`a, b, c ≥ 0`, `a^2 + b^2 + c^2 ≤ 3`, `a + b - c ≤ √3`, `a + c - b ≤ √3`, and
`b + c - a ≤ √3` is attained by an explicit three-qubit density matrix `ρ`. -/
theorem three_qubit_sector_length_sufficiency (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hball : a ^ 2 + b ^ 2 + c ^ 2 ≤ 3)
    (h1 : a + b - c ≤ Real.sqrt 3)
    (h2 : a + c - b ≤ Real.sqrt 3)
    (h3 : b + c - a ≤ Real.sqrt 3) :
    ∃ ρ : Mat8, IsDensityMatrix ρ ∧ sectorLengths ρ = (a, b, c) :=
  attain_sector_region ha hb hc hball h1 h2 h3

/-- **Theorem 1 (Combined Characterization)**: A triple `(a, b, c) ∈ ℝ^3` is the triple of
Frobenius norms `(‖T_{AB}‖_F, ‖T_{BC}‖_F, ‖T_{CA}‖_F)` of the two-body Pauli correlation
matrices of a three-qubit density matrix if and only if
`a, b, c ≥ 0`, `a^2 + b^2 + c^2 ≤ 3`, and `a + b - c ≤ √3`, `a + c - b ≤ √3`, `b + c - a ≤ √3`. -/
theorem three_qubit_sector_length_region_iff (a b c : ℝ) :
    (∃ ρ : Mat8, IsDensityMatrix ρ ∧ sectorLengths ρ = (a, b, c)) ↔
      (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
        a ^ 2 + b ^ 2 + c ^ 2 ≤ 3 ∧
        a + b - c ≤ Real.sqrt 3 ∧
        a + c - b ≤ Real.sqrt 3 ∧
        b + c - a ≤ Real.sqrt 3) := by
  constructor
  · rintro ⟨ρ, hρ, hsec⟩
    have h := three_qubit_sector_length_necessity ρ hρ
    rw [hsec] at h
    exact h
  · rintro ⟨ha, hb, hc, hball, h1, h2, h3⟩
    exact three_qubit_sector_length_sufficiency a b c ha hb hc hball h1 h2 h3

end ShravanMorelli
