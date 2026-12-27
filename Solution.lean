module

public import BerestyckiRomik

/-!
# Dyadic integrality of the half-plane percolation kernel and nested-arch Pfaffians

This module proves the four theorems matching `Challenge.lean`, backed by the complete
`BerestyckiRomik` formalization of [the manuscript](https://doi.org/10.5281/zenodo.24988005).
-/

@[expose] public section

open BerestyckiRomik Matrix

/-- Theorem 1 (Akyazi-Zavadski-Berestycki-Chhita Conjecture 6.1): for all integers
`1 ≤ c₂ < c₁`, the scaled half-plane inverse-Kasteleyn kernel `2^{2c₁ + 2c₂ - 2} H_∞(c₁, c₂)`
is an integer. -/
theorem berestycki_romik_conjecture_6_1 (c₁ c₂ : ℕ) (hc₂ : 1 ≤ c₂) (hlt : c₂ < c₁) :
    ∃ m : ℤ, (2 : ℚ) ^ (2 * c₁ + 2 * c₂ - 2) * H_inf c₁ c₂ = (m : ℚ) :=
  conjecture_6_1 c₁ c₂ hc₂ hlt

/-- Sharpness of Theorem 1 at `(20, 12)`: the exact scaled entry is the odd integer
`146600678376026875`, so `2^{61} H_∞(20, 12) ∉ ℤ` and no uniform exponent reduction `δ ≥ 1`
holds over all `1 ≤ c₂ < c₁`. -/
theorem berestycki_romik_conjecture_6_1_sharp :
    (2 : ℚ) ^ (2 * 20 + 2 * 12 - 2) * H_inf 20 12 = 146600678376026875 ∧
    (¬ ∃ m : ℤ, (2 : ℚ) ^ (2 * 20 + 2 * 12 - 3) * H_inf 20 12 = (m : ℚ)) ∧
    (¬ ∃ δ : ℕ, 1 ≤ δ ∧
      ∀ c₁ c₂ : ℕ, 1 ≤ c₂ → c₂ < c₁ →
        ∃ m : ℤ, (2 : ℚ) ^ (2 * c₁ + 2 * c₂ - 2 - δ) * H_inf c₁ c₂ = (m : ℚ)) :=
  ⟨K_20_12_eq, conjecture_6_1_sharp, conjecture_6_1_exponent_optimal⟩

/-- Corollary 2 (Romik's 2013 dyadic rationality conjecture for `k` nested arches `F_k`):
for every `k : ℕ`, `2^{4k^2 + 2k} ℙ_ℍ(F_k) ∈ ℤ`. -/
theorem berestycki_romik_nested_arch_dyadic (k : ℕ) :
    ∃ m : ℤ, (2 : ℚ) ^ (4 * k ^ 2 + 2 * k) * P_H_Fk k = (m : ℚ) :=
  romik_dyadic_rationality k

/-- Certification of `P_H_Fk` against Mathlib's `Matrix.det` (skew-symmetry of `M_k` and
`(P_H_Fk k)^2 = det(M_k)` for all `k : ℕ`), together with the exact Table 1 controls
`ℙ_ℍ(F_1) = 3/8` and `ℙ_ℍ(F_2) = 59/1024`. -/
theorem berestycki_romik_pfaffian_cert_and_controls :
    (∀ k : ℕ, (M_k k)ᵀ = -(M_k k) ∧ (P_H_Fk k) ^ 2 = (M_k k).det) ∧
    P_H_Fk 1 = 3 / 8 ∧
    P_H_Fk 2 = 59 / 1024 :=
  ⟨fun k => ⟨M_k_skew k, P_H_Fk_sq_eq_det k⟩, P_H_Fk_one, P_H_Fk_two⟩

#print axioms berestycki_romik_conjecture_6_1
#print axioms berestycki_romik_conjecture_6_1_sharp
#print axioms berestycki_romik_nested_arch_dyadic
#print axioms berestycki_romik_pfaffian_cert_and_controls
