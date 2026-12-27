module

public import ReaddyModuli

/-!
# Exact Polynomiality and Disproof of Readdy's Conjecture on the Hilbert Series of Mbar_{0, n}

This module proves the five theorems matching `Challenge.lean`, backed by the complete
`ReaddyModuli` formalization of [the manuscript](https://doi.org/10.5281/zenodo.25068635).
-/

@[expose] public section

open ReaddyModuli

/-- Theorem 1 (Exact Degree-`3k` Positive Replacement Theorem) and Theorem 2(b) (pole-line
non-divisibility). -/
theorem readdy_positive_replacement (k : ℕ) :
    (∃! R : MvPolynomial (Fin 2) ℚ,
      ∀ s t : ℕ, 1 ≤ t → k ≤ 2 * s →
        HasExpPolyCoeff (fSeries (s + t - 1)) (2 * s - k) t
          (unshiftedScale k s t * evalNat R s t)) ∧
    (∃ R : MvPolynomial (Fin 2) ℚ,
      (∀ s t : ℕ, 1 ≤ t → k ≤ 2 * s →
        HasExpPolyCoeff (fSeries (s + t - 1)) (2 * s - k) t
          (unshiftedScale k s t * evalNat R s t)) ∧
      R.totalDegree = 3 * k ∧
      MvPolynomial.homogeneousComponent (3 * k) R =
        MvPolynomial.C ((2 : ℚ) ^ k / ((3 : ℚ) ^ k * (k.factorial : ℚ))) *
          (MvPolynomial.X 0) ^ k * (MvPolynomial.X 1) ^ k *
          (5 * MvPolynomial.X 0 + 9 * MvPolynomial.X 1) ^ k ∧
      fallingMv 0 ((k + 1) / 2) ∣ R ∧
      (MvPolynomial.X 1) ^ k ∣ R ∧
      coeffS (2 * k) R =
        Polynomial.monomial k ((10 : ℚ) ^ k / ((3 : ℚ) ^ k * (k.factorial : ℚ))) ∧
      (∀ s0 : ℕ, (k + 1) / 2 ≤ s0 →
        ((Nat.descFactorial (2 * s0) k : ℚ) / (k.factorial : ℚ)) ≤
          (coeffT (2 * k) R).eval (s0 : ℚ) ∧
        0 < (coeffT (2 * k) R).eval (s0 : ℚ)) ∧
      (2 ≤ k →
        (∀ i : ℕ, (k + 1) / 2 ≤ i → i < k →
          ¬ (MvPolynomial.X 0 - MvPolynomial.C (i : ℚ)) ∣ R) ∧
        (∀ j : ℕ, 1 ≤ j → j < k →
          ¬ (MvPolynomial.X 1 - MvPolynomial.C (j : ℚ)) ∣ R))) :=
  ⟨positive_replacement_exists_unique k,
   ⟨R_poly k,
    fun s t ht hs => R_poly_hasExpPolyCoeff k s t ht hs,
    R_poly_totalDegree k,
    R_poly_topHom k,
    (R_poly_dvd k).1,
    (R_poly_dvd k).2,
    R_poly_coeffS_2k k,
    fun s0 hs0 => R_poly_coeffT_2k_pos k s0 hs0,
    fun hk => R_poly_not_dvd_pole_lines k hk⟩⟩

/-- Complete disproof of Readdy's Conjecture 4.1 (even without degree restriction)
for every `k ≥ 2`. -/
theorem readdy_conjecture_disproof_all_ge_two (k : ℕ) (hk : 2 ≤ k) :
    ¬ ReaddyConjectureAnyDeg k :=
  disproof_readdy_conjecture k hk

/-- Exact polynomiality dichotomy (both verbatim Conjecture 4.1 and unbounded-degree):
polynomiality on `Lambda k` holds if and only if `k = 0 ∨ k = 1`. -/
theorem readdy_conjecture_dichotomy (k : ℕ) :
    (ReaddyConjectureAnyDeg k ↔ k = 0 ∨ k = 1) ∧
    (ReaddyConjectureAt k ↔ k = 0 ∨ k = 1) :=
  ⟨ReaddyModuli.readdy_conjecture_dichotomy k, ReaddyModuli.readdy_conjecture_iff k⟩

/-- Explicit partial-fraction formula along `t = 2` for `k = 2` and infinite prime-pole
witness showing `p ∣ Q_2(p + 1, 2).den` for every prime `p ∉ {2, 3, 11}`. -/
theorem readdy_k2_line_and_prime_poles :
    (∀ s : ℕ, 2 ≤ s →
      HasExpPolyCoeff (fSeries (s + 1)) (2 * s - 2) 2
        (readdyScale 2 s 2 *
          (((50 * (s : ℚ) ^ 2 + 197 * (s : ℚ) + 288) / 18) + 11 / ((s : ℚ) - 1)))) ∧
    (∀ p : ℕ, Nat.Prime p → p ≠ 2 → p ≠ 3 → p ≠ 11 →
      let q : ℚ := ((50 * ((p + 1 : ℕ) : ℚ) ^ 2 + 197 * ((p + 1 : ℕ) : ℚ) + 288) / 18) +
        11 / (((p + 1 : ℕ) : ℚ) - 1)
      p ∣ q.den) :=
  ⟨Q2_line_t2, Q2_prime_pole_witness⟩

/-- Algebraic uniqueness of exponential-polynomial coefficient extraction. -/
theorem readdy_exp_poly_coeff_unique {f : PowerSeries ℚ} {m t : ℕ} {c₁ c₂ : ℚ}
    (h₁ : HasExpPolyCoeff f m t c₁) (h₂ : HasExpPolyCoeff f m t c₂) : c₁ = c₂ :=
  HasExpPolyCoeff_unique h₁ h₂

#print axioms readdy_positive_replacement
#print axioms readdy_conjecture_disproof_all_ge_two
#print axioms _root_.readdy_conjecture_dichotomy
#print axioms readdy_k2_line_and_prime_poles
#print axioms readdy_exp_poly_coeff_unique
