module

public import TranspositionAlpha

/-!
# Uniform 0.6578 Transposition Bound for Trace-Annihilating Quantum Perturbations

This module proves the six main theorems matching `Challenge.lean`, backed by the
complete `TranspositionAlpha` formalization of
[the manuscript](https://doi.org/10.5281/zenodo.25365219).
-/

@[expose] public section

open scoped Matrix MatrixOrder Kronecker ComplexOrder BigOperators
open TranspositionAlpha

/-- Theorem 1, Eq. (1.1): Exact operator reductions and the strict uniform upper bound
`k_d = α_unitary(d) ≤ α_CPTP(d) = β_1(d) ≤ α_HPTA(d) = β(d) < 3289/5000 = 0.6578`
in every dimension `d ≥ 2`. -/
theorem transposition_dimension_chain (d : ℕ) (hd : 2 ≤ d) :
    kVal d = alphaUnitary d ∧
    alphaUnitary d ≤ alphaCPTP d ∧
    alphaCPTP d = betaOne d ∧
    betaOne d ≤ alphaHPTA d ∧
    alphaHPTA d = beta d ∧
    beta d < 3289 / 5000 :=
  main_chain hd

/-- Theorem 1, Part (i): For every `d ≥ 3`, complete classification of maximizing non-identity
unitary channels via rotated regular `d`-gon spectra, exact rank-two value `β_rank2(d) = k_d`,
and classification of all rank-two extremizers. -/
theorem transposition_unitary_classification (d : ℕ) (hd : 3 ≤ d) :
    (∀ U ∈ Matrix.unitaryGroup (Fin d) ℂ, adUnitary U ≠ LinearMap.id →
      (transpositionRatio (LinearMap.id - adUnitary U) = kVal d ↔
        IsRotatedRegularPolygon U)) ∧
    betaRankTwo d = kVal d ∧
    (∀ X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      X.IsHermitian → X ≠ 0 → partialTrace₁ X = 0 → X.rank = 2 →
      traceNorm (partialTranspose X) / ((d : ℝ) * traceNorm X) = kVal d →
      ∃ (p q : Fin d × Fin d → ℂ) (U : Matrix (Fin d) (Fin d) ℂ),
        U ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
        IsRotatedRegularPolygon U ∧
        IsMaximallyEntangled p ∧
        IsMaximallyEntangled q ∧
        q = (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ p ∧
        X = (((traceNorm X / 2 : ℝ) : ℂ)) • (pureState p - pureState q)) :=
  main_part_i hd

/-- Theorem 1, Part (ii): Exact qubit identity `1/2` attained by every non-identity qubit
unitary, together with sharper finite-dimensional upper bounds for `3 ≤ d ≤ 6` including
`β(3) < 0.63275 < 2/π`. -/
theorem transposition_low_dim_bounds :
    (kVal 2 = 1 / 2 ∧ alphaUnitary 2 = 1 / 2 ∧ alphaCPTP 2 = 1 / 2 ∧
      betaOne 2 = 1 / 2 ∧ alphaHPTA 2 = 1 / 2 ∧ beta 2 = 1 / 2) ∧
    (∀ U ∈ Matrix.unitaryGroup (Fin 2) ℂ, adUnitary U ≠ LinearMap.id →
      transpositionRatio (LinearMap.id - adUnitary U) = 1 / 2) ∧
    (beta 3 < 63275 / 100000 ∧ (63275 / 100000 : ℝ) < 2 / Real.pi) ∧
    beta 4 < 64568 / 100000 ∧
    beta 5 < 65122 / 100000 ∧
    beta 6 < 65402 / 100000 :=
  main_part_ii

/-- Theorem 1, Part (iii) and Abstract gap closure: Universally over all `d ≥ 2`,
`2/π ≤ α_CPTP^* ≤ α_HPTA^* ≤ 3289/5000 < 2/3 < 1/√2`, closing more than `69.95%` of the gap
between `1/√2` and `2/π`. -/
theorem transposition_universal_bound :
    2 / Real.pi ≤ alphaCPTPStar ∧
    alphaCPTPStar ≤ alphaHPTAStar ∧
    alphaHPTAStar ≤ 3289 / 5000 ∧
    (3289 / 5000 : ℝ) < 2 / 3 ∧
    (2 / 3 : ℝ) < 1 / Real.sqrt 2 ∧
    (6995 / 10000 : ℝ) < (1 / Real.sqrt 2 - 3289 / 5000) / (1 / Real.sqrt 2 - 2 / Real.pi) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := main_part_iii
  exact ⟨h1, h2, h3, h4, h5, gap_closed_gt_6995_percent⟩

/-- Corollary 1.1: Triangle-inequality Holevo-Werner converse `d (1 - 2 C ε) ≤ g^n` and
achievable rate bound for `ε < 1 / (2 C)` whenever `α_CPTP(d) ≤ C`. -/
theorem transposition_holevo_werner_converse (d d_in d_out n : ℕ)
    (hd : 2 ≤ d) (hd_in : 1 ≤ d_in) (hd_out : 1 ≤ d_out)
    (M : Matrix (Fin d_in) (Fin d_in) ℂ →ₗ[ℂ] Matrix (Fin d_out) (Fin d_out) ℂ)
    (E : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin (d_in ^ n)) (Fin (d_in ^ n)) ℂ)
    (D : Matrix (Fin (d_out ^ n)) (Fin (d_out ^ n)) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (hM : IsCPTP M) (hE : IsCPTP E) (hD : IsCPTP D)
    (C : ℝ) (hC : alphaCPTP d ≤ C) :
    let L_code := D.comp ((tensorPow M n).comp E)
    let g := diamondNorm ((transposeMap d_out).comp M)
    let ε := (1 / 2 : ℝ) * diamondNorm (LinearMap.id - L_code)
    (d : ℝ) * (1 - 2 * C * ε) ≤ g ^ n ∧
    (0 < n → ε < 1 / (2 * C) → 0 < C →
      (Real.log (d : ℝ) / Real.log 2) / (n : ℝ) ≤
        Real.log g / Real.log 2 +
        (1 / (n : ℝ)) * (Real.log (1 / (1 - 2 * C * ε)) / Real.log 2)) :=
  holevo_werner_triangle_converse hd hd_in hd_out M E D hM hE hD hC

/-- Corollary 1.2: Shared-marginal Lipschitz continuity of partial-transpose trace norm,
negativity, and logarithmic negativity when two bipartite states share a marginal on either
subsystem. -/
theorem transposition_negativity_continuity (d : ℕ) (hd : 2 ≤ d)
    (ρ₁ ρ₂ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hρ₁ : ρ₁.PosSemidef) (hρ₁_tr : ρ₁.trace = 1)
    (hρ₂ : ρ₂.PosSemidef) (hρ₂_tr : ρ₂.trace = 1)
    (hmarg : partialTrace₁ ρ₁ = partialTrace₁ ρ₂ ∨ partialTrace₂ ρ₁ = partialTrace₂ ρ₂)
    (C : ℝ) (hC : beta d ≤ C) :
    let Z := ρ₁ - ρ₂
    let rΓ : ℕ := (partialTranspose Z).rank
    let L := min (C * (d : ℝ)) (Real.sqrt ((rΓ : ℝ) / 2))
    |traceNorm (partialTranspose ρ₁) - traceNorm (partialTranspose ρ₂)| ≤
      traceNorm (partialTranspose Z) ∧
    traceNorm (partialTranspose Z) ≤ L * traceNorm Z ∧
    |negativity ρ₁ - negativity ρ₂| ≤ (1 / 2 : ℝ) * L * traceNorm Z ∧
    |logNegativity ρ₁ - logNegativity ρ₂| ≤ (1 / Real.log 2) * L * traceNorm Z :=
  shared_marginal_negativity_continuity hd hρ₁ hρ₁_tr hρ₂ hρ₂_tr hmarg hC

#print axioms transposition_dimension_chain
#print axioms transposition_unitary_classification
#print axioms transposition_low_dim_bounds
#print axioms transposition_universal_bound
#print axioms transposition_holevo_werner_converse
#print axioms transposition_negativity_continuity
