module

public import RSWShuffling

/-!
# Commutativity classification and irrational eigenvalues for families of symmetrized shuffling operators

This module proves the five theorems matching `Challenge.lean`, backed by the complete
`RSWShuffling` formalization of [the manuscript](https://doi.org/10.5281/zenodo.25021058).
-/

@[expose] public section

open RSWShuffling

/-- Theorem 1 (Reiner-Saliola-Welker Conjecture 1.7 / Lafreniere Conjecture 140):
for every `n ≥ 1` and every pair of distinct nontrivial partitions `lam, gam : Nat.Partition n`,
`nu ℂ lam` and `nu ℂ gam` commute iff both are hooks or both have all parts at most `2`;
moreover, whenever commutativity fails, `nu ℝ lam` and `nu ℝ gam` already fail to commute
on the ordered-pair representation `rhoOrd n`. -/
theorem rsw_theorem_1_commutativity_classification {n : ℕ} (hn : 1 ≤ n)
    (lam gam : Nat.Partition n)
    (hne : lam ≠ gam) (hlam : IsNontrivial lam) (hgam : IsNontrivial gam) :
    (nu ℂ lam * nu ℂ gam = nu ℂ gam * nu ℂ lam ↔
      (IsHook lam ∧ IsHook gam) ∨ (HasPartsLeTwo lam ∧ HasPartsLeTwo gam)) ∧
    (¬ ((IsHook lam ∧ IsHook gam) ∨ (HasPartsLeTwo lam ∧ HasPartsLeTwo gam)) →
      evalRep (rhoOrd n) (nu ℝ lam) * evalRep (rhoOrd n) (nu ℝ gam) ≠
        evalRep (rhoOrd n) (nu ℝ gam) * evalRep (rhoOrd n) (nu ℝ lam)) :=
  theorem_1_commutativity_classification hn lam gam hne hlam hgam

/-- Theorem 2 (Irrationality of all size-three mixed shuffles):
1. For every `k ≥ 1` and `m ≥ 0`, `nu_{(3, 2^k, 1^m)}` has an irrational eigenvalue.
2. For `k = 1`, `m ≥ 1`, `5 + m ∉ {6, 13}`, two distinct irrational eigenvalues occur on `Λ³ V₀`.
3. For `k = 1`, `5 + m ∈ {5, 6, 13}`, two distinct irrational eigenvalues occur on `Λ² V₀`. -/
theorem rsw_theorem_2_triple_irrational :
    (∀ k m : ℕ, 1 ≤ k → HasIrrationalEigenvalue (tripleFamilyPartition k m)) ∧
    (∀ m : ℕ, 1 ≤ m → 5 + m ≠ 6 → 5 + m ≠ 13 →
      ∃ μ₁ μ₂ : ℝ, μ₁ ≠ μ₂ ∧ Irrational μ₁ ∧ Irrational μ₂ ∧
        (∃ w₁ : AltVec (5 + m) 3, w₁ ≠ 0 ∧ projAlt (5 + m) 2 w₁ = w₁ ∧
          evalRep (rhoAlt (5 + m) 3) (nu ℝ (tripleFamilyPartition 1 m)) w₁ = μ₁ • w₁) ∧
        (∃ w₂ : AltVec (5 + m) 3, w₂ ≠ 0 ∧ projAlt (5 + m) 2 w₂ = w₂ ∧
          evalRep (rhoAlt (5 + m) 3) (nu ℝ (tripleFamilyPartition 1 m)) w₂ = μ₂ • w₂)) ∧
    (∀ m : ℕ, (5 + m = 5 ∨ 5 + m = 6 ∨ 5 + m = 13) →
      ∃ μ₁ μ₂ : ℝ, μ₁ ≠ μ₂ ∧ Irrational μ₁ ∧ Irrational μ₂ ∧
        (∃ w₁ : AltVec (3 + 2 * 1 + m) 2, w₁ ≠ 0 ∧ projAlt (3 + 2 * 1 + m) 1 w₁ = w₁ ∧
          evalRep (rhoAlt (3 + 2 * 1 + m) 2) (nu ℝ (tripleFamilyPartition 1 m)) w₁ = μ₁ • w₁) ∧
        (∃ w₂ : AltVec (3 + 2 * 1 + m) 2, w₂ ≠ 0 ∧ projAlt (3 + 2 * 1 + m) 1 w₂ = w₂ ∧
          evalRep (rhoAlt (3 + 2 * 1 + m) 2) (nu ℝ (tripleFamilyPartition 1 m)) w₂ = μ₂ • w₂)) :=
  theorem_2_triple_irrational

/-- Theorem 3 (Irrationality in the size-four family `(4, 2^k, 1^m)`):
(a) for every `k ≥ 1`, both `(4, 2^k)` and `(4, 2^k, 1)` have an irrational eigenvalue;
(b) for every fixed `m ≥ 0` and `k ≥ 1` with `fixedMThreshold m ≤ 4 + 2k + m`, `(4, 2^k, 1^m)`
    has an irrational eigenvalue;
(c) along the affine ray `(k, m) = (3t, 8t)` for every `t ≥ 1`, `(4, 2^{3t}, 1^{8t})` has an
    irrational eigenvalue. -/
theorem rsw_theorem_3_four_irrational :
    (∀ k : ℕ, 1 ≤ k → HasIrrationalEigenvalue (fourFamilyPartition k 0) ∧
      HasIrrationalEigenvalue (fourFamilyPartition k 1)) ∧
    (∀ m : ℕ, ∀ k : ℕ, 1 ≤ k → fixedMThreshold m ≤ 4 + 2 * k + m →
      HasIrrationalEigenvalue (fourFamilyPartition k m)) ∧
    (∀ t : ℕ, 1 ≤ t → HasIrrationalEigenvalue (fourFamilyPartition (3 * t) (8 * t))) :=
  theorem_3_four_irrational

/-- Theorem 4 (Symmetric discriminant, divisor criterion, and asymptotic density one):
in the family `(4, 2^k, 1^m)`:
1. Integral spectrum forces `F_fourSym (4 + 2k + m) k` to be a perfect square.
2. For `n ≥ 6` and `k ≥ 1`, `IsSquare (F_fourSym n k)` holds iff the exact divisor criterion
   with target `C_four n = 5400 (n - 4)^2 (n + 3) (n - 2)` has a solution.
3. For every `N`, at most `48 (N + 3) (1 + log (N + 3))^15` pairs up to `N` have integral spectrum.
4. Irrational-spectrum types have asymptotic density `1`. -/
theorem rsw_theorem_4_four_density_one :
    (∀ k m : ℕ, 1 ≤ k → HasIntegralSpectrum (fourFamilyPartition k m) →
      IsSquare (F_fourSym (4 + 2 * k + m) k)) ∧
    (∀ n k : ℕ, 6 ≤ n → 1 ≤ k →
      (IsSquare (F_fourSym n k) ↔
        ∃ u v : ℕ, 0 < u ∧ u < v ∧ u * v = C_four n ∧
          4 * (a0_four n) ^ 2 * k + 2 * b0_four n + u = v ∧
          (2 * a0_four n) ∣ (u + v))) ∧
    (∀ N : ℕ, ((fourIntegralPairs N).card : ℝ) ≤
      48 * ((N : ℝ) + 3) * (1 + Real.log ((N : ℝ) + 3)) ^ 15) ∧
    Filter.Tendsto
      (fun N : ℕ => ((fourIrrationalPairs N).card : ℝ) / ((fourAdmissiblePairs N).card : ℝ))
      Filter.atTop (nhds 1) :=
  theorem_4_four_density_one

/-- Concrete small-deck non-vacuity witnesses at `n = 5, 7, 18`:
noncommuting nontrivial pair on `rhoOrd 5`, irrationality of `(4, 2^3, 1^8)` despite
`F_fourSym 18 3 = 852^2`, and non-integral spectrum of `(4, 2, 1)`. -/
theorem rsw_nonvacuity_controls :
    (∃ lam gam : Nat.Partition 5,
      lam ≠ gam ∧ IsNontrivial lam ∧ IsNontrivial gam ∧
      nu ℂ lam * nu ℂ gam ≠ nu ℂ gam * nu ℂ lam ∧
      evalRep (rhoOrd 5) (nu ℝ lam) * evalRep (rhoOrd 5) (nu ℝ gam) ≠
        evalRep (rhoOrd 5) (nu ℝ gam) * evalRep (rhoOrd 5) (nu ℝ lam)) ∧
    HasIrrationalEigenvalue (fourFamilyPartition 3 8) ∧
    IsSquare (F_fourSym 18 3) ∧
    (1, 1) ∈ fourAdmissiblePairs 7 ∧
    ¬ HasIntegralSpectrum (fourFamilyPartition 1 1) :=
  ⟨⟨tripleFamilyPartition 1 0, matchingPartition 5 2 (by decide), nonvacuity_noncomm_5⟩,
   nonvacuity_four_small.2.2.1,
   nonvacuity_four_small.2.2.2,
   nonvacuity_four_density.1,
   nonvacuity_four_density.2.1⟩

#print axioms rsw_theorem_1_commutativity_classification
#print axioms rsw_theorem_2_triple_irrational
#print axioms rsw_theorem_3_four_irrational
#print axioms rsw_theorem_4_four_density_one
#print axioms rsw_nonvacuity_controls
