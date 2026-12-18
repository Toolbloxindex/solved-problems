module

public import TranspositionAlpha.MatrixAnalysis
public import TranspositionAlpha.Bipartite
public import TranspositionAlpha.Reduction
public import TranspositionAlpha.Unitary
public import TranspositionAlpha.UnitaryClass
public import TranspositionAlpha.Optimality
public import TranspositionAlpha.Quadratic
public import TranspositionAlpha.ScalarBounds
public import TranspositionAlpha.SecondMoment
public import TranspositionAlpha.Bernstein
public import TranspositionAlpha.Consequences

/-!
# Master Theorem 1 (`thm:main`): Uniform 0.6578 Transposition Bound, Exact Reductions, and Unitary Classification

This module assembles the complete main theorem (Theorem 1, Eq. 1.1, Parts (i)-(iii), and Table 1)
of the paper:
"A Uniform 0.6578 Transposition Bound for Trace-Annihilating Quantum Perturbations and
Unitary Maximizer Classification (Version 2.0)".
-/

open scoped Matrix MatrixOrder ComplexOrder Kronecker BigOperators

@[expose] public section

namespace TranspositionAlpha

/-- **Theorem 1, Eq. (1.1) (`eq:chain`)**: For every integer `d ≥ 2`,
`k_d = α_unitary(d) ≤ α_CPTP(d) = β_1(d) ≤ α_HPTA(d) = β(d) < 3289 / 5000 = 0.6578`. -/
theorem main_chain {d : ℕ} (hd : 2 ≤ d) :
    kVal d = alphaUnitary d ∧
    alphaUnitary d ≤ alphaCPTP d ∧
    alphaCPTP d = betaOne d ∧
    betaOne d ≤ alphaHPTA d ∧
    alphaHPTA d = beta d ∧
    beta d < 3289 / 5000 := by
  have h1 : kVal d = alphaUnitary d := (alphaUnitary_eq_kVal hd).symm
  have h2 : alphaUnitary d ≤ alphaCPTP d := alphaUnitary_le_alphaCPTP hd
  have h3 : alphaCPTP d = betaOne d := alphaCPTP_eq_betaOne hd
  have h4 : betaOne d ≤ alphaHPTA d := by
    rw [← h3]
    exact alphaCPTP_le_alphaHPTA hd
  have h5 : alphaHPTA d = beta d := alphaHPTA_eq_beta hd
  have h6 : beta d < 3289 / 5000 := beta_lt_3289_div_5000 hd
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- **Theorem 1, Part (i)**: For every `d ≥ 3`:
- A non-identity unitary channel `Ad_U` attains `a(id - Ad_U) = k_d` iff `σ(U)` is a rotated
  regular `d`-gon;
- The rank-two restriction `β_rank2(d)` equals `k_d`;
- Every rank-two extremizer of `β(d)` consists of two maximally entangled orthogonal eigenvectors
  related on `ℋ_1` by a unitary whose spectrum is a rotated regular `d`-gon. -/
theorem main_part_i {d : ℕ} (hd : 3 ≤ d) :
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
        X = (((traceNorm X / 2 : ℝ) : ℂ)) • (pureState p - pureState q)) := by
  refine ⟨fun U hU hne => unitary_maximizer_classification hd hU hne,
    betaRankTwo_eq_kVal (by omega),
    fun X hX hXne htr1 hrk hext => rankTwo_extremizer_classification hd hX hXne htr1 hrk hext⟩

/-- **Theorem 1, Part (ii)**:
- For `d = 2`, all constants in Eq. (1.1) equal `1/2`, attained by every non-identity qubit unitary;
- For `3 ≤ d ≤ 6`, the sharp Table 1 / Proposition 6.2 upper bounds hold, including
  `β(3) < 0.63275 < 2 / π`. -/
theorem main_part_ii :
    (kVal 2 = 1 / 2 ∧ alphaUnitary 2 = 1 / 2 ∧ alphaCPTP 2 = 1 / 2 ∧
      betaOne 2 = 1 / 2 ∧ alphaHPTA 2 = 1 / 2 ∧ beta 2 = 1 / 2) ∧
    (∀ U ∈ Matrix.unitaryGroup (Fin 2) ℂ, adUnitary U ≠ LinearMap.id →
      transpositionRatio (LinearMap.id - adUnitary U) = 1 / 2) ∧
    (beta 3 < 63275 / 100000 ∧ (63275 / 100000 : ℝ) < 2 / Real.pi) ∧
    beta 4 < 64568 / 100000 ∧
    beta 5 < 65122 / 100000 ∧
    beta 6 < 65402 / 100000 :=
  ⟨qubit_constants_eq_half,
   fun _ hU hne => qubit_unitary_transpositionRatio_eq_half hU hne,
   finite_bound_d3,
   finite_bound_d4,
   finite_bound_d5,
   finite_bound_d6⟩

/-- **Theorem 1, Part (iii)**: Universally over all `d ≥ 2`,
`2 / π ≤ α_CPTP^* ≤ α_HPTA^* ≤ 3289 / 5000 < 2 / 3 < 1 / √2`. -/
theorem main_part_iii :
    2 / Real.pi ≤ alphaCPTPStar ∧
    alphaCPTPStar ≤ alphaHPTAStar ∧
    alphaHPTAStar ≤ 3289 / 5000 ∧
    (3289 / 5000 : ℝ) < 2 / 3 ∧
    (2 / 3 : ℝ) < 1 / Real.sqrt 2 := by
  have hbdd_HPTA : BddAbove {r : ℝ | ∃ d : ℕ, 2 ≤ d ∧ r = alphaHPTA d} := by
    refine ⟨3289 / 5000, ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    rw [alphaHPTA_eq_beta hd]
    exact (beta_lt_3289_div_5000 hd).le
  have hbdd_CPTP : BddAbove {r : ℝ | ∃ d : ℕ, 2 ≤ d ∧ r = alphaCPTP d} := by
    refine ⟨3289 / 5000, ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    exact ((alphaCPTP_le_alphaHPTA hd).trans_eq (alphaHPTA_eq_beta hd)).trans
      (beta_lt_3289_div_5000 hd).le
  have h1 : 2 / Real.pi ≤ alphaCPTPStar := by
    rw [← sSup_kVal_eq_two_div_pi, alphaCPTPStar]
    have hne : {r : ℝ | ∃ d : ℕ, 2 ≤ d ∧ r = kVal d}.Nonempty := ⟨kVal 2, 2, le_rfl, rfl⟩
    refine csSup_le hne ?_
    rintro _ ⟨d, hd, rfl⟩
    have hk : kVal d ≤ alphaCPTP d := by
      rw [← alphaUnitary_eq_kVal hd]; exact alphaUnitary_le_alphaCPTP hd
    exact hk.trans (le_csSup hbdd_CPTP ⟨d, hd, rfl⟩)
  have h2 : alphaCPTPStar ≤ alphaHPTAStar := by
    rw [alphaCPTPStar, alphaHPTAStar]
    have hne : {r : ℝ | ∃ d : ℕ, 2 ≤ d ∧ r = alphaCPTP d}.Nonempty :=
      ⟨alphaCPTP 2, 2, le_rfl, rfl⟩
    refine csSup_le hne ?_
    rintro _ ⟨d, hd, rfl⟩
    exact (alphaCPTP_le_alphaHPTA hd).trans (le_csSup hbdd_HPTA ⟨d, hd, rfl⟩)
  have h3 : alphaHPTAStar ≤ 3289 / 5000 := by
    rw [alphaHPTAStar]
    have hne : {r : ℝ | ∃ d : ℕ, 2 ≤ d ∧ r = alphaHPTA d}.Nonempty :=
      ⟨alphaHPTA 2, 2, le_rfl, rfl⟩
    refine csSup_le hne ?_
    rintro _ ⟨d, hd, rfl⟩
    rw [alphaHPTA_eq_beta hd]
    exact (beta_lt_3289_div_5000 hd).le
  have h4 : (3289 / 5000 : ℝ) < 2 / 3 := by norm_num
  have h5 : (2 / 3 : ℝ) < 1 / Real.sqrt 2 := by
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [lt_div_iff₀ hsqrt2_pos]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **Master Theorem 1 (`thm:main`)**: Complete statement combining Eq. (1.1) and Parts (i), (ii),
and (iii) of Theorem 1 in `paper.tex`. -/
theorem theorem_1 :
    (∀ d : ℕ, 2 ≤ d →
      kVal d = alphaUnitary d ∧
      alphaUnitary d ≤ alphaCPTP d ∧
      alphaCPTP d = betaOne d ∧
      betaOne d ≤ alphaHPTA d ∧
      alphaHPTA d = beta d ∧
      beta d < 3289 / 5000) ∧
    (∀ d : ℕ, 3 ≤ d →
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
          X = (((traceNorm X / 2 : ℝ) : ℂ)) • (pureState p - pureState q))) ∧
    ((kVal 2 = 1 / 2 ∧ alphaUnitary 2 = 1 / 2 ∧ alphaCPTP 2 = 1 / 2 ∧
        betaOne 2 = 1 / 2 ∧ alphaHPTA 2 = 1 / 2 ∧ beta 2 = 1 / 2) ∧
      (∀ U ∈ Matrix.unitaryGroup (Fin 2) ℂ, adUnitary U ≠ LinearMap.id →
        transpositionRatio (LinearMap.id - adUnitary U) = 1 / 2) ∧
      (beta 3 < 63275 / 100000 ∧ (63275 / 100000 : ℝ) < 2 / Real.pi) ∧
      beta 4 < 64568 / 100000 ∧
      beta 5 < 65122 / 100000 ∧
      beta 6 < 65402 / 100000) ∧
    (2 / Real.pi ≤ alphaCPTPStar ∧
      alphaCPTPStar ≤ alphaHPTAStar ∧
      alphaHPTAStar ≤ 3289 / 5000 ∧
      (3289 / 5000 : ℝ) < 2 / 3 ∧
      (2 / 3 : ℝ) < 1 / Real.sqrt 2) :=
  ⟨fun _ hd => main_chain hd,
   fun _ hd => main_part_i hd,
   main_part_ii,
   main_part_iii⟩

/-- Quantitative gap closure from the Abstract: `3289/5000 = 0.6578` closes more than `69.95%`
of the gap between `1 / √2` and `2 / π`. -/
theorem gap_closed_gt_6995_percent :
    (6995 / 10000 : ℝ) < (1 / Real.sqrt 2 - 3289 / 5000) / (1 / Real.sqrt 2 - 2 / Real.pi) := by
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_lt : Real.sqrt 2 < 1414214 / 1000000 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hpi_gt : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_lt : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hinv_gt : (1000000 / 1414214 : ℝ) < 1 / Real.sqrt 2 := by
    rw [div_lt_div_iff₀ (by norm_num) hsqrt2_pos]; linarith
  have h2pi_lt : 2 / Real.pi < (2 / 3.141592 : ℝ) := by
    rw [div_lt_div_iff₀ Real.pi_pos (by norm_num)]; linarith
  have h2pi_gt : (2 / 3.141593 : ℝ) < 2 / Real.pi := by
    rw [div_lt_div_iff₀ (by norm_num) Real.pi_pos]; linarith
  have hgap_pos : 0 < 1 / Real.sqrt 2 - 2 / Real.pi := by linarith
  rw [lt_div_iff₀ hgap_pos]
  linarith

end TranspositionAlpha
