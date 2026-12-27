module

public import DrumondTerraCunha

/-!
# Finite-time disentanglement and local unitary dynamics on bipartite quantum systems

This module proves the five theorems matching `Challenge.lean`, backed by the complete
`DrumondTerraCunha` formalization of [the manuscript](https://doi.org/10.5281/zenodo.25025785).
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder Topology
open DrumondTerraCunha

private lemma isLocalUnitaryFamily_iff {dA dB : ℕ}
    (Λ : Set.Ici (0 : ℝ) → (Op dA dB →ₗ[ℂ] Op dA dB)) :
    IsLocalUnitaryFamily Λ ↔ IsLocalUnitaryDynamics Λ := by
  refine forall_congr' fun t => ?_
  constructor
  · rintro ⟨UA, UB, h⟩
    refine ⟨UA, UB, ?_⟩
    ext X i j
    exact congrFun (congrFun (h X) i) j
  · rintro ⟨UA, UB, h⟩
    refine ⟨UA, UB, fun X => ?_⟩
    rw [h]
    rfl

/-- Theorem 1 (Universality of finite-time disentanglement, Drumond et al. PRA 93, 022313, 2016,
Conjecture 2). -/
theorem drumond_universality_of_ftd {dA dB : ℕ} (hA : 2 ≤ dA) (hB : 2 ≤ dB)
    (Λ : Set.Ici (0 : ℝ) → (Op dA dB →ₗ[ℂ] Op dA dB))
    (hCont : ∀ X : Op dA dB, Continuous fun t => Λ t X)
    (hCPTP : ∀ t : Set.Ici (0 : ℝ), IsCPTP (Λ t))
    (hInit : Λ ⟨0, Set.mem_Ici.mpr le_rfl⟩ = LinearMap.id) :
    (IsLocalUnitaryFamily Λ ↔ PreservesEntanglement Λ) ∧
    (PreservesEntanglement Λ ↔ NoFiniteTimeDisentanglement Λ) ∧
    (NoFiniteTimeDisentanglement Λ ↔ NoEntangledIntoInterior Λ) := by
  obtain ⟨h1, h2, h3⟩ := theorem_1_universality_of_ftd hA hB Λ hCont hCPTP hInit
  exact ⟨(isLocalUnitaryFamily_iff Λ).trans h1, h2, h3⟩

/-- Dimension-1 contrast: when `dA = 1` or `dB = 1`, every bipartite density operator is
separable. -/
theorem drumond_dim_one_separable {dA dB : ℕ} (h : dA = 1 ∨ dB = 1)
    {ρ : Op dA dB} (hρ : IsDensityOp ρ) :
    IsSeparable ρ :=
  theorem_1b_dim_one_separable h hρ

/-- Lemma 2 (White-noise separability boundary characterization). -/
theorem drumond_white_noise_boundary {dA dB : ℕ} (hA : 2 ≤ dA) (hB : 2 ≤ dB)
    {ω : Op dA dB} (hω : IsDensityOp ω) :
    IsSeparable (whiteNoiseMix ω) ∧
      (¬ IsInteriorSeparable (whiteNoiseMix ω) ↔ IsM2 hA hB ω) :=
  lemma_2_white_noise_boundary hA hB hω

/-- Corollary 4 (GKSL semigroup characterization). -/
theorem drumond_gksl_characterization {dA dB m : ℕ} (hA : 2 ≤ dA) (hB : 2 ≤ dB)
    {H : Op dA dB} (hH : H.IsHermitian) (A : Fin m → Op dA dB) :
    NoFiniteTimeDisentanglement (gkslSemigroup H A) ↔
      (∀ α : Fin m, ∃ c : ℂ, A α = c • (1 : Op dA dB)) ∧
      (∃ (HA : Matrix (Fin dA) (Fin dA) ℂ) (HB : Matrix (Fin dB) (Fin dB) ℂ),
        HA.IsHermitian ∧ HB.IsHermitian ∧ H = matKron HA 1 + matKron 1 HB) :=
  corollary_4_gksl_characterization hA hB hH A

/-- Proposition 5 (Weyl-Bell GKSL witness trace identity) and concrete `2 × 2` non-vacuity
witnesses. -/
theorem drumond_prop5_and_nonvacuity :
    (∀ {d m : ℕ} (hd : 2 ≤ d) (H : Op d d) (A : Fin m → Op d d),
      (∀ k : Fin d × Fin d, IsBlockPositive (prop5Witness hd k)) ∧
      (∀ k : Fin d × Fin d, IsSeparable (prop5State hd k)) ∧
      (∀ k : Fin d × Fin d, (prop5Witness hd k * prop5State hd k).trace = 0) ∧
      (∑ k : Fin d × Fin d, (prop5Witness hd k * gkslGenerator H A (prop5State hd k)).trace =
        (((2 * (((d : ℂ) ^ 2 - 1)))⁻¹)) *
          ∑ α : Fin m, ∑ k : Fin d × Fin d,
            (((prop5Witness hd k * A α - A α * prop5Witness hd k)ᴴ *
              (prop5Witness hd k * A α - A α * prop5Witness hd k)).trace))) ∧
    (∃ Λ : Set.Ici (0 : ℝ) → (Op 2 2 →ₗ[ℂ] Op 2 2),
      (∀ X, Continuous fun t => Λ t X) ∧
      (∀ t, IsCPTP (Λ t)) ∧
      Λ ⟨0, Set.mem_Ici.mpr le_rfl⟩ = LinearMap.id ∧
      NoFiniteTimeDisentanglement Λ) ∧
    (∃ Λ : Set.Ici (0 : ℝ) → (Op 2 2 →ₗ[ℂ] Op 2 2),
      (∀ X, Continuous fun t => Λ t X) ∧
      (∀ t, IsCPTP (Λ t)) ∧
      Λ ⟨0, Set.mem_Ici.mpr le_rfl⟩ = LinearMap.id ∧
      ¬ NoFiniteTimeDisentanglement Λ) :=
  ⟨fun hd H A => proposition_5_gksl_witness_identity hd H A,
   nonvacuity_local_unitary_2x2,
   nonvacuity_depolarizing_ftd_2x2⟩

#print axioms drumond_universality_of_ftd
#print axioms drumond_dim_one_separable
#print axioms drumond_white_noise_boundary
#print axioms drumond_gksl_characterization
#print axioms drumond_prop5_and_nonvacuity
