import DrumondTerraCunha

/-!
# Axiom and Statement Audit for DrumondTerraCunha

Verifies that every exported theorem across all five library modules compiles with
standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`) and matches
the intended mathematical statements of Drumond, Duarte, Terra Cunha & Nemes
(Phys. Rev. A 93, 022313, 2016, Conjecture 2).
-/

open scoped Matrix
open DrumondTerraCunha

-- ============================================================================
-- 1. Explicit Headline Signature Checks
-- ============================================================================

example {dA dB : ℕ} (hA : 2 ≤ dA) (hB : 2 ≤ dB)
    (Λ : Set.Ici (0 : ℝ) → (Op dA dB →ₗ[ℂ] Op dA dB))
    (hCont : ∀ X : Op dA dB, Continuous fun t => Λ t X)
    (hCPTP : ∀ t : Set.Ici (0 : ℝ), IsCPTP (Λ t))
    (hInit : Λ ⟨0, Set.mem_Ici.mpr le_rfl⟩ = LinearMap.id) :
    (IsLocalUnitaryDynamics Λ ↔ PreservesEntanglement Λ) ∧
    (PreservesEntanglement Λ ↔ NoFiniteTimeDisentanglement Λ) ∧
    (NoFiniteTimeDisentanglement Λ ↔ NoEntangledIntoInterior Λ) :=
  theorem_1_universality_of_ftd hA hB Λ hCont hCPTP hInit

example {dA dB : ℕ} (hA : 2 ≤ dA) (hB : 2 ≤ dB)
    (Λ : Set.Ici (0 : ℝ) → (Op dA dB →ₗ[ℂ] Op dA dB))
    (hCont : ∀ X : Op dA dB, Continuous fun t => Λ t X)
    (hCPTP : ∀ t : Set.Ici (0 : ℝ), IsCPTP (Λ t))
    (hInit : Λ ⟨0, Set.mem_Ici.mpr le_rfl⟩ = LinearMap.id) :
    NoFiniteTimeDisentanglement Λ ↔ IsLocalUnitaryDynamics Λ :=
  theorem_1_no_ftd_iff_local_unitary hA hB Λ hCont hCPTP hInit

example {dA dB : ℕ} (h : dA = 1 ∨ dB = 1) {ρ : Op dA dB} (hρ : IsDensityOp ρ) :
    IsSeparable ρ :=
  theorem_1b_dim_one_separable h hρ

example {dA dB : ℕ} (hA : 2 ≤ dA) (hB : 2 ≤ dB)
    {ω : Op dA dB} (hω : IsDensityOp ω) :
    IsSeparable (whiteNoiseMix ω) ∧
      (¬ IsInteriorSeparable (whiteNoiseMix ω) ↔ IsM2 hA hB ω) :=
  lemma_2_white_noise_boundary hA hB hω

example {dA dB : ℕ} (hA : 2 ≤ dA) (hB : 2 ≤ dB) :
    ∃ U : Set (SuperOp dA dB),
      IsOpen U ∧ (1 : SuperOp dA dB) ∈ U ∧
      ∀ Φ : Op dA dB →ₗ[ℂ] Op dA dB,
        IsCPTP Φ → superOpMatrix Φ ∈ U →
        (∀ ρ : Op dA dB, IsEntangled ρ → ¬ IsInteriorSeparable (Φ ρ)) →
        IsLocalUnitaryChannel Φ :=
  lemma_3_rigidity_near_id hA hB

example {dA dB m : ℕ} (hA : 2 ≤ dA) (hB : 2 ≤ dB)
    {H : Op dA dB} (hH : H.IsHermitian) (A : Fin m → Op dA dB) :
    NoFiniteTimeDisentanglement (gkslSemigroup H A) ↔
      (∀ α : Fin m, ∃ c : ℂ, A α = c • (1 : Op dA dB)) ∧
      (∃ (HA : Matrix (Fin dA) (Fin dA) ℂ) (HB : Matrix (Fin dB) (Fin dB) ℂ),
        HA.IsHermitian ∧ HB.IsHermitian ∧ H = matKron HA 1 + matKron 1 HB) :=
  corollary_4_gksl_characterization hA hB hH A

example {d m : ℕ} (hd : 2 ≤ d) (H : Op d d) (A : Fin m → Op d d) :
    (∀ k : Fin d × Fin d, IsBlockPositive (prop5Witness hd k)) ∧
    (∀ k : Fin d × Fin d, IsSeparable (prop5State hd k)) ∧
    (∀ k : Fin d × Fin d, (prop5Witness hd k * prop5State hd k).trace = 0) ∧
    (∑ k : Fin d × Fin d, (prop5Witness hd k * gkslGenerator H A (prop5State hd k)).trace =
      (((2 * (((d : ℂ) ^ 2 - 1)))⁻¹)) *
        ∑ α : Fin m, ∑ k : Fin d × Fin d,
          (((prop5Witness hd k * A α - A α * prop5Witness hd k)ᴴ *
            (prop5Witness hd k * A α - A α * prop5Witness hd k)).trace)) :=
  proposition_5_gksl_witness_identity hd H A

example :
    ∃ Λ : Set.Ici (0 : ℝ) → (Op 2 2 →ₗ[ℂ] Op 2 2),
      (∀ X, Continuous fun t => Λ t X) ∧
      (∀ t, IsCPTP (Λ t)) ∧
      Λ ⟨0, Set.mem_Ici.mpr le_rfl⟩ = LinearMap.id ∧
      NoFiniteTimeDisentanglement Λ :=
  nonvacuity_local_unitary_2x2

example :
    ∃ Λ : Set.Ici (0 : ℝ) → (Op 2 2 →ₗ[ℂ] Op 2 2),
      (∀ X, Continuous fun t => Λ t X) ∧
      (∀ t, IsCPTP (Λ t)) ∧
      Λ ⟨0, Set.mem_Ici.mpr le_rfl⟩ = LinearMap.id ∧
      ¬ NoFiniteTimeDisentanglement Λ :=
  nonvacuity_depolarizing_ftd_2x2

-- ============================================================================
-- 2. Axiom Prints for Every Exported Theorem Across All 5 Modules
-- ============================================================================

-- Module 1: DrumondTerraCunha.Basic
#print axioms DrumondTerraCunha.one_mem_interior_sepConeSet
#print axioms DrumondTerraCunha.mem_interior_sepStates_iff_mem_interior_sepCone
#print axioms DrumondTerraCunha.maxMixed_isInteriorSeparable
#print axioms DrumondTerraCunha.blend_interior_sepCone
#print axioms DrumondTerraCunha.blend_interior_sepStates
#print axioms DrumondTerraCunha.sepStatesSet_isCompact
#print axioms DrumondTerraCunha.sepStatesSet_isClosed
#print axioms DrumondTerraCunha.schmidt_decomposition

-- Module 2: DrumondTerraCunha.Lemma2
#print axioms DrumondTerraCunha.z3PhaseAvg_eq
#print axioms DrumondTerraCunha.one_add_two_projVec_sep_and_interior
#print axioms DrumondTerraCunha.whiteNoiseMix_isSeparable
#print axioms DrumondTerraCunha.sixPauli_two_design
#print axioms DrumondTerraCunha.supporting_ray_uniqueness_bell0
#print axioms DrumondTerraCunha.hermOp_riesz_repr
#print axioms DrumondTerraCunha.exists_supporting_witness
#print axioms DrumondTerraCunha.lemma_2_white_noise_boundary

-- Module 3: DrumondTerraCunha.Channel
#print axioms DrumondTerraCunha.IsCompletelyPositive.exists_kraus
#print axioms DrumondTerraCunha.IsCPTP.exists_kraus
#print axioms DrumondTerraCunha.exists_nhds_id_invertible
#print axioms DrumondTerraCunha.isCompletelyPositive_isClosed
#print axioms DrumondTerraCunha.localUnitarySuperOpSet_isClosed

-- Module 4: DrumondTerraCunha.Lemma3
#print axioms DrumondTerraCunha.bip_shift_clock_average
#print axioms DrumondTerraCunha.preserves_M2_of_invertible
#print axioms DrumondTerraCunha.unitary_of_preserves_M2
#print axioms DrumondTerraCunha.localUnitary_of_unitary_near_id
#print axioms DrumondTerraCunha.lemma_3_rigidity_near_id

-- Module 5: DrumondTerraCunha.MainTheorem
#print axioms DrumondTerraCunha.theorem_1_universality_of_ftd
#print axioms DrumondTerraCunha.theorem_1_no_ftd_iff_local_unitary
#print axioms DrumondTerraCunha.theorem_1b_dim_one_separable
#print axioms DrumondTerraCunha.gkslSemigroup_isCPTP
#print axioms DrumondTerraCunha.corollary_4_gksl_characterization
#print axioms DrumondTerraCunha.proposition_5_gksl_witness_identity
#print axioms DrumondTerraCunha.nonvacuity_local_unitary_2x2
#print axioms DrumondTerraCunha.nonvacuity_depolarizing_ftd_2x2
