import AyyerGlauber

/-!
# Independent Audit Script for the 1D Disordered Asymmetric Glauber Formalization

Checks exact theorem types, non-vacuity control witnesses (`L = 1, 2, 3`), and kernel foundation
dependencies across the headline theorem and every core theorem from all five library modules.
Every declaration must depend strictly on standard Lean 4 kernel foundations
`[propext, Classical.choice, Quot.sound]`.
-/

namespace AyyerGlauber.Audit

-- ============================================================================
-- 1. Headline Theorem and Low-Length Controls (`AyyerGlauber.MainTheorem`)
-- ============================================================================

#print axioms AyyerGlauber.theorem_1_ayyer_conjecture_1
#print axioms AyyerGlauber.partitionPoly_one
#print axioms AyyerGlauber.stationaryWeightsInt_one
#print axioms AyyerGlauber.partitionPoly_two
#print axioms AyyerGlauber.stationaryWeightsInt_two
#print axioms AyyerGlauber.partitionPoly_three
#print axioms AyyerGlauber.scaledSpinMomentInt_three
#print axioms AyyerGlauber.evalReal_partitionPoly_three_ones
#print axioms AyyerGlauber.evalReal_partitionPoly_three_disordered

-- ============================================================================
-- 2. Underlying Core Theorems Across All Modules
-- ============================================================================

-- MarkovModel
#print axioms AyyerGlauber.hadamard_inversion
#print axioms AyyerGlauber.mulVec_eq_zero_iff_spinRecurrence
#print axioms AyyerGlauber.spinRecurrence_unique
#print axioms AyyerGlauber.stationaryDist_exists_unique

-- Pfaffian
#print axioms AyyerGlauber.omega_recurrence
#print axioms AyyerGlauber.unpaired_collision_sum_zero
#print axioms AyyerGlauber.paired_collision_sum
#print axioms AyyerGlauber.stationarySpinMoment_eq_pfaffian
#print axioms AyyerGlauber.topCoeff_bivector_pow

-- Residues
#print axioms AyyerGlauber.exterior_pole_affine
#print axioms AyyerGlauber.resMat_homogeneous
#print axioms AyyerGlauber.resMat_eq_pair_wedge
#print axioms AyyerGlauber.resMat_pair_ne_zero
#print axioms AyyerGlauber.resMat_eq_singleton_wedge
#print axioms AyyerGlauber.resMat_singleton_ne_zero
#print axioms AyyerGlauber.t_mul_pfaffian_omegaQ_mem_regSubring
#print axioms AyyerGlauber.partitionPoly_mul_stationarySpinMoment_mem_QPoly
#print axioms AyyerGlauber.partitionPoly_mul_stationaryDist_mem_QPoly
#print axioms AyyerGlauber.not_dvd_partitionPoly_mul_omega_singleton
#print axioms AyyerGlauber.not_dvd_partitionPoly_mul_omega_pair

-- Localization
#print axioms AyyerGlauber.occMoment_stationaryDist_recurrence
#print axioms AyyerGlauber.occMoment_stationaryDist_mem_D0Subring
#print axioms AyyerGlauber.eval_eq_sum_occMoment
#print axioms AyyerGlauber.stationaryDist_mem_D0Subring
#print axioms AyyerGlauber.mem_range_algebraMap_of_mem_D0_of_mem_QPoly
#print axioms AyyerGlauber.partitionPoly_mul_stationaryDist_mem_RatePoly
#print axioms AyyerGlauber.two_pow_dvd_hadamard_scaledSpinMomentInt

-- MainTheorem
#print axioms AyyerGlauber.stationaryWeightsInt_mulVec
#print axioms AyyerGlauber.sum_stationaryWeightsInt
#print axioms AyyerGlauber.isPrimitive_partitionPoly
#print axioms AyyerGlauber.stationaryWeightsInt_primitive
#print axioms AyyerGlauber.partitionPoly_dvd_of_clears
#print axioms AyyerGlauber.stationaryWeightsInt_unique_of_primitive
#print axioms AyyerGlauber.evalReal_partitionPoly
#print axioms AyyerGlauber.evalReal_partitionPoly_pos

-- ============================================================================
-- 3. Explicit Statement & Type Checks (Non-Vacuity Verification)
-- ============================================================================

/-- Exact headline type signature check for `theorem_1_ayyer_conjecture_1`. -/
example (L : ℕ) (hL : 1 ≤ L) :
    (generatorMatrixPoly L).mulVec (stationaryWeightsInt L) = 0 ∧
    (∑ η : Config L, stationaryWeightsInt L η = partitionPoly L) ∧
    (∀ η : Config L,
      algebraMap (RatePoly L) (RateField L) (stationaryWeightsInt L η) =
        algebraMap (RatePoly L) (RateField L) (partitionPoly L) * stationaryDist L η) ∧
    (∀ d : RatePoly L, (∀ η : Config L, d ∣ stationaryWeightsInt L η) → IsUnit d) ∧
    (∀ D : RatePoly L,
      (∀ η : Config L, ∃ N : RatePoly L,
        algebraMap (RatePoly L) (RateField L) D * stationaryDist L η =
          algebraMap (RatePoly L) (RateField L) N) →
      partitionPoly L ∣ D) ∧
    (∀ w : Config L → RatePoly L,
      (generatorMatrixPoly L).mulVec w = 0 →
      (∀ d : RatePoly L, (∀ η : Config L, d ∣ w η) → IsUnit d) →
      (0 < evalReal L (fun _ => 1) (fun _ => 1) (∑ η : Config L, w η)) →
      w = stationaryWeightsInt L ∧ ∑ η : Config L, w η = partitionPoly L) ∧
    (∀ α β : Fin L → ℝ, (∀ i, 0 < α i) → (∀ i, 0 < β i) →
      evalReal L α β (partitionPoly L) =
        (∏ i : Fin L, (α i + β i)) *
          ∏ p ∈ pairFinset L, (α p.1 + β p.1 + α p.2 + β p.2) ∧
      0 < evalReal L α β (partitionPoly L)) :=
  theorem_1_ayyer_conjecture_1 L hL

/-- Check concrete `L = 1` control. -/
example :
    partitionPoly 1 = αPoly 1 0 + βPoly 1 0 ∧
    stationaryWeightsInt 1 = weightsOne :=
  ⟨partitionPoly_one, stationaryWeightsInt_one⟩

/-- Check concrete `L = 2` control. -/
example :
    partitionPoly 2 = sPoly 2 0 * sPoly 2 1 * (sPoly 2 0 + sPoly 2 1) ∧
    stationaryWeightsInt 2 = weightsTwo :=
  ⟨partitionPoly_two, stationaryWeightsInt_two⟩

/-- Check concrete `L = 3` control (closed-form `Z_3`, all 8 scaled spin moments, and values). -/
example :
    partitionPoly 3 =
      sPoly 3 0 * sPoly 3 1 * sPoly 3 2 *
        (sPoly 3 0 + sPoly 3 1) * (sPoly 3 0 + sPoly 3 2) * (sPoly 3 1 + sPoly 3 2) ∧
    scaledSpinMomentInt 3 = scaledSpinThree ∧
    evalReal 3 (fun _ => 1) (fun _ => 1) (partitionPoly 3) = 512 ∧
    evalReal 3 ![1, 2, 3] ![4, 5, 6] (partitionPoly 3) = 846720 :=
  ⟨partitionPoly_three, scaledSpinMomentInt_three,
   evalReal_partitionPoly_three_ones, evalReal_partitionPoly_three_disordered⟩

end AyyerGlauber.Audit
