import HeningerRainsSloane

/-!
# Independent Kernel Audit Script for Heninger-Rains-Sloane (2006) Conjecture 2

Checks `#print axioms` on all headline and core module theorems and verifies exact
statement types and concrete non-vacuity instantiations. Every audited declaration must
depend strictly on the standard Lean 4 kernel axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace HeningerRainsSloane.Audit

open PowerSeries

-- ============================================================================
-- 1. Headline Theorems (`HeningerRainsSloane.MainTheorem`)
-- ============================================================================

#print axioms HeningerRainsSloane.theorem_1_heninger_rains_sloane_conjecture_2
#print axioms HeningerRainsSloane.theorem_1_cyclic_parity_extension
#print axioms HeningerRainsSloane.theorem_1_exists_field_and_primitive
#print axioms HeningerRainsSloane.theorem_2_translation_invariant_sets
#print axioms HeningerRainsSloane.theorem_2_translation_invariant_sets_vectorSpace
#print axioms HeningerRainsSloane.concrete_nonlinear_theorem_2_witness
#print axioms HeningerRainsSloane.concrete_theorem_1_m1_t1
#print axioms HeningerRainsSloane.concrete_theorem_1_m7_t5

-- ============================================================================
-- 2. Underlying Core Theorems Across All Four Proof Modules
-- ============================================================================

#print axioms HeningerRainsSloane.isIntegralPowerSeriesRoot_iff_exists_pow
#print axioms HeningerRainsSloane.eq_of_pow_eq_of_constantCoeff_eq_one
#print axioms HeningerRainsSloane.power_of_two_root_near_one
#print axioms HeningerRainsSloane.power_of_two_root_of_congruence
#print axioms HeningerRainsSloane.pow_two_pow_congruence_iff
#print axioms HeningerRainsSloane.isIntegralPowerSeriesRoot_two_pow_iff

#print axioms HeningerRainsSloane.sqfreeMonomial_linearIndependent
#print axioms HeningerRainsSloane.sqfreeMonomial_span_eq_top
#print axioms HeningerRainsSloane.RM_eq_reedMuller
#print axioms HeningerRainsSloane.RM_comp_affine
#print axioms HeningerRainsSloane.RM_orthogonal_compl
#print axioms HeningerRainsSloane.RM_weight_class_step
#print axioms HeningerRainsSloane.RM_weightSeries_congruence
#print axioms HeningerRainsSloane.RM_isIntegralPowerSeriesRoot

#print axioms HeningerRainsSloane.mem_reedMuller_of_finrank_periodSpace_ge
#print axioms HeningerRainsSloane.mem_RM_of_finrank_periodSpace_ge
#print axioms HeningerRainsSloane.reedMuller_weight_classes_modEq
#print axioms HeningerRainsSloane.translation_invariant_congruence_and_root
#print axioms HeningerRainsSloane.translation_invariant_RM_congruence_and_root

#print axioms HeningerRainsSloane.card_bitSupport_le
#print axioms HeningerRainsSloane.EBCH_translate
#print axioms HeningerRainsSloane.cyclicBCH_isCyclic
#print axioms HeningerRainsSloane.weightSeries_extendedCyclicBCH_eq_EBCH
#print axioms HeningerRainsSloane.EBCH_min_distance
#print axioms HeningerRainsSloane.dualCode_EBCH_le_reedMuller
#print axioms HeningerRainsSloane.reedMuller_le_EBCH
#print axioms HeningerRainsSloane.EBCH_congruence_and_root
#print axioms HeningerRainsSloane.extendedCyclicBCH_congruence_and_root

-- ============================================================================
-- 3. Statement-Type and Concrete Non-Vacuity Checks
-- ============================================================================

/-- Verify Theorem 1 statement type for arbitrary `F`, `m ≥ 1`, `1 ≤ t ≤ 2^(m-1)`. -/
example {F : Type*} [Field F] [Fintype F]
    {m t : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t) (htm : t ≤ 2 ^ (m - 1))
    (hcard : Fintype.card F = 2 ^ m) :
    let k := Nat.clog 2 (2 * t)
    let d' := 2 ^ k
    (1 ≤ k ∧ k ≤ m ∧ 2 ^ (k - 1) < 2 * t ∧ 2 * t ≤ d' ∧ 2 ^ m / d' = 2 ^ (m - k)) ∧
    (∀ w, (2 : ℤ) ^ (m - k + 1) ∣
      PowerSeries.coeff w
        (weightSeries (EBCHSet F t) - (1 + PowerSeries.X ^ d') ^ (2 ^ m / d'))) ∧
    ((2 : PowerSeries ℤ) ^ (m - k + 1) ∣
      weightSeries (EBCHSet F t) - (1 + PowerSeries.X ^ d') ^ (2 ^ m / d')) ∧
    IsIntegralPowerSeriesRoot (2 ^ m / d') (weightSeries (EBCHSet F t)) ∧
    (∃ g : PowerSeries ℤ, PowerSeries.constantCoeff g = 1 ∧
      g ^ (2 ^ m / d') = weightSeries (EBCHSet F t)) :=
  theorem_1_heninger_rains_sloane_conjecture_2 hm ht htm hcard

/-- Verify Theorem 2 statement type for arbitrary translation-invariant `A ⊇ RM r m`. -/
example (r m : ℕ) (hrm : r ≤ m)
    (A : Set ((Fin m → ZMod 2) → ZMod 2))
    (hA : ∀ a c, c ∈ A → (fun x => c (x + a)) ∈ A)
    (hr : ∀ c ∈ RM r m, c ∈ A) :
    (∀ w, (2 : ℤ) ^ (r + 1) ∣
      PowerSeries.coeff w
        (weightSeries A - weightSeries (RM r m : Set ((Fin m → ZMod 2) → ZMod 2)))) ∧
    (∀ w, (2 : ℤ) ^ (r + 1) ∣
      PowerSeries.coeff w (weightSeries A - (1 + PowerSeries.X ^ (2 ^ (m - r))) ^ (2 ^ r))) ∧
    ((2 : PowerSeries ℤ) ^ (r + 1) ∣
      weightSeries A - (1 + PowerSeries.X ^ (2 ^ (m - r))) ^ (2 ^ r)) ∧
    IsIntegralPowerSeriesRoot (2 ^ r) (weightSeries A) ∧
    (∃ g : PowerSeries ℤ, PowerSeries.constantCoeff g = 1 ∧ g ^ (2 ^ r) = weightSeries A) :=
  theorem_2_translation_invariant_sets r m hrm A hA hr

/-- Verify nonlinear witness for Theorem 2 (`RM(1, 3) ∪ orbit(x₀ x₁)`). -/
example :
    witnessQuad ∈ witnessNonlinearSet ∧
    (fun _ : Fin 3 → ZMod 2 => (1 : ZMod 2)) ∈ witnessNonlinearSet ∧
    (witnessQuad + fun _ => (1 : ZMod 2)) ∉ witnessNonlinearSet ∧
    ((2 : PowerSeries ℤ) ^ 2 ∣
      weightSeries witnessNonlinearSet - (1 + PowerSeries.X ^ 4) ^ 2) ∧
    IsIntegralPowerSeriesRoot 2 (weightSeries witnessNonlinearSet) :=
  concrete_nonlinear_theorem_2_witness

/-- Verify endpoint witness `m = 1, t = 1` over `ZMod 2`. -/
example :
    Nat.clog 2 2 = 1 ∧
    ((2 : PowerSeries ℤ) ^ 1 ∣
      weightSeries (EBCHSet (ZMod 2) 1) - (1 + PowerSeries.X ^ 2) ^ 1) ∧
    IsIntegralPowerSeriesRoot 1 (weightSeries (EBCHSet (ZMod 2) 1)) :=
  concrete_theorem_1_m1_t1

/-- Verify length-128 witness `m = 7, t = 5` (`d' = 16`, root order `8`, modulus `16`). -/
example :
    Nat.clog 2 10 = 4 ∧
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 2) (α : Fˣ),
      Fintype.card F = 128 ∧
      orderOf α = 127 ∧
      (∀ c ∈ extendedCyclicBCH α 127 5, c ≠ 0 → 10 ≤ hammingWeight c) ∧
      ((2 : PowerSeries ℤ) ^ 4 ∣
        weightSeries (extendedCyclicBCH α 127 5 :
            Set (Option (Fin 127) → ZMod 2)) -
          (1 + PowerSeries.X ^ 16) ^ 8) ∧
      IsIntegralPowerSeriesRoot 8
        (weightSeries (extendedCyclicBCH α 127 5 :
          Set (Option (Fin 127) → ZMod 2))) :=
  concrete_theorem_1_m7_t5

end HeningerRainsSloane.Audit
