import CrampeVinetZaimi

/-!
# Audit Script for the Crampe-Vinet-Zaimi & Classical Racah Formalization

Verifies `#print axioms` and concrete non-vacuity instantiations for all four headline theorems
and their underlying module theorems. Every declaration must depend strictly on the standard
Lean 4 kernel axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace CrampeVinetZaimi.Audit

-- ============================================================================
-- 1. Headline Theorems (`CrampeVinetZaimi.MainTheorems`)
-- ============================================================================

#print axioms CrampeVinetZaimi.theorem_1_generic_ratFunc
#print axioms CrampeVinetZaimi.theorem_1_generic_cofinite
#print axioms CrampeVinetZaimi.theorem_1_concrete_spin_half_ratFunc

#print axioms CrampeVinetZaimi.theorem_2_quantum_conjecture_4_2_disproof
#print axioms CrampeVinetZaimi.theorem_2_concrete_witness_m3

#print axioms CrampeVinetZaimi.theorem_3_classical_racah_conjecture_2_1_disproof
#print axioms CrampeVinetZaimi.theorem_3_concrete_witness_s6

#print axioms CrampeVinetZaimi.theorem_4_exact_casimir_repair
#print axioms CrampeVinetZaimi.theorem_4_separation_conjecture_4_1_vs_4_2
#print axioms CrampeVinetZaimi.theorem_4_concrete_repair_spin_half
#print axioms CrampeVinetZaimi.theorem_4_concrete_repair_spin_one

-- ============================================================================
-- 2. Underlying Core Theorems Across Modules
-- ============================================================================

#print axioms CrampeVinetZaimi.crampe_vinet_zaimi_theorem_1_ratFunc
#print axioms CrampeVinetZaimi.crampe_vinet_zaimi_theorem_1_cofinite
#print axioms CrampeVinetZaimi.awBlock_bijective_of_generic
#print axioms CrampeVinetZaimi.awFull_bijective_of_generic
#print axioms CrampeVinetZaimi.crampe_vinet_zaimi_theorem_2
#print axioms CrampeVinetZaimi.awBlock_character_casimir_discrepancy
#print axioms CrampeVinetZaimi.crampe_poulain_dandecy_vinet_theorem_3
#print axioms CrampeVinetZaimi.racah_spin6_counterexample
#print axioms CrampeVinetZaimi.awBlockRepairedEquiv
#print axioms CrampeVinetZaimi.crampe_vinet_zaimi_separation_j72

-- ============================================================================
-- 3. Concrete Non-Vacuity Witnesses (Type & Statement Checks)
-- ============================================================================

/-- Check concrete `s = 6` Racah counterexample (`n = 3`, `x = 7`, `dim > 169`). -/
example :
    pellSpin 1 = 6 ∧ pellInter 1 = 7 ∧
    χ_racah_block 1 (le_refl 1) (rbA 6) = 56 ∧
    χ_racah_block 1 (le_refl 1) (rbB 6) = 56 ∧
    χ_racah_block 1 (le_refl 1) (rbC 6) = 42 ∧
    ¬ Function.Injective (φ_racah_block 6) ∧
    ¬ Function.Injective (φ_racah_full 12 12 12) ∧
    169 < Module.finrank ℂ (RacahBlock 6) :=
  theorem_3_concrete_witness_s6

/-- Check concrete `m = 3` (`j = 7/2`) quantum separation of Conj. 4.1 vs Conj. 4.2 + repair. -/
example :
    ∃ (q : ℝ) (hq : 1 < q),
      (6531 / 5000 : ℝ) < q ∧ q < (130621 / 100000 : ℝ) ∧
      Function.Bijective (φ_aw_full (notRootOfUnity_realUnits hq) 7 7 7) ∧
      ¬ Function.Injective
          (φ_aw_block (notRootOfUnity_realUnits hq) 7 7 7 7 (equal_halfint_mem_totalSpins 3)) ∧
      64 < Module.finrank ℂ (AWBlock ℂ (realUnits hq) 7 7 7 7) ∧
      Function.Bijective
          (φ_aw_repaired (notRootOfUnity_realUnits hq) 7 7 7 7 (equal_halfint_mem_totalSpins 3)) :=
  theorem_4_separation_conjecture_4_1_vs_4_2

/-- Check concrete small-spin Casimir repair (`j = 1/2` and `j = 1` at `q = 2`). -/
example :
    let hq2 : (1 : ℝ) < 2 := by norm_num
    blockDim 1 1 1 1 = 2 ∧
    Function.Bijective
      (φ_aw_repaired (notRootOfUnity_realUnits hq2) 1 1 1 1 (equal_spin_mem_totalSpins 1)) :=
  theorem_4_concrete_repair_spin_half

example :
    let hq2 : (1 : ℝ) < 2 := by norm_num
    blockDim 2 2 2 2 = 3 ∧
    Function.Bijective
      (φ_aw_repaired (notRootOfUnity_realUnits hq2) 2 2 2 2 (equal_spin_mem_totalSpins 2)) :=
  theorem_4_concrete_repair_spin_one

/-- Check concrete `RatFunc ℂ` (`ℂ(q)`) generic isomorphism at `j₁ = j₂ = j₃ = 1/2`. -/
example :
    1 ∈ totalSpins 1 1 1 ∧
    blockDim 1 1 1 1 = 2 ∧
    Function.Bijective (φ_aw_full notRootOfUnity_qRF 1 1 1) ∧
    Function.Bijective
      (φ_aw_block notRootOfUnity_qRF 1 1 1 1 (equal_spin_mem_totalSpins 1)) :=
  theorem_1_concrete_spin_half_ratFunc

/-- Check concrete `m = 3` (`j = 7/2`) explicit Casimir discrepancy on the 1D character. -/
example :
    ∃ (q : ℝ) (hq : 1 < q),
      (6531 / 5000 : ℝ) < q ∧ q < (130621 / 100000 : ℝ) ∧
      (∃ χ : AWBlock ℂ (realUnits hq) 7 7 7 7 →ₐ[ℂ] ℂ,
        χ (awbA ℂ (realUnits hq) 7 7 7 7) = chi (realUnits hq) 8 ∧
        χ (awOmega (realUnits hq)
            (awA0 (realUnits hq) 7 7 7 7)
            (awB0 (realUnits hq) 7 7 7 7)
            (awC0 (realUnits hq) 7 7 7 7)
            (awbA ℂ (realUnits hq) 7 7 7 7)
            (awbB ℂ (realUnits hq) 7 7 7 7)
            (awbD ℂ (realUnits hq) 7 7 7 7)) ≠
          awOmegaVal (realUnits hq) 7 7 7 7) ∧
      ¬ Function.Injective
          (φ_aw_block (notRootOfUnity_realUnits hq) 7 7 7 7 (equal_halfint_mem_totalSpins 3)) ∧
      64 < Module.finrank ℂ (AWBlock ℂ (realUnits hq) 7 7 7 7) :=
  theorem_2_concrete_witness_m3

end CrampeVinetZaimi.Audit
