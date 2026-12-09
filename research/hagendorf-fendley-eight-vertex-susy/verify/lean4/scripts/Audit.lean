import HagendorfFendley

/-!
# Independent Audit Script for the Hagendorf-Fendley Conjecture 2 Formalization

Verifies `#print axioms` and exact statement/non-vacuity type-pinning for every headline
theorem and core intermediate theorem across all four library modules. Every declaration must
depend strictly on the standard Lean 4 kernel axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace HagendorfFendley.Audit

-- ============================================================================
-- 1. Headline Theorems (`HagendorfFendley.MainTheorem`)
-- ============================================================================

#print axioms HagendorfFendley.theorem_1_conjecture_2_charpoly_dvd
#print axioms HagendorfFendley.theorem_1_conjecture_2_universal_E0
#print axioms HagendorfFendley.theorem_1_conjecture_2_all_rings
#print axioms HagendorfFendley.theorem_1_conjecture_2_domain
#print axioms HagendorfFendley.corollary_complex_all_couplings
#print axioms HagendorfFendley.corollary_supersymmetric_locus
#print axioms HagendorfFendley.control_N3
#print axioms HagendorfFendley.control_N5
#print axioms HagendorfFendley.control_N7

-- ============================================================================
-- 2. Core Supporting Theorems Across All Modules
-- ============================================================================

-- SpinChain.lean
#print axioms HagendorfFendley.card_idxPlus_eq_card_idxMinus_add
#print axioms HagendorfFendley.finrank_VPlus_eq_finrank_VMinus_add

-- TransferMatrix.lean
#print axioms HagendorfFendley.local_divergence_identity
#print axioms HagendorfFendley.xyzHamiltonian_comm_transferMatrix
#print axioms HagendorfFendley.restrict_xyz_intertwine_parityOddTransfer

-- FreeFermion.lean
#print axioms HagendorfFendley.transferMatrix_slater
#print axioms HagendorfFendley.slater_apply_det
#print axioms HagendorfFendley.reflection_slaterFinset_symmetric
#print axioms HagendorfFendley.exists_freeFermion_point_injective
#print axioms HagendorfFendley.exists_freeFermion_restrict_injective

-- MainTheorem.lean (descent & coupling surjectivity)
#print axioms HagendorfFendley.charpoly_dvd_descent
#print axioms HagendorfFendley.phiCoupling_surjective_complex
#print axioms HagendorfFendley.phiPullback_injective

-- ============================================================================
-- 3. Explicit Statement & Non-Vacuity Type-Pinning Checks
-- ============================================================================

/-- Pin exact statement of Headline Theorem 1 over `MvPolynomial (Fin 3) ℚ`. -/
example (N : ℕ) [NeZero N] (hN : Odd N) (s : Bool) (E0 : MvPolynomial (Fin 3) ℚ) :
    let R3 := MvPolynomial (Fin 3) ℚ
    let Jx : R3 := MvPolynomial.X 0
    let Jy : R3 := MvPolynomial.X 1
    let Jz : R3 := MvPolynomial.X 2
    Module.finrank R3 (VPlus R3 N s) = Module.finrank R3 (VMinus R3 N s) + 2 ^ ((N - 1) / 2) ∧
    (LinearMap.charpoly (xyzRestrictMinus N s Jx Jy Jz E0)) ∣
      (LinearMap.charpoly (xyzRestrictPlus N s Jx Jy Jz E0)) ∧
    ∃ Q : Polynomial R3,
      Q.Monic ∧ Q.natDegree = 2 ^ ((N - 1) / 2) ∧
      LinearMap.charpoly (xyzRestrictPlus N s Jx Jy Jz E0) =
        LinearMap.charpoly (xyzRestrictMinus N s Jx Jy Jz E0) * Q :=
  theorem_1_conjecture_2_charpoly_dvd N hN s E0

/-- Pin exact 4-indeterminate universal statement over `MvPolynomial (Fin 4) ℚ`. -/
example (N : ℕ) [NeZero N] (hN : Odd N) (s : Bool) :
    let R4 := MvPolynomial (Fin 4) ℚ
    (LinearMap.charpoly (xyzRestrictMinus N s (MvPolynomial.X 0 : R4) (MvPolynomial.X 1)
      (MvPolynomial.X 2) (MvPolynomial.X 3))) ∣
    (LinearMap.charpoly (xyzRestrictPlus N s (MvPolynomial.X 0 : R4) (MvPolynomial.X 1)
      (MvPolynomial.X 2) (MvPolynomial.X 3))) :=
  theorem_1_conjecture_2_universal_E0 N hN s

/-- Pin exact statement of `corollary_complex_all_couplings` (all `(Jx, Jy, Jz, E0) ∈ ℂ⁴`). -/
example (N : ℕ) [NeZero N] (hN : Odd N) (s : Bool) (Jx Jy Jz E0 : ℂ) :
    Module.finrank ℂ (VPlus ℂ N s) = Module.finrank ℂ (VMinus ℂ N s) + 2 ^ ((N - 1) / 2) ∧
    (LinearMap.charpoly (xyzRestrictMinus N s Jx Jy Jz E0)) ∣
      (LinearMap.charpoly (xyzRestrictPlus N s Jx Jy Jz E0)) ∧
    ∀ E : ℂ,
      Polynomial.rootMultiplicity E (LinearMap.charpoly (xyzRestrictMinus N s Jx Jy Jz E0)) ≤
      Polynomial.rootMultiplicity E (LinearMap.charpoly (xyzRestrictPlus N s Jx Jy Jz E0)) :=
  corollary_complex_all_couplings N hN s Jx Jy Jz E0

/-- Pin exact supersymmetric locus statement (`Jx*Jy + Jx*Jz + Jy*Jz = 0`). -/
example (N : ℕ) [NeZero N] (hN : Odd N) (s : Bool) (ζ : ℂ) :
    let Jx : ℂ := 1 + ζ
    let Jy : ℂ := 1 - ζ
    let Jz : ℂ := (ζ ^ 2 - 1) / 2
    let E0 : ℂ := (N : ℂ) * (3 + ζ ^ 2) / 4
    Jx * Jy + Jx * Jz + Jy * Jz = 0 ∧
    (LinearMap.charpoly (xyzRestrictMinus N s Jx Jy Jz E0)) ∣
      (LinearMap.charpoly (xyzRestrictPlus N s Jx Jy Jz E0)) ∧
    ∀ E : ℂ,
      Polynomial.rootMultiplicity E (LinearMap.charpoly (xyzRestrictMinus N s Jx Jy Jz E0)) ≤
      Polynomial.rootMultiplicity E (LinearMap.charpoly (xyzRestrictPlus N s Jx Jy Jz E0)) :=
  corollary_supersymmetric_locus N hN s ζ

/-- Pin concrete controls at `N = 3, 5, 7` (confirming non-vacuity `dim V_{7,s}^- = 1`,
`dim V_{7,s}^+ = 9` for both spin parities `s = false, true`). -/
example (s : Bool) :
    let R3 := MvPolynomial (Fin 3) ℚ
    Module.finrank R3 (VPlus R3 3 s) = 2 ∧
    Module.finrank R3 (VMinus R3 3 s) = 0 ∧
    (LinearMap.charpoly (xyzRestrictMinus 3 s (MvPolynomial.X 0 : R3) (MvPolynomial.X 1) (MvPolynomial.X 2) 0)) ∣
    (LinearMap.charpoly (xyzRestrictPlus 3 s (MvPolynomial.X 0 : R3) (MvPolynomial.X 1) (MvPolynomial.X 2) 0)) :=
  control_N3 s

example (s : Bool) :
    let R3 := MvPolynomial (Fin 3) ℚ
    Module.finrank R3 (VPlus R3 5 s) = 4 ∧
    Module.finrank R3 (VMinus R3 5 s) = 0 ∧
    (LinearMap.charpoly (xyzRestrictMinus 5 s (MvPolynomial.X 0 : R3) (MvPolynomial.X 1) (MvPolynomial.X 2) 0)) ∣
    (LinearMap.charpoly (xyzRestrictPlus 5 s (MvPolynomial.X 0 : R3) (MvPolynomial.X 1) (MvPolynomial.X 2) 0)) :=
  control_N5 s

example (s : Bool) :
    let R3 := MvPolynomial (Fin 3) ℚ
    Module.finrank R3 (VPlus R3 7 s) = 9 ∧
    Module.finrank R3 (VMinus R3 7 s) = 1 ∧
    (LinearMap.charpoly (xyzRestrictMinus 7 s (MvPolynomial.X 0 : R3) (MvPolynomial.X 1) (MvPolynomial.X 2) 0)) ∣
    (LinearMap.charpoly (xyzRestrictPlus 7 s (MvPolynomial.X 0 : R3) (MvPolynomial.X 1) (MvPolynomial.X 2) 0)) :=
  control_N7 s

example (s : Bool) :
    isCanonRep (chiralWitness7 s) = true ∧
    spinParityBool (chiralWitness7 s) = s ∧
    configCode (chiralWitness7 s) < configCode (canonRep (reflectConfig (chiralWitness7 s))) :=
  chiralWitness7_mem s

end HagendorfFendley.Audit
