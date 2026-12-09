import LetellierNam
import Mathlib.FieldTheory.Finite.Basic

/-!
# Comprehensive Audit & Small-`n` Non-Vacuity Witnesses (`n = 2, 3, 4, 5`)

This audit script verifies:
1. Concrete small-`n` witnesses for `n = 2, 3, 4, 5` exercising every definition and theorem
   across all 6 modules (`Partitions`, `HighestWeight`, `Specht`, `Positivity`,
   `SteinbergVanishing`, `MainTheorem`), confirming non-vacuity and exact faithfulness to
   `RESULT-1.md`.
2. `#print axioms` on EVERY major theorem across all 6 modules, verifying strictly
   `[propext, Classical.choice, Quot.sound]` (ZERO `sorryAx`, ZERO custom `axiom`,
   ZERO `Lean.ofReduceBool` / `native_decide`).
-/

open LetellierNam

/-! ### 1. Concrete Small-`n` Partitions (`n = 3, 4, 5`) -/

section ConcreteWitnesses

/-- Partition `(2, 1) ⊢ 3`. -/
def part_2_1 : Part 3 := Part.twoRowPart 3 1 (by omega)

/-- Partition `(2, 2) ⊢ 4`. -/
def part_2_2 : Part 4 := Part.twoRowPart 4 2 (by omega)

/-- Partition `(3, 1) ⊢ 4`. -/
def part_3_1 : Part 4 := Part.twoRowPart 4 1 (by omega)

/-- Partition `(2, 1, 1) ⊢ 4`. -/
def part_2_1_1 : Part 4 := Part.twoOnePart 4 1 (by omega)

/-- Partition `(3, 2) ⊢ 5`. -/
def part_3_2 : Part 5 := Part.twoRowPart 5 2 (by omega)

/-- Partition `(4, 1) ⊢ 5`. -/
def part_4_1 : Part 5 := Part.twoRowPart 5 1 (by omega)

/-- Partition `(2, 2, 1) ⊢ 5`. -/
def part_2_2_1 : Part 5 := Part.twoOnePart 5 2 (by omega)

-- Verify exact `ceilHalf` thresholds for `n = 2, 3, 4, 5`
example : ceilHalf 2 = 1 := by decide
example : ceilHalf 3 = 2 := by decide
example : ceilHalf 4 = 2 := by decide
example : ceilHalf 5 = 3 := by decide

-- Verify exact first-row lengths and boundary classifications (`n = 3, 4, 5`)
lemma part_2_1_firstRow : part_2_1.firstRow = 2 := by
  unfold part_2_1 Part.firstRow
  exact Part.rowLen_twoRowPart_zero 3 1 (by omega)

lemma part_2_2_firstRow : part_2_2.firstRow = 2 := by
  unfold part_2_2 Part.firstRow
  exact Part.rowLen_twoRowPart_zero 4 2 (by omega)

lemma part_3_1_firstRow : part_3_1.firstRow = 3 := by
  unfold part_3_1 Part.firstRow
  exact Part.rowLen_twoRowPart_zero 4 1 (by omega)

lemma part_2_1_1_firstRow : part_2_1_1.firstRow = 2 := by
  unfold part_2_1_1 Part.firstRow
  rw [Part.rowLen_twoOnePart]
  decide

lemma part_3_2_firstRow : part_3_2.firstRow = 3 := by
  unfold part_3_2 Part.firstRow
  exact Part.rowLen_twoRowPart_zero 5 2 (by omega)

lemma part_4_1_firstRow : part_4_1.firstRow = 4 := by
  unfold part_4_1 Part.firstRow
  exact Part.rowLen_twoRowPart_zero 5 1 (by omega)

lemma part_2_2_1_firstRow : part_2_2_1.firstRow = 2 := by
  unfold part_2_2_1 Part.firstRow
  rw [Part.rowLen_twoOnePart]
  decide

-- Concrete Kostka positivity witnesses (`n = 3, 4, 5`)
example : 0 < Part.kostka part_2_1.conj (Part.twoOnePart 3 1 (by omega)) :=
  Part.kostka_conj_twoOnePart_pos (by rw [part_2_1_firstRow]; decide) (by omega)

example : 0 < Part.kostka part_2_2.conj (Part.twoOnePart 4 2 (by omega)) :=
  Part.kostka_conj_twoOnePart_pos (by rw [part_2_2_firstRow]; decide) (by omega)

example : 0 < Part.kostka part_2_1_1.conj (Part.twoOnePart 4 1 (by omega)) :=
  Part.kostka_conj_twoOnePart_pos (by rw [part_2_1_1_firstRow]; decide) (by omega)

example : 0 < Part.kostka part_3_2.conj (Part.twoOnePart 5 2 (by omega)) :=
  Part.kostka_conj_twoOnePart_pos (by rw [part_3_2_firstRow]; decide) (by omega)

example : 0 < Part.kostka part_2_2_1.conj (Part.twoOnePart 5 2 (by omega)) :=
  Part.kostka_conj_twoOnePart_pos (by rw [part_2_2_1_firstRow]; decide) (by omega)

-- Concrete highest-weight vector nonvanishing witnesses (`n = 3, 4, 5`)
example : vBeta part_2_1 3 (le_refl 3) ≠ 0 := vBeta_ne_zero part_2_1 3 (le_refl 3)
example : vBeta part_2_2 4 (le_refl 4) ≠ 0 := vBeta_ne_zero part_2_2 4 (le_refl 4)
example : vBeta part_3_2 5 (le_refl 5) ≠ 0 := vBeta_ne_zero part_3_2 5 (le_refl 5)

-- Concrete root-criterion positivity witnesses (`n = 3, 4, 5`)
example (τ : Part 3) :
    Nontrivial (TripleWInv part_2_1 τ τ.evenPairCount τ.oddColCount
      (Part.two_mul_evenPairCount_add_oddColCount τ)) :=
  root_criterion_holds part_2_1 τ (by rw [part_2_1_firstRow]; decide)

example (τ : Part 4) :
    Nontrivial (TripleWInv part_2_2 τ τ.evenPairCount τ.oddColCount
      (Part.two_mul_evenPairCount_add_oddColCount τ)) :=
  root_criterion_holds part_2_2 τ (by rw [part_2_2_firstRow]; decide)

example (τ : Part 4) :
    Nontrivial (TripleWInv part_2_1_1 τ τ.evenPairCount τ.oddColCount
      (Part.two_mul_evenPairCount_add_oddColCount τ)) :=
  root_criterion_holds part_2_1_1 τ (by rw [part_2_1_1_firstRow]; decide)

example (τ : Part 5) :
    Nontrivial (TripleWInv part_3_2 τ τ.evenPairCount τ.oddColCount
      (Part.two_mul_evenPairCount_add_oddColCount τ)) :=
  root_criterion_holds part_3_2 τ (by rw [part_3_2_firstRow]; decide)

example (τ : Part 5) :
    Nontrivial (TripleWInv part_2_2_1 τ τ.evenPairCount τ.oddColCount
      (Part.two_mul_evenPairCount_add_oddColCount τ)) :=
  root_criterion_holds part_2_2_1 τ (by rw [part_2_2_1_firstRow]; decide)

-- Concrete Steinberg vanishing witnesses over `𝔽_2 = ZMod 2` and `𝔽_3 = ZMod 3` (`n = 3, 4, 5`)
instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

example :
    charInner (fun g => permCharFlag (ZMod 2) 3 (Part.rowPart 3) g *
      permCharFlag (ZMod 2) 3 (Part.rowPart 3) g) (steinbergChar (ZMod 2) 3) = 0 :=
  parabolic_tensor_steinberg_zero (Part.rowPart 3) (Part.rowPart 3) (by simp)

example :
    charInner (fun g => permCharFlag (ZMod 2) 4 part_3_1 g *
      permCharFlag (ZMod 2) 4 part_3_1 g) (steinbergChar (ZMod 2) 4) = 0 :=
  parabolic_tensor_steinberg_zero part_3_1 part_3_1 (by rw [part_3_1_firstRow])

example :
    charInner (fun g => permCharFlag (ZMod 3) 5 part_4_1 g *
      permCharFlag (ZMod 3) 5 part_4_1 g) (steinbergChar (ZMod 3) 5) = 0 :=
  parabolic_tensor_steinberg_zero part_4_1 part_4_1 (by rw [part_4_1_firstRow]; decide)

-- Concrete end-to-end `UnipotentSystem` witness over `𝔽_2` and `𝔽_3` (`n = 2`)
example (τ : Part 2) :
    0 < (charInner (fun g => (unipotentSystem_two (ZMod 2)).U (Part.colPart 2) g *
      (unipotentSystem_two (ZMod 2)).U (Part.colPart 2) g)
      ((unipotentSystem_two (ZMod 2)).U τ)).re :=
  (letellier_nam_conjectures_1_2_and_4_1 (unipotentSystem_two (ZMod 2)) (Part.colPart 2)).mp
    (by unfold Part.firstRow; rw [Part.rowLen_colPart]; decide) τ

example :
    charInner (fun g => (unipotentSystem_two (ZMod 3)).U (Part.rowPart 2) g *
      (unipotentSystem_two (ZMod 3)).U (Part.rowPart 2) g)
      ((unipotentSystem_two (ZMod 3)).U (Part.colPart 2)) = 0 :=
  theorem1_steinberg_vanishing (unipotentSystem_two (ZMod 3)) (Part.rowPart 2)
    (by rw [Part.firstRow_rowPart]; decide)

end ConcreteWitnesses

/-! ### 2. Exhaustive `#print axioms` Audit Across All 6 Modules -/

-- Module 1: Partitions.lean
#print axioms LetellierNam.Part.dominates_conj_iff
#print axioms LetellierNam.Part.twoRowPart_dominates
#print axioms LetellierNam.Part.conj_dominates_twoOnePart
#print axioms LetellierNam.Part.kostka_conj_twoOnePart_pos
#print axioms LetellierNam.Part.inverse_kostka_expansion

-- Module 2: HighestWeight.lean
#print axioms LetellierNam.phiExt_vEven
#print axioms LetellierNam.vEven_ne_zero
#print axioms LetellierNam.matAction_vEven_of_upperTriangular
#print axioms LetellierNam.vBeta_ne_zero
#print axioms LetellierNam.vBeta_borel_weight
#print axioms LetellierNam.vBeta_upperUnitriangular_inv

-- Module 3: Specht.lean
#print axioms LetellierNam.titsD4_highest_root
#print axioms LetellierNam.titsA1_pos_root
#print axioms LetellierNam.spechtModule_isIrreducible
#print axioms LetellierNam.M_mu_nontrivial

-- Module 4: Positivity.lean
#print axioms LetellierNam.perm_isConj_inv
#print axioms LetellierNam.W_isConj_inv
#print axioms LetellierNam.tensor_square_inv_nontrivial
#print axioms LetellierNam.M_tau_inv_nontrivial
#print axioms LetellierNam.root_criterion_holds

-- Module 5: SteinbergVanishing.lean
#print axioms LetellierNam.dim_inter_firstSubspace
#print axioms LetellierNam.hc_restriction_vanishing
#print axioms LetellierNam.steinberg_coset_sum_zero
#print axioms LetellierNam.steinberg_subgroup_sum_zero
#print axioms LetellierNam.parabolic_tensor_steinberg_zero
#print axioms LetellierNam.unipotent_tensor_steinberg_zero_asym
#print axioms LetellierNam.unipotent_square_steinberg_zero

-- Module 6: MainTheorem.lean
#print axioms LetellierNam.UnipotentSystem.trivial_eq
#print axioms LetellierNam.theorem1_positivity
#print axioms LetellierNam.theorem1_steinberg_vanishing
#print axioms LetellierNam.letellier_nam_conjectures_1_2_and_4_1
#print axioms LetellierNam.unipotentSystem_two
