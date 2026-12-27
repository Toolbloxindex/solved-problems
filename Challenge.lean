module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-!
# Refined Bessis-Moussa-Villani Lower Bound for Three-Letter Bidegrees and Bidegree (4,4)

Theorem 1 and Corollary 1.1 of [the manuscript](https://doi.org/10.5281/zenodo.25361586)
prove the lower bound of the refined Bessis-Moussa-Villani conjecture (IQOQI Open Quantum
Problem 40), its stronger alternating fractional-power matrix trace inequality, and complete
equality characterizations in every finite complex dimension `d` whenever `min(n, m) <= 3`
or `(n, m) = (4, 4)`.
-/

@[expose] public section

namespace RefinedBMV

open Matrix Finset BigOperators
open scoped MatrixOrder ComplexOrder

noncomputable section

section Words

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Product of `n + m` matrices where positions in `S` receive `B` and other positions receive `A`. -/
def wordProd (n m : ℕ) (A B : Matrix ι ι ℂ) (S : Finset (Fin (n + m))) : Matrix ι ι ℂ :=
  ((List.finRange (n + m)).map fun k => if k ∈ S then B else A).prod

/-- Sum `S_{n+m, m}(A, B)` of all `choose (n + m) m` words with `n` copies of `A` and `m` copies of `B`. -/
def wordSum (n m : ℕ) (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ S ∈ (Finset.univ : Finset (Fin (n + m))).powersetCard m, wordProd n m A B S

/-- Normalized word average `A_{n, m}(A, B) = choose (n + m) m⁻¹ * Tr S_{n+m, m}(A, B)`. -/
def wordAvg (n m : ℕ) (A B : Matrix ι ι ℂ) : ℂ :=
  ((Nat.choose (n + m) m : ℂ))⁻¹ * (wordSum n m A B).trace

end Words

section MatrixRpow

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real fractional power `A ^ r` of a Hermitian matrix via continuous functional calculus. -/
def matRpow (A : Matrix ι ι ℂ) (r : ℝ) : Matrix ι ι ℂ :=
  cfc (fun x : ℝ => x ^ r) A

/-- Alternating fractional-power trace `Tr((A^{n/m} B)^m)`. -/
def altTrace (n m : ℕ) (A B : Matrix ι ι ℂ) : ℂ :=
  ((matRpow A ((n : ℝ) / (m : ℝ)) * B) ^ m).trace

end MatrixRpow

end

end RefinedBMV

open scoped ComplexOrder
open RefinedBMV

set_option warn.sorry false

/-- Theorem 1(i): Matrix trace inequality `(E)` and complete equality characterization in every
finite complex dimension `d` for all positive integers `n, m` with `min n m ≤ 3` or `(n, m) = (4, 4)`
and all positive semidefinite `A, B`. -/
theorem refined_bmv_matrix_trace_bound (d n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hnm : min n m ≤ 3 ∨ (n = 4 ∧ m = 4))
    (A B : Matrix (Fin d) (Fin d) ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (altTrace n m A B).re ≤ (wordAvg n m A B).re ∧
      (altTrace n m A B).im = 0 ∧
      (wordAvg n m A B).im = 0 ∧
      (2 ≤ m → (wordAvg n m A B = altTrace n m A B ↔ A * B = B * A)) ∧
      (m = 1 → wordAvg n m A B = altTrace n m A B) := by sorry

open scoped Matrix.Norms.L2Operator in
/-- Theorem 1(ii): Exponential trace inequality `(L)` stated directly with Mathlib's
`NormedSpace.exp` (under `L²` operator norm) and complete equality characterization in every
finite complex dimension `d` for all positive integers `n, m` with `min n m ≤ 3` or `(n, m) = (4, 4)`
and all Hermitian `α, β`. -/
theorem refined_bmv_exp_trace_bound (d n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hnm : min n m ≤ 3 ∨ (n = 4 ∧ m = 4))
    (α β : Matrix (Fin d) (Fin d) ℂ) (hα : α.IsHermitian) (hβ : β.IsHermitian) :
    (NormedSpace.exp ((n : ℝ) • α + (m : ℝ) • β)).trace.re ≤
      (wordAvg n m (NormedSpace.exp α) (NormedSpace.exp β)).re ∧
    (NormedSpace.exp ((n : ℝ) • α + (m : ℝ) • β)).trace.im = 0 ∧
    (wordAvg n m (NormedSpace.exp α) (NormedSpace.exp β)).im = 0 ∧
    (wordAvg n m (NormedSpace.exp α) (NormedSpace.exp β) =
      (NormedSpace.exp ((n : ℝ) • α + (m : ℝ) • β)).trace ↔ α * β = β * α) := by sorry

open scoped Matrix.Norms.L2Operator in
/-- Total-degree `<= 8` consequence of Theorem 1: for every positive bidegree `(n, m)` with
`n + m ≤ 8` and every finite complex dimension `d`, both `(E)` and `(L)` hold with their exact
equality characterizations. -/
theorem refined_bmv_degree_le_eight (d n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hsum : n + m ≤ 8) :
    (∀ (A B : Matrix (Fin d) (Fin d) ℂ), A.PosSemidef → B.PosSemidef →
      (altTrace n m A B).re ≤ (wordAvg n m A B).re ∧
      (2 ≤ m → (wordAvg n m A B = altTrace n m A B ↔ A * B = B * A))) ∧
    (∀ (α β : Matrix (Fin d) (Fin d) ℂ), α.IsHermitian → β.IsHermitian →
      (NormedSpace.exp ((n : ℝ) • α + (m : ℝ) • β)).trace.re ≤
        (wordAvg n m (NormedSpace.exp α) (NormedSpace.exp β)).re ∧
      (wordAvg n m (NormedSpace.exp α) (NormedSpace.exp β) =
        (NormedSpace.exp ((n : ℝ) • α + (m : ℝ) • β)).trace ↔ α * β = β * α)) := by sorry

/-- Corollary 1.1: At bidegree `(4, 4)`, the inequality `Tr((A B)^4) ≤ A_{4, 4}(A, B)` and
equality characterization `A * B = B * A` hold in every finite complex dimension `d` for every
positive semidefinite `A` and every arbitrary Hermitian `B` (no positivity assumption on `B`). -/
theorem refined_bmv_bidegree_44_hermitian (d : ℕ)
    (A B : Matrix (Fin d) (Fin d) ℂ) (hA : A.PosSemidef) (hB : B.IsHermitian) :
    (((A * B) ^ 4).trace).re ≤ (wordAvg 4 4 A B).re ∧
      (wordAvg 4 4 A B = ((A * B) ^ 4).trace ↔ A * B = B * A) := by sorry
