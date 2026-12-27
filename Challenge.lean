module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Order.AddGroupWithTop
public import Mathlib.Algebra.Order.GroupWithZero.Canonical
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finsupp.Lex
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.RingTheory.Valuation.ExtendToLocalization
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Tactic

/-!
# Principal-minor valuations form a valuated delta-matroid when A + A* has rank at most one

This module states Theorem 1 and Corollaries 2 and 3 of
[the manuscript](https://doi.org/10.5281/zenodo.24988265), resolving Conjectures 6.14, 6.17,
and 7.3 of Cheung, Chin, Liu, and Vinzant (*Algebraic Combinatorics* 9(5), 2026).
-/

set_option warn.sorry false

@[expose] public section

namespace VinzantDeltaMatroids

open Matrix Finset

/-- The conjugate transpose `A*` of a matrix with respect to a ring automorphism `σ`. -/
def conjTransposeσ {R : Type*} [CommRing R] {m n : Type*} (σ : R ≃+* R) (A : Matrix m n R) :
    Matrix n m R :=
  (A.map σ)ᵀ

/-- The principal minor `A_S = det A[S, S]` for `S : Finset (Fin n)`. -/
def principalMinor {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (S : Finset (Fin n)) : R :=
  (A.submatrix ((↑) : S → Fin n) ((↑) : S → Fin n)).det

/-- A Δ-matroid (in the symmetric-exchange sense of Bouchet / Cheung-Chin-Liu-Vinzant §1):
a nonempty family of subsets of `Fin n` satisfying the symmetric exchange axiom. -/
def IsDeltaMatroid {n : ℕ} (F : Set (Finset (Fin n))) : Prop :=
  F.Nonempty ∧
    ∀ T ∈ F, ∀ S ∈ F, ∀ i ∈ symmDiff T S,
      ∃ j ∈ symmDiff T S, symmDiff T ({i, j} : Finset (Fin n)) ∈ F

/-- Weight-shifted valuation `p(S) + ∑_{i ∈ S} w_i`. -/
noncomputable def shiftedVal {n : ℕ} (p : Finset (Fin n) → WithTop ℝ) (w : Fin n → ℝ)
    (S : Finset (Fin n)) : WithTop ℝ :=
  p S + ((∑ i ∈ S, w i : ℝ) : WithTop ℝ)

/-- The lower-face minimizing family `ℱ_w` of subsets minimizing `p(S) + ∑_{i ∈ S} w_i`
with finite value. -/
noncomputable def minFamily {n : ℕ} (p : Finset (Fin n) → WithTop ℝ) (w : Fin n → ℝ) :
    Set (Finset (Fin n)) :=
  {S | shiftedVal p w S ≠ ⊤ ∧ ∀ U : Finset (Fin n), shiftedVal p w S ≤ shiftedVal p w U}

/-- A function `p : Finset (Fin n) → WithTop ℝ` is a valuated Δ-matroid if its effective domain
is nonempty and every lower-face minimizing family `minFamily p w` is a Δ-matroid. -/
def IsValuatedDeltaMatroid {n : ℕ} (p : Finset (Fin n) → WithTop ℝ) : Prop :=
  (∃ S : Finset (Fin n), p S ≠ ⊤) ∧ ∀ w : Fin n → ℝ, IsDeltaMatroid (minFamily p w)

/-- The principal-minor valuation function `S ↦ ν(det A[S, S])`. -/
noncomputable def principalMinorVal {n : ℕ} {K : Type*} [Field K] (ν : AddValuation K (WithTop ℝ))
    (A : Matrix (Fin n) (Fin n) K) (S : Finset (Fin n)) : WithTop ℝ :=
  ν (principalMinor A S)

/-- Coordinate index type for a `(2n + 1)`-dimensional Hermitian space in a Witt basis:
`Sum.inl i` = `e_i`, `Sum.inr (Sum.inl i)` = `f_i`, `Sum.inr (Sum.inr ())` = `g`. -/
abbrev WittCoord (n : ℕ) := Fin n ⊕ Fin n ⊕ Unit

/-- Hyperbolic coordinate `e_i` (`x_i`). -/
abbrev xCoord {n : ℕ} (i : Fin n) : WittCoord n := Sum.inl i

/-- Hyperbolic coordinate `f_i` (`y_i`). -/
abbrev yCoord {n : ℕ} (i : Fin n) : WittCoord n := Sum.inr (Sum.inl i)

/-- Anisotropic coordinate `g` (`z`). -/
abbrev zCoord {n : ℕ} : WittCoord n := Sum.inr (Sum.inr ())

/-- The nondegenerate Hermitian form in a Witt basis:
`b((x, y, z), (x', y', z')) = ∑_i (σ(x_i) y'_i + σ(y_i) x'_i) + α σ(z) z'`. -/
def wittHermitianForm {K : Type*} [Field K] {n : ℕ} (σ : K ≃+* K) (α : K)
    (v w : WittCoord n → K) : K :=
  (∑ i : Fin n, (σ (v (xCoord i)) * w (yCoord i) + σ (v (yCoord i)) * w (xCoord i))) +
    α * σ (v zCoord) * w zCoord

/-- A subspace `L ≤ K^{2n+1}` is isotropic for `wittHermitianForm σ α`. -/
def IsWittIsotropic {K : Type*} [Field K] {n : ℕ} (σ : K ≃+* K) (α : K)
    (L : Submodule K (WittCoord n → K)) : Prop :=
  ∀ v ∈ L, ∀ w ∈ L, wittHermitianForm σ α v w = 0

/-- Transversal matrix selecting `e_i` (`x_i`) for `i ∈ S` and `f_i` (`y_i`) for `i ∉ S`. -/
noncomputable def transversalMatrixEF {K : Type*} [Field K] {n : ℕ}
    {L : Submodule K (WittCoord n → K)}
    (B : Module.Basis (Fin n) K L) (S : Finset (Fin n)) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun r i => (B r : WittCoord n → K) (if i ∈ S then xCoord i else yCoord i)

end VinzantDeltaMatroids

open VinzantDeltaMatroids

/-- Theorem 1: If `A ∈ K^{n × n}` satisfies `rank(A + A*) ≤ 1` for a real-valued nonarchimedean
valuation `ν : AddValuation K (WithTop ℝ)` and valuation-preserving automorphic involution `σ`,
then `S ↦ ν(det A[S, S])` is a valuated Δ-matroid. -/
theorem vinzant_rank_le_one_valuated_delta_matroid
    {K : Type*} [Field K] {n : ℕ}
    (ν : AddValuation K (WithTop ℝ)) (σ : K ≃+* K)
    (hσ : Function.Involutive σ) (hνσ : ∀ x : K, ν (σ x) = ν x)
    (A : Matrix (Fin n) (Fin n) K)
    (hrank : (A + conjTransposeσ σ A).rank ≤ 1) :
    IsValuatedDeltaMatroid (principalMinorVal ν A) := by
  sorry

/-- Corollary 2(1) / Conjecture 6.14: If `A = B + C` with `B` skew-Hermitian (`B* = -B`) and
`C` Hermitian (`C* = C`) of rank at most one, then `S ↦ ν(det A[S, S])` is a valuated Δ-matroid. -/
theorem vinzant_conj_6_14
    {K : Type*} [Field K] {n : ℕ}
    (ν : AddValuation K (WithTop ℝ)) (σ : K ≃+* K)
    (hσ : Function.Involutive σ) (hνσ : ∀ x : K, ν (σ x) = ν x)
    (B C : Matrix (Fin n) (Fin n) K)
    (hB : conjTransposeσ σ B = -B)
    (hC : conjTransposeσ σ C = C)
    (hCrank : C.rank ≤ 1) :
    IsValuatedDeltaMatroid (principalMinorVal ν (B + C)) := by
  sorry

/-- Corollary 2(2) / Conjecture 6.17: In characteristic 2, if `A = B + ω • C` with `B, C`
Hermitian, `rank C ≤ 1`, and `ω + σ ω = 1`, then `S ↦ ν(det A[S, S])` is a valuated Δ-matroid. -/
theorem vinzant_conj_6_17
    {K : Type*} [Field K] {n : ℕ} [CharP K 2]
    (ν : AddValuation K (WithTop ℝ)) (σ : K ≃+* K)
    (hσ : Function.Involutive σ) (hνσ : ∀ x : K, ν (σ x) = ν x)
    (B C : Matrix (Fin n) (Fin n) K) (ω : K)
    (hB : conjTransposeσ σ B = B)
    (hC : conjTransposeσ σ C = C)
    (hCrank : C.rank ≤ 1)
    (hω : ω + σ ω = 1) :
    IsValuatedDeltaMatroid (principalMinorVal ν (B + ω • C)) := by
  sorry

/-- Corollary 3 / Conjecture 7.3: For any `n`-dimensional maximal isotropic subspace `L` of a
`(2n + 1)`-dimensional nondegenerate Hermitian Witt space over `(K, ν, σ)` with basis `B`,
the transversal minor valuations `S ↦ ν(det M[{e_i : i ∈ S} ∪ {f_i : i ∉ S}])` form a
valuated Δ-matroid on `Fin n`. -/
theorem vinzant_conj_7_3_odd_hermitian_isotropic
    {K : Type*} [Field K] {n : ℕ}
    (ν : AddValuation K (WithTop ℝ)) (σ : K ≃+* K)
    (hσ : Function.Involutive σ) (hνσ : ∀ x : K, ν (σ x) = ν x)
    (α : K) (hα : α ≠ 0)
    (L : Submodule K (WittCoord n → K))
    (hiso : IsWittIsotropic σ α L)
    (B : Module.Basis (Fin n) K L) :
    IsValuatedDeltaMatroid (fun S : Finset (Fin n) => ν (transversalMatrixEF B S).det) := by
  sorry

/-- Column-ordering invariance of Corollary 3 / Conjecture 7.3: arbitrary per-subset column
permutations preserve the valuated Δ-matroid of transversal minor valuations. -/
theorem vinzant_conj_7_3_any_col_order
    {K : Type*} [Field K] {n : ℕ}
    (ν : AddValuation K (WithTop ℝ)) (σ : K ≃+* K)
    (hσ : Function.Involutive σ) (hνσ : ∀ x : K, ν (σ x) = ν x)
    (α : K) (hα : α ≠ 0)
    (L : Submodule K (WittCoord n → K))
    (hiso : IsWittIsotropic σ α L)
    (B : Module.Basis (Fin n) K L)
    (π : Finset (Fin n) → Equiv.Perm (Fin n)) :
    IsValuatedDeltaMatroid
      (fun S : Finset (Fin n) => ν ((transversalMatrixEF B S).submatrix id (π S)).det) := by
  sorry
