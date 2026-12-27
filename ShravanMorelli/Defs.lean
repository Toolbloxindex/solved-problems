module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# The Exact Two-Body Pauli Sector-Length Region of Three-Qubit States

Challenge interface for Theorem 1 of
[the manuscript](https://doi.org/10.5281/zenodo.25009613), settling Conjecture 1
(Conjecture 3 in arXiv v1) of Shravan, Morelli, Gühne, and Imai on the exact
attainable triples of Frobenius norms of the two-body Pauli correlation matrices
of arbitrary three-qubit density matrices.
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Matrix

namespace ShravanMorelli

/-- Single-qubit computational basis index. -/
abbrev Qubit := Fin 2

/-- Three-qubit computational basis index `(a, b, c) ∈ {0, 1}^3`. -/
abbrev Qubit3 := Fin 2 × Fin 2 × Fin 2

/-- Complex `2 × 2` matrices acting on one qubit. -/
abbrev Mat2 := Matrix Qubit Qubit ℂ

/-- Complex `8 × 8` matrices acting on three qubits. -/
abbrev Mat8 := Matrix Qubit3 Qubit3 ℂ

/-- Identity Pauli matrix `I = σ₀`. -/
def pauliI : Mat2 := !![1, 0; 0, 1]

/-- Pauli `X = σ₁`. -/
def pauliX : Mat2 := !![0, 1; 1, 0]

/-- Pauli `Y = σ₂`. -/
def pauliY : Mat2 := !![0, -Complex.I; Complex.I, 0]

/-- Pauli `Z = σ₃`. -/
def pauliZ : Mat2 := !![1, 0; 0, -1]

/-- The four Pauli matrices indexed by `Fin 4` (`0 = I, 1 = X, 2 = Y, 3 = Z`). -/
def pauli : Fin 4 → Mat2
  | 0 => pauliI
  | 1 => pauliX
  | 2 => pauliY
  | 3 => pauliZ

/-- Three-qubit Kronecker product on `Fin 2 × Fin 2 × Fin 2`. -/
def kron3 (A B C : Mat2) : Mat8 :=
  Matrix.of fun (a₁, b₁, c₁) (a₂, b₂, c₂) => A a₁ a₂ * B b₁ b₂ * C c₁ c₂

/-- Three-qubit Pauli string `σ_a ⊗ σ_b ⊗ σ_c`. -/
def pauli3 (a b c : Fin 4) : Mat8 := kron3 (pauli a) (pauli b) (pauli c)

/-- A three-qubit density matrix is an `8 × 8` positive semidefinite complex matrix of trace `1`.
Note that `PosSemidef` includes `IsHermitian`. -/
def IsDensityMatrix (ρ : Mat8) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Two-body Pauli correlation matrix `T_{AB}`:
`(T_{AB})_{ij} = Re Tr(ρ (σ_i ⊗ σ_j ⊗ I))`. -/
def corrAB (ρ : Mat8) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => ((ρ * pauli3 i.succ j.succ 0).trace).re

/-- Two-body Pauli correlation matrix `T_{BC}`:
`(T_{BC})_{ij} = Re Tr(ρ (I ⊗ σ_i ⊗ σ_j))`. -/
def corrBC (ρ : Mat8) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => ((ρ * pauli3 0 i.succ j.succ).trace).re

/-- Two-body Pauli correlation matrix `T_{CA}`:
`(T_{CA})_{ij} = Re Tr(ρ (σ_j ⊗ I ⊗ σ_i))`. -/
def corrCA (ρ : Mat8) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => ((ρ * pauli3 j.succ 0 i.succ).trace).re

/-- Squared Frobenius norm `‖M‖_F^2 = ∑_{i,j} M_{ij}^2` of a real matrix. -/
def frobNormSq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) : ℝ :=
  ∑ i, ∑ j, (M i j) ^ 2

/-- Frobenius norm `‖M‖_F = √(∑_{i,j} M_{ij}^2)` of a real matrix. -/
noncomputable def frobNorm {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) : ℝ :=
  Real.sqrt (frobNormSq M)

/-- The triple of two-body sector lengths `(‖T_{AB}‖_F, ‖T_{BC}‖_F, ‖T_{CA}‖_F)`. -/
noncomputable def sectorLengths (ρ : Mat8) : ℝ × ℝ × ℝ :=
  (frobNorm (corrAB ρ), frobNorm (corrBC ρ), frobNorm (corrCA ρ))

end ShravanMorelli

