import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# Reusable Multi-Qubit Pauli, Bloch, Partial-Trace, and Spin-Reversal Core

This module provides reusable quantum information primitives for 1-, 2-, and 3-qubit systems
over `ℂ`:

- Standard single-qubit Pauli matrices `pauliI`, `pauliX`, `pauliY`, `pauliZ`, indexed by
  `Fin 4`, with Hermiticity, involutivity, trace orthogonality, and completeness.
- Explicit Kronecker products `kron2` (on `Fin 2 × Fin 2`) and `kron3` (on `Fin 2 × Fin 2 × Fin 2`)
  with multiplicativity, adjoint, trace, and Parseval identities for 1, 2, and 3 qubits.
- Density matrices (`IsDensityMatrix`), pure states (`pureState`), maximally mixed state
  (`maxMixed`), convex mixtures (`convexMix`), qubit cyclic permutations (`permuteCyclic`),
  and partial traces (`partialTraceBC`, `partialTraceA`, etc.).
- Two-body Pauli correlation matrices (`corrAB`, `corrBC`, `corrCA`), Frobenius norms
  (`frobNormSq`, `frobNorm`), and the sector-length triple (`sectorLengths`).
- The three-qubit antiunitary spin-reversal operator `J = (iY)^{\otimes 3} K` (`spinFlipVec`,
  `spinFlipMat`, `spinFlipSymm`), satisfying `J^2 = -I`, `⟨Ju, Jv⟩ = ⟨v, u⟩`, `⟨u, Ju⟩ = 0`,
  and `J P J⁻¹ = (-1)^{wt(P)} P` on all 64 Pauli strings.
-/

open scoped Matrix ComplexOrder
open Matrix

namespace ShravanMorelli

/-! ## 1. Basic Types and Real-Valued Trace Helpers -/

/-- Single-qubit computational basis index. -/
abbrev Qubit := Fin 2

/-- Two-qubit computational basis index. -/
abbrev Qubit2 := Fin 2 × Fin 2

/-- Three-qubit computational basis index `(a, b, c) ∈ {0, 1}^3`. -/
abbrev Qubit3 := Fin 2 × Fin 2 × Fin 2

/-- Complex `2 × 2` matrices acting on one qubit. -/
abbrev Mat2 := Matrix Qubit Qubit ℂ

/-- Complex `4 × 4` matrices acting on two qubits. -/
abbrev Mat4 := Matrix Qubit2 Qubit2 ℂ

/-- Complex `8 × 8` matrices acting on three qubits. -/
abbrev Mat8 := Matrix Qubit3 Qubit3 ℂ

/-- Helper: multiplying a positive semidefinite complex matrix by a nonnegative real scalar
(cast to `ℂ`) preserves positive semidefiniteness. -/
lemma posSemidef_smul_ofReal {n : Type*} [Fintype n] {M : Matrix n n ℂ}
    (hM : M.PosSemidef) {r : ℝ} (hr : 0 ≤ r) : ((r : ℂ) • M).PosSemidef := by
  have h : (r : ℂ) • M = r • M := by
    ext i j
    simp [Complex.real_smul]
  rw [h]
  exact hM.smul hr

/-- The trace of the product of two Hermitian complex matrices is invariant under conjugation. -/
lemma star_trace_mul_of_isHermitian {n : Type*} [Fintype n] {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    star (A * B).trace = (A * B).trace := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
    Matrix.trace_mul_comm]

/-- The trace of the product of two Hermitian complex matrices has zero imaginary part. -/
lemma trace_mul_im_eq_zero {n : Type*} [Fintype n] {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((A * B).trace).im = 0 := by
  have h := star_trace_mul_of_isHermitian hA hB
  have him := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- The trace of the product of two Hermitian complex matrices equals the real part cast to `ℂ`. -/
lemma trace_mul_eq_ofReal_re {n : Type*} [Fintype n] {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace = (((A * B).trace).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [trace_mul_im_eq_zero hA hB]

/-- Real part of `z * w` when `z` and `w` have zero imaginary part. -/
lemma re_mul_of_im_zero {z w : ℂ} (hz : z.im = 0) (hw : w.im = 0) :
    (z * w).re = z.re * w.re := by
  simp [Complex.mul_re, hz, hw]

/-- `star x ⬝ᵥ x` is real and equals the sum of squared norms. -/
lemma dotProduct_star_self_eq_sum_normSq {n : Type*} [Fintype n] (x : n → ℂ) :
    star x ⬝ᵥ x = ∑ i, (Complex.normSq (x i) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
    Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Sum of `normSq` is nonnegative. -/
lemma sum_normSq_nonneg {n : Type*} [Fintype n] (x : n → ℂ) :
    0 ≤ ∑ i, Complex.normSq (x i) :=
  Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (x i)

/-! ## 2. Single-Qubit Pauli Matrices -/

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

/-- The three traceless Pauli matrices `X, Y, Z` indexed by `Fin 3`. -/
def pauliXYZ (i : Fin 3) : Mat2 := pauli i.succ

@[simp] lemma pauli_zero : pauli 0 = (1 : Mat2) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli, pauliI]

lemma pauli_isHermitian (k : Fin 4) : (pauli k).IsHermitian := by
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, pauliI, pauliX, pauliY, pauliZ, conjTranspose_apply]

lemma pauli_mul_self (k : Fin 4) : pauli k * pauli k = 1 := by
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, pauliI, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

lemma trace_pauli (k : Fin 4) : (pauli k).trace = if k = 0 then 2 else 0 := by
  fin_cases k <;> (simp [pauli, pauliI, pauliX, pauliY, pauliZ, Matrix.trace, Fin.sum_univ_two]; try ring)

lemma trace_pauli_mul (j k : Fin 4) :
    (pauli j * pauli k).trace = if j = k then 2 else 0 := by
  fin_cases j <;> fin_cases k <;>
    (simp [pauli, pauliI, pauliX, pauliY, pauliZ, Matrix.trace, Fin.sum_univ_two]; try ring)

/-- Entrywise completeness identity for single-qubit Pauli matrices:
`∑_{k=0}^3 (σ_k)_{i₁ j₁} (σ_k)_{j₂ i₂} = 2 δ_{i₁ i₂} δ_{j₁ j₂}`. -/
lemma pauli_completeness_entry (i₁ j₁ i₂ j₂ : Qubit) :
    ∑ k : Fin 4, pauli k i₁ j₁ * pauli k j₂ i₂ =
      if i₁ = i₂ ∧ j₁ = j₂ then (2 : ℂ) else 0 := by
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
    simp [Fin.sum_univ_four, pauli, pauliI, pauliX, pauliY, pauliZ] <;>
    ring

/-- Single-qubit Pauli basis expansion: `M = (1/2) ∑_k Tr(M σ_k) σ_k`. -/
lemma pauli1_expansion (M : Mat2) :
    M = (1 / 2 : ℂ) • ∑ k : Fin 4, (M * pauli k).trace • pauli k := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply]
  have hswap :
      ∑ k : Fin 4, (∑ a : Qubit, ∑ b : Qubit, M a b * pauli k b a) * pauli k i j =
      ∑ a : Qubit, ∑ b : Qubit, M a b * (∑ k : Fin 4, pauli k b a * pauli k i j) := by
    calc
      ∑ k : Fin 4, (∑ a : Qubit, ∑ b : Qubit, M a b * pauli k b a) * pauli k i j
          = ∑ k : Fin 4, ∑ a : Qubit, ∑ b : Qubit, M a b * (pauli k b a * pauli k i j) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            ring
      _ = ∑ a : Qubit, ∑ k : Fin 4, ∑ b : Qubit, M a b * (pauli k b a * pauli k i j) := by
            rw [Finset.sum_comm]
      _ = ∑ a : Qubit, ∑ b : Qubit, ∑ k : Fin 4, M a b * (pauli k b a * pauli k i j) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a : Qubit, ∑ b : Qubit, M a b * (∑ k : Fin 4, pauli k b a * pauli k i j) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
  rw [hswap]
  have hcomp : ∀ a b : Qubit,
      ∑ k : Fin 4, pauli k b a * pauli k i j = if b = j ∧ a = i then (2 : ℂ) else 0 :=
    fun a b => pauli_completeness_entry b a j i
  simp only [hcomp]
  fin_cases i <;> fin_cases j <;> (simp [Fin.sum_univ_two]; ring)

/-- Single-qubit Parseval identity: `Tr(A B) = (1/2) ∑_k Tr(A σ_k) Tr(B σ_k)`. -/
lemma trace_mul_eq_pauli1 (A B : Mat2) :
    (A * B).trace = (1 / 2 : ℂ) * ∑ k : Fin 4, (A * pauli k).trace * (B * pauli k).trace := by
  conv_lhs => rw [pauli1_expansion B]
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum, Matrix.trace_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_comm]

/-! ## 3. Multi-Qubit Kronecker Products and Parseval Identities -/

/-- Two-qubit Kronecker product on `Fin 2 × Fin 2`. -/
def kron2 (A B : Mat2) : Mat4 :=
  Matrix.of fun (a₁, b₁) (a₂, b₂) => A a₁ a₂ * B b₁ b₂

/-- Three-qubit Kronecker product on `Fin 2 × Fin 2 × Fin 2`. -/
def kron3 (A B C : Mat2) : Mat8 :=
  Matrix.of fun (a₁, b₁, c₁) (a₂, b₂, c₂) => A a₁ a₂ * B b₁ b₂ * C c₁ c₂

@[simp] lemma kron2_apply (A B : Mat2) (a₁ b₁ a₂ b₂ : Qubit) :
    kron2 A B (a₁, b₁) (a₂, b₂) = A a₁ a₂ * B b₁ b₂ := rfl

@[simp] lemma kron3_apply (A B C : Mat2) (a₁ b₁ c₁ a₂ b₂ c₂ : Qubit) :
    kron3 A B C (a₁, b₁, c₁) (a₂, b₂, c₂) = A a₁ a₂ * B b₁ b₂ * C c₁ c₂ := rfl

lemma kron2_one : kron2 (1 : Mat2) (1 : Mat2) = (1 : Mat4) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [kron2, Matrix.one_apply, ha, hb]

lemma kron3_one : kron3 (1 : Mat2) (1 : Mat2) (1 : Mat2) = (1 : Mat8) := by
  ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
  by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> by_cases hc : c₁ = c₂ <;>
    simp [kron3, Matrix.one_apply, ha, hb, hc]

lemma kron2_mul (A B A' B' : Mat2) :
    kron2 A B * kron2 A' B' = kron2 (A * A') (B * B') := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.mul_apply, kron2_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

private lemma sum_mul_sum_mul_sum {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → ℂ) (g : β → ℂ) (h : γ → ℂ) :
    (∑ a, f a) * (∑ b, g b) * (∑ c, h c) = ∑ a, ∑ b, ∑ c, f a * g b * h c := by
  rw [mul_assoc, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => by ring

lemma kron3_mul (A B C A' B' C' : Mat2) :
    kron3 A B C * kron3 A' B' C' = kron3 (A * A') (B * B') (C * C') := by
  ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
  simp only [Matrix.mul_apply, kron3_apply, Fintype.sum_prod_type]
  rw [sum_mul_sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => by ring

lemma kron2_conjTranspose (A B : Mat2) :
    (kron2 A B)ᴴ = kron2 Aᴴ Bᴴ := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [kron2, conjTranspose_apply]

lemma kron3_conjTranspose (A B C : Mat2) :
    (kron3 A B C)ᴴ = kron3 Aᴴ Bᴴ Cᴴ := by
  ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
  simp [kron3, conjTranspose_apply]

lemma kron3_map_star (A B C : Mat2) :
    (kron3 A B C).map star = kron3 (A.map star) (B.map star) (C.map star) := by
  ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
  simp [kron3]

lemma kron3_smul_left (c : ℂ) (A B C : Mat2) :
    kron3 (c • A) B C = c • kron3 A B C := by
  ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
  simp [kron3, mul_assoc]

lemma kron3_smul_mid (c : ℂ) (A B C : Mat2) :
    kron3 A (c • B) C = c • kron3 A B C := by
  ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
  simp [kron3]
  ring

lemma kron3_smul_right (c : ℂ) (A B C : Mat2) :
    kron3 A B (c • C) = c • kron3 A B C := by
  ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
  simp [kron3]
  ring

lemma kron2_isHermitian {A B : Mat2} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (kron2 A B).IsHermitian := by
  change (kron2 A B)ᴴ = kron2 A B
  rw [kron2_conjTranspose, hA.eq, hB.eq]

lemma kron3_isHermitian {A B C : Mat2} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hC : C.IsHermitian) : (kron3 A B C).IsHermitian := by
  change (kron3 A B C)ᴴ = kron3 A B C
  rw [kron3_conjTranspose, hA.eq, hB.eq, hC.eq]

lemma trace_kron2 (A B : Mat2) : (kron2 A B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, kron2_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]

lemma trace_kron3 (A B C : Mat2) : (kron3 A B C).trace = A.trace * B.trace * C.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, kron3_apply, Fintype.sum_prod_type]
  rw [sum_mul_sum_mul_sum]

/-- Two-qubit Pauli string `σ_a ⊗ σ_b`. -/
def pauli2 (a b : Fin 4) : Mat4 := kron2 (pauli a) (pauli b)

/-- Three-qubit Pauli string `σ_a ⊗ σ_b ⊗ σ_c`. -/
def pauli3 (a b c : Fin 4) : Mat8 := kron3 (pauli a) (pauli b) (pauli c)

/-- Pauli weight: number of non-identity tensor factors in `(a, b, c)`. -/
def pauliWeight (a b c : Fin 4) : ℕ :=
  (if a = 0 then 0 else 1) + (if b = 0 then 0 else 1) + (if c = 0 then 0 else 1)

lemma pauli2_isHermitian (a b : Fin 4) : (pauli2 a b).IsHermitian :=
  kron2_isHermitian (pauli_isHermitian a) (pauli_isHermitian b)

lemma pauli3_isHermitian (a b c : Fin 4) : (pauli3 a b c).IsHermitian :=
  kron3_isHermitian (pauli_isHermitian a) (pauli_isHermitian b) (pauli_isHermitian c)

lemma pauli3_zero : pauli3 0 0 0 = (1 : Mat8) := by
  simp [pauli3, kron3_one]

lemma trace_pauli3 (a b c : Fin 4) :
    (pauli3 a b c).trace = if a = 0 ∧ b = 0 ∧ c = 0 then 8 else 0 := by
  rw [pauli3, trace_kron3, trace_pauli, trace_pauli, trace_pauli]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
    (simp [ha, hb, hc]; try norm_num)

/-- Two-qubit Pauli completeness entrywise identity. -/
lemma pauli2_completeness_entry (x₁ y₁ x₂ y₂ : Qubit2) :
    ∑ a : Fin 4, ∑ b : Fin 4, pauli2 a b x₁ y₁ * pauli2 a b y₂ x₂ =
      if x₁ = x₂ ∧ y₁ = y₂ then (4 : ℂ) else 0 := by
  rcases x₁ with ⟨a₁, b₁⟩
  rcases y₁ with ⟨a₂, b₂⟩
  rcases x₂ with ⟨a₃, b₃⟩
  rcases y₂ with ⟨a₄, b₄⟩
  have hfact :
      ∑ a : Fin 4, ∑ b : Fin 4, pauli2 a b (a₁, b₁) (a₂, b₂) * pauli2 a b (a₄, b₄) (a₃, b₃) =
      (∑ a : Fin 4, pauli a a₁ a₂ * pauli a a₄ a₃) *
        (∑ b : Fin 4, pauli b b₁ b₂ * pauli b b₄ b₃) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [pauli2, kron2_apply]
    ring
  rw [hfact, pauli_completeness_entry, pauli_completeness_entry]
  by_cases ha1 : a₁ = a₃ <;> by_cases ha2 : a₂ = a₄ <;>
    by_cases hb1 : b₁ = b₃ <;> by_cases hb2 : b₂ = b₄ <;>
    (simp [ha1, ha2, hb1, hb2]; try norm_num)

/-- Two-qubit Pauli basis expansion: `M = (1/4) ∑_{a,b} Tr(M (σ_a ⊗ σ_b)) (σ_a ⊗ σ_b)`. -/
lemma pauli2_expansion (M : Mat4) :
    M = (1 / 4 : ℂ) • ∑ a : Fin 4, ∑ b : Fin 4, (M * pauli2 a b).trace • pauli2 a b := by
  ext x y
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply]
  have hswap :
      ∑ a : Fin 4, ∑ b : Fin 4, (∑ u : Qubit2, ∑ v : Qubit2, M u v * pauli2 a b v u) * pauli2 a b x y =
      ∑ u : Qubit2, ∑ v : Qubit2, M u v * (∑ a : Fin 4, ∑ b : Fin 4, pauli2 a b v u * pauli2 a b x y) := by
    calc
      ∑ a : Fin 4, ∑ b : Fin 4, (∑ u : Qubit2, ∑ v : Qubit2, M u v * pauli2 a b v u) * pauli2 a b x y
          = ∑ a : Fin 4, ∑ b : Fin 4, ∑ u : Qubit2, ∑ v : Qubit2,
              M u v * (pauli2 a b v u * pauli2 a b x y) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun v _ => ?_
            ring
      _ = ∑ a : Fin 4, ∑ u : Qubit2, ∑ v : Qubit2, ∑ b : Fin 4,
            M u v * (pauli2 a b v u * pauli2 a b x y) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ u : Qubit2, ∑ v : Qubit2, ∑ a : Fin 4, ∑ b : Fin 4,
            M u v * (pauli2 a b v u * pauli2 a b x y) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ u : Qubit2, ∑ v : Qubit2,
            M u v * (∑ a : Fin 4, ∑ b : Fin 4, pauli2 a b v u * pauli2 a b x y) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
  rw [hswap]
  have hcomp : ∀ u v : Qubit2,
      ∑ a : Fin 4, ∑ b : Fin 4, pauli2 a b v u * pauli2 a b x y =
        if v = y ∧ u = x then (4 : ℂ) else 0 :=
    fun u v => pauli2_completeness_entry v u y x
  simp only [hcomp]
  have hsum : ∑ u : Qubit2, ∑ v : Qubit2, M u v * (if v = y ∧ u = x then (4 : ℂ) else 0) =
      M x y * 4 := by
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp
      · intro v _ hvy; simp [hvy]
      · intro hy; exact (hy (Finset.mem_univ y)).elim
    · intro u _ hux
      refine Finset.sum_eq_zero fun v _ => ?_
      simp [hux]
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  rw [hsum]
  ring

/-- Two-qubit Parseval identity: `Tr(A B) = (1/4) ∑_{a,b} Tr(A P_{ab}) Tr(B P_{ab})`. -/
lemma trace_mul_eq_pauli2 (A B : Mat4) :
    (A * B).trace =
      (1 / 4 : ℂ) * ∑ a : Fin 4, ∑ b : Fin 4,
        (A * pauli2 a b).trace * (B * pauli2 a b).trace := by
  conv_lhs => rw [pauli2_expansion B]
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum, Matrix.trace_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_comm]

/-- Three-qubit Pauli completeness entrywise identity. -/
lemma pauli3_completeness_entry (x₁ y₁ x₂ y₂ : Qubit3) :
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, pauli3 a b c x₁ y₁ * pauli3 a b c y₂ x₂ =
      if x₁ = x₂ ∧ y₁ = y₂ then (8 : ℂ) else 0 := by
  rcases x₁ with ⟨a₁, b₁, c₁⟩
  rcases y₁ with ⟨a₂, b₂, c₂⟩
  rcases x₂ with ⟨a₃, b₃, c₃⟩
  rcases y₂ with ⟨a₄, b₄, c₄⟩
  have hfact :
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
        pauli3 a b c (a₁, b₁, c₁) (a₂, b₂, c₂) * pauli3 a b c (a₄, b₄, c₄) (a₃, b₃, c₃) =
      (∑ a : Fin 4, pauli a a₁ a₂ * pauli a a₄ a₃) *
        (∑ b : Fin 4, pauli b b₁ b₂ * pauli b b₄ b₃) *
        (∑ c : Fin 4, pauli c c₁ c₂ * pauli c c₄ c₃) := by
    rw [sum_mul_sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    simp only [pauli3, kron3_apply]
    ring
  rw [hfact, pauli_completeness_entry, pauli_completeness_entry, pauli_completeness_entry]
  by_cases ha1 : a₁ = a₃ <;> by_cases ha2 : a₂ = a₄ <;>
    by_cases hb1 : b₁ = b₃ <;> by_cases hb2 : b₂ = b₄ <;>
    by_cases hc1 : c₁ = c₃ <;> by_cases hc2 : c₂ = c₄ <;>
    (simp [ha1, ha2, hb1, hb2, hc1, hc2]; try norm_num)

/-- Three-qubit Pauli basis expansion: `M = (1/8) ∑_{a,b,c} Tr(M P_{abc}) P_{abc}`. -/
lemma pauli3_expansion (M : Mat8) :
    M = (1 / 8 : ℂ) • ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
      (M * pauli3 a b c).trace • pauli3 a b c := by
  ext x y
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply]
  have hswap :
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
        (∑ u : Qubit3, ∑ v : Qubit3, M u v * pauli3 a b c v u) * pauli3 a b c x y =
      ∑ u : Qubit3, ∑ v : Qubit3,
        M u v * (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, pauli3 a b c v u * pauli3 a b c x y) := by
    calc
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
        (∑ u : Qubit3, ∑ v : Qubit3, M u v * pauli3 a b c v u) * pauli3 a b c x y
          = ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ u : Qubit3, ∑ v : Qubit3,
              M u v * (pauli3 a b c v u * pauli3 a b c x y) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun v _ => ?_
            ring
      _ = ∑ a : Fin 4, ∑ b : Fin 4, ∑ u : Qubit3, ∑ v : Qubit3, ∑ c : Fin 4,
            M u v * (pauli3 a b c v u * pauli3 a b c x y) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ a : Fin 4, ∑ u : Qubit3, ∑ v : Qubit3, ∑ b : Fin 4, ∑ c : Fin 4,
            M u v * (pauli3 a b c v u * pauli3 a b c x y) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ u : Qubit3, ∑ v : Qubit3, ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
            M u v * (pauli3 a b c v u * pauli3 a b c x y) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ u : Qubit3, ∑ v : Qubit3,
            M u v * (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
              pauli3 a b c v u * pauli3 a b c x y) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
  rw [hswap]
  have hcomp : ∀ u v : Qubit3,
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, pauli3 a b c v u * pauli3 a b c x y =
        if v = y ∧ u = x then (8 : ℂ) else 0 :=
    fun u v => pauli3_completeness_entry v u y x
  simp only [hcomp]
  have hsum : ∑ u : Qubit3, ∑ v : Qubit3, M u v * (if v = y ∧ u = x then (8 : ℂ) else 0) =
      M x y * 8 := by
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp
      · intro v _ hvy; simp [hvy]
      · intro hy; exact (hy (Finset.mem_univ y)).elim
    · intro u _ hux
      refine Finset.sum_eq_zero fun v _ => ?_
      simp [hux]
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  rw [hsum]
  ring

/-- Three-qubit Parseval identity: `Tr(A B) = (1/8) ∑_{a,b,c} Tr(A P_{abc}) Tr(B P_{abc})`. -/
lemma trace_mul_eq_pauli3 (A B : Mat8) :
    (A * B).trace =
      (1 / 8 : ℂ) * ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
        (A * pauli3 a b c).trace * (B * pauli3 a b c).trace := by
  conv_lhs => rw [pauli3_expansion B]
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum, Matrix.trace_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_comm]

/-! ## 4. Density Matrices, Pure States, Partial Traces, and Qubit Permutations -/

/-- A three-qubit density matrix is an `8 × 8` positive semidefinite complex matrix of trace `1`.
Note that `PosSemidef` includes `IsHermitian`. -/
def IsDensityMatrix (ρ : Mat8) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Pure state density matrix `|ψ⟩⟨ψ|` for a state vector `ψ : Qubit3 → ℂ`. -/
def pureState (ψ : Qubit3 → ℂ) : Mat8 :=
  Matrix.vecMulVec ψ (star ψ)

/-- Maximally mixed three-qubit state `I / 8`. -/
noncomputable def maxMixed : Mat8 :=
  ((1 / 8 : ℝ) : ℂ) • (1 : Mat8)

/-- Convex mixture `p ρ₁ + (1 - p) ρ₂` of two three-qubit matrices. -/
def convexMix (p : ℝ) (ρ₁ ρ₂ : Mat8) : Mat8 :=
  (p : ℂ) • ρ₁ + ((1 - p : ℝ) : ℂ) • ρ₂

@[simp] lemma pureState_apply (ψ : Qubit3 → ℂ) (i j : Qubit3) :
    pureState ψ i j = ψ i * star (ψ j) := rfl

lemma pureState_posSemidef (ψ : Qubit3 → ℂ) : (pureState ψ).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star ψ

lemma pureState_isHermitian (ψ : Qubit3 → ℂ) : (pureState ψ).IsHermitian :=
  (pureState_posSemidef ψ).isHermitian

lemma pureState_trace (ψ : Qubit3 → ℂ) :
    (pureState ψ).trace = star ψ ⬝ᵥ ψ := by
  simp only [Matrix.trace, Matrix.diag_apply, pureState_apply, dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma pureState_isDensityMatrix {ψ : Qubit3 → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    IsDensityMatrix (pureState ψ) :=
  ⟨pureState_posSemidef ψ, by rw [pureState_trace, hψ]⟩

lemma trace_pureState_mul (ψ : Qubit3 → ℂ) (M : Mat8) :
    (pureState ψ * M).trace = star ψ ⬝ᵥ (M *ᵥ ψ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply,
    dotProduct, mulVec, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma pureState_mul_pureState (u v : Qubit3 → ℂ) :
    pureState u * pureState v = (star u ⬝ᵥ v) • Matrix.vecMulVec u (star v) := by
  ext i j
  simp only [Matrix.mul_apply, pureState_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, smul_eq_mul, dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma pureState_mul_self_of_norm_one {u : Qubit3 → ℂ} (hu : star u ⬝ᵥ u = 1) :
    pureState u * pureState u = pureState u := by
  rw [pureState_mul_pureState, hu, one_smul]
  rfl

lemma pureState_mul_eq_zero_of_orth {u v : Qubit3 → ℂ} (h : star u ⬝ᵥ v = 0) :
    pureState u * pureState v = 0 := by
  rw [pureState_mul_pureState, h, zero_smul]

lemma mul_pureState_of_mulVec {A : Mat8} {u : Qubit3 → ℂ} {μ : ℂ}
    (h : A *ᵥ u = μ • u) : A * pureState u = μ • pureState u := by
  ext i j
  have hi := congrFun h i
  simp only [Matrix.mul_apply, pureState_apply, Matrix.smul_apply, smul_eq_mul] at hi ⊢
  calc
    ∑ k : Qubit3, A i k * (u k * star (u j))
        = (∑ k : Qubit3, A i k * u k) * star (u j) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
    _ = (A *ᵥ u) i * star (u j) := rfl
    _ = μ * (u i * star (u j)) := by
          rw [hi]
          simp [mul_assoc]

lemma maxMixed_isDensityMatrix : IsDensityMatrix maxMixed := by
  refine ⟨posSemidef_smul_ofReal Matrix.PosSemidef.one (by positivity), ?_⟩
  simp only [maxMixed, Matrix.trace_smul, Matrix.trace_one, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul]
  norm_num

lemma convexMix_isDensityMatrix {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ρ₁ ρ₂ : Mat8} (h₁ : IsDensityMatrix ρ₁) (h₂ : IsDensityMatrix ρ₂) :
    IsDensityMatrix (convexMix p ρ₁ ρ₂) := by
  refine ⟨(posSemidef_smul_ofReal h₁.1 hp0).add (posSemidef_smul_ofReal h₂.1 (by linarith)), ?_⟩
  simp only [convexMix, Matrix.trace_add, Matrix.trace_smul, h₁.2, h₂.2, smul_eq_mul, mul_one]
  push_cast
  ring

/-- Partial trace over qubits B and C, yielding the 1-qubit marginal `ρ_A`. -/
def partialTraceBC (ρ : Mat8) : Mat2 :=
  Matrix.of fun a₁ a₂ => ∑ b : Qubit, ∑ c : Qubit, ρ (a₁, b, c) (a₂, b, c)

/-- Partial trace over qubit A, yielding the 2-qubit marginal `ρ_{BC}`. -/
def partialTraceA (ρ : Mat8) : Mat4 :=
  Matrix.of fun (b₁, c₁) (b₂, c₂) => ∑ a : Qubit, ρ (a, b₁, c₁) (a, b₂, c₂)

lemma partialTraceBC_trace (ρ : Mat8) : (partialTraceBC ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, partialTraceBC, Matrix.of_apply,
    Fintype.sum_prod_type]

lemma partialTraceA_trace (ρ : Mat8) : (partialTraceA ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, partialTraceA, Matrix.of_apply,
    Fintype.sum_prod_type]
  trans ∑ b : Qubit, ∑ a : Qubit, ∑ c : Qubit, ρ (a, b, c) (a, b, c)
  · refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
  · exact Finset.sum_comm

lemma partialTraceBC_posSemidef {ρ : Mat8} (hρ : ρ.PosSemidef) :
    (partialTraceBC ρ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext a₁ a₂
    simp only [conjTranspose_apply, partialTraceBC, Matrix.of_apply, star_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    have hH := congrFun (congrFun hρ.isHermitian.eq (a₁, b, c)) (a₂, b, c)
    simpa [conjTranspose_apply] using hH
  · have hterm : ∀ b c : Qubit,
        star (fun t : Qubit3 => if t.2.1 = b ∧ t.2.2 = c then x t.1 else 0) ⬝ᵥ
          (ρ *ᵥ (fun t : Qubit3 => if t.2.1 = b ∧ t.2.2 = c then x t.1 else 0)) =
        ∑ a₁ : Qubit, ∑ a₂ : Qubit, star (x a₁) * (ρ (a₁, b, c) (a₂, b, c) * x a₂) := by
      intro b c
      simp only [dotProduct, mulVec, Pi.star_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single c]
        · simp only [true_and, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a₂ _ => ?_
          rw [Finset.sum_eq_single b]
          · rw [Finset.sum_eq_single c]
            · simp
            · intro c₂ _ hc₂; simp [hc₂]
            · intro hc; exact (hc (Finset.mem_univ c)).elim
          · intro b₂ _ hb₂
            refine Finset.sum_eq_zero fun c₂ _ => ?_
            simp [hb₂]
          · intro hb; exact (hb (Finset.mem_univ b)).elim
        · intro c₁ _ hc₁; simp [hc₁]
        · intro hc; exact (hc (Finset.mem_univ c)).elim
      · intro b₁ _ hb₁
        refine Finset.sum_eq_zero fun c₁ _ => ?_
        simp [hb₁]
      · intro hb; exact (hb (Finset.mem_univ b)).elim
    have hsum :
        star x ⬝ᵥ (partialTraceBC ρ *ᵥ x) =
          ∑ b : Qubit, ∑ c : Qubit,
            star (fun t : Qubit3 => if t.2.1 = b ∧ t.2.2 = c then x t.1 else 0) ⬝ᵥ
              (ρ *ᵥ (fun t : Qubit3 => if t.2.1 = b ∧ t.2.2 = c then x t.1 else 0)) := by
      simp_rw [hterm]
      simp only [dotProduct, mulVec, partialTraceBC, Matrix.of_apply, Pi.star_apply]
      calc
        ∑ a₁ : Qubit, star (x a₁) * ∑ a₂ : Qubit, (∑ b : Qubit, ∑ c : Qubit, ρ (a₁, b, c) (a₂, b, c)) * x a₂
            = ∑ a₁ : Qubit, ∑ a₂ : Qubit, ∑ b : Qubit, ∑ c : Qubit,
                star (x a₁) * (ρ (a₁, b, c) (a₂, b, c) * x a₂) := by
              refine Finset.sum_congr rfl fun a₁ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a₂ _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
        _ = ∑ a₁ : Qubit, ∑ b : Qubit, ∑ c : Qubit, ∑ a₂ : Qubit,
              star (x a₁) * (ρ (a₁, b, c) (a₂, b, c) * x a₂) := by
              refine Finset.sum_congr rfl fun a₁ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
        _ = ∑ b : Qubit, ∑ c : Qubit, ∑ a₁ : Qubit, ∑ a₂ : Qubit,
              star (x a₁) * (ρ (a₁, b, c) (a₂, b, c) * x a₂) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
    rw [hsum]
    exact Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ =>
      hρ.dotProduct_mulVec_nonneg _

lemma trace_partialTraceBC_mul (ρ : Mat8) (A : Mat2) :
    (partialTraceBC ρ * A).trace = (ρ * kron3 A 1 1).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, partialTraceBC, Matrix.of_apply,
    kron3_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  have hrhs : ∀ b₁ c₁ : Qubit,
      ∑ a₂ : Qubit, ∑ b₂ : Qubit, ∑ c₂ : Qubit,
        ρ (a₁, b₁, c₁) (a₂, b₂, c₂) * (A a₂ a₁ * (1 : Mat2) b₂ b₁ * (1 : Mat2) c₂ c₁) =
      ∑ a₂ : Qubit, ρ (a₁, b₁, c₁) (a₂, b₁, c₁) * A a₂ a₁ := by
    intro b₁ c₁
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [Finset.sum_eq_single b₁]
    · rw [Finset.sum_eq_single c₁]
      · simp
      · intro c₂ _ hc₂; simp [hc₂]
      · intro hc; exact (hc (Finset.mem_univ c₁)).elim
    · intro b₂ _ hb₂
      refine Finset.sum_eq_zero fun c₂ _ => ?_
      simp [hb₂]
    · intro hb; exact (hb (Finset.mem_univ b₁)).elim
  simp_rw [hrhs]
  calc
    ∑ a₂ : Qubit, (∑ b₁ : Qubit, ∑ c₁ : Qubit, ρ (a₁, b₁, c₁) (a₂, b₁, c₁)) * A a₂ a₁
        = ∑ a₂ : Qubit, ∑ b₁ : Qubit, ∑ c₁ : Qubit, ρ (a₁, b₁, c₁) (a₂, b₁, c₁) * A a₂ a₁ := by
          refine Finset.sum_congr rfl fun a₂ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_mul _ _ _
    _ = ∑ b₁ : Qubit, ∑ c₁ : Qubit, ∑ a₂ : Qubit, ρ (a₁, b₁, c₁) (a₂, b₁, c₁) * A a₂ a₁ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_comm

lemma trace_partialTraceA_mul (ρ : Mat8) (B C : Mat2) :
    (partialTraceA ρ * kron2 B C).trace = (ρ * kron3 1 B C).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, partialTraceA, Matrix.of_apply,
    kron2_apply, kron3_apply, Fintype.sum_prod_type]
  have hrhs : ∀ a₁ b₁ c₁ : Qubit,
      ∑ a₂ : Qubit, ∑ b₂ : Qubit, ∑ c₂ : Qubit,
        ρ (a₁, b₁, c₁) (a₂, b₂, c₂) * ((1 : Mat2) a₂ a₁ * B b₂ b₁ * C c₂ c₁) =
      ∑ b₂ : Qubit, ∑ c₂ : Qubit, ρ (a₁, b₁, c₁) (a₁, b₂, c₂) * (B b₂ b₁ * C c₂ c₁) := by
    intro a₁ b₁ c₁
    rw [Finset.sum_eq_single a₁]
    · simp
    · intro a₂ _ ha₂
      refine Finset.sum_eq_zero fun b₂ _ => Finset.sum_eq_zero fun c₂ _ => ?_
      simp [ha₂]
    · intro ha; exact (ha (Finset.mem_univ a₁)).elim
  simp_rw [hrhs]
  calc
    ∑ b₁ : Qubit, ∑ c₁ : Qubit, ∑ b₂ : Qubit, ∑ c₂ : Qubit,
      (∑ a₁ : Qubit, ρ (a₁, b₁, c₁) (a₁, b₂, c₂)) * (B b₂ b₁ * C c₂ c₁)
        = ∑ b₁ : Qubit, ∑ c₁ : Qubit, ∑ b₂ : Qubit, ∑ c₂ : Qubit, ∑ a₁ : Qubit,
            ρ (a₁, b₁, c₁) (a₁, b₂, c₂) * (B b₂ b₁ * C c₂ c₁) := by
          refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun c₁ _ =>
            Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun c₂ _ => Finset.sum_mul _ _ _
    _ = ∑ b₁ : Qubit, ∑ c₁ : Qubit, ∑ a₁ : Qubit, ∑ b₂ : Qubit, ∑ c₂ : Qubit,
          ρ (a₁, b₁, c₁) (a₁, b₂, c₂) * (B b₂ b₁ * C c₂ c₁) := by
          refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun c₁ _ => ?_
          trans ∑ b₂ : Qubit, ∑ a₁ : Qubit, ∑ c₂ : Qubit,
            ρ (a₁, b₁, c₁) (a₁, b₂, c₂) * (B b₂ b₁ * C c₂ c₁)
          · refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_comm
          · exact Finset.sum_comm
    _ = ∑ a₁ : Qubit, ∑ b₁ : Qubit, ∑ c₁ : Qubit, ∑ b₂ : Qubit, ∑ c₂ : Qubit,
          ρ (a₁, b₁, c₁) (a₁, b₂, c₂) * (B b₂ b₁ * C c₂ c₁) := by
          trans ∑ b₁ : Qubit, ∑ a₁ : Qubit, ∑ c₁ : Qubit, ∑ b₂ : Qubit, ∑ c₂ : Qubit,
            ρ (a₁, b₁, c₁) (a₁, b₂, c₂) * (B b₂ b₁ * C c₂ c₁)
          · refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_comm
          · exact Finset.sum_comm

/-- Cyclic qubit permutation `(a, b, c) ↦ (b, c, a)`. -/
def cycleQubits : Qubit3 ≃ Qubit3 where
  toFun t := (t.2.1, t.2.2, t.1)
  invFun t := (t.2.2, t.1, t.2.1)
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _⟩ => rfl

/-- Cyclically permute the three qubits of a density matrix:
`(permuteCyclic ρ) (a₁, b₁, c₁) (a₂, b₂, c₂) = ρ (b₁, c₁, a₁) (b₂, c₂, a₂)`. -/
def permuteCyclic (ρ : Mat8) : Mat8 :=
  ρ.submatrix cycleQubits cycleQubits

lemma permuteCyclic_posSemidef {ρ : Mat8} (hρ : ρ.PosSemidef) :
    (permuteCyclic ρ).PosSemidef :=
  hρ.submatrix cycleQubits

lemma permuteCyclic_trace (ρ : Mat8) : (permuteCyclic ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, permuteCyclic, Matrix.submatrix_apply]
  exact Equiv.sum_comp cycleQubits (fun t => ρ t t)

lemma permuteCyclic_isDensityMatrix {ρ : Mat8} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (permuteCyclic ρ) :=
  ⟨permuteCyclic_posSemidef hρ.1, by rw [permuteCyclic_trace, hρ.2]⟩

lemma trace_permuteCyclic_kron3 (ρ : Mat8) (A B C : Mat2) :
    (permuteCyclic ρ * kron3 A B C).trace = (ρ * kron3 B C A).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, permuteCyclic,
    Matrix.submatrix_apply, kron3_apply, cycleQubits, Equiv.coe_fn_mk, Fintype.sum_prod_type]
  calc
    ∑ a₁ : Qubit, ∑ b₁ : Qubit, ∑ c₁ : Qubit,
      ∑ a₂ : Qubit, ∑ b₂ : Qubit, ∑ c₂ : Qubit,
        ρ (b₁, c₁, a₁) (b₂, c₂, a₂) * (A a₂ a₁ * B b₂ b₁ * C c₂ c₁)
      = ∑ b₁ : Qubit, ∑ c₁ : Qubit, ∑ a₁ : Qubit,
          ∑ b₂ : Qubit, ∑ c₂ : Qubit, ∑ a₂ : Qubit,
            ρ (b₁, c₁, a₁) (b₂, c₂, a₂) * (B b₂ b₁ * C c₂ c₁ * A a₂ a₁) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c₁ _ => ?_
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₂ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c₂ _ => ?_
          refine Finset.sum_congr rfl fun a₂ _ => ?_
          ring

/-! ## 5. Two-Body Correlation Matrices and Sector Lengths -/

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

lemma frobNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    0 ≤ frobNormSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frobNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    0 ≤ frobNorm M :=
  Real.sqrt_nonneg _

lemma frobNorm_sq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    (frobNorm M) ^ 2 = frobNormSq M :=
  Real.sq_sqrt (frobNormSq_nonneg M)

lemma frobNormSq_smul {m n : Type*} [Fintype m] [Fintype n] (r : ℝ) (M : Matrix m n ℝ) :
    frobNormSq (r • M) = r ^ 2 * frobNormSq M := by
  simp only [frobNormSq, Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

lemma frobNorm_smul_of_nonneg {m n : Type*} [Fintype m] [Fintype n] {r : ℝ} (hr : 0 ≤ r)
    (M : Matrix m n ℝ) : frobNorm (r • M) = r * frobNorm M := by
  rw [frobNorm, frobNormSq_smul, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr, frobNorm]

lemma corrAB_permuteCyclic (ρ : Mat8) : corrAB (permuteCyclic ρ) = corrCA ρ := by
  ext i j
  simp only [corrAB, corrCA, Matrix.of_apply, pauli3]
  rw [trace_permuteCyclic_kron3]

lemma corrBC_permuteCyclic (ρ : Mat8) : corrBC (permuteCyclic ρ) = corrAB ρ := by
  ext i j
  simp only [corrBC, corrAB, Matrix.of_apply, pauli3]
  rw [trace_permuteCyclic_kron3]

lemma corrCA_permuteCyclic (ρ : Mat8) : corrCA (permuteCyclic ρ) = corrBC ρ := by
  ext i j
  simp only [corrCA, corrBC, Matrix.of_apply, pauli3]
  rw [trace_permuteCyclic_kron3]

lemma sectorLengths_permuteCyclic (ρ : Mat8) :
    sectorLengths (permuteCyclic ρ) =
      ((sectorLengths ρ).2.2, (sectorLengths ρ).1, (sectorLengths ρ).2.1) := by
  simp only [sectorLengths, corrAB_permuteCyclic, corrBC_permuteCyclic, corrCA_permuteCyclic]

lemma corrAB_add (ρ₁ ρ₂ : Mat8) : corrAB (ρ₁ + ρ₂) = corrAB ρ₁ + corrAB ρ₂ := by
  ext i j
  simp [corrAB, add_mul, Matrix.trace_add]

lemma corrBC_add (ρ₁ ρ₂ : Mat8) : corrBC (ρ₁ + ρ₂) = corrBC ρ₁ + corrBC ρ₂ := by
  ext i j
  simp [corrBC, add_mul, Matrix.trace_add]

lemma corrCA_add (ρ₁ ρ₂ : Mat8) : corrCA (ρ₁ + ρ₂) = corrCA ρ₁ + corrCA ρ₂ := by
  ext i j
  simp [corrCA, add_mul, Matrix.trace_add]

lemma corrAB_smul_ofReal (r : ℝ) (ρ : Mat8) : corrAB ((r : ℂ) • ρ) = r • corrAB ρ := by
  ext i j
  simp [corrAB, Matrix.trace_smul]

lemma corrBC_smul_ofReal (r : ℝ) (ρ : Mat8) : corrBC ((r : ℂ) • ρ) = r • corrBC ρ := by
  ext i j
  simp [corrBC, Matrix.trace_smul]

lemma corrCA_smul_ofReal (r : ℝ) (ρ : Mat8) : corrCA ((r : ℂ) • ρ) = r • corrCA ρ := by
  ext i j
  simp [corrCA, Matrix.trace_smul]

lemma corrAB_maxMixed : corrAB maxMixed = 0 := by
  ext i j
  simp only [corrAB, maxMixed, Matrix.of_apply, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, smul_eq_mul, Matrix.zero_apply, trace_pauli3]
  simp

lemma corrBC_maxMixed : corrBC maxMixed = 0 := by
  ext i j
  simp only [corrBC, maxMixed, Matrix.of_apply, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, smul_eq_mul, Matrix.zero_apply, trace_pauli3]
  simp

lemma corrCA_maxMixed : corrCA maxMixed = 0 := by
  ext i j
  simp only [corrCA, maxMixed, Matrix.of_apply, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, smul_eq_mul, Matrix.zero_apply, trace_pauli3]
  simp

lemma sectorLengths_maxMixed : sectorLengths maxMixed = (0, 0, 0) := by
  simp [sectorLengths, corrAB_maxMixed, corrBC_maxMixed, corrCA_maxMixed, frobNorm, frobNormSq]

/-! ## 6. Spin-Reversal Operator `J = (iY)^{\otimes 3} K` -/

/-- Single-qubit spin-flip unitary `iY = !![0, 1; -1, 0]`. -/
def pauliIY : Mat2 := !![0, 1; -1, 0]

lemma pauliIY_eq_I_smul_pauliY : pauliIY = Complex.I • pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliIY, pauliY]

lemma pauliIY_map_star : pauliIY.map star = pauliIY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliIY]

lemma pauliIY_conjTranspose : pauliIYᴴ = -pauliIY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliIY, conjTranspose_apply]

lemma pauliIY_mul_self : pauliIY * pauliIY = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliIY, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliIY_mul_conjTranspose : pauliIY * pauliIYᴴ = 1 := by
  rw [pauliIY_conjTranspose, Matrix.mul_neg, pauliIY_mul_self, neg_neg]

lemma pauliIY_conjTranspose_mul : pauliIYᴴ * pauliIY = 1 := by
  rw [pauliIY_conjTranspose, Matrix.neg_mul, pauliIY_mul_self, neg_neg]

/-- Single-qubit spin-reversal identity `(iY) \overline{\sigma_k} (iY)^\dagger = \pm \sigma_k`. -/
lemma spinFlip1_pauli (k : Fin 4) :
    pauliIY * (pauli k).map star * pauliIYᴴ =
      (if k = 0 then (1 : ℂ) else -1) • pauli k := by
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, pauliI, pauliX, pauliY, pauliZ, pauliIY, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, conjTranspose_apply, Fin.sum_univ_two]

/-- Three-qubit unitary part of spin reversal: `S = (iY)^{\otimes 3}`. -/
def spinFlipOp : Mat8 := kron3 pauliIY pauliIY pauliIY

lemma spinFlipOp_map_star : spinFlipOp.map star = spinFlipOp := by
  rw [spinFlipOp, kron3_map_star, pauliIY_map_star]

lemma spinFlipOp_conjTranspose : spinFlipOpᴴ = -spinFlipOp := by
  rw [spinFlipOp, kron3_conjTranspose, pauliIY_conjTranspose]
  ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
  simp [kron3]

lemma spinFlipOp_mul_self : spinFlipOp * spinFlipOp = -1 := by
  rw [spinFlipOp, kron3_mul, pauliIY_mul_self, ← kron3_one]
  ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
  simp [kron3]

lemma spinFlipOp_mul_conjTranspose : spinFlipOp * spinFlipOpᴴ = 1 := by
  rw [spinFlipOp_conjTranspose, Matrix.mul_neg, spinFlipOp_mul_self, neg_neg]

lemma spinFlipOp_conjTranspose_mul : spinFlipOpᴴ * spinFlipOp = 1 := by
  rw [spinFlipOp_conjTranspose, Matrix.neg_mul, spinFlipOp_mul_self, neg_neg]

/-- Antiunitary spin-reversal map on three-qubit state vectors: `J u = (iY)^{\otimes 3} \bar u`. -/
def spinFlipVec (u : Qubit3 → ℂ) : Qubit3 → ℂ :=
  spinFlipOp *ᵥ star u

/-- Matrix conjugation by spin reversal: `J M J^{-1} = S \overline{M} S^\dagger`. -/
def spinFlipMat (M : Mat8) : Mat8 :=
  spinFlipOp * M.map star * spinFlipOpᴴ

/-- Spin-reversal symmetrization `\tilde{\rho} = (\rho + J \rho J^{-1}) / 2`. -/
noncomputable def spinFlipSymm (ρ : Mat8) : Mat8 :=
  ((1 / 2 : ℝ) : ℂ) • (ρ + spinFlipMat ρ)

lemma star_mulVec_map_star {n : Type*} [Fintype n] (A : Matrix n n ℂ) (v : n → ℂ) :
    star (A *ᵥ v) = A.map star *ᵥ star v := by
  ext i
  simp [mulVec, dotProduct]

/-- `J^2 = -I` on state vectors. -/
lemma spinFlipVec_spinFlipVec (u : Qubit3 → ℂ) :
    spinFlipVec (spinFlipVec u) = -u := by
  simp only [spinFlipVec, star_mulVec_map_star, spinFlipOp_map_star, star_star,
    Matrix.mulVec_mulVec, spinFlipOp_mul_self, Matrix.neg_mulVec, Matrix.one_mulVec]

/-- Antiunitarity of `J`: `⟨Ju, Jv⟩ = ⟨v, u⟩` (with `⟨x, y⟩ = star x ⬝ᵥ y`). -/
lemma dotProduct_star_spinFlipVec (u v : Qubit3 → ℂ) :
    star (spinFlipVec u) ⬝ᵥ spinFlipVec v = star v ⬝ᵥ u := by
  simp only [spinFlipVec]
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    spinFlipOp_conjTranspose_mul, Matrix.vecMul_one, star_star, dotProduct_comm]

/-- Kramers orthogonality: `⟨u, Ju⟩ = 0` for every three-qubit state vector `u`. -/
lemma dotProduct_star_self_spinFlipVec (u : Qubit3 → ℂ) :
    star u ⬝ᵥ spinFlipVec u = 0 := by
  have h1 := dotProduct_star_spinFlipVec (spinFlipVec u) u
  rw [spinFlipVec_spinFlipVec, star_neg, neg_dotProduct] at h1
  have h3 : (2 : ℂ) * (star u ⬝ᵥ spinFlipVec u) = 0 := by linear_combination -h1
  exact (mul_eq_zero.mp h3).resolve_left (by norm_num)

lemma spinFlipVec_smul_real (r : ℝ) (u : Qubit3 → ℂ) :
    spinFlipVec ((r : ℂ) • u) = (r : ℂ) • spinFlipVec u := by
  simp only [spinFlipVec, star_smul, Complex.star_def, Complex.conj_ofReal, Matrix.mulVec_smul]

lemma spinFlipMat_involutive (M : Mat8) : spinFlipMat (spinFlipMat M) = M := by
  simp only [spinFlipMat]
  have hmap : (spinFlipOp * M.map star * spinFlipOpᴴ).map star =
      spinFlipOp * M * spinFlipOpᴴ := by
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, star_sum, star_mul']
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : ∀ l : Qubit3,
        star (spinFlipOp i l) * star (star (M l k)) * star (spinFlipOpᴴ k j) =
        spinFlipOp i l * M l k * spinFlipOpᴴ k j := by
      intro l
      have hs1 : star (spinFlipOp i l) = spinFlipOp i l := by
        simpa using congrFun (congrFun spinFlipOp_map_star i) l
      have hs2 : star (spinFlipOpᴴ k j) = spinFlipOpᴴ k j := by
        rw [spinFlipOp_conjTranspose, Matrix.neg_apply, star_neg]
        have := congrFun (congrFun spinFlipOp_map_star k) j
        simpa using congrArg Neg.neg this
      rw [hs1, hs2, star_star]
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => h1 l
  rw [hmap]
  have hSH2 : spinFlipOpᴴ * spinFlipOpᴴ = -1 := by
    rw [spinFlipOp_conjTranspose, Matrix.neg_mul, Matrix.mul_neg, neg_neg, spinFlipOp_mul_self]
  calc
    spinFlipOp * (spinFlipOp * M * spinFlipOpᴴ) * spinFlipOpᴴ
        = (spinFlipOp * spinFlipOp) * M * (spinFlipOpᴴ * spinFlipOpᴴ) := by
          simp only [Matrix.mul_assoc]
    _ = (-1) * M * (-1) := by rw [spinFlipOp_mul_self, hSH2]
    _ = M := by simp

lemma spinFlipMat_mul (M N : Mat8) :
    spinFlipMat (M * N) = spinFlipMat M * spinFlipMat N := by
  have hmap : (M * N).map star = M.map star * N.map star := by
    ext i j
    simp [Matrix.mul_apply, map_sum]
  simp only [spinFlipMat, hmap]
  calc
    spinFlipOp * (M.map star * N.map star) * spinFlipOpᴴ
        = spinFlipOp * M.map star * (1 : Mat8) * N.map star * spinFlipOpᴴ := by
          simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = spinFlipOp * M.map star * (spinFlipOpᴴ * spinFlipOp) * N.map star * spinFlipOpᴴ := by
          rw [spinFlipOp_conjTranspose_mul]
    _ = (spinFlipOp * M.map star * spinFlipOpᴴ) * (spinFlipOp * N.map star * spinFlipOpᴴ) := by
          simp only [Matrix.mul_assoc]

lemma spinFlipMat_add (M N : Mat8) :
    spinFlipMat (M + N) = spinFlipMat M + spinFlipMat N := by
  have hmap : (M + N).map star = M.map star + N.map star := by
    ext i j; simp
  simp only [spinFlipMat, hmap, Matrix.mul_add, Matrix.add_mul]

lemma spinFlipMat_smul_real (r : ℝ) (M : Mat8) :
    spinFlipMat ((r : ℂ) • M) = (r : ℂ) • spinFlipMat M := by
  have hmap : ((r : ℂ) • M).map star = (r : ℂ) • M.map star := by
    ext i j; simp
  simp only [spinFlipMat, hmap, Matrix.mul_smul, Matrix.smul_mul]

lemma spinFlipMat_one : spinFlipMat (1 : Mat8) = 1 := by
  have hmap : (1 : Mat8).map star = 1 := by
    ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  simp only [spinFlipMat, hmap, Matrix.mul_one, spinFlipOp_mul_conjTranspose]

lemma spinFlipMat_trace (M : Mat8) : (spinFlipMat M).trace = star M.trace := by
  simp only [spinFlipMat]
  rw [Matrix.trace_mul_cycle, spinFlipOp_conjTranspose_mul, Matrix.one_mul]
  simp [Matrix.trace]

lemma spinFlipMat_posSemidef {ρ : Mat8} (hρ : ρ.PosSemidef) :
    (spinFlipMat ρ).PosSemidef := by
  have hmap : ρ.map star = ρᵀ := by
    ext i j
    have hH := congrFun (congrFun hρ.isHermitian.eq j) i
    simpa [conjTranspose_apply] using hH
  rw [spinFlipMat, hmap]
  exact hρ.transpose.mul_mul_conjTranspose_same spinFlipOp

lemma spinFlipMat_pureState (u : Qubit3 → ℂ) :
    spinFlipMat (pureState u) = pureState (spinFlipVec u) := by
  ext i j
  simp only [spinFlipMat, pureState_apply, spinFlipVec, Matrix.mul_apply, Matrix.map_apply,
    mulVec, dotProduct, Pi.star_apply, star_mul', star_star, conjTranspose_apply, star_sum]
  calc
    ∑ x : Qubit3, (∑ y : Qubit3, spinFlipOp i y * (star (u y) * u x)) * star (spinFlipOp j x)
        = (∑ y : Qubit3, spinFlipOp i y * star (u y)) *
            (∑ x : Qubit3, u x * star (spinFlipOp j x)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          ring
    _ = (∑ y : Qubit3, spinFlipOp i y * star (u y)) *
          (∑ x : Qubit3, star (spinFlipOp j x) * u x) := by
          congr 1
          exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- Action of spin reversal on any three-qubit Pauli string: `J P J^{-1} = (-1)^{wt(P)} P`. -/
lemma spinFlipMat_pauli3 (a b c : Fin 4) :
    spinFlipMat (pauli3 a b c) = ((-1 : ℂ) ^ pauliWeight a b c) • pauli3 a b c := by
  simp only [spinFlipMat, spinFlipOp, pauli3, kron3_map_star, kron3_conjTranspose, kron3_mul,
    spinFlip1_pauli, kron3_smul_left, kron3_smul_mid, kron3_smul_right, smul_smul]
  congr 1
  simp only [pauliWeight, pow_add]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
    simp [ha, hb, hc]

lemma spinFlipMat_fixed_mulVec {M : Mat8} (hM : spinFlipMat M = M) (u : Qubit3 → ℂ) :
    M *ᵥ spinFlipVec u = spinFlipVec (M *ᵥ u) := by
  have hcomm : M * spinFlipOp = spinFlipOp * M.map star := by
    calc
      M * spinFlipOp = spinFlipMat M * spinFlipOp := by rw [hM]
      _ = spinFlipOp * M.map star * (spinFlipOpᴴ * spinFlipOp) := by
            simp only [spinFlipMat, Matrix.mul_assoc]
      _ = spinFlipOp * M.map star := by rw [spinFlipOp_conjTranspose_mul, Matrix.mul_one]
  simp only [spinFlipVec, Matrix.mulVec_mulVec, star_mulVec_map_star, hcomm]

lemma spinFlipSymm_isDensityMatrix {ρ : Mat8} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (spinFlipSymm ρ) := by
  refine ⟨posSemidef_smul_ofReal (hρ.1.add (spinFlipMat_posSemidef hρ.1)) (by positivity), ?_⟩
  simp only [spinFlipSymm, Matrix.trace_smul, Matrix.trace_add, spinFlipMat_trace, hρ.2,
    star_one, smul_eq_mul]
  norm_num

lemma spinFlipSymm_fixed (ρ : Mat8) : spinFlipMat (spinFlipSymm ρ) = spinFlipSymm ρ := by
  simp only [spinFlipSymm, spinFlipMat_smul_real, spinFlipMat_add, spinFlipMat_involutive,
    add_comm]

lemma trace_spinFlipSymm_pauli3_of_weight_two {ρ : Mat8} (hρ : ρ.IsHermitian)
    {a b c : Fin 4} (hw : pauliWeight a b c = 2) :
    (spinFlipSymm ρ * pauli3 a b c).trace = (ρ * pauli3 a b c).trace := by
  have hP : spinFlipMat (pauli3 a b c) = pauli3 a b c := by
    rw [spinFlipMat_pauli3, hw]
    norm_num
  have hflip : (spinFlipMat ρ * pauli3 a b c).trace = (ρ * pauli3 a b c).trace := by
    calc
      (spinFlipMat ρ * pauli3 a b c).trace
          = (spinFlipMat ρ * spinFlipMat (pauli3 a b c)).trace := by rw [hP]
      _ = (spinFlipMat (ρ * pauli3 a b c)).trace := by rw [← spinFlipMat_mul]
      _ = star (ρ * pauli3 a b c).trace := spinFlipMat_trace _
      _ = (ρ * pauli3 a b c).trace := star_trace_mul_of_isHermitian hρ (pauli3_isHermitian a b c)
  simp only [spinFlipSymm, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add,
    hflip, smul_eq_mul]
  push_cast
  ring

lemma corrAB_spinFlipSymm {ρ : Mat8} (hρ : ρ.IsHermitian) :
    corrAB (spinFlipSymm ρ) = corrAB ρ := by
  ext i j
  simp only [corrAB, Matrix.of_apply]
  rw [trace_spinFlipSymm_pauli3_of_weight_two hρ]
  simp [pauliWeight, Fin.succ_ne_zero]

lemma corrBC_spinFlipSymm {ρ : Mat8} (hρ : ρ.IsHermitian) :
    corrBC (spinFlipSymm ρ) = corrBC ρ := by
  ext i j
  simp only [corrBC, Matrix.of_apply]
  rw [trace_spinFlipSymm_pauli3_of_weight_two hρ]
  simp [pauliWeight, Fin.succ_ne_zero]

lemma corrCA_spinFlipSymm {ρ : Mat8} (hρ : ρ.IsHermitian) :
    corrCA (spinFlipSymm ρ) = corrCA ρ := by
  ext i j
  simp only [corrCA, Matrix.of_apply]
  rw [trace_spinFlipSymm_pauli3_of_weight_two hρ]
  simp [pauliWeight, Fin.succ_ne_zero]

/-! ## 7. Frobenius Inner Product and Cauchy-Schwarz Helpers -/

/-- Frobenius inner product of two `3 × 3` real matrices. -/
def matInner (A B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, A i j * B i j

lemma matInner_self (A : Matrix (Fin 3) (Fin 3) ℝ) : matInner A A = frobNormSq A := by
  simp only [matInner, frobNormSq, sq]

lemma matInner_comm (A B : Matrix (Fin 3) (Fin 3) ℝ) : matInner A B = matInner B A := by
  simp only [matInner, mul_comm]

lemma matInner_add_right (A B C : Matrix (Fin 3) (Fin 3) ℝ) :
    matInner A (B + C) = matInner A B + matInner A C := by
  simp only [matInner, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

lemma matInner_smul_right (r : ℝ) (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    matInner A (r • B) = r * matInner A B := by
  simp only [matInner, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma matInner_smul_left (r : ℝ) (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    matInner (r • A) B = r * matInner A B := by
  rw [matInner_comm, matInner_smul_right, matInner_comm]

lemma matInner_neg_left (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    matInner (-A) B = -matInner A B := by
  simp only [matInner, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- Cauchy-Schwarz inequality for `3 × 3` real matrices: `(⟨A, B⟩)^2 ≤ ‖A‖_F^2 ‖B‖_F^2`. -/
lemma matInner_sq_le (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    (matInner A B) ^ 2 ≤ frobNormSq A * frobNormSq B := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3))
    (fun p => A p.1 p.2) (fun p => B p.1 p.2)
  simpa only [matInner, frobNormSq, Fintype.sum_prod_type] using h

lemma matInner_le_frobNorm_mul (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    matInner A B ≤ frobNorm A * frobNorm B := by
  have hsq : (matInner A B) ^ 2 ≤ (frobNorm A * frobNorm B) ^ 2 := by
    rw [mul_pow, frobNorm_sq, frobNorm_sq]
    exact matInner_sq_le A B
  have hnonneg : 0 ≤ frobNorm A * frobNorm B := mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
  nlinarith [sq_nonneg (frobNorm A * frobNorm B - matInner A B),
    sq_nonneg (frobNorm A * frobNorm B + matInner A B)]

lemma neg_frobNorm_mul_le_matInner (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    -(frobNorm A * frobNorm B) ≤ matInner A B := by
  have h := matInner_le_frobNorm_mul (-A) B
  rw [matInner_neg_left] at h
  have hnorm : frobNorm (-A) = frobNorm A := by
    simp [frobNorm, frobNormSq]
  rw [hnorm] at h
  linarith

end ShravanMorelli
