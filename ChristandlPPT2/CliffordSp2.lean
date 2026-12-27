module

public import ChristandlPPT2.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.Data.Fin.VecNotation

/-!
# Canonical Clifford-`sp(2)` Splitting of `M_4(ℂ)` and Exact Composition Identity

This module defines the `2 × 2` Pauli matrices, the five Hermitian unitary Dirac gamma matrices
`gamma : Fin 5 → Mat 4`, the skew-symmetric symplectic unitary `Vsymp = σ_x ⊗ σ_y`, the ten
Hermitian unitary `i sp(2)` generators `Lgen : Fin 10 → Mat 4`, the anti-automorphism
`tau Y = Vsympᴴ * Yᵀ * Vsymp`, the `6 + 10` splitting `spinFactor ⊕ sp2Compl`, the gauge-relative
coefficient and quadratic-form operators (`F0, Fk, Ea, G0, Gk, Ha, SF, SE, SG, SH, Delta1, Delta2,
mu1, mu2`), and proves all exact basis relations together with the composition identity Eq. (2.2).
-/

@[expose] public section

namespace ChristandlPPT2

open scoped Matrix BigOperators ComplexOrder

/-- Helper: in `ℂ`, `z = -z` implies `z = 0`. -/
lemma complex_eq_zero_of_eq_neg {z : ℂ} (h : z = -z) : z = 0 := by
  have h2 : (2 : ℂ) * z = 0 := by
    calc (2 : ℂ) * z = z + z := by ring
      _ = z + (-z) := by conv_rhs => rw [← h]
      _ = 0 := add_neg_cancel z
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- `2 × 2` identity matrix `I_2`. -/
def pauliI : Mat 2 := ![![1, 0], ![0, 1]]

/-- Pauli matrix `σ_x`. -/
def pauliX : Mat 2 := ![![0, 1], ![1, 0]]

/-- Pauli matrix `σ_y`. -/
def pauliY : Mat 2 := ![![0, -Complex.I], ![Complex.I, 0]]

/-- Pauli matrix `σ_z`. -/
def pauliZ : Mat 2 := ![![1, 0], ![0, -1]]

/-- High bit `i / 2` for `Fin 4`. -/
def fin4Hi : Fin 4 → Fin 2
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1

/-- Low bit `i % 2` for `Fin 4`. -/
def fin4Lo : Fin 4 → Fin 2
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 1

/-- Kronecker product `A ⊗ B` flattened onto `Fin 4`. -/
def kron2 (A B : Mat 2) : Mat 4 :=
  fun i j => A (fin4Hi i) (fin4Hi j) * B (fin4Lo i) (fin4Lo j)

lemma kron2_mul (A₁ A₂ B₁ B₂ : Mat 2) :
    kron2 A₁ B₁ * kron2 A₂ B₂ = kron2 (A₁ * A₂) (B₁ * B₂) := by
  ext i j
  simp only [Matrix.mul_apply, kron2, Fin.sum_univ_four, Fin.sum_univ_two, fin4Hi, fin4Lo]
  ring

lemma kron2_conjTranspose (A B : Mat 2) :
    (kron2 A B)ᴴ = kron2 Aᴴ Bᴴ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, kron2, star_mul']

lemma kron2_transpose (A B : Mat 2) :
    (kron2 A B)ᵀ = kron2 Aᵀ Bᵀ := by
  ext i j
  simp only [Matrix.transpose_apply, kron2]

lemma kron2_smul_left (c : ℂ) (A B : Mat 2) :
    kron2 (c • A) B = c • kron2 A B := by
  ext i j; simp [kron2, mul_assoc]

lemma kron2_smul_right (c : ℂ) (A B : Mat 2) :
    kron2 A (c • B) = c • kron2 A B := by
  ext i j; simp [kron2]; ring

lemma kron2_neg_left (A B : Mat 2) : kron2 (-A) B = -kron2 A B := by
  ext i j; simp [kron2]

lemma kron2_neg_right (A B : Mat 2) : kron2 A (-B) = -kron2 A B := by
  ext i j; simp [kron2]

lemma kron2_trace (A B : Mat 2) :
    (kron2 A B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag, kron2, Fin.sum_univ_four, Fin.sum_univ_two, fin4Hi, fin4Lo]
  ring

lemma kron2_one : kron2 pauliI pauliI = (1 : Mat 4) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kron2, fin4Hi, fin4Lo, pauliI]

lemma pauliI_eq_one : pauliI = (1 : Mat 2) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliI]

lemma pauliI_isHermitian : pauliI.IsHermitian := by
  rw [pauliI_eq_one]; exact Matrix.isHermitian_one

lemma pauliX_isHermitian : pauliX.IsHermitian := by
  ext i j; rw [Matrix.conjTranspose_apply]; fin_cases i <;> fin_cases j <;> simp [pauliX]

lemma pauliY_isHermitian : pauliY.IsHermitian := by
  ext i j; rw [Matrix.conjTranspose_apply]; fin_cases i <;> fin_cases j <;> simp [pauliY]

lemma pauliZ_isHermitian : pauliZ.IsHermitian := by
  ext i j; rw [Matrix.conjTranspose_apply]; fin_cases i <;> fin_cases j <;> simp [pauliZ]

lemma pauliI_transpose : pauliIᵀ = pauliI := by
  rw [pauliI_eq_one, Matrix.transpose_one]

lemma pauliX_transpose : pauliXᵀ = pauliX := by
  ext i j; rw [Matrix.transpose_apply]; fin_cases i <;> fin_cases j <;> simp [pauliX]

lemma pauliY_transpose : pauliYᵀ = -pauliY := by
  ext i j; rw [Matrix.transpose_apply, Matrix.neg_apply]; fin_cases i <;> fin_cases j <;> simp [pauliY]

lemma pauliZ_transpose : pauliZᵀ = pauliZ := by
  ext i j; rw [Matrix.transpose_apply]; fin_cases i <;> fin_cases j <;> simp [pauliZ]

lemma pauliI_mul (A : Mat 2) : pauliI * A = A := by rw [pauliI_eq_one, Matrix.one_mul]
lemma mul_pauliI (A : Mat 2) : A * pauliI = A := by rw [pauliI_eq_one, Matrix.mul_one]

lemma pauliX_sq : pauliX * pauliX = pauliI := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [pauliX, pauliI]

lemma pauliY_sq : pauliY * pauliY = pauliI := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [pauliY, pauliI]

lemma pauliZ_sq : pauliZ * pauliZ = pauliI := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [pauliZ, pauliI]

lemma pauliX_mul_Y : pauliX * pauliY = Complex.I • pauliZ := by
  ext i j; rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ]

lemma pauliY_mul_X : pauliY * pauliX = (-Complex.I) • pauliZ := by
  ext i j; rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ]

lemma pauliY_mul_Z : pauliY * pauliZ = Complex.I • pauliX := by
  ext i j; rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ]

lemma pauliZ_mul_Y : pauliZ * pauliY = (-Complex.I) • pauliX := by
  ext i j; rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ]

lemma pauliZ_mul_X : pauliZ * pauliX = Complex.I • pauliY := by
  ext i j; rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ]

lemma pauliX_mul_Z : pauliX * pauliZ = (-Complex.I) • pauliY := by
  ext i j; rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ]

/-- The five Hermitian unitary Clifford gamma matrices `γ₁, ..., γ₅ ∈ M_4(ℂ)`. -/
def gamma : Fin 5 → Mat 4
  | ⟨0, _⟩ => kron2 pauliX pauliI
  | ⟨1, _⟩ => kron2 pauliY pauliI
  | ⟨2, _⟩ => kron2 pauliZ pauliX
  | ⟨3, _⟩ => kron2 pauliZ pauliY
  | ⟨4, _⟩ => kron2 pauliZ pauliZ

/-- Skew-symmetric symplectic unitary `V = σ_x ⊗ σ_y ∈ U(4)`. -/
def Vsymp : Mat 4 := kron2 pauliX pauliY

/-- The ten pairs `(i, j)` with `0 ≤ i < j ≤ 4` indexing `L_a = -i γ_i γ_j`. -/
def sp2Pair : Fin 10 → Fin 5 × Fin 5
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (0, 2)
  | ⟨2, _⟩ => (0, 3)
  | ⟨3, _⟩ => (0, 4)
  | ⟨4, _⟩ => (1, 2)
  | ⟨5, _⟩ => (1, 3)
  | ⟨6, _⟩ => (1, 4)
  | ⟨7, _⟩ => (2, 3)
  | ⟨8, _⟩ => (2, 4)
  | ⟨9, _⟩ => (3, 4)

/-- The ten Hermitian unitary generators `L_a = -i γ_i γ_j` (`1 ≤ i < j ≤ 5`) of `i sp(2)`. -/
def Lgen (a : Fin 10) : Mat 4 :=
  (-Complex.I) • (gamma (sp2Pair a).1 * gamma (sp2Pair a).2)

/-- The 16-element orthogonal Hermitian basis `{I_4, γ₁..γ₅, L₁..L₁₀}` of `M_4(ℂ)`. -/
def basis16 : Fin 16 → Mat 4
  | ⟨0, _⟩ => 1
  | ⟨n + 1, h⟩ =>
    if h5 : n < 5 then gamma ⟨n, h5⟩
    else Lgen ⟨n - 5, by omega⟩

/-- The symplectic involutive anti-automorphism `τ(Y) = Vᴴ Yᵀ V`. -/
def tau (Y : Mat 4) : Mat 4 := Vsympᴴ * Yᵀ * Vsymp

/-- The six-dimensional complex spin factor `S_ℂ = span_ℂ {I_4, γ₁, ..., γ₅}`. -/
def spinFactor : Submodule ℂ (Mat 4) :=
  Submodule.span ℂ ({(1 : Mat 4)} ∪ Set.range gamma)

/-- The ten-dimensional orthogonal complement `A_ℂ = span_ℂ {L₁, ..., L₁₀}`. -/
def sp2Compl : Submodule ℂ (Mat 4) :=
  Submodule.span ℂ (Set.range Lgen)

/-! ### Exact Clifford-`sp(2)` matrix identities -/

lemma gamma_isHermitian (k : Fin 5) : (gamma k).IsHermitian := by
  fin_cases k <;>
    exact by
      change (_ : Mat 4)ᴴ = _
      simp [gamma, kron2_conjTranspose, pauliI_isHermitian.eq, pauliX_isHermitian.eq,
        pauliY_isHermitian.eq, pauliZ_isHermitian.eq]

lemma gamma_sq (k : Fin 5) : gamma k * gamma k = 1 := by
  fin_cases k <;>
    simp [gamma, kron2_mul, pauliI_mul, pauliX_sq, pauliY_sq, pauliZ_sq, kron2_one]

lemma gamma_anticomm {i j : Fin 5} (hij : i ≠ j) :
    gamma i * gamma j + gamma j * gamma i = 0 := by
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | simp [gamma, kron2_mul, kron2_smul_left, kron2_smul_right, kron2_neg_left, kron2_neg_right,
        pauliI_mul, mul_pauliI, pauliZ_sq,
        pauliX_mul_Y, pauliY_mul_X, pauliY_mul_Z, pauliZ_mul_Y, pauliZ_mul_X, pauliX_mul_Z]

lemma gamma_prod_five :
    gamma 0 * gamma 1 * gamma 2 * gamma 3 * gamma 4 = -(1 : Mat 4) := by
  simp [gamma, kron2_mul, kron2_smul_left, kron2_smul_right,
    pauliI_mul, mul_pauliI, pauliZ_sq, pauliX_mul_Y, kron2_one, smul_smul]

lemma Vsymp_isHermitian : Vsymp.IsHermitian := by
  change Vsympᴴ = Vsymp
  simp [Vsymp, kron2_conjTranspose, pauliX_isHermitian.eq, pauliY_isHermitian.eq]

lemma Vsymp_sq : Vsymp * Vsymp = 1 := by
  simp [Vsymp, kron2_mul, pauliX_sq, pauliY_sq, kron2_one]

lemma Vsymp_unitary : Vsympᴴ * Vsymp = 1 := by
  rw [Vsymp_isHermitian.eq, Vsymp_sq]

lemma Vsymp_unitary' : Vsymp * Vsympᴴ = 1 := by
  rw [Vsymp_isHermitian.eq, Vsymp_sq]

lemma Vsymp_skew : Vsympᵀ = -Vsymp := by
  simp [Vsymp, kron2_transpose, pauliX_transpose, pauliY_transpose, kron2_neg_right]

lemma Lgen_isHermitian (a : Fin 10) : (Lgen a).IsHermitian := by
  have hne : (sp2Pair a).1 ≠ (sp2Pair a).2 := by
    fin_cases a <;> decide
  change (Lgen a)ᴴ = Lgen a
  unfold Lgen
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    (gamma_isHermitian _).eq, (gamma_isHermitian _).eq]
  have hanti : gamma (sp2Pair a).2 * gamma (sp2Pair a).1 =
      -(gamma (sp2Pair a).1 * gamma (sp2Pair a).2) := by
    exact eq_neg_of_add_eq_zero_right (gamma_anticomm hne)
  rw [hanti]
  simp [smul_neg]

lemma Lgen_sq (a : Fin 10) : Lgen a * Lgen a = 1 := by
  have hne : (sp2Pair a).1 ≠ (sp2Pair a).2 := by
    fin_cases a <;> decide
  unfold Lgen
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hI : (-Complex.I) * (-Complex.I) = -1 := by simp
  rw [hI]
  have hanti : gamma (sp2Pair a).2 * gamma (sp2Pair a).1 =
      -(gamma (sp2Pair a).1 * gamma (sp2Pair a).2) :=
    eq_neg_of_add_eq_zero_right (gamma_anticomm hne)
  calc
    (-1 : ℂ) • (gamma (sp2Pair a).1 * gamma (sp2Pair a).2 *
        (gamma (sp2Pair a).1 * gamma (sp2Pair a).2))
      = (-1 : ℂ) • (gamma (sp2Pair a).1 * (gamma (sp2Pair a).2 * gamma (sp2Pair a).1) *
          gamma (sp2Pair a).2) := by simp only [Matrix.mul_assoc]
    _ = (-1 : ℂ) • (gamma (sp2Pair a).1 * (-(gamma (sp2Pair a).1 * gamma (sp2Pair a).2)) *
          gamma (sp2Pair a).2) := by rw [hanti]
    _ = (gamma (sp2Pair a).1 * gamma (sp2Pair a).1) *
          (gamma (sp2Pair a).2 * gamma (sp2Pair a).2) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, smul_neg, neg_smul, one_smul, neg_neg,
            Matrix.mul_assoc]
    _ = 1 := by rw [gamma_sq, gamma_sq, Matrix.mul_one]

lemma tau_mul (X Y : Mat 4) : tau (X * Y) = tau Y * tau X := by
  unfold tau
  rw [Matrix.transpose_mul]
  calc
    Vsympᴴ * (Yᵀ * Xᵀ) * Vsymp
      = Vsympᴴ * Yᵀ * (Vsymp * Vsympᴴ) * Xᵀ * Vsymp := by
          rw [Vsymp_unitary', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (Vsympᴴ * Yᵀ * Vsymp) * (Vsympᴴ * Xᵀ * Vsymp) := by
          simp only [Matrix.mul_assoc]

lemma tau_one : tau 1 = 1 := by
  simp [tau, Vsymp_unitary]

lemma tau_gamma (k : Fin 5) : tau (gamma k) = gamma k := by
  rw [tau, Vsymp_isHermitian.eq]
  fin_cases k <;>
    simp [Vsymp, gamma, kron2_transpose, kron2_mul, kron2_smul_left, kron2_smul_right,
      kron2_neg_left, kron2_neg_right, pauliI_transpose, pauliX_transpose, pauliY_transpose,
      pauliZ_transpose, pauliI_mul, mul_pauliI, pauliX_sq, pauliY_sq,
      pauliX_mul_Y, pauliY_mul_X, pauliY_mul_Z, pauliZ_mul_Y, pauliZ_mul_X, pauliX_mul_Z,
      smul_smul]

lemma tau_Lgen (a : Fin 10) : tau (Lgen a) = -Lgen a := by
  have hne : (sp2Pair a).1 ≠ (sp2Pair a).2 := by fin_cases a <;> decide
  have hanti : gamma (sp2Pair a).2 * gamma (sp2Pair a).1 =
      -(gamma (sp2Pair a).1 * gamma (sp2Pair a).2) :=
    eq_neg_of_add_eq_zero_right (gamma_anticomm hne)
  unfold Lgen tau
  rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul]
  change (-Complex.I) • tau (gamma (sp2Pair a).1 * gamma (sp2Pair a).2) = _
  rw [tau_mul, tau_gamma, tau_gamma, hanti, smul_neg]

lemma gamma_transpose (k : Fin 5) : (gamma k)ᵀ = Vsymp * gamma k * Vsympᴴ := by
  have h := tau_gamma k
  unfold tau at h
  calc
    (gamma k)ᵀ = (Vsymp * Vsympᴴ) * (gamma k)ᵀ * (Vsymp * Vsympᴴ) := by
      rw [Vsymp_unitary', Matrix.one_mul, Matrix.mul_one]
    _ = Vsymp * (Vsympᴴ * (gamma k)ᵀ * Vsymp) * Vsympᴴ := by simp only [Matrix.mul_assoc]
    _ = Vsymp * gamma k * Vsympᴴ := by rw [h]

lemma Lgen_transpose (a : Fin 10) : (Lgen a)ᵀ = -(Vsymp * Lgen a * Vsympᴴ) := by
  have h := tau_Lgen a
  unfold tau at h
  calc
    (Lgen a)ᵀ = (Vsymp * Vsympᴴ) * (Lgen a)ᵀ * (Vsymp * Vsympᴴ) := by
      rw [Vsymp_unitary', Matrix.one_mul, Matrix.mul_one]
    _ = Vsymp * (Vsympᴴ * (Lgen a)ᵀ * Vsymp) * Vsympᴴ := by simp only [Matrix.mul_assoc]
    _ = Vsymp * (-Lgen a) * Vsympᴴ := by rw [h]
    _ = -(Vsymp * Lgen a * Vsympᴴ) := by simp

lemma basis16_isHermitian (α : Fin 16) : (basis16 α).IsHermitian := by
  rcases α with ⟨n, hn⟩
  match n with
  | 0 => exact Matrix.isHermitian_one
  | m + 1 =>
    simp only [basis16]
    split_ifs with h5
    · exact gamma_isHermitian _
    · exact Lgen_isHermitian _

lemma basis16_sq (α : Fin 16) : basis16 α * basis16 α = 1 := by
  rcases α with ⟨n, hn⟩
  match n with
  | 0 => simp [basis16]
  | m + 1 =>
    simp only [basis16]
    split_ifs with h5
    · exact gamma_sq _
    · exact Lgen_sq _

lemma gamma_trace_zero (k : Fin 5) : (gamma k).trace = 0 := by
  have ⟨j, hj⟩ : ∃ j : Fin 5, j ≠ k := by
    fin_cases k
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
  have hanti : gamma j * gamma k = -(gamma k * gamma j) :=
    eq_neg_of_add_eq_zero_left (gamma_anticomm hj)
  have htr : (gamma k).trace = -(gamma k).trace := by
    calc
      (gamma k).trace = (gamma k * (gamma j * gamma j)).trace := by rw [gamma_sq, Matrix.mul_one]
      _ = (gamma j * gamma k * gamma j).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = (-(gamma k * gamma j) * gamma j).trace := by rw [hanti]
      _ = (-(gamma k * (gamma j * gamma j))).trace := by
            simp only [Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(gamma k).trace := by rw [gamma_sq, Matrix.mul_one, Matrix.trace_neg]
  exact complex_eq_zero_of_eq_neg htr

lemma gamma_mul_trace_zero {i j : Fin 5} (hij : i ≠ j) : (gamma i * gamma j).trace = 0 := by
  have hanti : gamma i * gamma j = -(gamma j * gamma i) :=
    eq_neg_of_add_eq_zero_left (gamma_anticomm hij)
  have htr : (gamma i * gamma j).trace = -(gamma i * gamma j).trace := by
    conv_lhs => rw [hanti, Matrix.trace_neg, Matrix.trace_mul_comm]
  exact complex_eq_zero_of_eq_neg htr

lemma Lgen_trace_zero (a : Fin 10) : (Lgen a).trace = 0 := by
  have hne : (sp2Pair a).1 ≠ (sp2Pair a).2 := by fin_cases a <;> decide
  simp [Lgen, Matrix.trace_smul, gamma_mul_trace_zero hne]

private lemma exists_fin5_ne_three : ∀ i j k : Fin 5, ∃ m : Fin 5, m ≠ i ∧ m ≠ j ∧ m ≠ k := by
  decide

private lemma gamma_three_trace_zero {i j k : Fin 5} (hne : i ≠ j) :
    (gamma k * (gamma i * gamma j)).trace = 0 := by
  by_cases hki : k = i
  · subst hki
    rw [← Matrix.mul_assoc, gamma_sq, Matrix.one_mul]
    exact gamma_trace_zero j
  · by_cases hkj : k = j
    · subst hkj
      have hanti : gamma i * gamma k = -(gamma k * gamma i) :=
        eq_neg_of_add_eq_zero_left (gamma_anticomm hne)
      rw [hanti, Matrix.mul_neg, ← Matrix.mul_assoc, gamma_sq, Matrix.one_mul, Matrix.trace_neg,
        gamma_trace_zero i, neg_zero]
    · rcases exists_fin5_ne_three i j k with ⟨m, hmi, hmj, hmk⟩
      have h1 : gamma m * gamma k = -(gamma k * gamma m) :=
        eq_neg_of_add_eq_zero_left (gamma_anticomm hmk)
      have h2 : gamma m * gamma i = -(gamma i * gamma m) :=
        eq_neg_of_add_eq_zero_left (gamma_anticomm hmi)
      have h3 : gamma m * gamma j = -(gamma j * gamma m) :=
        eq_neg_of_add_eq_zero_left (gamma_anticomm hmj)
      have hflip : gamma m * (gamma k * (gamma i * gamma j)) * gamma m =
          -(gamma k * (gamma i * gamma j)) := by
        calc
          gamma m * (gamma k * (gamma i * gamma j)) * gamma m
            = (gamma m * gamma k) * gamma i * gamma j * gamma m := by simp only [Matrix.mul_assoc]
          _ = -((gamma k * (gamma m * gamma i)) * gamma j * gamma m) := by
                rw [h1]; simp only [Matrix.neg_mul, Matrix.mul_assoc]
          _ = gamma k * (gamma i * (gamma m * gamma j)) * gamma m := by
                rw [h2]; simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
          _ = -(gamma k * (gamma i * (gamma j * (gamma m * gamma m)))) := by
                rw [h3]; simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
          _ = -(gamma k * (gamma i * gamma j)) := by rw [gamma_sq, Matrix.mul_one]
      have htr : (gamma k * (gamma i * gamma j)).trace = -(gamma k * (gamma i * gamma j)).trace := by
        calc
          (gamma k * (gamma i * gamma j)).trace
            = (gamma k * (gamma i * gamma j) * (gamma m * gamma m)).trace := by
                rw [gamma_sq, Matrix.mul_one]
          _ = (gamma m * (gamma k * (gamma i * gamma j)) * gamma m).trace := by
                rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
          _ = (-(gamma k * (gamma i * gamma j))).trace := by rw [hflip]
          _ = -(gamma k * (gamma i * gamma j)).trace := Matrix.trace_neg _
      exact complex_eq_zero_of_eq_neg htr

lemma gamma_mul_Lgen_trace_zero (k : Fin 5) (a : Fin 10) :
    (gamma k * Lgen a).trace = 0 := by
  have hne : (sp2Pair a).1 ≠ (sp2Pair a).2 := by fin_cases a <;> decide
  unfold Lgen
  rw [Matrix.mul_smul, Matrix.trace_smul, gamma_three_trace_zero hne, smul_zero]

private lemma gamma_four_trace_zero {i j k l : Fin 5}
    (hpa : i < j) (hpb : k < l) (hpair_ne : (i, j) ≠ (k, l)) :
    (gamma i * gamma j * (gamma k * gamma l)).trace = 0 := by
  have hij : i ≠ j := ne_of_lt hpa
  by_cases hik : i = k
  · have hjl : j ≠ l := fun h => hpair_ne (Prod.ext hik h)
    subst hik
    have hanti : gamma j * gamma i = -(gamma i * gamma j) :=
      eq_neg_of_add_eq_zero_right (gamma_anticomm hij)
    calc
      (gamma i * gamma j * (gamma i * gamma l)).trace
        = (gamma i * (gamma j * gamma i) * gamma l).trace := by simp only [Matrix.mul_assoc]
      _ = (-(gamma i * gamma i * (gamma j * gamma l))).trace := by
            rw [hanti]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(gamma j * gamma l).trace := by rw [gamma_sq, Matrix.one_mul, Matrix.trace_neg]
      _ = 0 := by rw [gamma_mul_trace_zero hjl, neg_zero]
  · by_cases hil : i = l
    · have hjk : j ≠ k := by
        intro h; rw [hil, h] at hpa; exact absurd (lt_trans hpa hpb) (lt_irrefl _)
      subst hil
      calc
        (gamma i * gamma j * (gamma k * gamma i)).trace
          = (gamma i * (gamma i * gamma j * gamma k)).trace := by
              rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
        _ = (gamma j * gamma k).trace := by
              rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, gamma_sq, Matrix.one_mul]
        _ = 0 := gamma_mul_trace_zero hjk
    · by_cases hjk : j = k
      · subst hjk
        calc
          (gamma i * gamma j * (gamma j * gamma l)).trace
            = (gamma i * (gamma j * gamma j) * gamma l).trace := by simp only [Matrix.mul_assoc]
          _ = (gamma i * gamma l).trace := by rw [gamma_sq, Matrix.mul_one]
          _ = 0 := gamma_mul_trace_zero hil
      · by_cases hjl : j = l
        · subst hjl
          have hanti : gamma k * gamma j = -(gamma j * gamma k) :=
            eq_neg_of_add_eq_zero_left (gamma_anticomm (Ne.symm hjk))
          calc
            (gamma i * gamma j * (gamma k * gamma j)).trace
              = (gamma i * gamma j * (-(gamma j * gamma k))).trace := by rw [hanti]
            _ = (-(gamma i * (gamma j * gamma j) * gamma k)).trace := by
                  simp only [Matrix.mul_neg, Matrix.mul_assoc]
            _ = -(gamma i * gamma k).trace := by rw [gamma_sq, Matrix.mul_one, Matrix.trace_neg]
            _ = 0 := by rw [gamma_mul_trace_zero hik, neg_zero]
        · have h1 : gamma j * gamma i = -(gamma i * gamma j) :=
            eq_neg_of_add_eq_zero_right (gamma_anticomm hij)
          have h2 : gamma k * gamma i = -(gamma i * gamma k) :=
            eq_neg_of_add_eq_zero_right (gamma_anticomm hik)
          have h3 : gamma l * gamma i = -(gamma i * gamma l) :=
            eq_neg_of_add_eq_zero_right (gamma_anticomm hil)
          have htr : (gamma i * gamma j * (gamma k * gamma l)).trace =
              -(gamma i * gamma j * (gamma k * gamma l)).trace := by
            calc
              (gamma i * gamma j * (gamma k * gamma l)).trace
                = (gamma i * (gamma j * (gamma k * gamma l))).trace := by
                    simp only [Matrix.mul_assoc]
              _ = (gamma j * (gamma k * gamma l) * gamma i).trace := Matrix.trace_mul_comm _ _
              _ = (gamma j * (gamma k * (gamma l * gamma i))).trace := by
                    simp only [Matrix.mul_assoc]
              _ = (-(gamma j * (gamma k * (gamma i * gamma l)))).trace := by
                    rw [h3]; simp only [Matrix.mul_neg]
              _ = (-(gamma j * ((gamma k * gamma i) * gamma l))).trace := by
                    simp only [Matrix.mul_assoc]
              _ = (gamma j * (gamma i * (gamma k * gamma l))).trace := by
                    rw [h2]; simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
              _ = ((gamma j * gamma i) * (gamma k * gamma l)).trace := by
                    simp only [Matrix.mul_assoc]
              _ = (-(gamma i * gamma j * (gamma k * gamma l))).trace := by
                    rw [h1]; simp only [Matrix.neg_mul]
              _ = -(gamma i * gamma j * (gamma k * gamma l)).trace := Matrix.trace_neg _
          exact complex_eq_zero_of_eq_neg htr

lemma Lgen_mul_trace_zero {a b : Fin 10} (hab : a ≠ b) : (Lgen a * Lgen b).trace = 0 := by
  have hpa : (sp2Pair a).1 < (sp2Pair a).2 := by fin_cases a <;> decide
  have hpb : (sp2Pair b).1 < (sp2Pair b).2 := by fin_cases b <;> decide
  have hpair_ne : sp2Pair a ≠ sp2Pair b := by
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide
  unfold Lgen
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    gamma_four_trace_zero hpa hpb hpair_ne, smul_zero, smul_zero]

/-- Exact Gram matrix identity: `Tr(B_α B_β) = 4 δ_{αβ}` for `{B_α} = {I_4, γ₁..γ₅, L₁..L₁₀}`. -/
theorem basis16_gram (α β : Fin 16) :
    (basis16 α * basis16 β).trace = if α = β then 4 else 0 := by
  by_cases hαβ : α = β
  · subst hαβ
    rw [ite_eq_left rfl, basis16_sq]
    simp [Matrix.trace_one]
  · rw [ite_eq_right hαβ]
    rcases α with ⟨a, ha⟩
    rcases β with ⟨b, hb⟩
    match a, b with
    | 0, 0 => exact absurd rfl hαβ
    | 0, b' + 1 =>
      simp only [basis16, Matrix.one_mul]
      split_ifs with hb5
      · exact gamma_trace_zero ⟨b', hb5⟩
      · exact Lgen_trace_zero ⟨b' - 5, by omega⟩
    | a' + 1, 0 =>
      simp only [basis16, Matrix.mul_one]
      split_ifs with ha5
      · exact gamma_trace_zero ⟨a', ha5⟩
      · exact Lgen_trace_zero ⟨a' - 5, by omega⟩
    | a' + 1, b' + 1 =>
      simp only [basis16]
      split_ifs with ha5 hb5 hb5
      · exact gamma_mul_trace_zero (fun h => hαβ (Fin.ext (show a' + 1 = b' + 1 by
          simp only [Fin.mk.injEq] at h; omega)))
      · exact gamma_mul_Lgen_trace_zero ⟨a', ha5⟩ ⟨b' - 5, by omega⟩
      · rw [Matrix.trace_mul_comm]
        exact gamma_mul_Lgen_trace_zero ⟨b', hb5⟩ ⟨a' - 5, by omega⟩
      · exact Lgen_mul_trace_zero (fun h => hαβ (Fin.ext (show a' + 1 = b' + 1 by
          simp only [Fin.mk.injEq] at h; omega)))

/-- Any `4 × 4` complex matrix expands uniquely in the orthonormal basis `{B_α / 2}`. -/
theorem mat4_basis16_expand (X : Mat 4) :
    X = (1 / 4 : ℂ) • ∑ α : Fin 16, (X * basis16 α).trace • basis16 α := by
  have hli : LinearIndependent ℂ basis16 := by
    rw [Fintype.linearIndependent_iff]
    intro c hc α
    have htr := congrArg (fun M : Mat 4 => (M * basis16 α).trace) hc
    simp only [Matrix.zero_mul, Matrix.trace_zero, Matrix.sum_mul, Matrix.smul_mul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, basis16_gram] at htr
    rw [Finset.sum_eq_single α] at htr
    · simp only [↓reduceIte] at htr
      exact (mul_eq_zero.mp htr).resolve_right (by norm_num)
    · intro β _ hβα; simp [hβα]
    · intro hα; exact absurd (Finset.mem_univ α) hα
  have hrank : Module.finrank ℂ (Mat 4) = Fintype.card (Fin 16) := by
    simp [Module.finrank_matrix]
  have hspan : Submodule.span ℂ (Set.range basis16) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, hrank])
  have hrepr : ∃ c : Fin 16 → ℂ, X = ∑ β : Fin 16, c β • basis16 β := by
    let hbasis := Module.Basis.mk hli (le_of_eq hspan.symm)
    refine ⟨fun β => hbasis.repr X β, ?_⟩
    have := (hbasis.sum_repr X).symm
    simpa [hbasis, Module.Basis.coe_mk] using this
  rcases hrepr with ⟨c, rfl⟩
  have hcoeff : ∀ α : Fin 16, ((∑ β : Fin 16, c β • basis16 β) * basis16 α).trace = 4 * c α := by
    intro α
    simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
      smul_eq_mul, basis16_gram]
    rw [Finset.sum_eq_single α]
    · simp [mul_comm]
    · intro β _ hβα; simp [hβα]
    · intro hα; exact absurd (Finset.mem_univ α) hα
  simp_rw [hcoeff]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [smul_smul]
  congr 1
  ring

/-- Explicit 6+10 expansion of any `X : Mat 4`. -/
theorem mat4_clifford_sp2_expand (X : Mat 4) :
    (4 : ℂ) • X = X.trace • (1 : Mat 4) +
      ∑ k : Fin 5, (X * gamma k).trace • gamma k +
      ∑ a : Fin 10, (X * Lgen a).trace • Lgen a := by
  have hexp := mat4_basis16_expand X
  have h4 : (4 : ℂ) • X = ∑ α : Fin 16, (X * basis16 α).trace • basis16 α := by
    conv_lhs => rw [hexp]
    rw [smul_smul]
    norm_num
  rw [h4]
  have hsum : ∀ f : Fin 16 → Mat 4,
      ∑ α : Fin 16, f α =
        f 0 + ∑ k : Fin 5, f ⟨k.val + 1, by omega⟩ +
          ∑ a : Fin 10, f ⟨a.val + 6, by omega⟩ := by
    intro f
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    abel
  rw [hsum]
  have h0 : (X * basis16 0).trace • basis16 0 = X.trace • (1 : Mat 4) := by
    simp [basis16]
  have h1 : ∑ k : Fin 5, (X * basis16 ⟨k.val + 1, by omega⟩).trace • basis16 ⟨k.val + 1, by omega⟩ =
      ∑ k : Fin 5, (X * gamma k).trace • gamma k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : basis16 ⟨k.val + 1, by omega⟩ = gamma k := by simp [basis16, k.isLt]
    rw [hk]
  have h2 : ∑ a : Fin 10, (X * basis16 ⟨a.val + 6, by omega⟩).trace • basis16 ⟨a.val + 6, by omega⟩ =
      ∑ a : Fin 10, (X * Lgen a).trace • Lgen a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have ha : basis16 ⟨a.val + 6, by omega⟩ = Lgen a := by
      have hnot : ¬ (a.val + 5 < 5) := by omega
      simp only [basis16, hnot, ↓reduceDIte]
      congr 1
    rw [ha]
  rw [h0, h1, h2]

/-- Characterization of `spinFactor` as the `+1` eigenspace of `τ`. -/
theorem mem_spinFactor_iff_tau_eq (Y : Mat 4) :
    Y ∈ spinFactor ↔ tau Y = Y := by
  constructor
  · intro hY
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hY
    · intro x hx
      rcases hx with rfl | ⟨k, rfl⟩
      · exact tau_one
      · exact tau_gamma k
    · simp [tau]
    · intro x y _ _ hx hy
      simp only [tau, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul] at hx hy ⊢
      rw [hx, hy]
    · intro c x _ hx
      simp only [tau, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul] at hx ⊢
      rw [hx]
  · intro htau
    have hEa : ∀ a : Fin 10, (Y * Lgen a).trace = 0 := by
      intro a
      have h1 : (Y * Lgen a).trace = -(Y * Lgen a).trace := by
        calc
          (Y * Lgen a).trace = (tau Y * Lgen a).trace := by rw [htau]
          _ = (Vsympᴴ * (Yᵀ * Vsymp * Lgen a)).trace := by
                unfold tau; simp only [Matrix.mul_assoc]
          _ = (Yᵀ * Vsymp * Lgen a * Vsympᴴ).trace := Matrix.trace_mul_comm _ _
          _ = (Yᵀ * (Vsymp * Lgen a * Vsympᴴ)).trace := by simp only [Matrix.mul_assoc]
          _ = (Yᵀ * (-(Lgen a)ᵀ)).trace := by
                have hL := Lgen_transpose a
                have hL' : Vsymp * Lgen a * Vsympᴴ = -(Lgen a)ᵀ := by rw [hL, neg_neg]
                rw [hL']
          _ = -((Lgen a * Y)ᵀ).trace := by
                rw [Matrix.mul_neg, Matrix.trace_neg, Matrix.transpose_mul]
          _ = -(Y * Lgen a).trace := by rw [Matrix.trace_transpose, Matrix.trace_mul_comm]
      exact complex_eq_zero_of_eq_neg h1
    have hexp := mat4_clifford_sp2_expand Y
    have hYeq : Y = (1 / 4 : ℂ) • (Y.trace • (1 : Mat 4) +
        ∑ k : Fin 5, (Y * gamma k).trace • gamma k) := by
      have hzero : ∑ a : Fin 10, (Y * Lgen a).trace • Lgen a = 0 :=
        Finset.sum_eq_zero fun a _ => by simp [hEa a]
      rw [hzero, add_zero] at hexp
      rw [← hexp, smul_smul]; norm_num
    rw [hYeq]
    refine Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ ?_)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl))
    · exact Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨k, rfl⟩))

/-- Characterization of `sp2Compl` as the `-1` eigenspace of `τ`. -/
theorem mem_sp2Compl_iff_tau_eq_neg (Y : Mat 4) :
    Y ∈ sp2Compl ↔ tau Y = -Y := by
  constructor
  · intro hY
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hY
    · rintro x ⟨a, rfl⟩; exact tau_Lgen a
    · simp [tau]
    · intro x y _ _ hx hy
      simp only [tau, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul] at hx hy ⊢
      rw [hx, hy, neg_add]
    · intro c x _ hx
      simp only [tau, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul] at hx ⊢
      rw [hx, smul_neg]
  · intro htau
    have htr : Y.trace = 0 := by
      have h1 : Y.trace = -Y.trace := by
        have := congrArg Matrix.trace htau
        rw [Matrix.trace_neg] at this
        have htau_tr : (tau Y).trace = Y.trace := by
          unfold tau
          calc
            (Vsympᴴ * Yᵀ * Vsymp).trace = (Vsympᴴ * (Yᵀ * Vsymp)).trace := by
              simp only [Matrix.mul_assoc]
            _ = (Yᵀ * Vsymp * Vsympᴴ).trace := Matrix.trace_mul_comm _ _
            _ = (Yᵀ * (Vsymp * Vsympᴴ)).trace := by simp only [Matrix.mul_assoc]
            _ = Y.trace := by rw [Vsymp_unitary', Matrix.mul_one, Matrix.trace_transpose]
        rw [htau_tr] at this
        exact this
      exact complex_eq_zero_of_eq_neg h1
    have hgk : ∀ k : Fin 5, (Y * gamma k).trace = 0 := by
      intro k
      have h1 : (Y * gamma k).trace = -(Y * gamma k).trace := by
        calc
          (Y * gamma k).trace = (-tau Y * gamma k).trace := by
                have : Y = -tau Y := by rw [htau, neg_neg]
                conv_lhs => rw [this]
          _ = -(Vsympᴴ * (Yᵀ * Vsymp * gamma k)).trace := by
                simp only [tau, Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc]
          _ = -(Yᵀ * Vsymp * gamma k * Vsympᴴ).trace := by rw [Matrix.trace_mul_comm]
          _ = -(Yᵀ * (Vsymp * gamma k * Vsympᴴ)).trace := by simp only [Matrix.mul_assoc]
          _ = -(Yᵀ * (gamma k)ᵀ).trace := by rw [← gamma_transpose k]
          _ = -((gamma k * Y)ᵀ).trace := by rw [Matrix.transpose_mul]
          _ = -(Y * gamma k).trace := by rw [Matrix.trace_transpose, Matrix.trace_mul_comm]
      exact complex_eq_zero_of_eq_neg h1
    have hexp := mat4_clifford_sp2_expand Y
    have hYeq : Y = (1 / 4 : ℂ) • ∑ a : Fin 10, (Y * Lgen a).trace • Lgen a := by
      have hzero : ∑ k : Fin 5, (Y * gamma k).trace • gamma k = 0 :=
        Finset.sum_eq_zero fun k _ => by simp [hgk k]
      rw [htr, zero_smul, hzero, zero_add, zero_add] at hexp
      rw [← hexp, smul_smul]; norm_num
    rw [hYeq]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))

/-! ### Gauge-relative Clifford-`sp(2)` coefficient and quadratic-form operators -/

/-- Gauge-transformed left map `Φ̃₁ = Ad_{T⁻¹} ∘ Φ₁`. -/
noncomputable def tildePhi1 {d₁ : ℕ} (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 4) (T : GL (Fin 4) ℂ) :
    Mat d₁ →ₗ[ℂ] Mat 4 :=
  (adMap (T⁻¹ : Mat 4)).comp Φ₁

/-- Gauge-transformed right map `Φ̃₂ = Φ₂ ∘ Ad_T`. -/
def tildePhi2 {d₂ : ℕ} (Φ₂ : Mat 4 →ₗ[ℂ] Mat d₂) (T : GL (Fin 4) ℂ) :
    Mat 4 →ₗ[ℂ] Mat d₂ :=
  Φ₂.comp (adMap (T : Mat 4))

lemma tildePhi2_comp_tildePhi1 {d₁ d₂ : ℕ} (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 4) (Φ₂ : Mat 4 →ₗ[ℂ] Mat d₂)
    (T : GL (Fin 4) ℂ) :
    (tildePhi2 Φ₂ T).comp (tildePhi1 Φ₁ T) = Φ₂.comp Φ₁ := by
  ext X i j
  simp only [tildePhi1, tildePhi2, LinearMap.comp_apply, adMap, LinearMap.coe_mk, AddHom.coe_mk]
  have hTT : (T : Mat 4) * (T⁻¹ : Mat 4) = 1 := by simp
  have hTTH : ((T⁻¹ : Mat 4))ᴴ * (T : Mat 4)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hTT, Matrix.conjTranspose_one]
  have hcancel : (T : Mat 4) * ((T⁻¹ : Mat 4) * Φ₁ X * ((T⁻¹ : Mat 4))ᴴ) * (T : Mat 4)ᴴ = Φ₁ X := by
    calc
      (T : Mat 4) * ((T⁻¹ : Mat 4) * Φ₁ X * ((T⁻¹ : Mat 4))ᴴ) * (T : Mat 4)ᴴ
        = ((T : Mat 4) * (T⁻¹ : Mat 4)) * Φ₁ X * (((T⁻¹ : Mat 4))ᴴ * (T : Mat 4)ᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = Φ₁ X := by rw [hTT, hTTH, Matrix.one_mul, Matrix.mul_one]
  rw [hcancel]

/-- Marginal operator `F₀(T) = Tr_B(C_{Φ̃₁})`. -/
noncomputable def F0 {d₁ : ℕ} (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 4) (T : GL (Fin 4) ℂ) : Mat d₁ :=
  partialTraceB (choi (tildePhi1 Φ₁ T))

/-- Clifford coefficient operators `F_k(T) = Tr_B(C_{Φ̃₁} (I_{d₁} ⊗ γ_k))`. -/
noncomputable def Fk {d₁ : ℕ} (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 4) (T : GL (Fin 4) ℂ) (k : Fin 5) : Mat d₁ :=
  partialTraceB (choi (tildePhi1 Φ₁ T) * kron 1 (gamma k))

/-- Symplectic `i sp(2)` coefficient operators `E_a(T) = Tr_B(C_{Φ̃₁} (I_{d₁} ⊗ L_a))`. -/
noncomputable def Ea {d₁ : ℕ} (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 4) (T : GL (Fin 4) ℂ) (a : Fin 10) : Mat d₁ :=
  partialTraceB (choi (tildePhi1 Φ₁ T) * kron 1 (Lgen a))

/-- Marginal operator `G₀(T) = Tr_A(C_{Φ̃₂})`. -/
def G0 {d₂ : ℕ} (Φ₂ : Mat 4 →ₗ[ℂ] Mat d₂) (T : GL (Fin 4) ℂ) : Mat d₂ :=
  partialTraceA (choi (tildePhi2 Φ₂ T))

/-- Clifford coefficient operators `G_k(T) = Φ̃₂(γ_k)`. -/
def Gk {d₂ : ℕ} (Φ₂ : Mat 4 →ₗ[ℂ] Mat d₂) (T : GL (Fin 4) ℂ) (k : Fin 5) : Mat d₂ :=
  tildePhi2 Φ₂ T (gamma k)

/-- Symplectic `i sp(2)` coefficient operators `H_a(T) = Φ̃₂(L_a)`. -/
def Ha {d₂ : ℕ} (Φ₂ : Mat 4 →ₗ[ℂ] Mat d₂) (T : GL (Fin 4) ℂ) (a : Fin 10) : Mat d₂ :=
  tildePhi2 Φ₂ T (Lgen a)

lemma G0_eq_apply_one {d₂ : ℕ} (Φ₂ : Mat 4 →ₗ[ℂ] Mat d₂) (T : GL (Fin 4) ℂ) :
    G0 Φ₂ T = tildePhi2 Φ₂ T 1 := by
  rw [choi_apply_eq]
  ext a b
  simp [G0, Matrix.transpose_one, kron_one_one]

lemma F0_posSemidef {d₁ : ℕ} (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 4) (T : GL (Fin 4) ℂ) (hΦ₁ : IsCP Φ₁) :
    (F0 Φ₁ T).PosSemidef := by
  apply partialTraceB_posSemidef
  rw [tildePhi1, choi_adMap_comp]
  exact hΦ₁.mul_mul_conjTranspose_same _

lemma G0_posSemidef {d₂ : ℕ} (Φ₂ : Mat 4 →ₗ[ℂ] Mat d₂) (T : GL (Fin 4) ℂ) (hΦ₂ : IsCP Φ₂) :
    (G0 Φ₂ T).PosSemidef := by
  apply partialTraceA_posSemidef
  rw [tildePhi2, choi_comp_adMap]
  exact hΦ₂.mul_mul_conjTranspose_same _

lemma Fk_isHermitian {d₁ : ℕ} (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 4) (T : GL (Fin 4) ℂ) (hΦ₁ : IsCP Φ₁)
    (k : Fin 5) : (Fk Φ₁ T k).IsHermitian := by
  have hcp : (choi (tildePhi1 Φ₁ T)).PosSemidef := by
    rw [tildePhi1, choi_adMap_comp]; exact hΦ₁.mul_mul_conjTranspose_same _
  exact partialTraceB_mul_kron_right_isHermitian hcp.isHermitian (gamma_isHermitian k)

lemma Ea_isHermitian {d₁ : ℕ} (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 4) (T : GL (Fin 4) ℂ) (hΦ₁ : IsCP Φ₁)
    (a : Fin 10) : (Ea Φ₁ T a).IsHermitian := by
  have hcp : (choi (tildePhi1 Φ₁ T)).PosSemidef := by
    rw [tildePhi1, choi_adMap_comp]; exact hΦ₁.mul_mul_conjTranspose_same _
  exact partialTraceB_mul_kron_right_isHermitian hcp.isHermitian (Lgen_isHermitian a)

lemma cp_apply_isHermitian {d₁ d₂ : ℕ} {Φ : Mat d₁ →ₗ[ℂ] Mat d₂} (hΦ : IsCP Φ)
    {X : Mat d₁} (hX : X.IsHermitian) : (Φ X).IsHermitian := by
  ext a b
  rw [Matrix.conjTranspose_apply, choi_apply_entry, choi_apply_entry, star_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hX' := congrFun (congrFun hX.eq j) i
  have hC' := congrFun (congrFun hΦ.isHermitian.eq (j, a)) (i, b)
  simp only [Matrix.conjTranspose_apply] at hX' hC'
  rw [star_mul', hX', hC', mul_comm]

lemma Gk_isHermitian {d₂ : ℕ} (Φ₂ : Mat 4 →ₗ[ℂ] Mat d₂) (T : GL (Fin 4) ℂ) (hΦ₂ : IsCP Φ₂)
    (k : Fin 5) : (Gk Φ₂ T k).IsHermitian := by
  have hcp : IsCP (tildePhi2 Φ₂ T) := by
    rw [IsCP, tildePhi2, choi_comp_adMap]; exact hΦ₂.mul_mul_conjTranspose_same _
  exact cp_apply_isHermitian hcp (gamma_isHermitian k)

lemma Ha_isHermitian {d₂ : ℕ} (Φ₂ : Mat 4 →ₗ[ℂ] Mat d₂) (T : GL (Fin 4) ℂ) (hΦ₂ : IsCP Φ₂)
    (a : Fin 10) : (Ha Φ₂ T a).IsHermitian := by
  have hcp : IsCP (tildePhi2 Φ₂ T) := by
    rw [IsCP, tildePhi2, choi_comp_adMap]; exact hΦ₂.mul_mul_conjTranspose_same _
  exact cp_apply_isHermitian hcp (Lgen_isHermitian a)

/-- Quadratic-form operator `S_F(T) = ∑_{k=1}^5 F_k F₀^+ F_k`. -/
noncomputable def SF {d₁ : ℕ} (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 4) (T : GL (Fin 4) ℂ) (hΦ₁ : IsCP Φ₁) :
    Mat d₁ :=
  ∑ k : Fin 5, Fk Φ₁ T k * psdPinv (F0 Φ₁ T) (F0_posSemidef Φ₁ T hΦ₁) * Fk Φ₁ T k

/-- Quadratic-form operator `S_E(T) = ∑_{a=1}^{10} E_a F₀^+ E_a`. -/
noncomputable def SE {d₁ : ℕ} (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 4) (T : GL (Fin 4) ℂ) (hΦ₁ : IsCP Φ₁) :
    Mat d₁ :=
  ∑ a : Fin 10, Ea Φ₁ T a * psdPinv (F0 Φ₁ T) (F0_posSemidef Φ₁ T hΦ₁) * Ea Φ₁ T a

/-- Quadratic-form operator `S_G(T) = ∑_{k=1}^5 G_k G₀^+ G_k`. -/
noncomputable def SG {d₂ : ℕ} (Φ₂ : Mat 4 →ₗ[ℂ] Mat d₂) (T : GL (Fin 4) ℂ) (hΦ₂ : IsCP Φ₂) :
    Mat d₂ :=
  ∑ k : Fin 5, Gk Φ₂ T k * psdPinv (G0 Φ₂ T) (G0_posSemidef Φ₂ T hΦ₂) * Gk Φ₂ T k

/-- Quadratic-form operator `S_H(T) = ∑_{a=1}^{10} H_a G₀^+ H_a`. -/
noncomputable def SH {d₂ : ℕ} (Φ₂ : Mat 4 →ₗ[ℂ] Mat d₂) (T : GL (Fin 4) ℂ) (hΦ₂ : IsCP Φ₂) :
    Mat d₂ :=
  ∑ a : Fin 10, Ha Φ₂ T a * psdPinv (G0 Φ₂ T) (G0_posSemidef Φ₂ T hΦ₂) * Ha Φ₂ T a

/-- Left spin-factor slack operator `Δ₁(T) = F₀(T) - S_F(T)`. -/
noncomputable def Delta1 {d₁ : ℕ} (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 4) (T : GL (Fin 4) ℂ) (hΦ₁ : IsCP Φ₁) :
    Mat d₁ :=
  F0 Φ₁ T - SF Φ₁ T hΦ₁

/-- Right spin-factor slack operator `Δ₂(T) = G₀(T) - S_G(T)`. -/
noncomputable def Delta2 {d₂ : ℕ} (Φ₂ : Mat 4 →ₗ[ℂ] Mat d₂) (T : GL (Fin 4) ℂ) (hΦ₂ : IsCP Φ₂) :
    Mat d₂ :=
  G0 Φ₂ T - SG Φ₂ T hΦ₂

/-- Relative `sp(2)`-to-slack spectral ratio `μ₁(T) = inf {μ ≥ 0 : S_E(T) ≼ μ Δ₁(T)}` in `ENNReal`. -/
noncomputable def mu1 {d₁ : ℕ} (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 4) (T : GL (Fin 4) ℂ) (hΦ₁ : IsCP Φ₁) :
    ENNReal :=
  sInf {μ : ENNReal | ∃ r : NNReal, μ = (r : ENNReal) ∧
    LoewnerLE (SE Φ₁ T hΦ₁) ((r : ℝ) • Delta1 Φ₁ T hΦ₁)}

/-- Relative `sp(2)`-to-slack spectral ratio `μ₂(T) = inf {μ ≥ 0 : S_H(T) ≼ μ Δ₂(T)}` in `ENNReal`. -/
noncomputable def mu2 {d₂ : ℕ} (Φ₂ : Mat 4 →ₗ[ℂ] Mat d₂) (T : GL (Fin 4) ℂ) (hΦ₂ : IsCP Φ₂) :
    ENNReal :=
  sInf {μ : ENNReal | ∃ r : NNReal, μ = (r : ENNReal) ∧
    LoewnerLE (SH Φ₂ T hΦ₂) ((r : ℝ) • Delta2 Φ₂ T hΦ₂)}

/-! ### Exact Choi expansions and Composition Identity Eq. (2.2) -/

lemma partialTraceB_mul_kron_entry {d₁ : ℕ} (X : BiMat d₁ 4) (B : Mat 4) (i j : Fin d₁) :
    partialTraceB (X * kron 1 B) i j =
      ((Matrix.of fun a b => X (i, a) (j, b)) * B).trace := by
  simp only [partialTraceB, Matrix.mul_apply, kron, kronRect, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Matrix.trace, Matrix.diag, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [hkj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma partialTraceB_choi_mul_kron_entry {d₁ : ℕ} (Φ : Mat d₁ →ₗ[ℂ] Mat 4) (B : Mat 4) (i j : Fin d₁) :
    partialTraceB (choi Φ * kron 1 B) i j = (Φ (Matrix.single i j 1) * B).trace := by
  rw [partialTraceB_mul_kron_entry]
  rfl

/-- Exact `6 + 10` Choi expansion of `C_{Φ̃₁}`. -/
theorem choi_tildePhi1_expand {d₁ : ℕ} (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 4) (T : GL (Fin 4) ℂ) :
    (4 : ℂ) • choi (tildePhi1 Φ₁ T) =
      kron (F0 Φ₁ T) 1 +
      ∑ k : Fin 5, kron (Fk Φ₁ T k) (gamma k) +
      ∑ a : Fin 10, kron (Ea Φ₁ T a) (Lgen a) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  have hexp := congrFun (congrFun (mat4_clifford_sp2_expand (tildePhi1 Φ₁ T (Matrix.single i j 1))) a) b
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, smul_eq_mul,
    kron, kronRect, Matrix.kroneckerMap_apply, choi] at hexp ⊢
  rw [hexp]
  have hF0 : F0 Φ₁ T i j = (tildePhi1 Φ₁ T (Matrix.single i j 1)).trace := by
    simp [F0, partialTraceB, choi, Matrix.trace, Matrix.diag]
  have hFk : ∀ k : Fin 5, Fk Φ₁ T k i j =
      (tildePhi1 Φ₁ T (Matrix.single i j 1) * gamma k).trace := fun k =>
    partialTraceB_choi_mul_kron_entry (tildePhi1 Φ₁ T) (gamma k) i j
  have hEa : ∀ r : Fin 10, Ea Φ₁ T r i j =
      (tildePhi1 Φ₁ T (Matrix.single i j 1) * Lgen r).trace := fun r =>
    partialTraceB_choi_mul_kron_entry (tildePhi1 Φ₁ T) (Lgen r) i j
  simp only [hF0, hFk, hEa]

/-- Exact `6 + 10` Choi expansion of `C_{Φ̃₂}`. -/
theorem choi_tildePhi2_expand {d₂ : ℕ} (Φ₂ : Mat 4 →ₗ[ℂ] Mat d₂) (T : GL (Fin 4) ℂ) :
    (4 : ℂ) • choi (tildePhi2 Φ₂ T) =
      kron 1 (G0 Φ₂ T) +
      ∑ k : Fin 5, kron (gamma k)ᵀ (Gk Φ₂ T k) +
      ∑ a : Fin 10, kron (Lgen a)ᵀ (Ha Φ₂ T a) := by
  ext ⟨r, a⟩ ⟨s, b⟩
  have hErs : (4 : ℂ) • Matrix.single r s (1 : ℂ) =
      (1 : Mat 4) s r • (1 : Mat 4) +
      ∑ k : Fin 5, (gamma k) s r • gamma k +
      ∑ t : Fin 10, (Lgen t) s r • Lgen t := by
    have h := mat4_clifford_sp2_expand (Matrix.single r s (1 : ℂ))
    have htr : ∀ B : Mat 4, (Matrix.single r s (1 : ℂ) * B).trace = B s r := by
      intro B
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single s]
        · simp
        · intro j _ hjs; simp [Ne.symm hjs]
        · intro hs; exact absurd (Finset.mem_univ s) hs
      · intro i _ hir
        refine Finset.sum_eq_zero fun j _ => by simp [Ne.symm hir]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    have htr1 : (Matrix.single r s (1 : ℂ)).trace = (1 : Mat 4) s r := by
      simpa using htr 1
    simpa only [htr, htr1] using h
  have happ := congrFun (congrFun (congrArg (tildePhi2 Φ₂ T) hErs) a) b
  simp only [map_smul, map_add, map_sum, Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply,
    smul_eq_mul, choi, kron, kronRect, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
    G0_eq_apply_one, Gk, Ha] at happ ⊢
  have h1T : (1 : Mat 4) r s = (1 : Mat 4) s r := by
    by_cases hrs : r = s <;> simp [Matrix.one_apply, hrs, Ne.symm]
  rw [h1T]
  exact happ

/-- Exact Clifford-`sp(2)` composition identity Eq. (2.2):
`4 C_{Φ₂ ∘ Φ₁} = F₀ ⊗ G₀ + ∑_{k=1}^5 F_k ⊗ G_k + ∑_{a=1}^{10} E_a ⊗ H_a`. -/
theorem choi_compose_clifford_sp2 {d₁ d₂ : ℕ}
    (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 4) (Φ₂ : Mat 4 →ₗ[ℂ] Mat d₂) (T : GL (Fin 4) ℂ) :
    (4 : ℂ) • choi (Φ₂.comp Φ₁) =
      kron (F0 Φ₁ T) (G0 Φ₂ T) +
      ∑ k : Fin 5, kron (Fk Φ₁ T k) (Gk Φ₂ T k) +
      ∑ a : Fin 10, kron (Ea Φ₁ T a) (Ha Φ₂ T a) := by
  rw [← tildePhi2_comp_tildePhi1 Φ₁ Φ₂ T]
  ext ⟨i, a⟩ ⟨j, b⟩
  have hexp := mat4_clifford_sp2_expand (tildePhi1 Φ₁ T (Matrix.single i j 1))
  have happ := congrFun (congrFun (congrArg (tildePhi2 Φ₂ T) hexp) a) b
  have hF0 : F0 Φ₁ T i j = (tildePhi1 Φ₁ T (Matrix.single i j 1)).trace := by
    simp [F0, partialTraceB, choi, Matrix.trace, Matrix.diag]
  have hFk : ∀ k : Fin 5, Fk Φ₁ T k i j =
      (tildePhi1 Φ₁ T (Matrix.single i j 1) * gamma k).trace := fun k =>
    partialTraceB_choi_mul_kron_entry (tildePhi1 Φ₁ T) (gamma k) i j
  have hEa : ∀ r : Fin 10, Ea Φ₁ T r i j =
      (tildePhi1 Φ₁ T (Matrix.single i j 1) * Lgen r).trace := fun r =>
    partialTraceB_choi_mul_kron_entry (tildePhi1 Φ₁ T) (Lgen r) i j
  simp only [map_smul, map_add, map_sum, Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply,
    smul_eq_mul, choi, LinearMap.comp_apply, kron, kronRect, Matrix.kroneckerMap_apply,
    G0_eq_apply_one, Gk, Ha, hF0, hFk, hEa] at happ ⊢
  exact happ

end ChristandlPPT2

