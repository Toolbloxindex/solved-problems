module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-!
# Matrix Analysis, Schatten Norms, SVD, and Functional Calculus Utilities

This module establishes the finite-dimensional matrix analysis foundations used throughout the
formalization of the uniform `3289/5000 = 0.6578` transposition bound:

- Hilbert-Schmidt norm `hsNorm` and L2 operator norm `opNorm` (bridged explicitly to Mathlib's
  `Matrix.Norms.Frobenius` and `Matrix.Norms.L2Operator` without introducing global norm clashes).
- Spectral functional calculus helpers (`sqrtMat`, `absMat`, `sgnMat`, `posPartMat`, `negPartMat`,
  `suppProj`, `pinv`, `pinvSqrt`, `pinvFourth`) and operator monotonicity `sqrtMat_mono`.
- Singular value decomposition (`exists_svd`) and isometric extension of matrices with equal Gram
  matrices (`exists_unitary_mul_eq_of_conjTranspose_mul_eq`).
- Trace norm `traceNorm` with trace duality, triangle inequality, Holder inequalities, spectral
  formulas, continuity, Jordan decomposition, rank bounds, and pure-state trace distance.
-/

open scoped Matrix MatrixOrder ComplexOrder BigOperators
open Matrix Filter

namespace TranspositionAlpha

section BasicHelpers

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]

lemma unitary_conjTranspose_mul_self [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) : Uᴴ * U = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU

lemma unitary_mul_conjTranspose_self [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) : U * Uᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU

lemma unitary_conjTranspose_mem [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) : Uᴴ ∈ Matrix.unitaryGroup n ℂ :=
  Unitary.star_mem hU

/-- Standard Euclidean inner product norm of a complex vector `x : n -> C`. -/
noncomputable def vecNorm (x : n → ℂ) : ℝ :=
  ‖WithLp.toLp 2 x‖

lemma vecNorm_nonneg (x : n → ℂ) : 0 ≤ vecNorm x := norm_nonneg _

lemma vecNorm_sq (x : n → ℂ) : vecNorm x ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  simpa [vecNorm] using EuclideanSpace.norm_sq_eq (WithLp.toLp 2 x)

lemma vecNorm_eq_sqrt (x : n → ℂ) : vecNorm x = Real.sqrt (∑ i, ‖x i‖ ^ 2) := by
  rw [← vecNorm_sq, Real.sqrt_sq (vecNorm_nonneg x)]

lemma vecNorm_eq_zero {x : n → ℂ} : vecNorm x = 0 ↔ x = 0 := by
  simp [vecNorm, WithLp.toLp_eq_zero]

lemma star_dotProduct_self_eq_vecNorm_sq (x : n → ℂ) :
    star x ⬝ᵥ x = ((vecNorm x ^ 2 : ℝ) : ℂ) := by
  rw [vecNorm_sq, Complex.ofReal_sum]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.conj_mul']

lemma star_dotProduct_self_re (x : n → ℂ) :
    (star x ⬝ᵥ x).re = vecNorm x ^ 2 := by
  rw [star_dotProduct_self_eq_vecNorm_sq, Complex.ofReal_re]

lemma norm_star_dotProduct_le (x y : n → ℂ) :
    ‖star x ⬝ᵥ y‖ ≤ vecNorm x * vecNorm y := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  simpa [vecNorm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using h

lemma vecNorm_smul (c : ℂ) (x : n → ℂ) : vecNorm (c • x) = ‖c‖ * vecNorm x := by
  simp [vecNorm, WithLp.toLp_smul, norm_smul]

lemma vecNorm_add_le (x y : n → ℂ) : vecNorm (x + y) ≤ vecNorm x + vecNorm y := by
  simpa [vecNorm] using norm_add_le (WithLp.toLp 2 x) (WithLp.toLp 2 y)

lemma vecNorm_sub_le (x y : n → ℂ) : vecNorm (x - y) ≤ vecNorm x + vecNorm y := by
  simpa [vecNorm] using norm_sub_le (WithLp.toLp 2 x) (WithLp.toLp 2 y)

lemma vecNorm_star (x : n → ℂ) : vecNorm (star x) = vecNorm x := by
  rw [vecNorm_eq_sqrt, vecNorm_eq_sqrt]
  simp

lemma vecNorm_unitary_mulVec [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (x : n → ℂ) :
    vecNorm (U *ᵥ x) = vecNorm x := by
  have hsq : vecNorm (U *ᵥ x) ^ 2 = vecNorm x ^ 2 := by
    rw [← star_dotProduct_self_re, ← star_dotProduct_self_re]
    have h1 : star (U *ᵥ x) ⬝ᵥ (U *ᵥ x) = star x ⬝ᵥ ((Uᴴ * U) *ᵥ x) := by
      rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, dotProduct_mulVec]
    rw [h1, unitary_conjTranspose_mul_self hU, one_mulVec]
  exact (sq_eq_sq₀ (vecNorm_nonneg _) (vecNorm_nonneg _)).mp hsq

/-- Hilbert-Schmidt (Frobenius) norm `‖A‖_2 = sqrt(sum_{i,j} ‖A i j‖^2)`. -/
noncomputable def hsNorm (A : Matrix m n ℂ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2)

lemma hsNorm_nonneg (A : Matrix m n ℂ) : 0 ≤ hsNorm A := Real.sqrt_nonneg _

lemma hsNorm_sq (A : Matrix m n ℂ) : hsNorm A ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma hsNorm_eq_frobenius (A : Matrix m n ℂ) :
    hsNorm A = @norm (Matrix m n ℂ) Matrix.frobeniusSeminormedAddCommGroup.toNorm A := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := ℂ)
  rw [Matrix.frobenius_norm_def, hsNorm, Real.sqrt_eq_rpow]
  norm_num

lemma hsNorm_eq_zero {A : Matrix m n ℂ} : hsNorm A = 0 ↔ A = 0 := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := m) (n := n) (α := ℂ)
  rw [hsNorm_eq_frobenius, norm_eq_zero]

lemma hsNorm_zero : hsNorm (0 : Matrix m n ℂ) = 0 := hsNorm_eq_zero.mpr rfl

lemma hsNorm_neg (A : Matrix m n ℂ) : hsNorm (-A) = hsNorm A := by
  simp [hsNorm]

lemma hsNorm_add_le (A B : Matrix m n ℂ) : hsNorm (A + B) ≤ hsNorm A + hsNorm B := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := ℂ)
  simpa only [← hsNorm_eq_frobenius] using norm_add_le A B

lemma hsNorm_sub_le (A B : Matrix m n ℂ) : hsNorm (A - B) ≤ hsNorm A + hsNorm B := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := ℂ)
  simpa only [← hsNorm_eq_frobenius] using norm_sub_le A B

lemma hsNorm_smul (c : ℂ) (A : Matrix m n ℂ) : hsNorm (c • A) = ‖c‖ * hsNorm A := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := ℂ)
  let _ := Matrix.frobeniusNormSMulClass (R := ℂ) (m := m) (n := n) (α := ℂ)
  simpa only [← hsNorm_eq_frobenius] using norm_smul c A

lemma hsNorm_conjTranspose (A : Matrix m n ℂ) : hsNorm Aᴴ = hsNorm A := by
  rw [hsNorm, hsNorm, Finset.sum_comm]
  simp [Matrix.conjTranspose_apply]

lemma hsNorm_transpose (A : Matrix m n ℂ) : hsNorm Aᵀ = hsNorm A := by
  rw [hsNorm, hsNorm, Finset.sum_comm]
  rfl

lemma hsNorm_map_conj (A : Matrix m n ℂ) : hsNorm (A.map star) = hsNorm A := by
  simp [hsNorm]

lemma hsNorm_mul_le (A : Matrix m k ℂ) (B : Matrix k n ℂ) :
    hsNorm (A * B) ≤ hsNorm A * hsNorm B := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := ℂ)
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := k) (α := ℂ)
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := k) (n := n) (α := ℂ)
  simpa only [← hsNorm_eq_frobenius] using Matrix.frobenius_norm_mul A B

lemma trace_conjTranspose_mul_self_eq_hsNorm_sq (A : Matrix m n ℂ) :
    (Aᴴ * A).trace = ((hsNorm A ^ 2 : ℝ) : ℂ) := by
  rw [hsNorm_sq, Complex.ofReal_sum]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.ofReal_sum, Complex.ofReal_pow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.conj_mul']

lemma trace_mul_conjTranspose_self_eq_hsNorm_sq (A : Matrix m n ℂ) :
    (A * Aᴴ).trace = ((hsNorm A ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.trace_mul_comm, trace_conjTranspose_mul_self_eq_hsNorm_sq]

lemma trace_conjTranspose_mul_self_re (A : Matrix m n ℂ) :
    (Aᴴ * A).trace.re = hsNorm A ^ 2 := by
  rw [trace_conjTranspose_mul_self_eq_hsNorm_sq, Complex.ofReal_re]

lemma trace_self_sq_re_of_isHermitian {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (A * A).trace.re = hsNorm A ^ 2 := by
  have h1 : A * A = Aᴴ * A := by rw [hA.eq]
  rw [h1]
  exact trace_conjTranspose_mul_self_re A

lemma hsNorm_sq_eq_trace_re (A : Matrix m n ℂ) :
    hsNorm A ^ 2 = (Aᴴ * A).trace.re :=
  (trace_conjTranspose_mul_self_re A).symm

lemma norm_trace_conjTranspose_mul_le (A B : Matrix m n ℂ) :
    ‖(Aᴴ * B).trace‖ ≤ hsNorm A * hsNorm B := by
  have h1 : (Aᴴ * B).trace = ∑ p : m × n, star (A p.1 p.2) * B p.1 p.2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  have h2 := norm_star_dotProduct_le (fun p : m × n => A p.1 p.2) (fun p : m × n => B p.1 p.2)
  have hdot : star (fun p : m × n => A p.1 p.2) ⬝ᵥ (fun p : m × n => B p.1 p.2) =
      (Aᴴ * B).trace := by
    rw [h1]; rfl
  have hA : vecNorm (fun p : m × n => A p.1 p.2) = hsNorm A := by
    rw [vecNorm_eq_sqrt, hsNorm, Fintype.sum_prod_type]
  have hB : vecNorm (fun p : m × n => B p.1 p.2) = hsNorm B := by
    rw [vecNorm_eq_sqrt, hsNorm, Fintype.sum_prod_type]
  rwa [hdot, hA, hB] at h2

lemma norm_trace_mul_le_hsNorm (A : Matrix m n ℂ) (B : Matrix n m ℂ) :
    ‖(A * B).trace‖ ≤ hsNorm A * hsNorm B := by
  have h := norm_trace_conjTranspose_mul_le Aᴴ B
  simpa [hsNorm_conjTranspose] using h

lemma hsNorm_unitary_mul [DecidableEq m] {U : Matrix m m ℂ}
    (hU : U ∈ Matrix.unitaryGroup m ℂ) (A : Matrix m n ℂ) :
    hsNorm (U * A) = hsNorm A := by
  have hsq : hsNorm (U * A) ^ 2 = hsNorm A ^ 2 := by
    rw [hsNorm_sq_eq_trace_re, hsNorm_sq_eq_trace_re, Matrix.conjTranspose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U A, unitary_conjTranspose_mul_self hU,
      Matrix.one_mul]
  exact (sq_eq_sq₀ (hsNorm_nonneg _) (hsNorm_nonneg _)).mp hsq

lemma hsNorm_mul_unitary [DecidableEq n] (A : Matrix m n ℂ) {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    hsNorm (A * U) = hsNorm A := by
  rw [← hsNorm_conjTranspose, Matrix.conjTranspose_mul,
    hsNorm_unitary_mul (unitary_conjTranspose_mem hU), hsNorm_conjTranspose]

lemma hsNorm_diagonal [DecidableEq n] (v : n → ℂ) :
    hsNorm (diagonal v) = vecNorm v := by
  rw [hsNorm, vecNorm_eq_sqrt]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.diagonal_apply, apply_ite norm]

lemma hsNorm_vecMulVec (x : m → ℂ) (y : n → ℂ) :
    hsNorm (vecMulVec x y) = vecNorm x * vecNorm y := by
  have hsq : hsNorm (vecMulVec x y) ^ 2 = (vecNorm x * vecNorm y) ^ 2 := by
    rw [hsNorm_sq, mul_pow, vecNorm_sq, vecNorm_sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [vecMulVec_apply, mul_pow]
  exact (sq_eq_sq₀ (hsNorm_nonneg _) (mul_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _))).mp hsq

lemma hsNorm_one [DecidableEq n] :
    hsNorm (1 : Matrix n n ℂ) = Real.sqrt (Fintype.card n : ℝ) := by
  rw [← diagonal_one, hsNorm_diagonal, vecNorm_eq_sqrt]
  simp

lemma hsNorm_parallelogram (A B : Matrix m n ℂ) :
    hsNorm (A + B) ^ 2 + hsNorm (A - B) ^ 2 = 2 * hsNorm A ^ 2 + 2 * hsNorm B ^ 2 := by
  simp only [hsNorm_sq, Matrix.add_apply, Matrix.sub_apply]
  have hpt : ∀ a b : ℂ, ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    intro a b
    simp only [Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub]
    ring
  simp_rw [← Finset.sum_add_distrib, hpt, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- L2 operator norm (largest singular value) of a matrix `A : Matrix m n ℂ`. -/
noncomputable def opNorm [DecidableEq n] (A : Matrix m n ℂ) : ℝ :=
  ‖(Matrix.toEuclideanLin (𝕜 := ℂ) (m := m) (n := n)).trans LinearMap.toContinuousLinearMap A‖

lemma opNorm_eq_l2 [DecidableEq n] (A : Matrix m n ℂ) :
    opNorm A = @norm (Matrix m n ℂ) Matrix.instL2OpNormedAddCommGroup.toNorm A := rfl

lemma opNorm_nonneg [DecidableEq n] (A : Matrix m n ℂ) : 0 ≤ opNorm A := norm_nonneg _

lemma opNorm_eq_zero [DecidableEq n] {A : Matrix m n ℂ} : opNorm A = 0 ↔ A = 0 := by
  let _ := Matrix.instL2OpNormedAddCommGroup (m := m) (n := n) (𝕜 := ℂ)
  rw [opNorm_eq_l2, norm_eq_zero]

lemma opNorm_zero [DecidableEq n] : opNorm (0 : Matrix m n ℂ) = 0 := opNorm_eq_zero.mpr rfl

lemma opNorm_neg [DecidableEq n] (A : Matrix m n ℂ) : opNorm (-A) = opNorm A := by
  let _ := Matrix.instL2OpNormedAddCommGroup (m := m) (n := n) (𝕜 := ℂ)
  simpa only [← opNorm_eq_l2] using norm_neg A

lemma opNorm_add_le [DecidableEq n] (A B : Matrix m n ℂ) : opNorm (A + B) ≤ opNorm A + opNorm B := by
  let _ := Matrix.instL2OpNormedAddCommGroup (m := m) (n := n) (𝕜 := ℂ)
  simpa only [← opNorm_eq_l2] using norm_add_le A B

lemma opNorm_sub_le [DecidableEq n] (A B : Matrix m n ℂ) : opNorm (A - B) ≤ opNorm A + opNorm B := by
  let _ := Matrix.instL2OpNormedAddCommGroup (m := m) (n := n) (𝕜 := ℂ)
  simpa only [← opNorm_eq_l2] using norm_sub_le A B

lemma opNorm_smul [DecidableEq n] (c : ℂ) (A : Matrix m n ℂ) : opNorm (c • A) = ‖c‖ * opNorm A := by
  let _ := Matrix.instL2OpNormedAddCommGroup (m := m) (n := n) (𝕜 := ℂ)
  let _ := Matrix.instL2OpNormedSpace (m := m) (n := n) (𝕜 := ℂ)
  simpa only [← opNorm_eq_l2] using norm_smul c A

lemma opNorm_mul_le [DecidableEq k] [DecidableEq n] (A : Matrix m k ℂ) (B : Matrix k n ℂ) :
    opNorm (A * B) ≤ opNorm A * opNorm B := by
  open scoped Matrix.Norms.L2Operator in
  simpa only [opNorm_eq_l2] using Matrix.l2_opNorm_mul A B

lemma opNorm_conjTranspose [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) :
    opNorm Aᴴ = opNorm A := by
  open scoped Matrix.Norms.L2Operator in
  simpa only [opNorm_eq_l2] using Matrix.l2_opNorm_conjTranspose A

lemma opNorm_conjTranspose_mul_self [DecidableEq n] (A : Matrix m n ℂ) :
    opNorm (Aᴴ * A) = opNorm A * opNorm A := by
  open scoped Matrix.Norms.L2Operator in
  simpa only [opNorm_eq_l2] using Matrix.l2_opNorm_conjTranspose_mul_self A

lemma vecNorm_mulVec_le [DecidableEq n] (A : Matrix m n ℂ) (x : n → ℂ) :
    vecNorm (A *ᵥ x) ≤ opNorm A * vecNorm x := by
  open scoped Matrix.Norms.L2Operator in
  have h := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 x)
  exact h

lemma opNorm_le_bound [DecidableEq n] (A : Matrix m n ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : n → ℂ, vecNorm (A *ᵥ x) ≤ C * vecNorm x) : opNorm A ≤ C := by
  rw [opNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  have hx := h (WithLp.ofLp x)
  exact hx

lemma opNorm_unitary_le [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) : opNorm U ≤ 1 :=
  opNorm_le_bound U zero_le_one fun x => by rw [vecNorm_unitary_mulVec hU, one_mul]

lemma opNorm_unitary [DecidableEq n] [Nonempty n] {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) : opNorm U = 1 := by
  refine le_antisymm (opNorm_unitary_le hU) ?_
  obtain ⟨i⟩ := ‹Nonempty n›
  have hx : vecNorm (Pi.single i (1 : ℂ)) = 1 := by
    rw [vecNorm_eq_sqrt]
    simp [Pi.single_apply, apply_ite norm]
  have hle := vecNorm_mulVec_le U (Pi.single i (1 : ℂ))
  rw [vecNorm_unitary_mulVec hU, hx, mul_one] at hle
  exact hle

lemma opNorm_one [DecidableEq n] [Nonempty n] : opNorm (1 : Matrix n n ℂ) = 1 :=
  opNorm_unitary (one_mem (Matrix.unitaryGroup n ℂ))

lemma opNorm_unitary_mul [DecidableEq m] [DecidableEq n] {U : Matrix m m ℂ}
    (hU : U ∈ Matrix.unitaryGroup m ℂ) (A : Matrix m n ℂ) :
    opNorm (U * A) = opNorm A := by
  refine le_antisymm ?_ ?_
  · calc opNorm (U * A) ≤ opNorm U * opNorm A := opNorm_mul_le U A
      _ ≤ 1 * opNorm A := mul_le_mul_of_nonneg_right (opNorm_unitary_le hU) (opNorm_nonneg A)
      _ = opNorm A := one_mul _
  · calc opNorm A = opNorm (Uᴴ * (U * A)) := by
          rw [← Matrix.mul_assoc, unitary_conjTranspose_mul_self hU, Matrix.one_mul]
      _ ≤ opNorm Uᴴ * opNorm (U * A) := opNorm_mul_le _ _
      _ ≤ 1 * opNorm (U * A) :=
          mul_le_mul_of_nonneg_right (opNorm_unitary_le (unitary_conjTranspose_mem hU))
            (opNorm_nonneg _)
      _ = opNorm (U * A) := one_mul _

lemma opNorm_mul_unitary [DecidableEq n] (A : Matrix m n ℂ) {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    opNorm (A * U) = opNorm A := by
  refine le_antisymm ?_ ?_
  · calc opNorm (A * U) ≤ opNorm A * opNorm U := opNorm_mul_le A U
      _ ≤ opNorm A * 1 := mul_le_mul_of_nonneg_left (opNorm_unitary_le hU) (opNorm_nonneg A)
      _ = opNorm A := mul_one _
  · calc opNorm A = opNorm ((A * U) * Uᴴ) := by
          rw [Matrix.mul_assoc, unitary_mul_conjTranspose_self hU, Matrix.mul_one]
      _ ≤ opNorm (A * U) * opNorm Uᴴ := opNorm_mul_le _ _
      _ ≤ opNorm (A * U) * 1 :=
          mul_le_mul_of_nonneg_left (opNorm_unitary_le (unitary_conjTranspose_mem hU))
            (opNorm_nonneg _)
      _ = opNorm (A * U) := mul_one _

lemma opNorm_diagonal [DecidableEq n] (v : n → ℂ) :
    opNorm (diagonal v) = ‖v‖ := by
  open scoped Matrix.Norms.L2Operator in
  simpa only [opNorm_eq_l2] using Matrix.l2_opNorm_diagonal v

lemma opNorm_map_conj [DecidableEq n] (A : Matrix m n ℂ) : opNorm (A.map star) = opNorm A := by
  have hle : ∀ B : Matrix m n ℂ, opNorm (B.map star) ≤ opNorm B := by
    intro B
    refine opNorm_le_bound _ (opNorm_nonneg B) fun x => ?_
    have hmul : B.map star *ᵥ x = star (B *ᵥ star x) := by
      ext i
      simp [mulVec, dotProduct, Matrix.map_apply]
    rw [hmul, vecNorm_star]
    simpa [vecNorm_star] using vecNorm_mulVec_le B (star x)
  refine le_antisymm (hle A) ?_
  have h2 := hle (A.map star)
  have hinv : (A.map star).map star = A := by ext i j; simp
  rwa [hinv] at h2

lemma opNorm_transpose [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) :
    opNorm Aᵀ = opNorm A := by
  have h : Aᵀ = Aᴴ.map star := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [h, opNorm_map_conj, opNorm_conjTranspose]

lemma opNorm_le_hsNorm [DecidableEq n] (A : Matrix m n ℂ) : opNorm A ≤ hsNorm A := by
  refine opNorm_le_bound A (hsNorm_nonneg A) fun x => ?_
  have hsq : vecNorm (A *ᵥ x) ^ 2 ≤ (hsNorm A * vecNorm x) ^ 2 := by
    rw [vecNorm_sq, mul_pow, hsNorm_sq, vecNorm_sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := norm_star_dotProduct_le (fun j => star (A i j)) x
    have hdot : star (fun j => star (A i j)) ⬝ᵥ x = (A *ᵥ x) i := by
      simp [mulVec, dotProduct]
    rw [hdot] at hi
    have hsqi := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _))).mpr hi
    rw [mul_pow, vecNorm_sq, vecNorm_sq] at hsqi
    simpa using hsqi
  exact (sq_le_sq₀ (vecNorm_nonneg _) (mul_nonneg (hsNorm_nonneg _) (vecNorm_nonneg _))).mp hsq

lemma hsNorm_mul_le_opNorm_mul_hsNorm [DecidableEq k] (A : Matrix m k ℂ) (B : Matrix k n ℂ) :
    hsNorm (A * B) ≤ opNorm A * hsNorm B := by
  have hsq : hsNorm (A * B) ^ 2 ≤ (opNorm A * hsNorm B) ^ 2 := by
    rw [hsNorm_sq, mul_pow, hsNorm_sq, Finset.sum_comm, Finset.sum_comm (f := fun i j => ‖B i j‖ ^ 2),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hcol := vecNorm_mulVec_le A (fun r => B r j)
    have hcol_sq := (sq_le_sq₀ (vecNorm_nonneg _) (mul_nonneg (opNorm_nonneg A) (vecNorm_nonneg _))).mpr hcol
    rw [mul_pow, vecNorm_sq, vecNorm_sq] at hcol_sq
    simpa [Matrix.mul_apply, mulVec, dotProduct] using hcol_sq
  exact (sq_le_sq₀ (hsNorm_nonneg _) (mul_nonneg (opNorm_nonneg _) (hsNorm_nonneg _))).mp hsq

lemma hsNorm_mul_le_hsNorm_mul_opNorm [DecidableEq k] [DecidableEq n]
    (A : Matrix m k ℂ) (B : Matrix k n ℂ) :
    hsNorm (A * B) ≤ hsNorm A * opNorm B := by
  rw [← hsNorm_conjTranspose, Matrix.conjTranspose_mul]
  calc hsNorm (Bᴴ * Aᴴ) ≤ opNorm Bᴴ * hsNorm Aᴴ := hsNorm_mul_le_opNorm_mul_hsNorm Bᴴ Aᴴ
    _ = hsNorm A * opNorm B := by rw [opNorm_conjTranspose, hsNorm_conjTranspose, mul_comm]

lemma hsNorm_vecMulVec_self (x : n → ℂ) :
    hsNorm (vecMulVec x (star x)) = vecNorm x ^ 2 := by
  rw [hsNorm_vecMulVec, vecNorm_star, sq]

end BasicHelpers

section FunctionalCalculusAndOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Matrix square root via continuous functional calculus (`CFC.sqrt`). -/
noncomputable def sqrtMat (A : Matrix n n ℂ) : Matrix n n ℂ :=
  open scoped Matrix.Norms.L2Operator in CFC.sqrt A

/-- Matrix absolute value `|A| = sqrt(Aᴴ * A)`. -/
noncomputable def absMat (A : Matrix n n ℂ) : Matrix n n ℂ :=
  sqrtMat (Aᴴ * A)

/-- Hermitian sign matrix `sgn(A)` (1 on positive, -1 on negative, 0 on kernel). -/
noncomputable def sgnMat (A : Matrix n n ℂ) : Matrix n n ℂ :=
  cfc (fun x : ℝ => if 0 < x then (1 : ℝ) else if x < 0 then -1 else 0) A

/-- Positive part `A_+` of a Hermitian matrix. -/
noncomputable def posPartMat (A : Matrix n n ℂ) : Matrix n n ℂ :=
  cfc (fun x : ℝ => max x 0) A

/-- Negative part `A_-` of a Hermitian matrix. -/
noncomputable def negPartMat (A : Matrix n n ℂ) : Matrix n n ℂ :=
  cfc (fun x : ℝ => max (-x) 0) A

/-- Orthogonal projection onto the support (positive eigenspace) of a PSD matrix `R`. -/
noncomputable def suppProj (R : Matrix n n ℂ) : Matrix n n ℂ :=
  cfc (fun x : ℝ => if 0 < x then (1 : ℝ) else 0) R

/-- Moore-Penrose pseudoinverse `R^{-1}` on the support of a PSD matrix `R`. -/
noncomputable def pinv (R : Matrix n n ℂ) : Matrix n n ℂ :=
  cfc (fun x : ℝ => if 0 < x then x⁻¹ else 0) R

/-- Inverse square root `R^{-1/2}` on the support of a PSD matrix `R`. -/
noncomputable def pinvSqrt (R : Matrix n n ℂ) : Matrix n n ℂ :=
  cfc (fun x : ℝ => if 0 < x then (Real.sqrt x)⁻¹ else 0) R

/-- Inverse fourth root `R^{-1/4}` on the support of a PSD matrix `R`. -/
noncomputable def pinvFourth (R : Matrix n n ℂ) : Matrix n n ℂ :=
  cfc (fun x : ℝ => if 0 < x then (Real.sqrt (Real.sqrt x))⁻¹ else 0) R

omit [Fintype n] in
lemma real_diagonal_conjTranspose (v : n → ℝ) :
    (diagonal (fun i => (v i : ℂ)))ᴴ = diagonal (fun i => (v i : ℂ)) := by
  ext a b
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab, Ne.symm hab]

lemma cfc_hermitian_eq_conj_diagonal {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A =
      (hA.eigenvectorUnitary : Matrix n n ℂ) *
        diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) *
        (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  rw [hA.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

lemma cfc_isHermitian {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).IsHermitian := by
  rw [cfc_hermitian_eq_conj_diagonal hA f]
  change ((hA.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) *
      (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ)ᴴ = _
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    real_diagonal_conjTranspose]

lemma cfc_posSemidef {A : Matrix n n ℂ} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ i, 0 ≤ f (hA.eigenvalues i)) : (cfc f A).PosSemidef := by
  rw [cfc_hermitian_eq_conj_diagonal hA f]
  have hdiag : (diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact_mod_cast hf i
  exact hdiag.mul_mul_conjTranspose_same (hA.eigenvectorUnitary : Matrix n n ℂ)

lemma cfc_mul_cfc {A : Matrix n n ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    cfc f A * cfc g A = cfc (fun x => f x * g x) A := by
  rw [cfc_hermitian_eq_conj_diagonal hA f, cfc_hermitian_eq_conj_diagonal hA g,
    cfc_hermitian_eq_conj_diagonal hA (fun x => f x * g x)]
  simp only [Matrix.mul_assoc]
  congr 1
  rw [← Matrix.mul_assoc (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ,
    unitary_conjTranspose_mul_self hA.eigenvectorUnitary.2, Matrix.one_mul,
    ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [hij, Complex.ofReal_mul]

lemma cfc_add_cfc {A : Matrix n n ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    cfc f A + cfc g A = cfc (fun x => f x + g x) A := by
  rw [cfc_hermitian_eq_conj_diagonal hA f, cfc_hermitian_eq_conj_diagonal hA g,
    cfc_hermitian_eq_conj_diagonal hA (fun x => f x + g x)]
  rw [← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
  congr 2; ext i; simp [Complex.ofReal_add]

lemma cfc_sub_cfc {A : Matrix n n ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    cfc f A - cfc g A = cfc (fun x => f x - g x) A := by
  rw [cfc_hermitian_eq_conj_diagonal hA f, cfc_hermitian_eq_conj_diagonal hA g,
    cfc_hermitian_eq_conj_diagonal hA (fun x => f x - g x)]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2
  ext i j
  by_cases hij : i = j <;> simp [hij, Complex.ofReal_sub]

lemma cfc_smul_eq {A : Matrix n n ℂ} (hA : A.IsHermitian) (r : ℝ) (f : ℝ → ℝ) :
    (r : ℂ) • cfc f A = cfc (fun x => r * f x) A := by
  rw [cfc_hermitian_eq_conj_diagonal hA f, cfc_hermitian_eq_conj_diagonal hA (fun x => r * f x)]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext i j
  by_cases hij : i = j <;> simp [hij, Complex.ofReal_mul]

lemma cfc_id_eq {A : Matrix n n ℂ} (hA : A.IsHermitian) : cfc (fun x : ℝ => x) A = A := by
  rw [cfc_hermitian_eq_conj_diagonal hA]
  exact hA.spectral_theorem.symm

lemma cfc_const_eq {A : Matrix n n ℂ} (hA : A.IsHermitian) (r : ℝ) :
    cfc (fun _ : ℝ => r) A = (r : ℂ) • (1 : Matrix n n ℂ) := by
  rw [cfc_hermitian_eq_conj_diagonal hA]
  have hdiag : diagonal (fun _ : n => (r : ℂ)) = (r : ℂ) • (1 : Matrix n n ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    unitary_mul_conjTranspose_self hA.eigenvectorUnitary.2]

lemma cfc_congr_eigenvalues {A : Matrix n n ℂ} (hA : A.IsHermitian) {f g : ℝ → ℝ}
    (h : ∀ i, f (hA.eigenvalues i) = g (hA.eigenvalues i)) : cfc f A = cfc g A := by
  rw [cfc_hermitian_eq_conj_diagonal hA f, cfc_hermitian_eq_conj_diagonal hA g]
  have hdiag : diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) =
      diagonal (fun i => ((g (hA.eigenvalues i) : ℝ) : ℂ)) := by
    congr 1; ext i; rw [h i]
  rw [hdiag]

lemma cfc_le_cfc_of_eigenvalues {A : Matrix n n ℂ} (hA : A.IsHermitian) {f g : ℝ → ℝ}
    (h : ∀ i, f (hA.eigenvalues i) ≤ g (hA.eigenvalues i)) : cfc f A ≤ cfc g A := by
  rw [Matrix.le_iff, cfc_sub_cfc hA]
  exact cfc_posSemidef hA fun i => sub_nonneg.mpr (h i)

lemma trace_cfc {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i, ((f (hA.eigenvalues i) : ℝ) : ℂ) := by
  rw [cfc_hermitian_eq_conj_diagonal hA f, Matrix.trace_mul_cycle,
    unitary_conjTranspose_mul_self hA.eigenvectorUnitary.2, Matrix.one_mul, Matrix.trace_diagonal]

lemma trace_cfc_re {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace.re = ∑ i, f (hA.eigenvalues i) := by
  rw [trace_cfc hA f]
  simp

lemma sqrtMat_eq_cfc {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    sqrtMat A = cfc Real.sqrt A := by
  open scoped Matrix.Norms.L2Operator in
  rw [sqrtMat, CFC.sqrt_eq_real_sqrt A (Matrix.nonneg_iff_posSemidef.mpr hA), cfcₙ_eq_cfc]

lemma sqrtMat_posSemidef {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    (sqrtMat A).PosSemidef := by
  rw [sqrtMat_eq_cfc hA]
  exact cfc_posSemidef hA.isHermitian fun _ => Real.sqrt_nonneg _

lemma sqrtMat_isHermitian {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    (sqrtMat A).IsHermitian := (sqrtMat_posSemidef hA).isHermitian

lemma sqrtMat_mul_self {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    sqrtMat A * sqrtMat A = A := by
  rw [sqrtMat_eq_cfc hA, cfc_mul_cfc hA.isHermitian]
  rw [cfc_congr_eigenvalues hA.isHermitian (g := fun x => x) fun i =>
    Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
  exact cfc_id_eq hA.isHermitian

lemma sqrtMat_unique {A B : Matrix n n ℂ} (hB : B.PosSemidef) (h : B * B = A) :
    sqrtMat A = B := by
  open scoped Matrix.Norms.L2Operator in
  have hA : A.PosSemidef := by
    rw [← h]
    simpa [hB.isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self B
  rw [sqrtMat]
  exact (CFC.sqrt_eq_iff A B (Matrix.nonneg_iff_posSemidef.mpr hA)
    (Matrix.nonneg_iff_posSemidef.mpr hB)).mpr h

lemma sqrtMat_mono {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (h : A ≤ B) : sqrtMat A ≤ sqrtMat B := by
  open scoped Matrix.Norms.L2Operator in
  have _ : (0 : Matrix n n ℂ) ≤ A := Matrix.nonneg_iff_posSemidef.mpr hA
  have _ : (0 : Matrix n n ℂ) ≤ B := Matrix.nonneg_iff_posSemidef.mpr hB
  exact CFC.sqrt_le_sqrt A B h

lemma sqrtMat_smul {A : Matrix n n ℂ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    sqrtMat ((c : ℂ) • A) = ((Real.sqrt c : ℝ) : ℂ) • sqrtMat A := by
  refine sqrtMat_unique ?_ ?_
  · have hnn : (0 : ℂ) ≤ (Real.sqrt c : ℂ) := by exact_mod_cast Real.sqrt_nonneg c
    exact (sqrtMat_posSemidef hA).smul hnn
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hc, sqrtMat_mul_self hA]

lemma absMat_posSemidef (A : Matrix n n ℂ) : (absMat A).PosSemidef :=
  sqrtMat_posSemidef (Matrix.posSemidef_conjTranspose_mul_self A)

lemma absMat_mul_self (A : Matrix n n ℂ) : absMat A * absMat A = Aᴴ * A :=
  sqrtMat_mul_self (Matrix.posSemidef_conjTranspose_mul_self A)

lemma absMat_of_isHermitian {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    absMat A = cfc (abs : ℝ → ℝ) A := by
  refine sqrtMat_unique (cfc_posSemidef hA fun _ => abs_nonneg _) ?_
  rw [cfc_mul_cfc hA, hA.eq]
  have hsq : A * A = cfc (fun x : ℝ => x * x) A := by
    have h1 : A * A = cfc (fun x : ℝ => x) A * cfc (fun x : ℝ => x) A := by rw [cfc_id_eq hA]
    rw [h1, cfc_mul_cfc hA]
  rw [hsq]
  exact cfc_congr_eigenvalues hA fun _ => by simp [← sq, sq_abs]

lemma absMat_of_posSemidef {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    absMat A = A := by
  rw [absMat_of_isHermitian hA.isHermitian]
  rw [cfc_congr_eigenvalues hA.isHermitian (g := fun x => x) fun i =>
    abs_of_nonneg (hA.eigenvalues_nonneg i)]
  exact cfc_id_eq hA.isHermitian

omit [DecidableEq n] in
lemma posSemidef_conj_le_conj {A B : Matrix n n ℂ} (h : A ≤ B) (C : Matrix n n ℂ) :
    Cᴴ * A * C ≤ Cᴴ * B * C := by
  rw [Matrix.le_iff] at h ⊢
  have heq : Cᴴ * B * C - Cᴴ * A * C = Cᴴ * (B - A) * C := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [heq]
  exact h.conjTranspose_mul_mul_same C

omit [DecidableEq n] in
lemma posSemidef_mul_conj_le {A B : Matrix n n ℂ} (h : A ≤ B) (C : Matrix n n ℂ) :
    C * A * Cᴴ ≤ C * B * Cᴴ := by
  simpa [Matrix.conjTranspose_conjTranspose] using posSemidef_conj_le_conj h Cᴴ

lemma trace_re_mul_nonneg {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  have h1 : (A * B).trace = (sqrtMat B * A * sqrtMat B).trace := by
    rw [← Matrix.trace_mul_cycle, Matrix.mul_assoc, sqrtMat_mul_self hB]
  rw [h1]
  have hpsd : (sqrtMat B * A * sqrtMat B).PosSemidef := by
    have hsb := (sqrtMat_isHermitian hB).eq
    simpa [hsb] using hA.conjTranspose_mul_mul_same (sqrtMat B)
  rw [hpsd.isHermitian.trace_eq_sum_eigenvalues]
  simp only [Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => by simpa using hpsd.eigenvalues_nonneg i

omit [DecidableEq n] in
lemma trace_mul_im_eq_zero_of_isHermitian {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (A * B).trace.im = 0 := by
  have hconj : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
      Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_im.mp hconj

lemma trace_re_mul_le_of_le {A B C : Matrix n n ℂ} (hA : A.PosSemidef) (hBC : B ≤ C) :
    (A * B).trace.re ≤ (A * C).trace.re := by
  have hsub := trace_re_mul_nonneg hA (Matrix.le_iff.mp hBC)
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hsub
  linarith

lemma trace_re_le_of_le {A B : Matrix n n ℂ} (hAB : A ≤ B) :
    A.trace.re ≤ B.trace.re := by
  simpa using trace_re_mul_le_of_le (Matrix.PosSemidef.one (n := n) (R := ℂ)) hAB

lemma posSemidef_mul_eq_zero_of_trace_re_eq_zero {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (h0 : (A * B).trace.re = 0) :
    A * B = 0 := by
  have hhs : hsNorm (sqrtMat A * sqrtMat B) ^ 2 = 0 := by
    rw [hsNorm_sq_eq_trace_re, Matrix.conjTranspose_mul, (sqrtMat_isHermitian hA).eq,
      (sqrtMat_isHermitian hB).eq]
    have htr : (sqrtMat B * sqrtMat A * (sqrtMat A * sqrtMat B)).trace = (A * B).trace := by
      calc (sqrtMat B * sqrtMat A * (sqrtMat A * sqrtMat B)).trace
          = (sqrtMat B * (sqrtMat A * sqrtMat A) * sqrtMat B).trace := by simp [Matrix.mul_assoc]
        _ = (sqrtMat B * A * sqrtMat B).trace := by rw [sqrtMat_mul_self hA]
        _ = (A * (sqrtMat B * sqrtMat B)).trace := by
            rw [Matrix.trace_mul_comm (sqrtMat B * A), ← Matrix.mul_assoc,
              Matrix.trace_mul_comm (sqrtMat B * sqrtMat B) A]
        _ = (A * B).trace := by rw [sqrtMat_mul_self hB]
    rw [htr, h0]
  have hsq0 : sqrtMat A * sqrtMat B = 0 := hsNorm_eq_zero.mp (sq_eq_zero_iff.mp hhs)
  calc A * B = (sqrtMat A * sqrtMat A) * (sqrtMat B * sqrtMat B) := by
        rw [sqrtMat_mul_self hA, sqrtMat_mul_self hB]
    _ = sqrtMat A * (sqrtMat A * sqrtMat B) * sqrtMat B := by simp [Matrix.mul_assoc]
    _ = 0 := by simp [hsq0]

lemma opNorm_of_isHermitian {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    opNorm A = ‖hA.eigenvalues‖ := by
  have hspec : A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => (hA.eigenvalues i : ℂ)) * (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ :=
    hA.spectral_theorem
  calc opNorm A
      = opNorm ((hA.eigenvectorUnitary : Matrix n n ℂ) *
          diagonal (fun i => (hA.eigenvalues i : ℂ)) *
          (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ) := congrArg opNorm hspec
    _ = opNorm (diagonal (fun i => (hA.eigenvalues i : ℂ))) := by
          rw [opNorm_mul_unitary _ (unitary_conjTranspose_mem hA.eigenvectorUnitary.2),
            opNorm_unitary_mul hA.eigenvectorUnitary.2]
    _ = ‖hA.eigenvalues‖ := by rw [opNorm_diagonal]; simp [Pi.norm_def]

lemma opNorm_le_iff_of_isHermitian {A : Matrix n n ℂ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c) :
    opNorm A ≤ c ↔ -((c : ℂ) • (1 : Matrix n n ℂ)) ≤ A ∧ A ≤ (c : ℂ) • (1 : Matrix n n ℂ) := by
  rw [opNorm_of_isHermitian hA, pi_norm_le_iff_of_nonneg hc]
  have h1 : A ≤ (c : ℂ) • (1 : Matrix n n ℂ) ↔ ∀ i, hA.eigenvalues i ≤ c := by
    have hsub : (c : ℂ) • (1 : Matrix n n ℂ) - A = cfc (fun x => c - x) A := by
      rw [← cfc_const_eq hA c, ← cfc_sub_cfc hA, cfc_id_eq hA]
    rw [Matrix.le_iff, hsub]
    constructor
    · intro hpsd i
      have hq := hpsd.re_dotProduct_nonneg (hA.eigenvectorBasis i)
      have hmul : cfc (fun x => c - x) A *ᵥ (hA.eigenvectorBasis i) =
          (((c - hA.eigenvalues i : ℝ) : ℂ)) • (hA.eigenvectorBasis i : n → ℂ) := by
        rw [cfc_hermitian_eq_conj_diagonal hA, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          ← Matrix.star_eq_conjTranspose, hA.star_eigenvectorUnitary_mulVec,
          Matrix.diagonal_mulVec_single]
        have hsing : Pi.single i ((((c - hA.eigenvalues i : ℝ) : ℂ)) * 1) =
            (((c - hA.eigenvalues i : ℝ) : ℂ)) • Pi.single i (1 : ℂ) := by
          ext j; by_cases hj : j = i <;> simp [hj]
        rw [hsing, Matrix.mulVec_smul, hA.eigenvectorUnitary_mulVec]
      rw [hmul, dotProduct_smul, smul_eq_mul, star_dotProduct_self_eq_vecNorm_sq] at hq
      have hvn : vecNorm (hA.eigenvectorBasis i : n → ℂ) = 1 :=
        hA.eigenvectorBasis.orthonormal.1 i
      rw [hvn] at hq
      simp only [one_pow, Complex.ofReal_one, mul_one, RCLike.re_to_complex, Complex.ofReal_re] at hq
      linarith
    · intro hle
      exact cfc_posSemidef hA fun i => sub_nonneg.mpr (hle i)
  have h2 : -((c : ℂ) • (1 : Matrix n n ℂ)) ≤ A ↔ ∀ i, -c ≤ hA.eigenvalues i := by
    have hsub : A - -((c : ℂ) • (1 : Matrix n n ℂ)) = cfc (fun x => x + c) A := by
      rw [sub_neg_eq_add, ← cfc_const_eq hA c, ← cfc_add_cfc hA, cfc_id_eq hA]
    rw [Matrix.le_iff, hsub]
    constructor
    · intro hpsd i
      have hq := hpsd.re_dotProduct_nonneg (hA.eigenvectorBasis i)
      have hmul : cfc (fun x => x + c) A *ᵥ (hA.eigenvectorBasis i) =
          (((hA.eigenvalues i + c : ℝ) : ℂ)) • (hA.eigenvectorBasis i : n → ℂ) := by
        rw [cfc_hermitian_eq_conj_diagonal hA, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          ← Matrix.star_eq_conjTranspose, hA.star_eigenvectorUnitary_mulVec,
          Matrix.diagonal_mulVec_single]
        have hsing : Pi.single i ((((hA.eigenvalues i + c : ℝ) : ℂ)) * 1) =
            (((hA.eigenvalues i + c : ℝ) : ℂ)) • Pi.single i (1 : ℂ) := by
          ext j; by_cases hj : j = i <;> simp [hj]
        rw [hsing, Matrix.mulVec_smul, hA.eigenvectorUnitary_mulVec]
      rw [hmul, dotProduct_smul, smul_eq_mul, star_dotProduct_self_eq_vecNorm_sq] at hq
      have hvn : vecNorm (hA.eigenvectorBasis i : n → ℂ) = 1 :=
        hA.eigenvectorBasis.orthonormal.1 i
      rw [hvn] at hq
      simp only [one_pow, Complex.ofReal_one, mul_one, RCLike.re_to_complex, Complex.ofReal_re] at hq
      linarith
    · intro hle
      exact cfc_posSemidef hA fun i => by linarith [hle i]
  rw [h1, h2, ← forall_and]
  refine forall_congr' fun i => ?_
  rw [Real.norm_eq_abs, abs_le]

lemma opNorm_le_iff_of_posSemidef {A : Matrix n n ℂ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    opNorm A ≤ c ↔ A ≤ (c : ℂ) • (1 : Matrix n n ℂ) := by
  rw [opNorm_le_iff_of_isHermitian hA.isHermitian hc]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rw [Matrix.le_iff, sub_neg_eq_add]
    have hnn : (0 : ℂ) ≤ (c : ℂ) := by exact_mod_cast hc
    exact hA.add ((Matrix.PosSemidef.one (n := n) (R := ℂ)).smul hnn)

lemma posSemidef_le_opNorm_smul_one {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    A ≤ (opNorm A : ℂ) • (1 : Matrix n n ℂ) :=
  (opNorm_le_iff_of_posSemidef hA (opNorm_nonneg A)).mp le_rfl

lemma posSemidef_mul_le_opNorm_mul {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A * B).trace.re ≤ opNorm A * B.trace.re := by
  have h := trace_re_mul_le_of_le hB (posSemidef_le_opNorm_smul_one hA)
  rw [Matrix.trace_mul_comm] at h
  simpa [Matrix.mul_smul, Matrix.mul_one, Complex.mul_re] using h

lemma suppProj_posSemidef {R : Matrix n n ℂ} (hR : R.PosSemidef) : (suppProj R).PosSemidef :=
  cfc_posSemidef hR.isHermitian fun _ => by split_ifs <;> norm_num

lemma suppProj_le_one {R : Matrix n n ℂ} (hR : R.PosSemidef) :
    suppProj R ≤ (1 : Matrix n n ℂ) := by
  have h1 : (1 : Matrix n n ℂ) = cfc (fun _ : ℝ => (1 : ℝ)) R := by
    rw [cfc_const_eq hR.isHermitian]; simp
  rw [h1]
  exact cfc_le_cfc_of_eigenvalues hR.isHermitian fun _ => by split_ifs <;> norm_num

lemma suppProj_mul_self {R : Matrix n n ℂ} (hR : R.PosSemidef) :
    suppProj R * suppProj R = suppProj R := by
  rw [suppProj, cfc_mul_cfc hR.isHermitian]
  exact cfc_congr_eigenvalues hR.isHermitian fun _ => by split_ifs <;> norm_num

lemma sqrtMat_mul_pinvSqrt {R : Matrix n n ℂ} (hR : R.PosSemidef) :
    sqrtMat R * pinvSqrt R = suppProj R := by
  rw [sqrtMat_eq_cfc hR, pinvSqrt, suppProj, cfc_mul_cfc hR.isHermitian]
  exact cfc_congr_eigenvalues hR.isHermitian fun i => by
    split_ifs with h
    · exact mul_inv_cancel₀ (Real.sqrt_pos.mpr h).ne'
    · ring

lemma pinvSqrt_mul_sqrtMat {R : Matrix n n ℂ} (hR : R.PosSemidef) :
    pinvSqrt R * sqrtMat R = suppProj R := by
  rw [sqrtMat_eq_cfc hR, pinvSqrt, suppProj, cfc_mul_cfc hR.isHermitian]
  exact cfc_congr_eigenvalues hR.isHermitian fun i => by
    split_ifs with h
    · exact inv_mul_cancel₀ (Real.sqrt_pos.mpr h).ne'
    · ring

lemma pinvSqrt_mul_self {R : Matrix n n ℂ} (hR : R.PosSemidef) :
    pinvSqrt R * pinvSqrt R = pinv R := by
  rw [pinvSqrt, pinv, cfc_mul_cfc hR.isHermitian]
  exact cfc_congr_eigenvalues hR.isHermitian fun i => by
    split_ifs with h
    · rw [← mul_inv, Real.mul_self_sqrt h.le]
    · ring

lemma pinvFourth_mul_self {R : Matrix n n ℂ} (hR : R.PosSemidef) :
    pinvFourth R * pinvFourth R = pinvSqrt R := by
  rw [pinvFourth, pinvSqrt, cfc_mul_cfc hR.isHermitian]
  exact cfc_congr_eigenvalues hR.isHermitian fun i => by
    split_ifs with h
    · rw [← mul_inv, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
    · ring

lemma mul_pinv {R : Matrix n n ℂ} (hR : R.PosSemidef) :
    R * pinv R = suppProj R := by
  have h1 : R * pinv R = cfc (fun x : ℝ => x) R * cfc (fun x : ℝ => if 0 < x then x⁻¹ else 0) R := by
    rw [cfc_id_eq hR.isHermitian]; rfl
  rw [h1, cfc_mul_cfc hR.isHermitian, suppProj]
  exact cfc_congr_eigenvalues hR.isHermitian fun i => by
    split_ifs with h
    · exact mul_inv_cancel₀ h.ne'
    · ring

lemma pinv_mul {R : Matrix n n ℂ} (hR : R.PosSemidef) :
    pinv R * R = suppProj R := by
  have h1 : pinv R * R = cfc (fun x : ℝ => if 0 < x then x⁻¹ else 0) R * cfc (fun x : ℝ => x) R := by
    rw [cfc_id_eq hR.isHermitian]; rfl
  rw [h1, cfc_mul_cfc hR.isHermitian, suppProj]
  exact cfc_congr_eigenvalues hR.isHermitian fun i => by
    split_ifs with h
    · exact inv_mul_cancel₀ h.ne'
    · ring

lemma pinv_posSemidef {R : Matrix n n ℂ} (hR : R.PosSemidef) : (pinv R).PosSemidef :=
  cfc_posSemidef hR.isHermitian fun i => by
    split_ifs with h
    · exact inv_nonneg.mpr h.le
    · exact le_rfl

lemma pinvSqrt_posSemidef {R : Matrix n n ℂ} (hR : R.PosSemidef) : (pinvSqrt R).PosSemidef :=
  cfc_posSemidef hR.isHermitian fun i => by
    split_ifs with h
    · exact inv_nonneg.mpr (Real.sqrt_nonneg _)
    · exact le_rfl

lemma pinvFourth_posSemidef {R : Matrix n n ℂ} (hR : R.PosSemidef) : (pinvFourth R).PosSemidef :=
  cfc_posSemidef hR.isHermitian fun i => by
    split_ifs with h
    · exact inv_nonneg.mpr (Real.sqrt_nonneg _)
    · exact le_rfl

lemma mul_suppProj_self {R : Matrix n n ℂ} (hR : R.PosSemidef) : R * suppProj R = R := by
  have h1 : R * suppProj R = cfc (fun x : ℝ => x) R * cfc (fun x : ℝ => if 0 < x then 1 else 0) R := by
    rw [cfc_id_eq hR.isHermitian]; rfl
  rw [h1, cfc_mul_cfc hR.isHermitian]
  rw [cfc_congr_eigenvalues hR.isHermitian (g := fun x => x) fun i => by
    split_ifs with h
    · ring
    · have := hR.eigenvalues_nonneg i
      linarith]
  exact cfc_id_eq hR.isHermitian

lemma suppProj_mul_eq_self_of_le {R E : Matrix n n ℂ} (hR : R.PosSemidef) (hE : E.PosSemidef)
    (hER : E ≤ R) : suppProj R * E = E := by
  have hQ : (1 - suppProj R).PosSemidef := Matrix.le_iff.mp (suppProj_le_one hR)
  have hRQ : R * (1 - suppProj R) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, mul_suppProj_self hR, sub_self]
  have htr_le : ((1 - suppProj R) * E).trace.re ≤ ((1 - suppProj R) * R).trace.re :=
    trace_re_mul_le_of_le hQ hER
  have htr_R : ((1 - suppProj R) * R).trace.re = 0 := by
    rw [Matrix.trace_mul_comm, hRQ, Matrix.trace_zero, Complex.zero_re]
  have htr_nn : 0 ≤ ((1 - suppProj R) * E).trace.re := trace_re_mul_nonneg hQ hE
  have h0 : (1 - suppProj R) * E = 0 :=
    posSemidef_mul_eq_zero_of_trace_re_eq_zero hQ hE (le_antisymm (htr_le.trans_eq htr_R) htr_nn)
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h0
  exact h0.symm

lemma mul_suppProj_eq_self_of_le {R E : Matrix n n ℂ} (hR : R.PosSemidef) (hE : E.PosSemidef)
    (hER : E ≤ R) : E * suppProj R = E := by
  have h := congrArg Matrix.conjTranspose (suppProj_mul_eq_self_of_le hR hE hER)
  rw [Matrix.conjTranspose_mul, hE.isHermitian.eq, (suppProj_posSemidef hR).isHermitian.eq] at h
  exact h

lemma sqrtMat_mul_pinvSqrt_conj_eq {R E : Matrix n n ℂ} (hR : R.PosSemidef) (hE : E.PosSemidef)
    (hER : E ≤ R) :
    sqrtMat R * (pinvSqrt R * E * pinvSqrt R) * sqrtMat R = E := by
  calc sqrtMat R * (pinvSqrt R * E * pinvSqrt R) * sqrtMat R
      = (sqrtMat R * pinvSqrt R) * E * (pinvSqrt R * sqrtMat R) := by simp [Matrix.mul_assoc]
    _ = suppProj R * E * suppProj R := by rw [sqrtMat_mul_pinvSqrt hR, pinvSqrt_mul_sqrtMat hR]
    _ = E := by rw [suppProj_mul_eq_self_of_le hR hE hER, mul_suppProj_eq_self_of_le hR hE hER]

lemma pinvSqrt_conj_posSemidef {R E : Matrix n n ℂ} (hR : R.PosSemidef) (hE : E.PosSemidef) :
    (pinvSqrt R * E * pinvSqrt R).PosSemidef := by
  have hp := (pinvSqrt_posSemidef hR).isHermitian.eq
  simpa [hp] using hE.conjTranspose_mul_mul_same (pinvSqrt R)

lemma pinvSqrt_conj_le_suppProj {R E : Matrix n n ℂ} (hR : R.PosSemidef) (hER : E ≤ R) :
    pinvSqrt R * E * pinvSqrt R ≤ suppProj R := by
  have hp := (pinvSqrt_posSemidef hR).isHermitian.eq
  have h1 := posSemidef_conj_le_conj hER (pinvSqrt R)
  rw [hp] at h1
  have h2 : pinvSqrt R * R * pinvSqrt R = suppProj R := by
    calc pinvSqrt R * R * pinvSqrt R
        = pinvSqrt R * (sqrtMat R * sqrtMat R) * pinvSqrt R := by rw [sqrtMat_mul_self hR]
      _ = (pinvSqrt R * sqrtMat R) * (sqrtMat R * pinvSqrt R) := by simp [Matrix.mul_assoc]
      _ = suppProj R * suppProj R := by rw [pinvSqrt_mul_sqrtMat hR, sqrtMat_mul_pinvSqrt hR]
      _ = suppProj R := suppProj_mul_self hR
  rwa [h2] at h1

lemma pinvSqrt_conj_le_one {R E : Matrix n n ℂ} (hR : R.PosSemidef) (hER : E ≤ R) :
    pinvSqrt R * E * pinvSqrt R ≤ (1 : Matrix n n ℂ) :=
  (pinvSqrt_conj_le_suppProj hR hER).trans (suppProj_le_one hR)

lemma posPartMat_posSemidef {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    (posPartMat X).PosSemidef := cfc_posSemidef hX fun _ => le_max_right _ _

lemma negPartMat_posSemidef {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    (negPartMat X).PosSemidef := cfc_posSemidef hX fun _ => le_max_right _ _

lemma posPartMat_sub_negPartMat {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    posPartMat X - negPartMat X = X := by
  rw [posPartMat, negPartMat, cfc_sub_cfc hX]
  rw [cfc_congr_eigenvalues hX (g := fun x => x) fun i => by
    rcases le_total 0 (hX.eigenvalues i) with h | h
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]]
  exact cfc_id_eq hX

lemma posPartMat_add_negPartMat {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    posPartMat X + negPartMat X = absMat X := by
  rw [posPartMat, negPartMat, absMat_of_isHermitian hX, cfc_add_cfc hX]
  exact cfc_congr_eigenvalues hX fun i => by
    rcases le_total 0 (hX.eigenvalues i) with h | h
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]

lemma posPartMat_mul_negPartMat {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    posPartMat X * negPartMat X = 0 := by
  rw [posPartMat, negPartMat, cfc_mul_cfc hX]
  rw [cfc_congr_eigenvalues hX (g := fun _ => (0 : ℝ)) fun i => by
    rcases le_total 0 (hX.eigenvalues i) with h | h
    · simp [max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right h]]
  rw [cfc_const_eq hX]; simp

lemma negPartMat_mul_posPartMat {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    negPartMat X * posPartMat X = 0 := by
  have h := congrArg Matrix.conjTranspose (posPartMat_mul_negPartMat hX)
  rw [Matrix.conjTranspose_mul, (posPartMat_posSemidef hX).isHermitian.eq,
    (negPartMat_posSemidef hX).isHermitian.eq, Matrix.conjTranspose_zero] at h
  exact h

lemma sgnMat_isHermitian {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    (sgnMat X).IsHermitian := cfc_isHermitian hX _

lemma sgnMat_opNorm_le_one {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    opNorm (sgnMat X) ≤ 1 := by
  rw [sgnMat, cfc_hermitian_eq_conj_diagonal hX,
    opNorm_mul_unitary _ (unitary_conjTranspose_mem hX.eigenvectorUnitary.2),
    opNorm_unitary_mul hX.eigenvectorUnitary.2, opNorm_diagonal,
    pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  split_ifs <;> simp

lemma sgnMat_mul_self_eq_absMat {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    sgnMat X * X = absMat X := by
  have h1 : sgnMat X * X =
      cfc (fun x : ℝ => if 0 < x then (1 : ℝ) else if x < 0 then -1 else 0) X *
        cfc (fun x : ℝ => x) X := by
    rw [cfc_id_eq hX]; rfl
  rw [h1, absMat_of_isHermitian hX, cfc_mul_cfc hX]
  exact cfc_congr_eigenvalues hX fun i => by
    split_ifs with h1 h2
    · simp [abs_of_pos h1]
    · simp [abs_of_neg h2]
    · have : hX.eigenvalues i = 0 := by linarith
      simp [this]

lemma self_mul_sgnMat_eq_absMat {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    X * sgnMat X = absMat X := by
  have h := congrArg Matrix.conjTranspose (sgnMat_mul_self_eq_absMat hX)
  rw [Matrix.conjTranspose_mul, hX.eq, (sgnMat_isHermitian hX).eq,
    (absMat_posSemidef X).isHermitian.eq] at h
  exact h

end FunctionalCalculusAndOrder

section SVDAndTraceNorm

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Isometric extension theorem: if `A, B : Matrix m n ℂ` have the same Gram matrix
`Aᴴ * A = Bᴴ * B`, then there exists a unitary `U ∈ unitaryGroup m ℂ` with `U * A = B`. -/
theorem exists_unitary_mul_eq_of_conjTranspose_mul_eq {A B : Matrix m n ℂ}
    (hGram : Aᴴ * A = Bᴴ * B) :
    ∃ U ∈ Matrix.unitaryGroup m ℂ, U * A = B := by
  let M : Matrix n n ℂ := Aᴴ * A
  have hM : M.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  let e := hM.isHermitian.eigenvectorBasis
  let lam := hM.isHermitian.eigenvalues
  have hlam_nn : ∀ j, 0 ≤ lam j := hM.eigenvalues_nonneg
  let S : Finset n := Finset.univ.filter (fun j => 0 < lam j)
  let u : S → EuclideanSpace ℂ m := fun j =>
    ((Real.sqrt (lam j.1))⁻¹ : ℂ) • WithLp.toLp 2 (A *ᵥ (e j.1 : n → ℂ))
  let w : S → EuclideanSpace ℂ m := fun j =>
    ((Real.sqrt (lam j.1))⁻¹ : ℂ) • WithLp.toLp 2 (B *ᵥ (e j.1 : n → ℂ))
  have hinner_A : ∀ i j : n,
      inner ℂ (WithLp.toLp 2 (A *ᵥ (e i : n → ℂ))) (WithLp.toLp 2 (A *ᵥ (e j : n → ℂ))) =
        if i = j then (lam j : ℂ) else 0 := by
    intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    have h3 : star (A *ᵥ (e i : n → ℂ)) ⬝ᵥ (A *ᵥ (e j : n → ℂ)) =
        star (e i : n → ℂ) ⬝ᵥ (M *ᵥ (e j : n → ℂ)) := by
      rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, dotProduct_mulVec]
    rw [h3, hM.isHermitian.mulVec_eigenvectorBasis j, dotProduct_smul,
      dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    have horth := orthonormal_iff_ite.mp e.orthonormal i j
    rw [horth]
    split_ifs <;> simp [lam, Complex.real_smul]
  have hinner_B : ∀ i j : n,
      inner ℂ (WithLp.toLp 2 (B *ᵥ (e i : n → ℂ))) (WithLp.toLp 2 (B *ᵥ (e j : n → ℂ))) =
        if i = j then (lam j : ℂ) else 0 := by
    intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    have h3 : star (B *ᵥ (e i : n → ℂ)) ⬝ᵥ (B *ᵥ (e j : n → ℂ)) =
        star (e i : n → ℂ) ⬝ᵥ (M *ᵥ (e j : n → ℂ)) := by
      rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, dotProduct_mulVec, ← hGram]
    rw [h3, hM.isHermitian.mulVec_eigenvectorBasis j, dotProduct_smul,
      dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    have horth := orthonormal_iff_ite.mp e.orthonormal i j
    rw [horth]
    split_ifs <;> simp [lam, Complex.real_smul]
  have hu_orth : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    intro a b
    simp only [u, inner_smul_left, inner_smul_right, hinner_A]
    by_cases hab : a = b
    · subst hab
      have hpos : 0 < lam a.1 := (Finset.mem_filter.mp a.2).2
      simp only [↓reduceIte]
      have hconj : starRingEnd ℂ ((Real.sqrt (lam a.1))⁻¹ : ℂ) = ((Real.sqrt (lam a.1))⁻¹ : ℂ) := by
        exact_mod_cast Complex.conj_ofReal ((Real.sqrt (lam a.1))⁻¹)
      rw [hconj]
      have hreal : (Real.sqrt (lam a.1))⁻¹ * ((Real.sqrt (lam a.1))⁻¹ * lam a.1) = 1 := by
        rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
      exact_mod_cast hreal
    · have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
      simp [hab, hne]
  have hw_orth : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]
    intro a b
    simp only [w, inner_smul_left, inner_smul_right, hinner_B]
    by_cases hab : a = b
    · subst hab
      have hpos : 0 < lam a.1 := (Finset.mem_filter.mp a.2).2
      simp only [↓reduceIte]
      have hconj : starRingEnd ℂ ((Real.sqrt (lam a.1))⁻¹ : ℂ) = ((Real.sqrt (lam a.1))⁻¹ : ℂ) := by
        exact_mod_cast Complex.conj_ofReal ((Real.sqrt (lam a.1))⁻¹)
      rw [hconj]
      have hreal : (Real.sqrt (lam a.1))⁻¹ * ((Real.sqrt (lam a.1))⁻¹ * lam a.1) = 1 := by
        rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
      exact_mod_cast hreal
    · have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
      simp [hab, hne]
  let Su : Submodule ℂ (EuclideanSpace ℂ m) := Submodule.span ℂ (Set.range u)
  let Sw : Submodule ℂ (EuclideanSpace ℂ m) := Submodule.span ℂ (Set.range w)
  have hfin_Su : Module.finrank ℂ Su = Fintype.card S := by
    rw [finrank_span_eq_card hu_orth.linearIndependent]
  have hfin_Sw : Module.finrank ℂ Sw = Fintype.card S := by
    rw [finrank_span_eq_card hw_orth.linearIndependent]
  have hfin_perp : Module.finrank ℂ (Suᗮ : Submodule ℂ (EuclideanSpace ℂ m)) =
      Module.finrank ℂ (Swᗮ : Submodule ℂ (EuclideanSpace ℂ m)) := by
    have h1 := Submodule.finrank_add_finrank_orthogonal Su
    have h2 := Submodule.finrank_add_finrank_orthogonal Sw
    omega
  let bu_perp := stdOrthonormalBasis ℂ (Suᗮ : Submodule ℂ (EuclideanSpace ℂ m))
  let bw_perp : OrthonormalBasis (Fin (Module.finrank ℂ (Suᗮ : Submodule ℂ (EuclideanSpace ℂ m))))
      ℂ (Swᗮ : Submodule ℂ (EuclideanSpace ℂ m)) :=
    (stdOrthonormalBasis ℂ (Swᗮ : Submodule ℂ (EuclideanSpace ℂ m))).reindex
      (finCongr hfin_perp.symm)
  let ι := S ⊕ Fin (Module.finrank ℂ (Suᗮ : Submodule ℂ (EuclideanSpace ℂ m)))
  let bu_vec : ι → EuclideanSpace ℂ m := Sum.elim u (fun k => (bu_perp k : EuclideanSpace ℂ m))
  let bw_vec : ι → EuclideanSpace ℂ m := Sum.elim w (fun k => (bw_perp k : EuclideanSpace ℂ m))
  have hbu_orth : Orthonormal ℂ bu_vec := by
    rw [orthonormal_iff_ite]
    intro x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        by_cases hij : i = j
        · subst hij; simpa [bu_vec] using orthonormal_iff_ite.mp hu_orth i i
        · have hne : (Sum.inl i : ι) ≠ Sum.inl j := fun h => hij (Sum.inl.inj h)
          simpa [bu_vec, hij, hne] using orthonormal_iff_ite.mp hu_orth i j
      | inr k =>
        have hk : (bu_perp k : EuclideanSpace ℂ m) ∈ Suᗮ := (bu_perp k).2
        have hi : u i ∈ Su := Submodule.subset_span ⟨i, rfl⟩
        simp [bu_vec, Submodule.inner_right_of_mem_orthogonal hi hk]
    | inr k =>
      cases y with
      | inl j =>
        have hk : (bu_perp k : EuclideanSpace ℂ m) ∈ Suᗮ := (bu_perp k).2
        have hj : u j ∈ Su := Submodule.subset_span ⟨j, rfl⟩
        simp [bu_vec, Submodule.inner_left_of_mem_orthogonal hj hk]
      | inr l =>
        by_cases hkl : k = l
        · subst hkl
          have h : ‖(bu_perp k : EuclideanSpace ℂ m)‖ = 1 := bu_perp.orthonormal.1 k
          simp [bu_vec, inner_self_eq_norm_sq_to_K, h]
        · have hne : (Sum.inr k : ι) ≠ Sum.inr l := fun h => hkl (Sum.inr.inj h)
          have h := bu_perp.orthonormal.2 hkl
          simpa [bu_vec, hne] using h
  have hbw_orth : Orthonormal ℂ bw_vec := by
    rw [orthonormal_iff_ite]
    intro x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        by_cases hij : i = j
        · subst hij; simpa [bw_vec] using orthonormal_iff_ite.mp hw_orth i i
        · have hne : (Sum.inl i : ι) ≠ Sum.inl j := fun h => hij (Sum.inl.inj h)
          simpa [bw_vec, hij, hne] using orthonormal_iff_ite.mp hw_orth i j
      | inr k =>
        have hk : (bw_perp k : EuclideanSpace ℂ m) ∈ Swᗮ := (bw_perp k).2
        have hi : w i ∈ Sw := Submodule.subset_span ⟨i, rfl⟩
        simp [bw_vec, Submodule.inner_right_of_mem_orthogonal hi hk]
    | inr k =>
      cases y with
      | inl j =>
        have hk : (bw_perp k : EuclideanSpace ℂ m) ∈ Swᗮ := (bw_perp k).2
        have hj : w j ∈ Sw := Submodule.subset_span ⟨j, rfl⟩
        simp [bw_vec, Submodule.inner_left_of_mem_orthogonal hj hk]
      | inr l =>
        by_cases hkl : k = l
        · subst hkl
          have h : ‖(bw_perp k : EuclideanSpace ℂ m)‖ = 1 := bw_perp.orthonormal.1 k
          simp [bw_vec, inner_self_eq_norm_sq_to_K, h]
        · have hne : (Sum.inr k : ι) ≠ Sum.inr l := fun h => hkl (Sum.inr.inj h)
          have h := bw_perp.orthonormal.2 hkl
          simpa [bw_vec, hne] using h
  have hcard_ι : Fintype.card ι = Module.finrank ℂ (EuclideanSpace ℂ m) := by
    simp only [ι, Fintype.card_sum, Fintype.card_fin]
    have h1 := Submodule.finrank_add_finrank_orthogonal Su
    omega
  let bu : OrthonormalBasis ι ℂ (EuclideanSpace ℂ m) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hbu_orth (by
      have hcard := finrank_span_eq_card hbu_orth.linearIndependent
      have htop : Submodule.span ℂ (Set.range bu_vec) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hcard, hcard_ι])
      rw [htop, Submodule.top_orthogonal_eq_bot])
  let bw : OrthonormalBasis ι ℂ (EuclideanSpace ℂ m) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hbw_orth (by
      have hcard := finrank_span_eq_card hbw_orth.linearIndependent
      have htop : Submodule.span ℂ (Set.range bw_vec) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hcard, hcard_ι])
      rw [htop, Submodule.top_orthogonal_eq_bot])
  let equivU : EuclideanSpace ℂ m ≃ₗᵢ[ℂ] EuclideanSpace ℂ m := bu.repr.trans bw.repr.symm
  let U : Matrix m m ℂ :=
    LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun m ℂ) equivU.toLinearMap
  have hU_lin : Matrix.toEuclideanLin U = equivU.toLinearMap := by
    simp [U, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  have hU_mem : U ∈ Matrix.unitaryGroup m ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    apply Matrix.toEuclideanLin.injective
    have h2 : Matrix.toEuclideanLin Uᴴ = LinearMap.adjoint equivU.toLinearMap := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_conjTranspose,
        ← Matrix.toEuclideanLin_eq_toLin_orthonormal, hU_lin]
    have hadj : LinearMap.adjoint equivU.toLinearMap = equivU.symm.toLinearMap := by
      apply LinearMap.ext fun y => ?_
      apply ext_inner_left ℂ fun z => ?_
      rw [LinearMap.adjoint_inner_right]
      exact equivU.inner_map_eq_flip z y
    have hcomp : Matrix.toEuclideanLin (Uᴴ * U) =
        Matrix.toEuclideanLin Uᴴ ∘ₗ Matrix.toEuclideanLin U := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_mul
        (v₂ := (EuclideanSpace.basisFun m ℂ).toBasis)]
    rw [Matrix.star_eq_conjTranspose, hcomp, hU_lin, h2, hadj]
    ext x
    simp
  refine ⟨U, hU_mem, ?_⟩
  apply Matrix.toEuclideanLin.injective
  apply e.toBasis.ext fun j => ?_
  have hU_apply : ∀ v : EuclideanSpace ℂ m, WithLp.toLp 2 (U *ᵥ (v : m → ℂ)) = equivU v := by
    intro v
    exact congrArg (fun f => f v) hU_lin
  change WithLp.toLp 2 ((U * A) *ᵥ (e j : n → ℂ)) = WithLp.toLp 2 (B *ᵥ (e j : n → ℂ))
  rw [← Matrix.mulVec_mulVec, hU_apply (WithLp.toLp 2 (A *ᵥ (e j : n → ℂ)))]
  by_cases hj : 0 < lam j
  · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    have hsq_ne : (Real.sqrt (lam j) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hj).ne'
    have hAj : WithLp.toLp 2 (A *ᵥ (e j : n → ℂ)) = (Real.sqrt (lam j) : ℂ) • u ⟨j, hjS⟩ := by
      simp [u, smul_smul, mul_inv_cancel₀ hsq_ne]
    have hBj : WithLp.toLp 2 (B *ᵥ (e j : n → ℂ)) = (Real.sqrt (lam j) : ℂ) • w ⟨j, hjS⟩ := by
      simp [w, smul_smul, mul_inv_cancel₀ hsq_ne]
    rw [hAj, map_smul, hBj]
    congr 1
    have hbu_eq : bu (Sum.inl ⟨j, hjS⟩) = u ⟨j, hjS⟩ := by simp [bu, bu_vec]
    have hbw_eq : bw (Sum.inl ⟨j, hjS⟩) = w ⟨j, hjS⟩ := by simp [bw, bw_vec]
    rw [← hbu_eq, ← hbw_eq]
    simp [equivU]
  · have hlam0 : lam j = 0 := le_antisymm (not_lt.mp hj) (hlam_nn j)
    have hA0 : WithLp.toLp 2 (A *ᵥ (e j : n → ℂ)) = 0 := by
      have hnorm : ‖WithLp.toLp 2 (A *ᵥ (e j : n → ℂ))‖ ^ 2 = 0 := by
        have hi := hinner_A j j
        simp only [inner_self_eq_norm_sq_to_K, ↓reduceIte, hlam0, Complex.ofReal_zero] at hi
        exact Complex.ofReal_eq_zero.mp (by simpa using hi)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    have hB0 : WithLp.toLp 2 (B *ᵥ (e j : n → ℂ)) = 0 := by
      have hnorm : ‖WithLp.toLp 2 (B *ᵥ (e j : n → ℂ))‖ ^ 2 = 0 := by
        have hi := hinner_B j j
        simp only [inner_self_eq_norm_sq_to_K, ↓reduceIte, hlam0, Complex.ofReal_zero] at hi
        exact Complex.ofReal_eq_zero.mp (by simpa using hi)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    rw [hA0, map_zero, hB0]

/-- Square Singular Value Decomposition: every `A : Matrix n n ℂ` factors as
`A = U * diagonal σ * Vᴴ` with `U, V` unitary and `σ i ≥ 0`. -/
theorem exists_svd (A : Matrix n n ℂ) :
    ∃ (U V : Matrix n n ℂ) (σ : n → ℝ),
      U ∈ Matrix.unitaryGroup n ℂ ∧ V ∈ Matrix.unitaryGroup n ℂ ∧
      (∀ i, 0 ≤ σ i) ∧
      A = U * diagonal (fun i => (σ i : ℂ)) * Vᴴ := by
  have hAA : (Aᴴ * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  let V : Matrix n n ℂ := hAA.isHermitian.eigenvectorUnitary
  have hV : V ∈ Matrix.unitaryGroup n ℂ := hAA.isHermitian.eigenvectorUnitary.2
  let σ : n → ℝ := fun i => Real.sqrt (hAA.isHermitian.eigenvalues i)
  have hσ : ∀ i, 0 ≤ σ i := fun _ => Real.sqrt_nonneg _
  let B : Matrix n n ℂ := diagonal (fun i => (σ i : ℂ)) * Vᴴ
  have hGram : Bᴴ * B = Aᴴ * A := by
    have hdiag_sq : diagonal (fun i => (σ i : ℂ)) * diagonal (fun i => (σ i : ℂ)) =
        diagonal (fun i => ((hAA.isHermitian.eigenvalues i : ℝ) : ℂ)) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext i
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hAA.eigenvalues_nonneg i)]
    have hBh : Bᴴ = V * diagonal (fun i => (σ i : ℂ)) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, real_diagonal_conjTranspose]
    calc Bᴴ * B = (V * diagonal (fun i => (σ i : ℂ))) * (diagonal (fun i => (σ i : ℂ)) * Vᴴ) := by
          rw [hBh]
      _ = V * (diagonal (fun i => (σ i : ℂ)) * diagonal (fun i => (σ i : ℂ))) * Vᴴ := by
          simp only [Matrix.mul_assoc]
      _ = V * diagonal (fun i => ((hAA.isHermitian.eigenvalues i : ℝ) : ℂ)) * Vᴴ := by
          rw [hdiag_sq]
      _ = Aᴴ * A := hAA.isHermitian.spectral_theorem.symm
  obtain ⟨U, hU, hUB⟩ := exists_unitary_mul_eq_of_conjTranspose_mul_eq hGram
  exact ⟨U, V, σ, hU, hV, hσ, by rw [← hUB]; simp [B, Matrix.mul_assoc]⟩

/-- Polar decomposition of a square matrix `A = U * |A|` with `U` unitary. -/
theorem exists_polar_decomp (A : Matrix n n ℂ) :
    ∃ U ∈ Matrix.unitaryGroup n ℂ, A = U * absMat A := by
  have hGram : (absMat A)ᴴ * absMat A = Aᴴ * A := by
    rw [(absMat_posSemidef A).isHermitian.eq, absMat_mul_self]
  obtain ⟨U, hU, hUA⟩ := exists_unitary_mul_eq_of_conjTranspose_mul_eq hGram
  exact ⟨U, hU, hUA.symm⟩

/-- Trace norm (Schatten-1 norm) `‖A‖_1 = Tr(|A|)`. -/
noncomputable def traceNorm (A : Matrix n n ℂ) : ℝ :=
  (absMat A).trace.re

lemma traceNorm_nonneg (A : Matrix n n ℂ) : 0 ≤ traceNorm A := by
  have h := absMat_posSemidef A
  rw [traceNorm, h.isHermitian.trace_eq_sum_eigenvalues]
  simp only [Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => by simpa using h.eigenvalues_nonneg i

lemma traceNorm_of_svd {A U V : Matrix n n ℂ} {σ : n → ℝ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (hV : V ∈ Matrix.unitaryGroup n ℂ)
    (hσ : ∀ i, 0 ≤ σ i) (hA : A = U * diagonal (fun i => (σ i : ℂ)) * Vᴴ) :
    traceNorm A = ∑ i, σ i := by
  have hD_psd : (diagonal (fun i => (σ i : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; exact_mod_cast hσ i
  have hAbs : absMat A = V * diagonal (fun i => (σ i : ℂ)) * Vᴴ := by
    refine sqrtMat_unique (hD_psd.mul_mul_conjTranspose_same V) ?_
    calc (V * diagonal (fun i => (σ i : ℂ)) * Vᴴ) * (V * diagonal (fun i => (σ i : ℂ)) * Vᴴ)
        = V * diagonal (fun i => (σ i : ℂ)) * (Vᴴ * V) * diagonal (fun i => (σ i : ℂ)) * Vᴴ := by
            simp [Matrix.mul_assoc]
      _ = V * (diagonal (fun i => (σ i : ℂ)) * diagonal (fun i => (σ i : ℂ))) * Vᴴ := by
            rw [unitary_conjTranspose_mul_self hV]; simp [Matrix.mul_assoc]
      _ = Aᴴ * A := by
            rw [hA, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
              Matrix.conjTranspose_conjTranspose, real_diagonal_conjTranspose]
            symm
            calc V * (diagonal (fun i => (σ i : ℂ)) * Uᴴ) * (U * diagonal (fun i => (σ i : ℂ)) * Vᴴ)
                = V * diagonal (fun i => (σ i : ℂ)) * (Uᴴ * U) *
                    diagonal (fun i => (σ i : ℂ)) * Vᴴ := by simp only [Matrix.mul_assoc]
              _ = V * (diagonal (fun i => (σ i : ℂ)) * diagonal (fun i => (σ i : ℂ))) * Vᴴ := by
                    rw [unitary_conjTranspose_mul_self hU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [traceNorm, hAbs, Matrix.trace_mul_cycle, unitary_conjTranspose_mul_self hV, Matrix.one_mul,
    Matrix.trace_diagonal]
  simp

lemma norm_trace_mul_le (B A : Matrix n n ℂ) :
    ‖(B * A).trace‖ ≤ opNorm B * traceNorm A := by
  obtain ⟨U, V, σ, hU, hV, hσ, hA⟩ := exists_svd A
  rw [traceNorm_of_svd hU hV hσ hA, hA]
  have htr : (B * (U * diagonal (fun i => (σ i : ℂ)) * Vᴴ)).trace =
      ((Vᴴ * B * U) * diagonal (fun i => (σ i : ℂ))).trace := by
    calc (B * (U * diagonal (fun i => (σ i : ℂ)) * Vᴴ)).trace
        = ((B * U * diagonal (fun i => (σ i : ℂ))) * Vᴴ).trace := by simp [Matrix.mul_assoc]
      _ = (Vᴴ * (B * U * diagonal (fun i => (σ i : ℂ)))).trace := Matrix.trace_mul_comm _ _
      _ = ((Vᴴ * B * U) * diagonal (fun i => (σ i : ℂ))).trace := by simp [Matrix.mul_assoc]
  rw [htr]
  set M := Vᴴ * B * U
  have hM_op : opNorm M ≤ opNorm B := by
    rw [opNorm_mul_unitary _ hU, opNorm_unitary_mul (unitary_conjTranspose_mem hV)]
  have hsum : (M * diagonal (fun i => (σ i : ℂ))).trace = ∑ i, M i i * (σ i : ℂ) := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
  rw [hsum]
  calc ‖∑ i, M i i * (σ i : ℂ)‖ ≤ ∑ i, ‖M i i * (σ i : ℂ)‖ := norm_sum_le _ _
    _ = ∑ i, ‖M i i‖ * σ i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hσ i)]
    _ ≤ ∑ i, opNorm B * σ i := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hσ i)
        have hdiag_le : ‖M i i‖ ≤ opNorm M := by
          have hv := vecNorm_mulVec_le M (Pi.single i (1 : ℂ))
          have h1 : vecNorm (Pi.single i (1 : ℂ)) = 1 := by
            rw [vecNorm_eq_sqrt]; simp [Pi.single_apply, apply_ite norm]
          rw [h1, mul_one] at hv
          have h2 : ‖M i i‖ ≤ vecNorm (M *ᵥ Pi.single i (1 : ℂ)) := by
            have hsq : ‖M i i‖ ^ 2 ≤ vecNorm (M *ᵥ Pi.single i (1 : ℂ)) ^ 2 := by
              rw [vecNorm_sq]
              have hmem : i ∈ (Finset.univ : Finset n) := Finset.mem_univ i
              have hle := Finset.single_le_sum (f := fun j => ‖(M *ᵥ Pi.single i (1 : ℂ)) j‖ ^ 2)
                (fun _ _ => sq_nonneg _) hmem
              simpa [Matrix.mulVec_single_one] using hle
            exact (sq_le_sq₀ (norm_nonneg _) (vecNorm_nonneg _)).mp hsq
          exact h2.trans hv
        exact hdiag_le.trans hM_op
    _ = opNorm B * ∑ i, σ i := (Finset.mul_sum _ _ _).symm

lemma trace_re_mul_le_opNorm_mul_traceNorm (B A : Matrix n n ℂ) :
    (B * A).trace.re ≤ opNorm B * traceNorm A :=
  (Complex.re_le_norm _).trans (norm_trace_mul_le B A)

lemma exists_unitary_trace_mul_eq_traceNorm (A : Matrix n n ℂ) :
    ∃ W ∈ Matrix.unitaryGroup n ℂ, (W * A).trace = (traceNorm A : ℂ) := by
  obtain ⟨U, hU, hA⟩ := exists_polar_decomp A
  refine ⟨Uᴴ, unitary_conjTranspose_mem hU, ?_⟩
  have hmul : Uᴴ * A = absMat A := by
    conv_lhs => rw [hA]
    rw [← Matrix.mul_assoc, unitary_conjTranspose_mul_self hU, Matrix.one_mul]
  rw [hmul]
  have hpsd := absMat_posSemidef A
  rw [traceNorm, hpsd.isHermitian.trace_eq_sum_eigenvalues]
  simp

lemma traceNorm_add_le (A B : Matrix n n ℂ) :
    traceNorm (A + B) ≤ traceNorm A + traceNorm B := by
  obtain ⟨W, hW, htr⟩ := exists_unitary_trace_mul_eq_traceNorm (A + B)
  have h1 : traceNorm (A + B) = (W * (A + B)).trace.re := by rw [htr, Complex.ofReal_re]
  rw [h1, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  have hA := trace_re_mul_le_opNorm_mul_traceNorm W A
  have hB := trace_re_mul_le_opNorm_mul_traceNorm W B
  have hW1 := opNorm_unitary_le hW
  nlinarith [traceNorm_nonneg A, traceNorm_nonneg B]

lemma traceNorm_neg (A : Matrix n n ℂ) : traceNorm (-A) = traceNorm A := by
  simp [traceNorm, absMat]

lemma traceNorm_sub_le (A B : Matrix n n ℂ) :
    traceNorm (A - B) ≤ traceNorm A + traceNorm B := by
  rw [sub_eq_add_neg, ← traceNorm_neg B]
  exact traceNorm_add_le A (-B)

lemma abs_traceNorm_sub_traceNorm_le (A B : Matrix n n ℂ) :
    |traceNorm A - traceNorm B| ≤ traceNorm (A - B) := by
  rw [abs_le]
  constructor
  · have h := traceNorm_add_le (B - A) A
    rw [sub_add_cancel, ← traceNorm_neg (B - A), neg_sub] at h
    linarith
  · have h := traceNorm_add_le (A - B) B
    rw [sub_add_cancel] at h
    linarith

lemma traceNorm_smul (c : ℂ) (A : Matrix n n ℂ) : traceNorm (c • A) = ‖c‖ * traceNorm A := by
  obtain ⟨U, V, σ, hU, hV, hσ, hA⟩ := exists_svd A
  by_cases hc : c = 0
  · subst hc
    simp only [zero_smul, norm_zero, zero_mul]
    have h0 : (0 : Matrix n n ℂ) = 1 * diagonal (fun _ => ((0 : ℝ) : ℂ)) * (1 : Matrix n n ℂ)ᴴ := by
      simp
    rw [traceNorm_of_svd (one_mem _) (one_mem _) (fun _ => le_rfl) h0]
    simp
  · let u : ℂ := c / (‖c‖ : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      simp [u, div_self (norm_ne_zero_iff.mpr hc)]
    have hu_mul : star u * u = 1 := by
      rw [Complex.star_def, Complex.conj_mul', hu_norm]; simp
    have hU' : (u • U) ∈ Matrix.unitaryGroup n ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hu_mul, one_smul]
      exact unitary_conjTranspose_mul_self hU
    have hcA : c • A = (u • U) * diagonal (fun i => ((‖c‖ * σ i : ℝ) : ℂ)) * Vᴴ := by
      have hdiag : diagonal (fun i => ((‖c‖ * σ i : ℝ) : ℂ)) =
          (‖c‖ : ℂ) • diagonal (fun i => (σ i : ℂ)) := by
        ext i j; by_cases hij : i = j <;> simp [hij, Complex.ofReal_mul]
      rw [hA, hdiag, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul]
      have hcu : u * (‖c‖ : ℂ) = c := div_mul_cancel₀ c (by exact_mod_cast norm_ne_zero_iff.mpr hc)
      rw [hcu]
    rw [traceNorm_of_svd hU' hV (fun i => mul_nonneg (norm_nonneg c) (hσ i)) hcA,
      traceNorm_of_svd hU hV hσ hA, Finset.mul_sum]

lemma traceNorm_zero : traceNorm (0 : Matrix n n ℂ) = 0 := by
  simpa using traceNorm_smul 0 (0 : Matrix n n ℂ)

lemma traceNorm_unitary_mul {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ)
    (A : Matrix n n ℂ) : traceNorm (U * A) = traceNorm A := by
  simp only [traceNorm, absMat, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U A, unitary_conjTranspose_mul_self hU, Matrix.one_mul]

lemma traceNorm_mul_unitary (A : Matrix n n ℂ) {V : Matrix n n ℂ}
    (hV : V ∈ Matrix.unitaryGroup n ℂ) : traceNorm (A * V) = traceNorm A := by
  obtain ⟨U, W, σ, hU, hW, hσ, hA⟩ := exists_svd A
  have hAV : A * V = U * diagonal (fun i => (σ i : ℂ)) * (Vᴴ * W)ᴴ := by
    rw [hA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [traceNorm_of_svd hU (mul_mem (unitary_conjTranspose_mem hV) hW) hσ hAV,
    traceNorm_of_svd hU hW hσ hA]

lemma traceNorm_conjTranspose (A : Matrix n n ℂ) : traceNorm Aᴴ = traceNorm A := by
  obtain ⟨U, V, σ, hU, hV, hσ, hA⟩ := exists_svd A
  have hAh : Aᴴ = V * diagonal (fun i => (σ i : ℂ)) * Uᴴ := by
    rw [hA, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      real_diagonal_conjTranspose, Matrix.mul_assoc]
  rw [traceNorm_of_svd hV hU hσ hAh, traceNorm_of_svd hU hV hσ hA]

lemma traceNorm_map_conj (A : Matrix n n ℂ) : traceNorm (A.map star) = traceNorm A := by
  obtain ⟨U, V, σ, hU, hV, hσ, hA⟩ := exists_svd A
  have hUc : U.map star ∈ Matrix.unitaryGroup n ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    have heq : (U.map star)ᴴ * U.map star = (Uᴴ * U).map star := by
      ext i j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [heq, unitary_conjTranspose_mul_self hU]
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hVc : V.map star ∈ Matrix.unitaryGroup n ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    have heq : (V.map star)ᴴ * V.map star = (Vᴴ * V).map star := by
      ext i j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [heq, unitary_conjTranspose_mul_self hV]
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hAc : A.map star = U.map star * diagonal (fun i => (σ i : ℂ)) * (V.map star)ᴴ := by
    rw [hA]
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      map_sum, map_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Complex.star_def, Complex.conj_ofReal]
  rw [traceNorm_of_svd hUc hVc hσ hAc, traceNorm_of_svd hU hV hσ hA]

lemma traceNorm_transpose (A : Matrix n n ℂ) : traceNorm Aᵀ = traceNorm A := by
  have h : Aᵀ = Aᴴ.map star := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [h, traceNorm_map_conj, traceNorm_conjTranspose]

lemma traceNorm_of_isHermitian {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    traceNorm A = ∑ i, |hA.eigenvalues i| := by
  rw [traceNorm, absMat_of_isHermitian hA, trace_cfc_re hA]

lemma traceNorm_of_posSemidef {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    traceNorm A = A.trace.re := by
  rw [traceNorm, absMat_of_posSemidef hA]

lemma hsNorm_le_traceNorm (A : Matrix n n ℂ) : hsNorm A ≤ traceNorm A := by
  obtain ⟨U, V, σ, hU, hV, hσ, hA⟩ := exists_svd A
  rw [traceNorm_of_svd hU hV hσ hA, hA, hsNorm_mul_unitary _ (unitary_conjTranspose_mem hV),
    hsNorm_unitary_mul hU, hsNorm_diagonal]
  have hsq : vecNorm (fun i => (σ i : ℂ)) ^ 2 ≤ (∑ i, σ i) ^ 2 := by
    rw [vecNorm_sq]
    have h1 : ∑ i, ‖(σ i : ℂ)‖ ^ 2 = ∑ i, σ i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (hσ i)]
    rw [h1]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => hσ i)
  exact (sq_le_sq₀ (vecNorm_nonneg _) (Finset.sum_nonneg (fun i _ => hσ i))).mp hsq

lemma traceNorm_eq_zero {A : Matrix n n ℂ} : traceNorm A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hle := hsNorm_le_traceNorm A
    rw [h] at hle
    exact hsNorm_eq_zero.mp (le_antisymm hle (hsNorm_nonneg A))
  · rintro rfl; exact traceNorm_zero

lemma traceNorm_le_sqrt_card_mul_hsNorm (A : Matrix n n ℂ) :
    traceNorm A ≤ Real.sqrt (Fintype.card n : ℝ) * hsNorm A := by
  obtain ⟨U, V, σ, hU, hV, hσ, hA⟩ := exists_svd A
  rw [traceNorm_of_svd hU hV hσ hA, hA, hsNorm_mul_unitary _ (unitary_conjTranspose_mem hV),
    hsNorm_unitary_mul hU, hsNorm_diagonal]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset n)) (f := σ)
  have hsq : (∑ i, σ i) ^ 2 ≤ (Real.sqrt (Fintype.card n : ℝ) * vecNorm (fun i => (σ i : ℂ))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), vecNorm_sq]
    have h1 : ∑ i, ‖(σ i : ℂ)‖ ^ 2 = ∑ i, σ i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (hσ i)]
    rw [h1]
    simpa using hcs
  exact (sq_le_sq₀ (Finset.sum_nonneg (fun i _ => hσ i))
    (mul_nonneg (Real.sqrt_nonneg _) (vecNorm_nonneg _))).mp hsq

lemma traceNorm_le_sqrt_rank_mul_hsNorm (A : Matrix n n ℂ) :
    traceNorm A ≤ Real.sqrt (A.rank : ℝ) * hsNorm A := by
  obtain ⟨U, V, σ, hU, hV, hσ, hA⟩ := exists_svd A
  have hrank : A.rank = Fintype.card {i : n // σ i ≠ 0} := by
    have hD : A.rank = (diagonal (fun i => (σ i : ℂ))).rank := by
      rw [hA]
      have hU_u : IsUnit U := ⟨⟨U, Uᴴ, unitary_mul_conjTranspose_self hU,
        unitary_conjTranspose_mul_self hU⟩, rfl⟩
      have hV_u : IsUnit Vᴴ := ⟨⟨Vᴴ, V, unitary_conjTranspose_mul_self hV,
        unitary_mul_conjTranspose_self hV⟩, rfl⟩
      rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hV_u),
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hU_u)]
    rw [hD, Matrix.rank_diagonal]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Complex.ofReal_ne_zero)
  rw [hrank, traceNorm_of_svd hU hV hσ hA, hA,
    hsNorm_mul_unitary _ (unitary_conjTranspose_mem hV), hsNorm_unitary_mul hU, hsNorm_diagonal]
  let S : Finset n := Finset.univ.filter (fun i => σ i ≠ 0)
  have hsum_eq : ∑ i, σ i = ∑ i ∈ S, σ i := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    exact hi
  have hsum_sq_eq : ∑ i, σ i ^ 2 = ∑ i ∈ S, σ i ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    simp [hi]
  have hcardS : Fintype.card {i : n // σ i ≠ 0} = S.card := Fintype.card_subtype _
  have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := σ)
  have hsq : (∑ i, σ i) ^ 2 ≤
      (Real.sqrt (Fintype.card {i : n // σ i ≠ 0} : ℝ) * vecNorm (fun i => (σ i : ℂ))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), vecNorm_sq, hsum_eq, hcardS]
    have h1 : ∑ i, ‖(σ i : ℂ)‖ ^ 2 = ∑ i ∈ S, σ i ^ 2 := by
      rw [← hsum_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (hσ i)]
    rw [h1]
    exact hcs
  exact (sq_le_sq₀ (Finset.sum_nonneg (fun i _ => hσ i))
    (mul_nonneg (Real.sqrt_nonneg _) (vecNorm_nonneg _))).mp hsq

lemma traceNorm_mul_le_opNorm_mul_traceNorm (A B : Matrix n n ℂ) :
    traceNorm (A * B) ≤ opNorm A * traceNorm B := by
  obtain ⟨W, hW, htr⟩ := exists_unitary_trace_mul_eq_traceNorm (A * B)
  have h1 : traceNorm (A * B) = ((W * A) * B).trace.re := by
    rw [Matrix.mul_assoc, htr, Complex.ofReal_re]
  rw [h1]
  calc ((W * A) * B).trace.re ≤ opNorm (W * A) * traceNorm B :=
        trace_re_mul_le_opNorm_mul_traceNorm (W * A) B
    _ = opNorm A * traceNorm B := by rw [opNorm_unitary_mul hW]

lemma traceNorm_mul_le_traceNorm_mul_opNorm (A B : Matrix n n ℂ) :
    traceNorm (A * B) ≤ traceNorm A * opNorm B := by
  rw [← traceNorm_conjTranspose, Matrix.conjTranspose_mul]
  calc traceNorm (Bᴴ * Aᴴ) ≤ opNorm Bᴴ * traceNorm Aᴴ :=
        traceNorm_mul_le_opNorm_mul_traceNorm Bᴴ Aᴴ
    _ = traceNorm A * opNorm B := by rw [opNorm_conjTranspose, traceNorm_conjTranspose, mul_comm]

lemma traceNorm_mul_le_hsNorm_mul_hsNorm (A B : Matrix n n ℂ) :
    traceNorm (A * B) ≤ hsNorm A * hsNorm B := by
  obtain ⟨W, hW, htr⟩ := exists_unitary_trace_mul_eq_traceNorm (A * B)
  have h1 : traceNorm (A * B) = ((W * A) * B).trace.re := by
    rw [Matrix.mul_assoc, htr, Complex.ofReal_re]
  rw [h1]
  calc ((W * A) * B).trace.re ≤ ‖((W * A) * B).trace‖ := Complex.re_le_norm _
    _ ≤ hsNorm (W * A) * hsNorm B := norm_trace_mul_le_hsNorm (W * A) B
    _ = hsNorm A * hsNorm B := by rw [hsNorm_unitary_mul hW]

lemma traceNorm_le_card_mul_opNorm (A : Matrix n n ℂ) :
    traceNorm A ≤ (Fintype.card n : ℝ) * opNorm A := by
  have h1 : traceNorm A = traceNorm (A * (1 : Matrix n n ℂ)) := by rw [Matrix.mul_one]
  rw [h1]
  calc traceNorm (A * 1) ≤ opNorm A * traceNorm (1 : Matrix n n ℂ) :=
        traceNorm_mul_le_opNorm_mul_traceNorm A 1
    _ = opNorm A * (Fintype.card n : ℝ) := by
        rw [traceNorm_of_posSemidef (Matrix.PosSemidef.one (n := n) (R := ℂ))]
        simp
    _ = (Fintype.card n : ℝ) * opNorm A := mul_comm _ _

lemma traceNorm_vecMulVec (x y : n → ℂ) :
    traceNorm (vecMulVec x y) = vecNorm x * vecNorm y := by
  have h1 : traceNorm (vecMulVec x y) ≤ vecNorm x * vecNorm y := by
    have hrank : (vecMulVec x y).rank ≤ 1 := by
      have hrange : LinearMap.range (Matrix.mulVecLin (vecMulVec x y)) ≤
          Submodule.span ℂ ({x} : Set (n → ℂ)) := by
        rintro _ ⟨v, rfl⟩
        have hv : vecMulVec x y *ᵥ v = (y ⬝ᵥ v) • x := by
          ext i
          simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_; ring
        rw [Matrix.mulVecLin_apply, hv]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton x))
      calc (vecMulVec x y).rank
          = Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin (vecMulVec x y))) :=
              (Matrix.finrank_range_mulVecLin _).symm
        _ ≤ Module.finrank ℂ (Submodule.span ℂ ({x} : Set (n → ℂ))) :=
            Submodule.finrank_mono hrange
        _ ≤ 1 := finrank_span_le_card ({x} : Set (n → ℂ))
    calc traceNorm (vecMulVec x y)
        ≤ Real.sqrt ((vecMulVec x y).rank : ℝ) * hsNorm (vecMulVec x y) :=
          traceNorm_le_sqrt_rank_mul_hsNorm _
      _ ≤ Real.sqrt 1 * hsNorm (vecMulVec x y) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hrank)) (hsNorm_nonneg _)
      _ = vecNorm x * vecNorm y := by rw [Real.sqrt_one, one_mul, hsNorm_vecMulVec]
  have h2 : vecNorm x * vecNorm y ≤ traceNorm (vecMulVec x y) := by
    rw [← hsNorm_vecMulVec]
    exact hsNorm_le_traceNorm (vecMulVec x y)
  exact le_antisymm h1 h2

lemma continuous_traceNorm : Continuous (traceNorm : Matrix n n ℂ → ℝ) := by
  open scoped Matrix.Norms.L2Operator in
  refine LipschitzWith.continuous (K := (Fintype.card n : NNReal)) ?_
  refine LipschitzWith.of_dist_le_mul fun A B => ?_
  rw [Real.dist_eq, dist_eq_norm, ← opNorm_eq_l2]
  exact (abs_traceNorm_sub_traceNorm_le A B).trans (traceNorm_le_card_mul_opNorm (A - B))

lemma hsNorm_sq_le_half_traceNorm_sq_of_trace_zero {X : Matrix n n ℂ}
    (hX : X.IsHermitian) (htr : X.trace = 0) :
    hsNorm X ^ 2 ≤ traceNorm X ^ 2 / 2 := by
  let P := posPartMat X
  let Q := negPartMat X
  have hP := posPartMat_posSemidef hX
  have hQ := negPartMat_posSemidef hX
  have hsub : P - Q = X := posPartMat_sub_negPartMat hX
  have hadd : P + Q = absMat X := posPartMat_add_negPartMat hX
  have hPQ : P * Q = 0 := posPartMat_mul_negPartMat hX
  have hQP : Q * P = 0 := negPartMat_mul_posPartMat hX
  have htr_eq : P.trace.re = Q.trace.re := by
    have h1 : (P - Q).trace = 0 := hsub.symm ▸ htr
    rw [Matrix.trace_sub, sub_eq_zero] at h1
    exact congrArg Complex.re h1
  have htn : traceNorm X = 2 * P.trace.re := by
    rw [traceNorm, ← hadd, Matrix.trace_add, Complex.add_re, htr_eq]; ring
  have hXsq : hsNorm X ^ 2 = hsNorm P ^ 2 + hsNorm Q ^ 2 := by
    rw [(trace_self_sq_re_of_isHermitian hX).symm, ← hsub]
    have hmul : (P - Q) * (P - Q) = P * P + Q * Q := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPQ, hQP]; simp [sub_eq_add_neg]
    rw [hmul, Matrix.trace_add, Complex.add_re, trace_self_sq_re_of_isHermitian hP.isHermitian,
      trace_self_sq_re_of_isHermitian hQ.isHermitian]
  have hP_le : hsNorm P ≤ P.trace.re := by
    rw [← traceNorm_of_posSemidef hP]; exact hsNorm_le_traceNorm P
  have hQ_le : hsNorm Q ≤ Q.trace.re := by
    rw [← traceNorm_of_posSemidef hQ]; exact hsNorm_le_traceNorm Q
  have hPsq : hsNorm P ^ 2 ≤ P.trace.re ^ 2 :=
    (sq_le_sq₀ (hsNorm_nonneg P) (by rw [← traceNorm_of_posSemidef hP]; exact traceNorm_nonneg P)).mpr hP_le
  have hQsq : hsNorm Q ^ 2 ≤ Q.trace.re ^ 2 :=
    (sq_le_sq₀ (hsNorm_nonneg Q) (by rw [← traceNorm_of_posSemidef hQ]; exact traceNorm_nonneg Q)).mpr hQ_le
  rw [hXsq, htn]
  have hQsq' : hsNorm Q ^ 2 ≤ P.trace.re ^ 2 := by rwa [← htr_eq] at hQsq
  nlinarith

/-- Number of strictly positive eigenvalues of a Hermitian matrix `X`, counting multiplicity. -/
noncomputable def posEigCount {X : Matrix n n ℂ} (hX : X.IsHermitian) : ℕ :=
  (Finset.univ.filter (fun i => 0 < hX.eigenvalues i)).card

/-- Helper: quadratic form of a Hermitian matrix on a linear combination of two orthonormal
eigenvectors. -/
lemma hermitian_quadForm_linComb {X : Matrix n n ℂ} (hX : X.IsHermitian) {i j : n} (hij : i ≠ j)
    (α β : ℂ) :
    (star (α • (hX.eigenvectorBasis i : n → ℂ) + β • (hX.eigenvectorBasis j : n → ℂ)) ⬝ᵥ
      (X *ᵥ (α • (hX.eigenvectorBasis i : n → ℂ) + β • (hX.eigenvectorBasis j : n → ℂ)))).re =
      ‖α‖ ^ 2 * hX.eigenvalues i + ‖β‖ ^ 2 * hX.eigenvalues j := by
  let vi : n → ℂ := hX.eigenvectorBasis i
  let vj : n → ℂ := hX.eigenvectorBasis j
  have hvi_norm : star vi ⬝ᵥ vi = 1 := by
    rw [star_dotProduct_self_eq_vecNorm_sq]
    have : vecNorm vi = 1 := hX.eigenvectorBasis.orthonormal.1 i
    simp [this]
  have hvj_norm : star vj ⬝ᵥ vj = 1 := by
    rw [star_dotProduct_self_eq_vecNorm_sq]
    have : vecNorm vj = 1 := hX.eigenvectorBasis.orthonormal.1 j
    simp [this]
  have hvivj : star vi ⬝ᵥ vj = 0 := by
    simpa [vi, vj, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
      hX.eigenvectorBasis.orthonormal.2 hij
  have hvjvi : star vj ⬝ᵥ vi = 0 := by
    simpa [vi, vj, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
      hX.eigenvectorBasis.orthonormal.2 hij.symm
  have hstar_lin : star (α • vi + β • vj) = star α • star vi + star β • star vj := by
    ext r; simp
  have hXvi : X *ᵥ vi = (hX.eigenvalues i : ℂ) • vi := by
    simpa [vi, Complex.real_smul] using hX.mulVec_eigenvectorBasis i
  have hXvj : X *ᵥ vj = (hX.eigenvalues j : ℂ) • vj := by
    simpa [vj, Complex.real_smul] using hX.mulVec_eigenvectorBasis j
  have hXv : X *ᵥ (α • vi + β • vj) =
      (α * (hX.eigenvalues i : ℂ)) • vi + (β * (hX.eigenvalues j : ℂ)) • vj := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hXvi, hXvj, smul_smul, smul_smul]
  change (star (α • vi + β • vj) ⬝ᵥ (X *ᵥ (α • vi + β • vj))).re = _
  rw [hstar_lin, hXv, add_dotProduct, dotProduct_add, dotProduct_add,
    smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
    dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
    hvi_norm, hvj_norm, hvivj, hvjvi]
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  have hterm : ∀ (z : ℂ) (r : ℝ), (star z * (z * (r : ℂ))).re = ‖z‖ ^ 2 * r := by
    intro z r
    rw [← mul_assoc, Complex.star_def, Complex.conj_mul']
    norm_cast
  rw [Complex.add_re, hterm, hterm]

/-- Hyperplane negativity lemma (Courant-Fischer for rank-1 positive part):
if a Hermitian matrix `X` is negative semidefinite on the orthogonal complement of a single vector
`ψ`, then `X` has at most one strictly positive eigenvalue. -/
lemma posEigCount_le_one_of_negSemidef_on_orth {X : Matrix n n ℂ} (hX : X.IsHermitian)
    (ψ : n → ℂ) (hneg : ∀ v : n → ℂ, star ψ ⬝ᵥ v = 0 → (star v ⬝ᵥ (X *ᵥ v)).re ≤ 0) :
    posEigCount hX ≤ 1 := by
  by_contra hgt
  have h2 : 1 < (Finset.univ.filter (fun i => 0 < hX.eigenvalues i)).card := Nat.lt_of_not_le hgt
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp h2
  have hi_pos : 0 < hX.eigenvalues i := (Finset.mem_filter.mp hi).2
  have hj_pos : 0 < hX.eigenvalues j := (Finset.mem_filter.mp hj).2
  let vi : n → ℂ := hX.eigenvectorBasis i
  let vj : n → ℂ := hX.eigenvectorBasis j
  let α : ℂ := star ψ ⬝ᵥ vj
  let β : ℂ := -(star ψ ⬝ᵥ vi)
  by_cases h0 : α = 0 ∧ β = 0
  · have horth : star ψ ⬝ᵥ vi = 0 := neg_eq_zero.mp h0.2
    have hq := hermitian_quadForm_linComb hX hij 1 0
    simp only [one_smul, zero_smul, add_zero, norm_one, one_pow, one_mul, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hq
    linarith [hneg vi horth]
  · let v : n → ℂ := α • vi + β • vj
    have horth : star ψ ⬝ᵥ v = 0 := by
      simp only [v, dotProduct_add, dotProduct_smul, smul_eq_mul, α, β]
      ring
    have hq := hermitian_quadForm_linComb hX hij α β
    have hpos : 0 < (star v ⬝ᵥ (X *ᵥ v)).re := by
      rw [hq]
      rcases not_and_or.mp h0 with hα | hβ
      · have hα_pos : 0 < ‖α‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hα)
        have hβ_nn : 0 ≤ ‖β‖ ^ 2 * hX.eigenvalues j := mul_nonneg (sq_nonneg _) hj_pos.le
        nlinarith
      · have hβ_pos : 0 < ‖β‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hβ)
        have hα_nn : 0 ≤ ‖α‖ ^ 2 * hX.eigenvalues i := mul_nonneg (sq_nonneg _) hi_pos.le
        nlinarith
    linarith [hneg v horth]

/-- Trace norm of the difference of two pure-state projectors `|a><a| - |b><b|` for unit vectors. -/
lemma traceNorm_pure_sub_pure {a b : n → ℂ} (ha : vecNorm a = 1) (hb : vecNorm b = 1) :
    traceNorm (vecMulVec a (star a) - vecMulVec b (star b)) =
      2 * Real.sqrt (1 - ‖star a ⬝ᵥ b‖ ^ 2) := by
  let P : Matrix n n ℂ := vecMulVec a (star a)
  let Q : Matrix n n ℂ := vecMulVec b (star b)
  let X : Matrix n n ℂ := P - Q
  have hP_h : P.IsHermitian := by
    ext i j; simp [P, Matrix.conjTranspose_apply, vecMulVec_apply, mul_comm]
  have hQ_h : Q.IsHermitian := by
    ext i j; simp [Q, Matrix.conjTranspose_apply, vecMulVec_apply, mul_comm]
  have hX_h : X.IsHermitian := hP_h.sub hQ_h
  have hP_tr : P.trace = 1 := by
    simp only [P, Matrix.trace, Matrix.diag, vecMulVec_apply, Pi.star_apply]
    have : ∑ i, a i * star (a i) = star a ⬝ᵥ a := by
      simp [dotProduct, mul_comm]
    rw [this, star_dotProduct_self_eq_vecNorm_sq, ha]; simp
  have hQ_tr : Q.trace = 1 := by
    simp only [Q, Matrix.trace, Matrix.diag, vecMulVec_apply, Pi.star_apply]
    have : ∑ i, b i * star (b i) = star b ⬝ᵥ b := by
      simp [dotProduct, mul_comm]
    rw [this, star_dotProduct_self_eq_vecNorm_sq, hb]; simp
  have hX_tr : X.trace = 0 := by simp [X, hP_tr, hQ_tr]
  have hPQ_tr : (P * Q).trace = ((‖star a ⬝ᵥ b‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : P * Q = (star a ⬝ᵥ b) • vecMulVec a (star b) := by
      ext i j
      simp only [P, Q, Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
        Pi.star_apply, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_; ring
    rw [h1, Matrix.trace_smul, smul_eq_mul]
    have h2 : (vecMulVec a (star b)).trace = star b ⬝ᵥ a := by
      simp [Matrix.trace, Matrix.diag, vecMulVec_apply, dotProduct, mul_comm]
    have h3 : star b ⬝ᵥ a = star (star a ⬝ᵥ b) := by
      simp [dotProduct, mul_comm]
    rw [h2, h3, Complex.star_def, Complex.mul_conj']
    norm_cast
  have hPP : P * P = P := by
    ext i j
    simp only [P, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply]
    have : ∑ k, a i * star (a k) * (a k * star (a j)) = (a i * star (a j)) * (star a ⬝ᵥ a) := by
      simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_; ring
    rw [this, star_dotProduct_self_eq_vecNorm_sq, ha]; simp
  have hQQ : Q * Q = Q := by
    ext i j
    simp only [Q, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply]
    have : ∑ k, b i * star (b k) * (b k * star (b j)) = (b i * star (b j)) * (star b ⬝ᵥ b) := by
      simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_; ring
    rw [this, star_dotProduct_self_eq_vecNorm_sq, hb]; simp
  have hXsq_tr : (X * X).trace.re = 2 * (1 - ‖star a ⬝ᵥ b‖ ^ 2) := by
    have hmul : X * X = P + Q - P * Q - Q * P := by
      simp only [X, Matrix.sub_mul, Matrix.mul_sub, hPP, hQQ]; abel
    rw [hmul]
    have hQP_tr : (Q * P).trace = (P * Q).trace := Matrix.trace_mul_comm Q P
    rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, hP_tr, hQ_tr, hQP_tr, hPQ_tr]
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re]
    ring
  have hvecMulVec_quad : ∀ (u v : n → ℂ),
      (star v ⬝ᵥ (vecMulVec u (star u) *ᵥ v)).re = ‖star u ⬝ᵥ v‖ ^ 2 := by
    intro u v
    have h1 : vecMulVec u (star u) *ᵥ v = (star u ⬝ᵥ v) • u := by
      ext r
      simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_; ring
    have h2 : star v ⬝ᵥ u = star (star u ⬝ᵥ v) := by
      simp [dotProduct, mul_comm]
    rw [h1, dotProduct_smul, smul_eq_mul, h2, mul_comm, Complex.star_def, Complex.conj_mul']
    norm_cast
  have hpos_le : posEigCount hX_h ≤ 1 := by
    refine posEigCount_le_one_of_negSemidef_on_orth hX_h a fun v hv => ?_
    have hPv : P *ᵥ v = 0 := by
      ext i
      have : (P *ᵥ v) i = a i * (star a ⬝ᵥ v) := by
        simp [P, mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_assoc]
      rw [this, hv, mul_zero]; rfl
    have hQv : (star v ⬝ᵥ (Q *ᵥ v)).re = ‖star b ⬝ᵥ v‖ ^ 2 := hvecMulVec_quad b v
    simp only [X, Matrix.sub_mulVec, hPv, zero_sub, dotProduct_neg, Complex.neg_re, hQv]
    linarith [sq_nonneg ‖star b ⬝ᵥ v‖]
  let lam := hX_h.eigenvalues
  have hsum0 : ∑ i, lam i = 0 := by
    have h := congrArg Complex.re hX_h.trace_eq_sum_eigenvalues
    rw [hX_tr, Complex.zero_re, Complex.re_sum] at h
    simpa [lam] using h.symm
  have hsum2 : ∑ i, lam i ^ 2 = 2 * (1 - ‖star a ⬝ᵥ b‖ ^ 2) := by
    have hsq : X * X = cfc (fun x : ℝ => x * x) X := by
      have h1 : X * X = cfc (fun x : ℝ => x) X * cfc (fun x : ℝ => x) X := by rw [cfc_id_eq hX_h]
      rw [h1, cfc_mul_cfc hX_h]
    rw [← hXsq_tr, hsq, trace_cfc_re hX_h]
    simp [sq, lam]
  have hneg_card : (Finset.univ.filter (fun i => lam i < 0)).card ≤ 1 := by
    by_contra hgt
    have h2 : 1 < (Finset.univ.filter (fun i => lam i < 0)).card := Nat.lt_of_not_le hgt
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp h2
    have hi_neg : lam i < 0 := (Finset.mem_filter.mp hi).2
    have hj_neg : lam j < 0 := (Finset.mem_filter.mp hj).2
    let vi : n → ℂ := hX_h.eigenvectorBasis i
    let vj : n → ℂ := hX_h.eigenvectorBasis j
    let α : ℂ := star b ⬝ᵥ vj
    let β : ℂ := -(star b ⬝ᵥ vi)
    have hnonneg_of_orth : ∀ v : n → ℂ, star b ⬝ᵥ v = 0 → 0 ≤ (star v ⬝ᵥ (X *ᵥ v)).re := by
      intro v hv
      have hQv : Q *ᵥ v = 0 := by
        ext r
        have : (Q *ᵥ v) r = b r * (star b ⬝ᵥ v) := by
          simp [Q, mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_assoc]
        rw [this, hv, mul_zero]; rfl
      have hPv : (star v ⬝ᵥ (P *ᵥ v)).re = ‖star a ⬝ᵥ v‖ ^ 2 := hvecMulVec_quad a v
      simp only [X, Matrix.sub_mulVec, hQv, sub_zero, hPv]
      exact sq_nonneg _
    by_cases h0 : α = 0 ∧ β = 0
    · have horth : star b ⬝ᵥ vi = 0 := neg_eq_zero.mp h0.2
      have hq := hermitian_quadForm_linComb hX_h hij 1 0
      simp only [one_smul, zero_smul, add_zero, norm_one, one_pow, one_mul, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hq
      linarith [hnonneg_of_orth vi horth]
    · let v : n → ℂ := α • vi + β • vj
      have horth : star b ⬝ᵥ v = 0 := by
        simp only [v, dotProduct_add, dotProduct_smul, smul_eq_mul, α, β]
        ring
      have hq := hermitian_quadForm_linComb hX_h hij α β
      have hlt : (star v ⬝ᵥ (X *ᵥ v)).re < 0 := by
        rw [hq]
        rcases not_and_or.mp h0 with hα | hβ
        · have hα_pos : 0 < ‖α‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hα)
          have hβ_np : ‖β‖ ^ 2 * lam j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hj_neg.le
          nlinarith
        · have hβ_pos : 0 < ‖β‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hβ)
          have hα_np : ‖α‖ ^ 2 * lam i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hi_neg.le
          nlinarith
      linarith [hnonneg_of_orth v horth]
  let Spos := Finset.univ.filter (fun i => 0 < lam i)
  let Sneg := Finset.univ.filter (fun i => lam i < 0)
  have hsum_pos_eq : ∑ i, max (lam i) 0 = ∑ i ∈ Spos, lam i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · exact max_eq_left h.le
    · exact max_eq_right (not_lt.mp h)
  have hsum_neg_eq : ∑ i, max (-lam i) 0 = ∑ i ∈ Sneg, (-lam i) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · exact max_eq_left (by linarith)
    · exact max_eq_right (by linarith)
  have hsum_abs : traceNorm X = (∑ i ∈ Spos, lam i) + (∑ i ∈ Sneg, (-lam i)) := by
    rw [traceNorm_of_isHermitian hX_h, ← hsum_pos_eq, ← hsum_neg_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change |lam i| = max (lam i) 0 + max (-lam i) 0
    rcases le_total 0 (lam i) with h | h
    · simp [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  have hbal : ∑ i ∈ Spos, lam i = ∑ i ∈ Sneg, (-lam i) := by
    have hsplit : ∑ i, lam i = (∑ i ∈ Spos, lam i) - (∑ i ∈ Sneg, (-lam i)) := by
      rw [← hsum_pos_eq, ← hsum_neg_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases le_total 0 (lam i) with h | h
      · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    linarith
  have hsq_pos : (∑ i ∈ Spos, lam i) ^ 2 = ∑ i ∈ Spos, lam i ^ 2 := by
    have hcard := Finset.card_le_one.mp hpos_le
    by_cases hne : Spos.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hne
      have heq : Spos = {i₀} := by
        ext x; simp only [Finset.mem_singleton]
        exact ⟨fun hx => hcard x hx i₀ hi₀, fun hx => hx ▸ hi₀⟩
      simp [heq]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have hsq_neg : (∑ i ∈ Sneg, (-lam i)) ^ 2 = ∑ i ∈ Sneg, lam i ^ 2 := by
    have hcard := Finset.card_le_one.mp hneg_card
    by_cases hne : Sneg.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hne
      have heq : Sneg = {i₀} := by
        ext x; simp only [Finset.mem_singleton]
        exact ⟨fun hx => hcard x hx i₀ hi₀, fun hx => hx ▸ hi₀⟩
      simp [heq]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have hsq_split : ∑ i, lam i ^ 2 = (∑ i ∈ Spos, lam i ^ 2) + (∑ i ∈ Sneg, lam i ^ 2) := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy (lam i) 0 with h | h | h
    · simp [h, not_lt.mpr h.le]
    · simp [h]
    · simp [h, not_lt.mpr h.le]
  have htn_sq : traceNorm X ^ 2 = 4 * (1 - ‖star a ⬝ᵥ b‖ ^ 2) := by
    have : traceNorm X = 2 * ∑ i ∈ Spos, lam i := by linarith [hsum_abs, hbal]
    rw [this]
    have h2 : 2 * (∑ i ∈ Spos, lam i) ^ 2 = 2 * (1 - ‖star a ⬝ᵥ b‖ ^ 2) := by
      have h1 : (∑ i ∈ Spos, lam i) ^ 2 + (∑ i ∈ Sneg, (-lam i)) ^ 2 = 2 * (1 - ‖star a ⬝ᵥ b‖ ^ 2) := by
        rw [hsq_pos, hsq_neg, ← hsq_split, hsum2]
      rw [← hbal] at h1
      linarith
    linarith
  have hrad_nn : 0 ≤ 1 - ‖star a ⬝ᵥ b‖ ^ 2 := by
    have hcs := norm_star_dotProduct_le a b
    rw [ha, hb, mul_one] at hcs
    nlinarith [norm_nonneg (star a ⬝ᵥ b)]
  have htarget_sq : (2 * Real.sqrt (1 - ‖star a ⬝ᵥ b‖ ^ 2)) ^ 2 = 4 * (1 - ‖star a ⬝ᵥ b‖ ^ 2) := by
    rw [mul_pow, Real.sq_sqrt hrad_nn]; ring
  exact (sq_eq_sq₀ (traceNorm_nonneg X) (by positivity)).mp (htn_sq.trans htarget_sq.symm)

end SVDAndTraceNorm

end TranspositionAlpha
