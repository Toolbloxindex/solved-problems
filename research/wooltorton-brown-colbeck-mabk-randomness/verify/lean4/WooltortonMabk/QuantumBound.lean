import WooltortonMabk.Boundary
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Finite-Dimensional Quantum Strategies, Halmos Dilation, Unitary Spectral Bound, and GHZ Realizations

This module formalizes the complete operator-algebraic and quantum-mechanical layer for
even-party MABK Bell inequalities (`N ≥ 2` even):

1. Exact finite-dimensional `N`-party tensor-product Hilbert space (`TensorIdx`, `tensorProd`),
   binary POVMs (`BinaryPOVM`), density matrices (`DensityMatrix`), and quantum strategies
   (`QuantumStrategy`), together with Born probabilities, parity expectation, and MABK score.
2. Exact Halmos POVM dilation (`halmosDilation`): every finite-dimensional binary-POVM strategy
   dilates to a projective reflection strategy on doubled local Hilbert spaces preserving all
   Born probabilities, parity expectation, and MABK score.
3. Exact finite-dimensional unitary spectral theorem (`unitary_diagonalization`) over `ℂ`.
4. Exact Werner-Wolf commuting-unitary shifted operator bound (`shifted_mabk_quantum_bound`)
   and the complete quantum parity-score boundary `-F(-γ) ≤ ⟨M_N⟩ ≤ F(γ)` for all finite-dimensional
   tensor-product quantum strategies (`quantum_parity_boundary_upper`, `quantum_parity_boundary_lower`).
5. Explicit `N`-qubit equatorial-Pauli GHZ realizations (`ghzStrategy`), including exact
   upper-boundary attainability (`upperBoundaryStrategy`), exact full-region attainability via
   convex mixtures (`mixStrategy`), literal Wooltorton-Brown-Colbeck Eq. (31) strategies
   (`wbcStrategy`), and pure uniform-output GHZ realizations across `[0, m_N^*]`.
-/

open scoped BigOperators Real ComplexConjugate Matrix ComplexOrder
open Matrix

namespace WooltortonMabk

-- ============================================================================
-- Section 1: Finite-Dimensional N-Party Tensor-Product Matrices
-- ============================================================================

/-- Basis index type of the finite-dimensional tensor-product Hilbert space `⨂_k ℂ^{d_k}`. -/
abbrev TensorIdx {N : ℕ} (d : Fin N → ℕ) := ∀ k : Fin N, Fin (d k)

/-- Kronecker / tensor product of `N` local matrices on `⨂_k ℂ^{d_k}`. -/
def tensorProd {N : ℕ} {d : Fin N → ℕ}
    (B : ∀ k : Fin N, Matrix (Fin (d k)) (Fin (d k)) ℂ) :
    Matrix (TensorIdx d) (TensorIdx d) ℂ :=
  fun i j => ∏ k : Fin N, B k (i k) (j k)

lemma tensorProd_apply {N : ℕ} {d : Fin N → ℕ}
    (B : ∀ k : Fin N, Matrix (Fin (d k)) (Fin (d k)) ℂ) (i j : TensorIdx d) :
    tensorProd B i j = ∏ k : Fin N, B k (i k) (j k) := rfl

lemma tensorProd_one {N : ℕ} {d : Fin N → ℕ} :
    tensorProd (d := d) (fun _ => (1 : Matrix _ _ ℂ)) = 1 := by
  ext i j
  simp only [tensorProd_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg hij]
    have hex : ∃ k, i k ≠ j k := by
      by_contra hall; push Not at hall; exact hij (funext hall)
    obtain ⟨k, hk⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)

lemma tensorProd_mul {N : ℕ} {d : Fin N → ℕ}
    (A B : ∀ k : Fin N, Matrix (Fin (d k)) (Fin (d k)) ℂ) :
    tensorProd A * tensorProd B = tensorProd (fun k => A k * B k) := by
  ext i j
  simp only [Matrix.mul_apply, tensorProd_apply]
  trans ∑ m : TensorIdx d, ∏ k : Fin N, A k (i k) (m k) * B k (m k) (j k)
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.prod_mul_distrib]
  · exact (Fintype.prod_sum (fun k m_k => A k (i k) m_k * B k m_k (j k))).symm

lemma tensorProd_conjTranspose {N : ℕ} {d : Fin N → ℕ}
    (A : ∀ k : Fin N, Matrix (Fin (d k)) (Fin (d k)) ℂ) :
    (tensorProd A)ᴴ = tensorProd (fun k => (A k)ᴴ) := by
  ext i j
  simp only [Matrix.conjTranspose_apply, tensorProd_apply, star_prod]

lemma tensorProd_diagonal {N : ℕ} {d : Fin N → ℕ}
    (v : ∀ k : Fin N, Fin (d k) → ℂ) :
    tensorProd (fun k => Matrix.diagonal (v k)) =
      Matrix.diagonal (fun i : TensorIdx d => ∏ k : Fin N, v k (i k)) := by
  ext i j
  simp only [tensorProd_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg hij]
    have hex : ∃ k, i k ≠ j k := by
      by_contra hall; push Not at hall; exact hij (funext hall)
    obtain ⟨k, hk⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)

lemma tensorProd_isHermitian {N : ℕ} {d : Fin N → ℕ}
    {A : ∀ k : Fin N, Matrix (Fin (d k)) (Fin (d k)) ℂ}
    (hA : ∀ k, (A k).IsHermitian) :
    (tensorProd A).IsHermitian := by
  rw [Matrix.IsHermitian, tensorProd_conjTranspose]
  congr 1; funext k; exact (hA k).eq

lemma tensorProd_unitary {N : ℕ} {d : Fin N → ℕ}
    {U : ∀ k : Fin N, Matrix (Fin (d k)) (Fin (d k)) ℂ}
    (hU : ∀ k, (U k)ᴴ * U k = 1) :
    (tensorProd U)ᴴ * tensorProd U = 1 := by
  rw [tensorProd_conjTranspose, tensorProd_mul]
  simpa only [hU] using (tensorProd_one (d := d))

lemma tensorProd_posSemidef {N : ℕ} {d : Fin N → ℕ}
    {A : ∀ k : Fin N, Matrix (Fin (d k)) (Fin (d k)) ℂ}
    (hA : ∀ k, (A k).PosSemidef) :
    (tensorProd A).PosSemidef := by
  let U : ∀ k : Fin N, Matrix (Fin (d k)) (Fin (d k)) ℂ :=
    fun k => ((hA k).isHermitian.eigenvectorUnitary : Matrix _ _ ℂ)
  let ev : ∀ k : Fin N, Fin (d k) → ℝ := fun k => (hA k).isHermitian.eigenvalues
  have hspec : ∀ k, A k = U k * Matrix.diagonal (fun i => (ev k i : ℂ)) * (U k)ᴴ := by
    intro k
    have hs := (hA k).isHermitian.spectral_theorem
    simpa only [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hs
  have hEq : tensorProd A =
      tensorProd U * Matrix.diagonal (fun idx : TensorIdx d => ((∏ k : Fin N, ev k (idx k) : ℝ) : ℂ)) *
        (tensorProd U)ᴴ := by
    have hdiag : Matrix.diagonal (fun idx : TensorIdx d => ((∏ k : Fin N, ev k (idx k) : ℝ) : ℂ)) =
        tensorProd (fun k => Matrix.diagonal (fun i => (ev k i : ℂ))) := by
      rw [tensorProd_diagonal]
      congr 1; funext idx; push_cast; rfl
    rw [tensorProd_conjTranspose, hdiag, tensorProd_mul, tensorProd_mul]
    congr 1; funext k; exact hspec k
  rw [hEq]
  have hdiag_psd : (Matrix.diagonal (fun idx : TensorIdx d =>
      ((∏ k : Fin N, ev k (idx k) : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro idx
    have hnonneg : 0 ≤ ∏ k : Fin N, ev k (idx k) :=
      Finset.prod_nonneg fun k _ => (hA k).eigenvalues_nonneg (idx k)
    exact Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; exact hnonneg, by rw [Complex.ofReal_im]⟩
  exact hdiag_psd.mul_mul_conjTranspose_same (tensorProd U)

lemma paritySign_ofReal_eq_prod {N : ℕ} (a : Fin N → Bool) :
    (paritySign a : ℂ) = ∏ k : Fin N, if a k then (-1 : ℂ) else 1 := by
  unfold paritySign hammingWeight
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  push_cast; rfl

lemma tensorProd_sum_bool {N : ℕ} {d : Fin N → ℕ}
    (M : ∀ k : Fin N, Bool → Matrix (Fin (d k)) (Fin (d k)) ℂ) :
    ∑ a : Fin N → Bool, tensorProd (fun k => M k (a k)) =
      tensorProd (fun k => M k false + M k true) := by
  ext i j
  simp only [Matrix.sum_apply, tensorProd_apply, Matrix.add_apply]
  have h := (Fintype.prod_sum (fun (k : Fin N) (b : Bool) => M k b (i k) (j k))).symm
  simpa [Fintype.sum_bool, add_comm] using h

lemma tensorProd_sum_parity {N : ℕ} {d : Fin N → ℕ}
    (M : ∀ k : Fin N, Bool → Matrix (Fin (d k)) (Fin (d k)) ℂ) :
    ∑ a : Fin N → Bool, (paritySign a : ℂ) • tensorProd (fun k => M k (a k)) =
      tensorProd (fun k => M k false - M k true) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tensorProd_apply, Matrix.sub_apply]
  trans ∑ a : Fin N → Bool, ∏ k : Fin N, (if a k then (-1 : ℂ) else 1) * M k (a k) (i k) (j k)
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [paritySign_ofReal_eq_prod, Finset.prod_mul_distrib]
  · have h := (Fintype.prod_sum (fun (k : Fin N) (b : Bool) =>
      (if b then (-1 : ℂ) else 1) * M k b (i k) (j k))).symm
    rw [h]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp; ring

lemma trace_diagonal_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℂ) (M : Matrix ι ι ℂ) :
    (Matrix.diagonal d * M).trace = ∑ i : ι, d i * M i i := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]

lemma trace_posSemidef_mul_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re ∧ (A * B).trace.im = 0 := by
  let U : Matrix ι ι ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  let ev : ι → ℝ := hA.isHermitian.eigenvalues
  have hspec : A = U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
    simpa only [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal]
      using hA.isHermitian.spectral_theorem
  have htr : (A * B).trace = ∑ i : ι, (ev i : ℂ) * (Uᴴ * B * U) i i := by
    calc
      (A * B).trace
        = (U * (Matrix.diagonal (fun i => (ev i : ℂ)) * (Uᴴ * B))).trace := by
          rw [hspec]; simp only [Matrix.mul_assoc]
      _ = ((Matrix.diagonal (fun i => (ev i : ℂ)) * (Uᴴ * B)) * U).trace :=
          Matrix.trace_mul_comm _ _
      _ = (Matrix.diagonal (fun i => (ev i : ℂ)) * (Uᴴ * B * U)).trace := by
          simp only [Matrix.mul_assoc]
      _ = ∑ i : ι, (ev i : ℂ) * (Uᴴ * B * U) i i := trace_diagonal_mul_eq _ _
  have hC_psd : (Uᴴ * B * U).PosSemidef := hB.conjTranspose_mul_mul_same U
  have hdiag_nonneg : ∀ i, 0 ≤ ((Uᴴ * B * U) i i).re ∧ ((Uᴴ * B * U) i i).im = 0 := by
    intro i
    have h0 : 0 ≤ (Uᴴ * B * U) i i := hC_psd.diag_nonneg
    exact ⟨(Complex.nonneg_iff.mp h0).1, (Complex.nonneg_iff.mp h0).2.symm⟩
  rw [htr]
  constructor
  · rw [Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (hA.eigenvalues_nonneg i) (hdiag_nonneg i).1
  · rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, (hdiag_nonneg i).2, mul_zero,
      zero_mul, add_zero]

lemma trace_hermitian_mul_hermitian_im {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace.im = 0 := by
  have hconj : conj (A * B).trace = (A * B).trace := by
    have h1 : (A * B)ᴴ.trace = conj (A * B).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply, map_sum, Complex.star_def]
    rw [← h1, Matrix.conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]
  have him := congrArg Complex.im hconj
  simp only [Complex.conj_im] at him
  linarith

-- ============================================================================
-- Section 2: Binary POVMs, Density Matrices, and Quantum Strategies
-- ============================================================================

/-- A binary-outcome quantum measurement (POVM) `{E₀, E₁}` on `ℂ^m`, where outcome `false`
(`0`, eigenvalue `+1`) has effect `E₀` and outcome `true` (`1`, eigenvalue `-1`) has effect `E₁`. -/
structure BinaryPOVM (m : ℕ) where
  E0 : Matrix (Fin m) (Fin m) ℂ
  E1 : Matrix (Fin m) (Fin m) ℂ
  pos0 : E0.PosSemidef
  pos1 : E1.PosSemidef
  sum_eq_one : E0 + E1 = 1

namespace BinaryPOVM

/-- POVM effect associated with Boolean outcome `b` (`false ↦ E₀`, `true ↦ E₁`). -/
def effect {m : ℕ} (P : BinaryPOVM m) (b : Bool) : Matrix (Fin m) (Fin m) ℂ :=
  if b then P.E1 else P.E0

/-- Hermitian observable `A = E₀ - E₁` with spectrum in `[-1, 1]`. -/
def obs {m : ℕ} (P : BinaryPOVM m) : Matrix (Fin m) (Fin m) ℂ := P.E0 - P.E1

lemma effect_posSemidef {m : ℕ} (P : BinaryPOVM m) (b : Bool) : (P.effect b).PosSemidef := by
  cases b <;> simp [effect, P.pos0, P.pos1]

lemma obs_isHermitian {m : ℕ} (P : BinaryPOVM m) : P.obs.IsHermitian :=
  P.pos0.isHermitian.sub P.pos1.isHermitian

lemma one_add_obs {m : ℕ} (P : BinaryPOVM m) : 1 + P.obs = (2 : ℂ) • P.E0 := by
  unfold obs; rw [← P.sum_eq_one, two_smul]; abel

lemma one_sub_obs {m : ℕ} (P : BinaryPOVM m) : 1 - P.obs = (2 : ℂ) • P.E1 := by
  unfold obs; rw [← P.sum_eq_one, two_smul]; abel

lemma obs_eigenvalues_mem_Icc {m : ℕ} (P : BinaryPOVM m) (i : Fin m) :
    -1 ≤ P.obs_isHermitian.eigenvalues i ∧ P.obs_isHermitian.eigenvalues i ≤ 1 := by
  let v : Fin m → ℂ := ⇑(P.obs_isHermitian.eigenvectorBasis i)
  have hv_eig : P.obs *ᵥ v = (P.obs_isHermitian.eigenvalues i : ℂ) • v := by
    simpa [v, RCLike.real_smul_eq_coe_smul] using P.obs_isHermitian.mulVec_eigenvectorBasis i
  have hv_norm : star v ⬝ᵥ v = 1 := by
    have h1 := P.obs_isHermitian.eigenvectorBasis.orthonormal.1 i
    have h2 : (star v ⬝ᵥ v) = inner ℂ (P.obs_isHermitian.eigenvectorBasis i)
        (P.obs_isHermitian.eigenvectorBasis i) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [h2, inner_self_eq_norm_sq_to_K, h1]; simp
  have hpsd_add : (1 + P.obs).PosSemidef := by
    rw [P.one_add_obs]
    exact P.pos0.smul (show (0 : ℂ) ≤ 2 by norm_num)
  have hpsd_sub : (1 - P.obs).PosSemidef := by
    rw [P.one_sub_obs]
    exact P.pos1.smul (show (0 : ℂ) ≤ 2 by norm_num)
  have h1 := hpsd_add.re_dotProduct_nonneg v
  have h2 := hpsd_sub.re_dotProduct_nonneg v
  rw [Matrix.add_mulVec, Matrix.one_mulVec, hv_eig, dotProduct_add, dotProduct_smul, hv_norm,
    smul_eq_mul, mul_one] at h1
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv_eig, dotProduct_sub, dotProduct_smul, hv_norm,
    smul_eq_mul, mul_one] at h2
  simp only [RCLike.re_to_complex, Complex.add_re, Complex.sub_re, Complex.one_re,
    Complex.ofReal_re] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- Construct a projective binary POVM from any Hermitian reflection `A` (`Aᴴ = A`, `A * A = 1`). -/
noncomputable def ofReflection {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (hHerm : A.IsHermitian) (hSq : A * A = 1) : BinaryPOVM m where
  E0 := (1 / 2 : ℂ) • (1 + A)
  E1 := (1 / 2 : ℂ) • (1 - A)
  pos0 := by
    have hEq : (1 / 2 : ℂ) • (1 + A) = ((1 / 2 : ℂ) • (1 + A))ᴴ * ((1 / 2 : ℂ) • (1 + A)) := by
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one, hHerm.eq,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_add, add_mul, add_mul, one_mul, mul_one,
        hSq]
      have hstar : star (1 / 2 : ℂ) * (1 / 2 : ℂ) = 1 / 4 := by norm_num
      rw [hstar]
      ext i j; simp; ring
    rw [hEq]; exact Matrix.posSemidef_conjTranspose_mul_self _
  pos1 := by
    have hEq : (1 / 2 : ℂ) • (1 - A) = ((1 / 2 : ℂ) • (1 - A))ᴴ * ((1 / 2 : ℂ) • (1 - A)) := by
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hHerm.eq,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_sub, sub_mul, sub_mul, one_mul, mul_one,
        hSq]
      have hstar : star (1 / 2 : ℂ) * (1 / 2 : ℂ) = 1 / 4 := by norm_num
      rw [hstar]
      ext i j; simp; ring
    rw [hEq]; exact Matrix.posSemidef_conjTranspose_mul_self _
  sum_eq_one := by
    ext i j; simp; ring

lemma ofReflection_obs {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (hHerm : A.IsHermitian) (hSq : A * A = 1) :
    (ofReflection A hHerm hSq).obs = A := by
  ext i j; simp [ofReflection, obs]; ring

end BinaryPOVM

/-- A finite-dimensional quantum state (density matrix `ρ ≥ 0`, `Tr ρ = 1`). -/
structure DensityMatrix (ι : Type*) [Fintype ι] [DecidableEq ι] where
  mat : Matrix ι ι ℂ
  pos : mat.PosSemidef
  trace_eq_one : mat.trace = 1

/-- Real MABK coefficient `c_x = S⁻¹ cos(β - π |x| / 2)` for input string `x ∈ {0, 1}^N`. -/
noncomputable def mabkCoeff (N : ℕ) (x : Fin N → Bool) : ℝ :=
  (mabkS N)⁻¹ * Real.cos (mabkBeta N - Real.pi * (hammingWeight x : ℝ) / 2)

/-- A general finite-dimensional `N`-party tensor-product quantum strategy with arbitrary
local Hilbert-space dimensions `d_k ≥ 1`, arbitrary local binary POVMs, and arbitrary
multipartite mixed state `ρ`. -/
structure QuantumStrategy (N : ℕ) where
  dim : Fin N → ℕ
  dim_pos : ∀ k : Fin N, 0 < dim k
  povm : ∀ k : Fin N, Bool → BinaryPOVM (dim k)
  state : DensityMatrix (TensorIdx dim)

namespace QuantumStrategy

/-- Local observable `A_{x}^{(k)} = E_{0|x}^{(k)} - E_{1|x}^{(k)}`. -/
def obsOp {N : ℕ} (S : QuantumStrategy N) (k : Fin N) (x : Bool) :
    Matrix (Fin (S.dim k)) (Fin (S.dim k)) ℂ :=
  (S.povm k x).obs

/-- Full `N`-party correlator operator `⨂_k A_{x_k}^{(k)}`. -/
def correlatorOp {N : ℕ} (S : QuantumStrategy N) (x : Fin N → Bool) :
    Matrix (TensorIdx S.dim) (TensorIdx S.dim) ℂ :=
  tensorProd (fun k => S.obsOp k (x k))

/-- All-zero parity operator `A_0 = ⨂_k A_0^{(k)}`. -/
def parityOp {N : ℕ} (S : QuantumStrategy N) :
    Matrix (TensorIdx S.dim) (TensorIdx S.dim) ℂ :=
  S.correlatorOp (fun _ => false)

/-- Full `N`-party MABK Bell operator `M_N = ∑_x c_x ⨂_k A_{x_k}^{(k)}`. -/
noncomputable def mabkOp {N : ℕ} (S : QuantumStrategy N) :
    Matrix (TensorIdx S.dim) (TensorIdx S.dim) ℂ :=
  ∑ x : Fin N → Bool, (mabkCoeff N x : ℂ) • S.correlatorOp x

/-- Born-rule joint outcome probability `p(a | x) = Re Tr(ρ ⨂_k E_{a_k | x_k}^{(k)})`. -/
noncomputable def prob {N : ℕ} (S : QuantumStrategy N)
    (x a : Fin N → Bool) : ℝ :=
  (S.state.mat * tensorProd (fun k => (S.povm k (x k)).effect (a k))).trace.re

/-- Parity expectation value `γ = ⟨A_0⟩ = Re Tr(ρ A_0)`. -/
noncomputable def parityExp {N : ℕ} (S : QuantumStrategy N) : ℝ :=
  (S.state.mat * S.parityOp).trace.re

/-- MABK Bell score `s = ⟨M_N⟩ = Re Tr(ρ M_N)`. -/
noncomputable def mabkScore {N : ℕ} (S : QuantumStrategy N) : ℝ :=
  (S.state.mat * S.mabkOp).trace.re

/-- Predicate stating that all local observables are projective reflections (`A^2 = 1`). -/
def IsProjective {N : ℕ} (S : QuantumStrategy N) : Prop :=
  ∀ k : Fin N, ∀ x : Bool, S.obsOp k x * S.obsOp k x = 1

lemma correlatorOp_isHermitian {N : ℕ} (S : QuantumStrategy N) (x : Fin N → Bool) :
    (S.correlatorOp x).IsHermitian :=
  tensorProd_isHermitian (fun k => (S.povm k (x k)).obs_isHermitian)

lemma parityOp_isHermitian {N : ℕ} (S : QuantumStrategy N) : S.parityOp.IsHermitian :=
  S.correlatorOp_isHermitian _

lemma mabkOp_isHermitian {N : ℕ} (S : QuantumStrategy N) : S.mabkOp.IsHermitian := by
  unfold mabkOp
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    (S.correlatorOp_isHermitian x).eq]

lemma prob_nonneg {N : ℕ} (S : QuantumStrategy N) (x a : Fin N → Bool) :
    0 ≤ S.prob x a := by
  unfold prob
  exact (trace_posSemidef_mul_posSemidef S.state.pos
    (tensorProd_posSemidef fun k => (S.povm k (x k)).effect_posSemidef (a k))).1

lemma prob_trace_im {N : ℕ} (S : QuantumStrategy N) (x a : Fin N → Bool) :
    (S.state.mat * tensorProd (fun k => (S.povm k (x k)).effect (a k))).trace.im = 0 :=
  (trace_posSemidef_mul_posSemidef S.state.pos
    (tensorProd_posSemidef fun k => (S.povm k (x k)).effect_posSemidef (a k))).2

lemma sum_prob {N : ℕ} (S : QuantumStrategy N) (x : Fin N → Bool) :
    ∑ a : Fin N → Bool, S.prob x a = 1 := by
  unfold prob
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, tensorProd_sum_bool]
  have h1 : tensorProd (fun k => (S.povm k (x k)).effect false + (S.povm k (x k)).effect true) = 1 := by
    have hEq : (fun k => (S.povm k (x k)).effect false + (S.povm k (x k)).effect true) =
        fun _ => (1 : Matrix _ _ ℂ) :=
      funext fun k => (S.povm k (x k)).sum_eq_one
    rw [hEq, tensorProd_one]
  rw [h1, mul_one, S.state.trace_eq_one, Complex.one_re]

lemma parityExp_eq_sum_prob {N : ℕ} (S : QuantumStrategy N) :
    S.parityExp = ∑ a : Fin N → Bool, paritySign a * S.prob (fun _ => false) a := by
  unfold parityExp parityOp correlatorOp obsOp prob
  have hobs : (fun k => (S.povm k false).obs) =
      fun k => (S.povm k false).effect false - (S.povm k false).effect true := by
    ext k i j; simp [BinaryPOVM.obs, BinaryPOVM.effect]
  rw [hobs, ← tensorProd_sum_parity, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

lemma abs_parityExp_le_one {N : ℕ} (S : QuantumStrategy N) : |S.parityExp| ≤ 1 := by
  rw [S.parityExp_eq_sum_prob]
  calc
    |∑ a : Fin N → Bool, paritySign a * S.prob (fun _ => false) a|
      ≤ ∑ a : Fin N → Bool, |paritySign a * S.prob (fun _ => false) a| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : Fin N → Bool, S.prob (fun _ => false) a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [abs_mul, abs_of_nonneg (S.prob_nonneg _ _)]
        have hps : |paritySign a| = 1 := by
          unfold paritySign; rw [abs_pow, abs_neg, abs_one, one_pow]
        rw [hps, one_mul]
    _ = 1 := S.sum_prob _

lemma mabkScore_sub_z_parityExp_eq {N : ℕ} (S : QuantumStrategy N) (z : ℝ) :
    ((S.mabkScore - z * S.parityExp : ℝ) : ℂ) =
      (S.state.mat * (S.mabkOp - (z : ℂ) • S.parityOp)).trace := by
  have himM : (S.state.mat * S.mabkOp).trace.im = 0 :=
    trace_hermitian_mul_hermitian_im S.state.pos.isHermitian S.mabkOp_isHermitian
  have himP : (S.state.mat * S.parityOp).trace.im = 0 :=
    trace_hermitian_mul_hermitian_im S.state.pos.isHermitian S.parityOp_isHermitian
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  apply Complex.ext
  · simp [mabkScore, parityExp, himP]
  · simp [himM, himP]

end QuantumStrategy

-- ============================================================================
-- Section 3: Halmos POVM Dilation to Projective Reflections
-- ============================================================================

/-- Canonical bijection `Fin (2 * m) ≃ Fin m ⊕ Fin m` for `2 × 2` block dilation. -/
def finTwoMulEquiv (m : ℕ) : Fin (2 * m) ≃ Fin m ⊕ Fin m where
  toFun i := if h : i.val < m then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - m, by omega⟩
  invFun s := match s with
    | Sum.inl i => ⟨i.val, by omega⟩
    | Sum.inr j => ⟨m + j.val, by omega⟩
  left_inv i := by
    dsimp only
    split_ifs with h
    · ext; rfl
    · ext; dsimp only; omega
  right_inv s := by
    cases s with
    | inl i => simp [i.isLt]
    | inr j =>
      have h : ¬(m + j.val < m) := by omega
      simp [h]

lemma finTwoMulEquiv_inl {m : ℕ} (i : Fin m) :
    finTwoMulEquiv m ⟨i.val, by omega⟩ = Sum.inl i := by
  simp [finTwoMulEquiv, i.isLt]

namespace BinaryPOVM

/-- Complementary Hermitian contraction `C = √(1 - A²)` commuting with `A = P.obs`. -/
noncomputable def halmosComplement {m : ℕ} (P : BinaryPOVM m) : Matrix (Fin m) (Fin m) ℂ :=
  let U : Matrix (Fin m) (Fin m) ℂ := (P.obs_isHermitian.eigenvectorUnitary : Matrix _ _ ℂ)
  let ev : Fin m → ℝ := P.obs_isHermitian.eigenvalues
  U * Matrix.diagonal (fun i => (Real.sqrt (1 - (ev i) ^ 2) : ℂ)) * Uᴴ

lemma halmosComplement_isHermitian {m : ℕ} (P : BinaryPOVM m) :
    P.halmosComplement.IsHermitian := by
  unfold halmosComplement
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2; ext i j
  simp [Matrix.diagonal_apply]

lemma obs_mul_halmosComplement {m : ℕ} (P : BinaryPOVM m) :
    P.obs * P.halmosComplement = P.halmosComplement * P.obs := by
  let U : Matrix (Fin m) (Fin m) ℂ := (P.obs_isHermitian.eigenvectorUnitary : Matrix _ _ ℂ)
  let ev : Fin m → ℝ := P.obs_isHermitian.eigenvalues
  have hU_mul : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp P.obs_isHermitian.eigenvectorUnitary.2
  have hspec : P.obs = U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
    simpa only [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal]
      using P.obs_isHermitian.spectral_theorem
  change P.obs * (U * Matrix.diagonal (fun i => (Real.sqrt (1 - (ev i) ^ 2) : ℂ)) * Uᴴ) =
    (U * Matrix.diagonal (fun i => (Real.sqrt (1 - (ev i) ^ 2) : ℂ)) * Uᴴ) * P.obs
  rw [hspec]
  calc
    U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ *
        (U * Matrix.diagonal (fun i => (Real.sqrt (1 - (ev i) ^ 2) : ℂ)) * Uᴴ)
      = U * (Matrix.diagonal (fun i => (ev i : ℂ)) * (Uᴴ * U) *
          Matrix.diagonal (fun i => (Real.sqrt (1 - (ev i) ^ 2) : ℂ))) * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i => (ev i : ℂ)) *
          Matrix.diagonal (fun i => (Real.sqrt (1 - (ev i) ^ 2) : ℂ))) * Uᴴ := by
        rw [hU_mul, mul_one]
    _ = U * (Matrix.diagonal (fun i => (Real.sqrt (1 - (ev i) ^ 2) : ℂ)) *
          Matrix.diagonal (fun i => (ev i : ℂ))) * Uᴴ := by
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 2; congr 1; funext i; ring
    _ = U * (Matrix.diagonal (fun i => (Real.sqrt (1 - (ev i) ^ 2) : ℂ)) * (Uᴴ * U) *
          Matrix.diagonal (fun i => (ev i : ℂ))) * Uᴴ := by
        rw [hU_mul, mul_one]
    _ = U * Matrix.diagonal (fun i => (Real.sqrt (1 - (ev i) ^ 2) : ℂ)) * Uᴴ *
          (U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ) := by
        simp only [Matrix.mul_assoc]

lemma obs_sq_add_halmosComplement_sq {m : ℕ} (P : BinaryPOVM m) :
    P.obs * P.obs + P.halmosComplement * P.halmosComplement = 1 := by
  let U : Matrix (Fin m) (Fin m) ℂ := (P.obs_isHermitian.eigenvectorUnitary : Matrix _ _ ℂ)
  let ev : Fin m → ℝ := P.obs_isHermitian.eigenvalues
  have hU_mul : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp P.obs_isHermitian.eigenvectorUnitary.2
  have hU_mul' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp P.obs_isHermitian.eigenvectorUnitary.2
  have hspec : P.obs = U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
    simpa only [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal]
      using P.obs_isHermitian.spectral_theorem
  have h1 : P.obs * P.obs = U * Matrix.diagonal (fun i => ((ev i) ^ 2 : ℂ)) * Uᴴ := by
    rw [hspec]
    calc
      U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ *
          (U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal (fun i => (ev i : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => (ev i : ℂ))) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => ((ev i) ^ 2 : ℂ)) * Uᴴ := by
          rw [hU_mul, mul_one, Matrix.diagonal_mul_diagonal]
          congr 2; congr 1; funext i; ring
  have h2 : P.halmosComplement * P.halmosComplement =
      U * Matrix.diagonal (fun i => ((1 - (ev i) ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    unfold halmosComplement
    calc
      U * Matrix.diagonal (fun i => (Real.sqrt (1 - (ev i) ^ 2) : ℂ)) * Uᴴ *
          (U * Matrix.diagonal (fun i => (Real.sqrt (1 - (ev i) ^ 2) : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal (fun i => (Real.sqrt (1 - (ev i) ^ 2) : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => (Real.sqrt (1 - (ev i) ^ 2) : ℂ))) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => ((1 - (ev i) ^ 2 : ℝ) : ℂ)) * Uᴴ := by
          rw [hU_mul, mul_one, Matrix.diagonal_mul_diagonal]
          congr 2; congr 1; funext i
          have hmem := P.obs_eigenvalues_mem_Icc i
          have hnn : 0 ≤ 1 - (ev i) ^ 2 := by nlinarith
          have hsq : Real.sqrt (1 - (ev i) ^ 2) * Real.sqrt (1 - (ev i) ^ 2) = 1 - (ev i) ^ 2 :=
            Real.mul_self_sqrt hnn
          exact_mod_cast hsq
  rw [h1, h2, ← Matrix.add_mul, ← Matrix.mul_add]
  have hdiag1 : Matrix.diagonal (fun i => ((ev i) ^ 2 : ℂ)) +
      Matrix.diagonal (fun i => ((1 - (ev i) ^ 2 : ℝ) : ℂ)) = 1 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> push_cast <;> ring
  rw [hdiag1, mul_one, hU_mul']

/-- Halmos reflection `[[A, C], [C, -A]]` on `ℂ^{2m}` dilating `P.obs`. -/
noncomputable def halmosRefl {m : ℕ} (P : BinaryPOVM m) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
  (Matrix.fromBlocks P.obs P.halmosComplement P.halmosComplement (-P.obs)).submatrix
    (finTwoMulEquiv m) (finTwoMulEquiv m)

lemma halmosRefl_isHermitian {m : ℕ} (P : BinaryPOVM m) : P.halmosRefl.IsHermitian := by
  unfold halmosRefl
  rw [Matrix.IsHermitian, Matrix.conjTranspose_submatrix, Matrix.fromBlocks_conjTranspose,
    P.obs_isHermitian.eq, P.halmosComplement_isHermitian.eq, Matrix.conjTranspose_neg,
    P.obs_isHermitian.eq]

lemma halmosRefl_sq {m : ℕ} (P : BinaryPOVM m) : P.halmosRefl * P.halmosRefl = 1 := by
  unfold halmosRefl
  have hsubmul : ∀ A B : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ,
      A.submatrix (finTwoMulEquiv m) (finTwoMulEquiv m) *
        B.submatrix (finTwoMulEquiv m) (finTwoMulEquiv m) =
      (A * B).submatrix (finTwoMulEquiv m) (finTwoMulEquiv m) := by
    intro A B; ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp (finTwoMulEquiv m)
      (fun x => A (finTwoMulEquiv m i) x * B x (finTwoMulEquiv m j))
  rw [hsubmul, Matrix.fromBlocks_multiply]
  have h11 : P.obs * P.obs + P.halmosComplement * P.halmosComplement = 1 :=
    P.obs_sq_add_halmosComplement_sq
  have h12 : P.obs * P.halmosComplement + P.halmosComplement * -P.obs = 0 := by
    rw [Matrix.mul_neg, P.obs_mul_halmosComplement, add_neg_cancel]
  have h21 : P.halmosComplement * P.obs + -P.obs * P.halmosComplement = 0 := by
    rw [Matrix.neg_mul, P.obs_mul_halmosComplement, add_neg_cancel]
  have h22 : P.halmosComplement * P.halmosComplement + -P.obs * -P.obs = 1 := by
    rw [neg_mul_neg, add_comm, h11]
  rw [h11, h12, h21, h22, Matrix.fromBlocks_one]
  exact Matrix.submatrix_one_equiv (finTwoMulEquiv m)

/-- Dilated projective binary POVM on `ℂ^{2m}`. -/
noncomputable def halmosPOVM {m : ℕ} (P : BinaryPOVM m) : BinaryPOVM (2 * m) :=
  ofReflection P.halmosRefl P.halmosRefl_isHermitian P.halmosRefl_sq

lemma halmosPOVM_obs {m : ℕ} (P : BinaryPOVM m) : P.halmosPOVM.obs = P.halmosRefl :=
  ofReflection_obs P.halmosRefl P.halmosRefl_isHermitian P.halmosRefl_sq

lemma halmosRefl_topLeft {m : ℕ} (P : BinaryPOVM m) (i j : Fin m) :
    P.halmosRefl ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = P.obs i j := by
  simp [halmosRefl, finTwoMulEquiv_inl]

lemma halmosPOVM_effect_topLeft {m : ℕ} (P : BinaryPOVM m) (b : Bool) (i j : Fin m) :
    P.halmosPOVM.effect b ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = P.effect b i j := by
  have h1 := P.one_add_obs
  have h2 := P.one_sub_obs
  cases b
  · have hE0 : P.E0 = (1 / 2 : ℂ) • (1 + P.obs) := by
      rw [h1, smul_smul]; norm_num
    simp only [effect, Bool.false_eq_true, ↓reduceIte, halmosPOVM, ofReflection,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, halmosRefl_topLeft,
      smul_eq_mul, hE0, Fin.ext_iff]
  · have hE1 : P.E1 = (1 / 2 : ℂ) • (1 - P.obs) := by
      rw [h2, smul_smul]; norm_num
    simp only [effect, ↓reduceIte, halmosPOVM, ofReflection,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, halmosRefl_topLeft,
      smul_eq_mul, hE1, Fin.ext_iff]

end BinaryPOVM

/-- Isometric embedding matrix `J` associated with an injective map `f : ι₁ → ι₂`. -/
def isometryMat {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (f : ι₁ → ι₂) : Matrix ι₂ ι₁ ℂ :=
  fun i₂ i₁ => if i₂ = f i₁ then 1 else 0

lemma isometryMat_conjTranspose_mul_self {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] {f : ι₁ → ι₂} (hf : Function.Injective f) :
    (isometryMat f)ᴴ * isometryMat f = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, isometryMat, Matrix.one_apply]
  rw [Finset.sum_eq_single (f i)]
  · by_cases hij : i = j
    · subst hij; simp
    · have hne : f i ≠ f j := fun h => hij (hf h)
      simp [hij, hne]
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ (f i)) h

lemma isometryMat_conjTranspose_mul_mul {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (f : ι₁ → ι₂) (M : Matrix ι₂ ι₂ ℂ) :
    (isometryMat f)ᴴ * M * isometryMat f = M.submatrix f f := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, isometryMat, Matrix.submatrix_apply]
  rw [Finset.sum_eq_single (f j)]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (f i)]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ (f i)) h
  · intro y _ hy; simp [hy]
  · intro h; exact absurd (Finset.mem_univ (f j)) h

lemma trace_isometry_lift {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (f : ι₁ → ι₂)
    (ρ : Matrix ι₁ ι₁ ℂ) (M : Matrix ι₂ ι₂ ℂ) :
    (isometryMat f * ρ * (isometryMat f)ᴴ * M).trace = (ρ * M.submatrix f f).trace := by
  calc
    (isometryMat f * ρ * (isometryMat f)ᴴ * M).trace
      = (isometryMat f * (ρ * ((isometryMat f)ᴴ * M))).trace := by simp only [Matrix.mul_assoc]
    _ = ((ρ * ((isometryMat f)ᴴ * M)) * isometryMat f).trace := Matrix.trace_mul_comm _ _
    _ = (ρ * ((isometryMat f)ᴴ * M * isometryMat f)).trace := by simp only [Matrix.mul_assoc]
    _ = (ρ * M.submatrix f f).trace := by rw [isometryMat_conjTranspose_mul_mul]

/-- Embedding `TensorIdx d → TensorIdx (fun k => 2 * d k)` into the top-left block on each party. -/
def halmosLiftIdx {N : ℕ} {d : Fin N → ℕ} (i : TensorIdx d) :
    TensorIdx (fun k => 2 * d k) :=
  fun k => ⟨(i k).val, by have := (i k).isLt; dsimp only; omega⟩

lemma halmosLiftIdx_injective {N : ℕ} {d : Fin N → ℕ} :
    Function.Injective (halmosLiftIdx (d := d)) := by
  intro i j hij
  ext k
  have hk := congrArg Fin.val (congrFun hij k)
  exact hk

/-- Full `N`-party Halmos dilation of an arbitrary finite-dimensional binary-POVM strategy
to a projective reflection strategy on doubled local spaces. -/
noncomputable def QuantumStrategy.halmosDilation {N : ℕ} (S : QuantumStrategy N) :
    QuantumStrategy N where
  dim := fun k => 2 * S.dim k
  dim_pos := fun k => by have := S.dim_pos k; omega
  povm := fun k x => (S.povm k x).halmosPOVM
  state :=
    { mat := isometryMat (halmosLiftIdx (d := S.dim)) * S.state.mat *
        (isometryMat (halmosLiftIdx (d := S.dim)))ᴴ
      pos := S.state.pos.mul_mul_conjTranspose_same _
      trace_eq_one := by
        rw [Matrix.trace_mul_cycle, isometryMat_conjTranspose_mul_self halmosLiftIdx_injective,
          one_mul, S.state.trace_eq_one] }

lemma QuantumStrategy.halmosDilation_isProjective {N : ℕ} (S : QuantumStrategy N) :
    S.halmosDilation.IsProjective := by
  intro k x
  change (S.povm k x).halmosPOVM.obs * (S.povm k x).halmosPOVM.obs = 1
  rw [BinaryPOVM.halmosPOVM_obs]
  exact (S.povm k x).halmosRefl_sq

lemma QuantumStrategy.halmosDilation_prob {N : ℕ} (S : QuantumStrategy N)
    (x a : Fin N → Bool) :
    S.halmosDilation.prob x a = S.prob x a := by
  unfold prob halmosDilation
  dsimp only
  rw [trace_isometry_lift]
  congr 3
  ext i j
  simp only [Matrix.submatrix_apply, tensorProd_apply, halmosLiftIdx]
  refine Finset.prod_congr rfl fun k _ => ?_
  exact (S.povm k (x k)).halmosPOVM_effect_topLeft (a k) (i k) (j k)

lemma QuantumStrategy.halmosDilation_parityExp {N : ℕ} (S : QuantumStrategy N) :
    S.halmosDilation.parityExp = S.parityExp := by
  rw [parityExp_eq_sum_prob, parityExp_eq_sum_prob]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [S.halmosDilation_prob]

lemma QuantumStrategy.halmosDilation_mabkScore {N : ℕ} (S : QuantumStrategy N) :
    S.halmosDilation.mabkScore = S.mabkScore := by
  unfold mabkScore halmosDilation
  dsimp only
  rw [trace_isometry_lift]
  congr 3
  ext i j
  simp only [Matrix.submatrix_apply, mabkOp, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    correlatorOp, obsOp, tensorProd_apply, halmosLiftIdx]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [BinaryPOVM.halmosPOVM_obs]
  exact (S.povm k (x k)).halmosRefl_topLeft (i k) (j k)

-- ============================================================================
-- Section 4: Finite-Dimensional Unitary Spectral Theorem
-- ============================================================================

/-- Spectral diagonalization of any finite-dimensional unitary matrix `U ∈ U(m)`:
`U = W * diagonal w * Wᴴ` for a unitary matrix `W` and unit-modulus eigenvalues `‖w i‖ = 1`. -/
theorem unitary_diagonalization {m : ℕ} (U : Matrix (Fin m) (Fin m) ℂ) (hU : Uᴴ * U = 1) :
    ∃ (W : Matrix.unitaryGroup (Fin m) ℂ) (w : Fin m → ℂ),
      (∀ i, ‖w i‖ = 1) ∧
      U = (W : Matrix (Fin m) (Fin m) ℂ) * Matrix.diagonal w *
        (W : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
  let E := EuclideanSpace ℂ (Fin m)
  let T : E →ₗ[ℂ] E := Matrix.toEuclideanLin U
  have hinner : ∀ x y : E, inner ℂ (T x) (T y) = inner ℂ x y := by
    intro x y
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    change dotProduct (U *ᵥ y.ofLp) (star (U *ᵥ x.ofLp)) = dotProduct y.ofLp (star x.ofLp)
    rw [dotProduct_comm, dotProduct_comm y.ofLp, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, hU, Matrix.vecMul_one]
  have hnorm_map : ∀ x : E, ‖T x‖ = ‖x‖ := by
    intro x
    have h := congrArg Complex.re (hinner x x)
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re] at h
    nlinarith [norm_nonneg (T x), norm_nonneg x]
  have heig_norm : ∀ {μ : ℂ} {v : E}, v ∈ Module.End.eigenspace T μ → v ≠ 0 → ‖μ‖ = 1 := by
    intro μ v hv hv0
    rw [Module.End.mem_eigenspace_iff] at hv
    have h1 := hnorm_map v
    rw [hv, norm_smul] at h1
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    nlinarith
  have heig_conj_mul : ∀ {μ : ℂ}, ‖μ‖ = 1 → conj μ * μ = 1 := by
    intro μ hμ
    have hns : Complex.normSq μ = 1 := by rw [Complex.normSq_eq_norm_sq, hμ]; norm_num
    rw [mul_comm, Complex.mul_conj, hns]; simp
  have hinv_orth : ∀ μ : ℂ, ∀ v ∈ (Module.End.eigenspace T μ)ᗮ,
      T v ∈ (Module.End.eigenspace T μ)ᗮ := by
    intro μ v hv w hw
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hμ1 : ‖μ‖ = 1 := heig_norm hw hw0
      have hμ_ne : conj μ ≠ 0 := by
        intro h0
        have h := congrArg norm h0
        rw [Complex.norm_conj, hμ1, norm_zero] at h
        norm_num at h
      have hTw : T w = μ • w := Module.End.mem_eigenspace_iff.mp hw
      have h0 : inner ℂ (T w) (T v) = 0 := by rw [hinner, hv w hw]
      rw [hTw, inner_smul_left] at h0
      exact (mul_eq_zero.mp h0).resolve_left hμ_ne
  have hortho : OrthogonalFamily ℂ (fun μ : ℂ => Module.End.eigenspace T μ)
      (fun μ => (Module.End.eigenspace T μ).subtypeₗᵢ) := by
    rintro μ ν hμν ⟨v, hv⟩ ⟨w, hw⟩
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hμ1 : ‖μ‖ = 1 := heig_norm hv hv0
      have hcm : conj μ * μ = 1 := heig_conj_mul hμ1
      have hTv : T v = μ • v := Module.End.mem_eigenspace_iff.mp hv
      have hTw : T w = ν • w := Module.End.mem_eigenspace_iff.mp hw
      have hEq : inner ℂ v w = (conj μ * ν) * inner ℂ v w := by
        calc
          inner ℂ v w = inner ℂ (T v) (T w) := (hinner v w).symm
          _ = inner ℂ (μ • v) (ν • w) := by rw [hTv, hTw]
          _ = (conj μ * ν) * inner ℂ v w := by
              rw [inner_smul_left, inner_smul_right]; ring
      have hne : (1 : ℂ) - conj μ * ν ≠ 0 := by
        intro h0
        have h1 : conj μ * ν = conj μ * μ := by rw [hcm]; linear_combination -h0
        have hμ_ne : conj μ ≠ 0 := by
          intro hc; rw [hc, zero_mul] at hcm; norm_num at hcm
        exact hμν (mul_left_cancel₀ hμ_ne h1).symm
      have hmul0 : ((1 : ℂ) - conj μ * ν) * inner ℂ v w = 0 := by linear_combination hEq
      exact (mul_eq_zero.mp hmul0).resolve_left hne
  have hortho' : OrthogonalFamily ℂ (fun μ : Module.End.Eigenvalues T => Module.End.eigenspace T μ)
      (fun μ => (Module.End.eigenspace T μ).subtypeₗᵢ) :=
    hortho.comp Subtype.coe_injective
  have hinv_top : ∀ ⦃v : E⦄, v ∈ (⨆ μ, Module.End.eigenspace T μ)ᗮ →
      T v ∈ (⨆ μ, Module.End.eigenspace T μ)ᗮ := by
    intro v hv
    rw [← Submodule.iInf_orthogonal] at hv ⊢
    exact T.iInf_invariant hinv_orth v hv
  have hbot : (⨆ μ, Module.End.eigenspace T μ)ᗮ = ⊥ := by
    by_contra hne_bot
    set p : Submodule ℂ E := (⨆ μ, Module.End.eigenspace T μ)ᗮ
    have : Nontrivial p := Submodule.nontrivial_iff_ne_bot.mpr hne_bot
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (T.restrict hinv_top)
    have hdisj : Disjoint (Module.End.eigenspace T μ) p :=
      ((Submodule.isOrtho_orthogonal_right _).mono_left (le_iSup _ _)).disjoint
    have heq_bot : Module.End.eigenspace (T.restrict hinv_top) μ = ⊥ :=
      Module.End.eigenspace_restrict_eq_bot hinv_top hdisj
    exact (Module.End.hasEigenvalue_iff.mp hμ) heq_bot
  have hbot' : (⨆ μ : Module.End.Eigenvalues T, Module.End.eigenspace T μ)ᗮ = ⊥ := by
    change (⨆ μ : { μ // Module.End.eigenspace T μ ≠ ⊥ }, Module.End.eigenspace T μ)ᗮ = ⊥
    rw [iSup_ne_bot_subtype, hbot]
  have hInt : DirectSum.IsInternal (fun μ : Module.End.Eigenvalues T => Module.End.eigenspace T μ) :=
    hortho'.isInternal_iff.mpr hbot'
  have hdim : Module.finrank ℂ E = m := finrank_euclideanSpace_fin
  let b : OrthonormalBasis (Fin m) ℂ E := hInt.subordinateOrthonormalBasis hdim hortho'
  let w : Fin m → ℂ := fun i => (hInt.subordinateOrthonormalBasisIndex hdim i hortho').val
  have hb_eig : ∀ i : Fin m, T (b i) = w i • b i := fun i =>
    Module.End.mem_eigenspace_iff.mp (hInt.subordinateOrthonormalBasis_subordinate hdim i hortho')
  have hw_norm : ∀ i : Fin m, ‖w i‖ = 1 := fun i =>
    heig_norm (hInt.subordinateOrthonormalBasis_subordinate hdim i hortho') (b.toBasis.ne_zero i)
  let W : Matrix.unitaryGroup (Fin m) ℂ :=
    ⟨(EuclideanSpace.basisFun (Fin m) ℂ).toBasis.toMatrix b.toBasis,
      (EuclideanSpace.basisFun (Fin m) ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩
  have hW_col : ∀ j : Fin m, (W : Matrix (Fin m) (Fin m) ℂ) *ᵥ Pi.single j 1 = ⇑(b j) := by
    intro j
    rw [Matrix.mulVec_single_one]
    rfl
  have hUW : U * (W : Matrix (Fin m) (Fin m) ℂ) =
      (W : Matrix (Fin m) (Fin m) ℂ) * Matrix.diagonal w := by
    ext i j
    have hmul : (U * (W : Matrix (Fin m) (Fin m) ℂ)) *ᵥ Pi.single j 1 =
        ((W : Matrix (Fin m) (Fin m) ℂ) * Matrix.diagonal w) *ᵥ Pi.single j 1 := by
      rw [← Matrix.mulVec_mulVec, hW_col j, ← Matrix.mulVec_mulVec,
        Matrix.diagonal_mulVec_single, mul_one,
        show Pi.single j (w j) = w j • Pi.single j (1 : ℂ) by
          ext k; by_cases hkj : k = j <;> simp [hkj],
        Matrix.mulVec_smul, hW_col j]
      exact congrArg WithLp.ofLp (hb_eig j)
    simpa [Matrix.mulVec_single_one] using congrFun hmul i
  have hWW : (W : Matrix (Fin m) (Fin m) ℂ) * (W : Matrix (Fin m) (Fin m) ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp W.2
  refine ⟨W, w, hw_norm, ?_⟩
  calc
    U = U * ((W : Matrix (Fin m) (Fin m) ℂ) * (W : Matrix (Fin m) (Fin m) ℂ)ᴴ) := by
        rw [hWW, mul_one]
    _ = (U * (W : Matrix (Fin m) (Fin m) ℂ)) * (W : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
        rw [Matrix.mul_assoc]
    _ = (W : Matrix (Fin m) (Fin m) ℂ) * Matrix.diagonal w *
        (W : Matrix (Fin m) (Fin m) ℂ)ᴴ := by rw [hUW]

-- ============================================================================
-- Section 5: Werner-Wolf Commuting-Unitary Spectral Bound & Parity Boundary
-- ============================================================================

lemma unit_norm_of_unitary_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℂ} (hV : Vᴴ * V = 1) {v : ι → ℂ} (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    ∑ i, ‖(V *ᵥ v) i‖ ^ 2 = 1 := by
  have hdot : ∀ u : ι → ℂ, (star u ⬝ᵥ u).re = ∑ i, ‖u i‖ ^ 2 := by
    intro u
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [← hdot (V *ᵥ v), Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hV,
    Matrix.vecMul_one, hdot v, hv]

lemma norm_trace_density_mul_unitary_diag_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : DensityMatrix ι) (V₁ V₂ : Matrix ι ι ℂ) (d : ι → ℂ) (M : ℝ)
    (hV₁ : V₁ * V₁ᴴ = 1) (hV₂ : V₂ * V₂ᴴ = 1)
    (hM0 : 0 ≤ M) (hd : ∀ i, ‖d i‖ ≤ M) :
    ‖(ρ.mat * (V₁ * Matrix.diagonal d * V₂ᴴ)).trace‖ ≤ M := by
  let U : Matrix ι ι ℂ := (ρ.pos.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  let p : ι → ℝ := ρ.pos.isHermitian.eigenvalues
  have hp_nn : ∀ r, 0 ≤ p r := fun r => ρ.pos.eigenvalues_nonneg r
  have hp_sum : ∑ r, p r = 1 := by
    have htr : ρ.mat.trace = ∑ r : ι, (p r : ℂ) := ρ.pos.isHermitian.trace_eq_sum_eigenvalues
    rw [ρ.trace_eq_one] at htr
    have hre := congrArg Complex.re htr
    simpa only [Complex.one_re, Complex.re_sum, Complex.ofReal_re] using hre.symm
  have hspec : ρ.mat = U * Matrix.diagonal (fun r => (p r : ℂ)) * Uᴴ := by
    simpa only [U, p, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal]
      using ρ.pos.isHermitian.spectral_theorem
  let X : Matrix ι ι ℂ := V₁ * Matrix.diagonal d * V₂ᴴ
  have htr_expand : (ρ.mat * X).trace = ∑ r : ι, (p r : ℂ) * (Uᴴ * X * U) r r := by
    calc
      (ρ.mat * X).trace
        = (U * (Matrix.diagonal (fun r => (p r : ℂ)) * (Uᴴ * X))).trace := by
          rw [hspec]; simp only [Matrix.mul_assoc]
      _ = ((Matrix.diagonal (fun r => (p r : ℂ)) * (Uᴴ * X)) * U).trace :=
          Matrix.trace_mul_comm _ _
      _ = (Matrix.diagonal (fun r => (p r : ℂ)) * (Uᴴ * X * U)).trace := by
          simp only [Matrix.mul_assoc]
      _ = ∑ r : ι, (p r : ℂ) * (Uᴴ * X * U) r r := trace_diagonal_mul_eq _ _
  have hdiag_le : ∀ r : ι, ‖(Uᴴ * X * U) r r‖ ≤ M := by
    intro r
    let vr : ι → ℂ := ⇑(ρ.pos.isHermitian.eigenvectorBasis r)
    have hvr_norm : ∑ i, ‖vr i‖ ^ 2 = 1 := by
      have h1 := ρ.pos.isHermitian.eigenvectorBasis.orthonormal.1 r
      have h2 : ∑ i, ‖vr i‖ ^ 2 = ‖ρ.pos.isHermitian.eigenvectorBasis r‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
      rw [h2, h1, one_pow]
    have hUcol : U *ᵥ Pi.single r 1 = vr := ρ.pos.isHermitian.eigenvectorUnitary_mulVec r
    have hdiag_eq : (Uᴴ * X * U) r r = star vr ⬝ᵥ (X *ᵥ vr) := by
      have h1 : (Uᴴ * X * U) r r = Pi.single r (1 : ℂ) ⬝ᵥ ((Uᴴ * X * U) *ᵥ Pi.single r 1) := by
        simp
      rw [h1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUcol, Matrix.dotProduct_mulVec,
        show (Pi.single r (1 : ℂ)) ᵥ* Uᴴ = star (U *ᵥ Pi.single r 1) by
          ext k; simp [Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, Pi.single_apply],
        hUcol]
    let a : ι → ℂ := V₁ᴴ *ᵥ vr
    let b : ι → ℂ := V₂ᴴ *ᵥ vr
    have ha_norm : ∑ i, ‖a i‖ ^ 2 = 1 := by
      apply unit_norm_of_unitary_mulVec _ hvr_norm
      simpa [Matrix.conjTranspose_conjTranspose] using hV₁
    have hb_norm : ∑ i, ‖b i‖ ^ 2 = 1 := by
      apply unit_norm_of_unitary_mulVec _ hvr_norm
      simpa [Matrix.conjTranspose_conjTranspose] using hV₂
    have hquad : star vr ⬝ᵥ (X *ᵥ vr) = ∑ i, conj (a i) * d i * b i := by
      dsimp only [X]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        show star vr ᵥ* V₁ = star a by
          dsimp only [a]; rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]]
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hdiag_eq, hquad]
    calc
      ‖∑ i, conj (a i) * d i * b i‖
        ≤ ∑ i, ‖conj (a i) * d i * b i‖ := norm_sum_le _ _
      _ = ∑ i, ‖d i‖ * (‖a i‖ * ‖b i‖) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, norm_mul, Complex.norm_conj]; ring
      _ ≤ ∑ i, M * ((‖a i‖ ^ 2 + ‖b i‖ ^ 2) / 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have ham : ‖a i‖ * ‖b i‖ ≤ (‖a i‖ ^ 2 + ‖b i‖ ^ 2) / 2 := by
            nlinarith [sq_nonneg (‖a i‖ - ‖b i‖)]
          calc
            ‖d i‖ * (‖a i‖ * ‖b i‖) ≤ M * (‖a i‖ * ‖b i‖) :=
              mul_le_mul_of_nonneg_right (hd i) (by positivity)
            _ ≤ M * ((‖a i‖ ^ 2 + ‖b i‖ ^ 2) / 2) :=
              mul_le_mul_of_nonneg_left ham hM0
      _ = M * ((∑ i, ‖a i‖ ^ 2 + ∑ i, ‖b i‖ ^ 2) / 2) := by
          rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
      _ = M := by rw [ha_norm, hb_norm]; ring
  rw [htr_expand]
  calc
    ‖∑ r : ι, (p r : ℂ) * (Uᴴ * X * U) r r‖
      ≤ ∑ r : ι, ‖(p r : ℂ) * (Uᴴ * X * U) r r‖ := norm_sum_le _ _
    _ = ∑ r : ι, p r * ‖(Uᴴ * X * U) r r‖ := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp_nn r)]
    _ ≤ ∑ r : ι, p r * M :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hdiag_le r) (hp_nn r)
    _ = (∑ r : ι, p r) * M := (Finset.sum_mul _ _ _).symm
    _ = M := by rw [hp_sum, one_mul]

/-- Werner-Wolf commuting-unitary spectral bound for projective strategies. -/
theorem shifted_mabk_projective_bound {N : ℕ} (S : QuantumStrategy N) (hproj : S.IsProjective)
    (z M : ℝ) (hM0 : 0 ≤ M)
    (hbound : ∀ w : Fin N → ℂ, (∀ k, ‖w k‖ = 1) → ‖mabkP N w - (z : ℂ)‖ ≤ M) :
    |S.mabkScore - z * S.parityExp| ≤ M := by
  let Uloc : ∀ k : Fin N, Matrix (Fin (S.dim k)) (Fin (S.dim k)) ℂ :=
    fun k => S.obsOp k false * S.obsOp k true
  have hUloc_unitary : ∀ k, (Uloc k)ᴴ * Uloc k = 1 := by
    intro k
    dsimp only [Uloc]
    rw [Matrix.conjTranspose_mul,
      show (S.obsOp k true)ᴴ = S.obsOp k true from (S.povm k true).obs_isHermitian.eq,
      show (S.obsOp k false)ᴴ = S.obsOp k false from (S.povm k false).obs_isHermitian.eq,
      Matrix.mul_assoc, ← Matrix.mul_assoc (S.obsOp k false),
      hproj k false, one_mul, hproj k true]
  have hdiag_exists : ∀ k : Fin N,
      ∃ (W : Matrix.unitaryGroup (Fin (S.dim k)) ℂ) (w : Fin (S.dim k) → ℂ),
        (∀ i, ‖w i‖ = 1) ∧
        Uloc k = (W : Matrix _ _ ℂ) * Matrix.diagonal w * (W : Matrix _ _ ℂ)ᴴ :=
    fun k => unitary_diagonalization (Uloc k) (hUloc_unitary k)
  choose Wk wk hwk_norm hUloc_diag using hdiag_exists
  let W : Matrix (TensorIdx S.dim) (TensorIdx S.dim) ℂ :=
    tensorProd (fun k => (Wk k : Matrix (Fin (S.dim k)) (Fin (S.dim k)) ℂ))
  have hW_unitary_l : Wᴴ * W = 1 :=
    tensorProd_unitary (fun k => Matrix.mem_unitaryGroup_iff'.mp (Wk k).2)
  have hW_unitary_r : W * Wᴴ = 1 := by
    rw [tensorProd_conjTranspose, tensorProd_mul]
    have hEq : (fun k => (Wk k : Matrix (Fin (S.dim k)) (Fin (S.dim k)) ℂ) *
        (Wk k : Matrix (Fin (S.dim k)) (Fin (S.dim k)) ℂ)ᴴ) = fun _ => 1 :=
      funext fun k => Matrix.mem_unitaryGroup_iff.mp (Wk k).2
    rw [hEq, tensorProd_one]
  have hA0_unitary : S.parityOp * S.parityOpᴴ = 1 := by
    rw [S.parityOp_isHermitian.eq]
    unfold QuantumStrategy.parityOp QuantumStrategy.correlatorOp
    rw [tensorProd_mul]
    simpa only [show ∀ k, S.obsOp k false * S.obsOp k false = 1 from fun k => hproj k false]
      using (tensorProd_one (d := S.dim))
  have hV1_unitary : (S.parityOp * W) * (S.parityOp * W)ᴴ = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W, hW_unitary_r,
      one_mul, hA0_unitary]
  have hcorr_fac : ∀ x : Fin N → Bool,
      S.correlatorOp x =
        S.parityOp * W *
          Matrix.diagonal (fun idx : TensorIdx S.dim =>
            ∏ k : Fin N, if x k then wk k (idx k) else 1) * Wᴴ := by
    intro x
    have hloc : ∀ k : Fin N,
        S.obsOp k (x k) =
          S.obsOp k false * (Wk k : Matrix _ _ ℂ) *
            Matrix.diagonal (fun i => if x k then wk k i else 1) * (Wk k : Matrix _ _ ℂ)ᴴ := by
      intro k
      cases hx : x k
      · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.diagonal_one, mul_one, Matrix.mul_assoc]
        have hWW : (Wk k : Matrix (Fin (S.dim k)) (Fin (S.dim k)) ℂ) *
            (Wk k : Matrix (Fin (S.dim k)) (Fin (S.dim k)) ℂ)ᴴ = 1 :=
          Matrix.mem_unitaryGroup_iff.mp (Wk k).2
        rw [hWW, mul_one]
      · simp only [↓reduceIte]
        have h1 : (Wk k : Matrix _ _ ℂ) * Matrix.diagonal (wk k) * (Wk k : Matrix _ _ ℂ)ᴴ =
            Uloc k := (hUloc_diag k).symm
        calc
          S.obsOp k true = 1 * S.obsOp k true := (one_mul _).symm
          _ = (S.obsOp k false * S.obsOp k false) * S.obsOp k true := by rw [hproj k false]
          _ = S.obsOp k false * Uloc k := by dsimp only [Uloc]; rw [Matrix.mul_assoc]
          _ = S.obsOp k false *
                ((Wk k : Matrix _ _ ℂ) * Matrix.diagonal (wk k) * (Wk k : Matrix _ _ ℂ)ᴴ) := by
              rw [h1]
          _ = S.obsOp k false * (Wk k : Matrix _ _ ℂ) * Matrix.diagonal (wk k) *
                (Wk k : Matrix _ _ ℂ)ᴴ := by simp only [Matrix.mul_assoc]
    have htd : Matrix.diagonal (fun idx : TensorIdx S.dim =>
          ∏ k : Fin N, if x k then wk k (idx k) else 1) =
        tensorProd (fun k => Matrix.diagonal (fun i => if x k then wk k i else 1)) :=
      (tensorProd_diagonal (fun k i => if x k then wk k i else 1)).symm
    rw [htd]
    unfold QuantumStrategy.parityOp
    unfold QuantumStrategy.correlatorOp
    dsimp only [W]
    rw [tensorProd_conjTranspose, tensorProd_mul, tensorProd_mul, tensorProd_mul]
    congr 1; funext k; exact hloc k
  have hshift_fac : S.mabkOp - (z : ℂ) • S.parityOp =
      (S.parityOp * W) *
        Matrix.diagonal (fun idx : TensorIdx S.dim => mabkP N (fun k => wk k (idx k)) - (z : ℂ)) *
        Wᴴ := by
    have hP : S.mabkOp =
        (S.parityOp * W) *
          Matrix.diagonal (fun idx : TensorIdx S.dim => mabkP N (fun k => wk k (idx k))) * Wᴴ := by
      unfold QuantumStrategy.mabkOp
      simp_rw [hcorr_fac]
      have hsm : ∀ x : Fin N → Bool,
          (mabkCoeff N x : ℂ) • (S.parityOp * W *
            Matrix.diagonal (fun idx : TensorIdx S.dim =>
              ∏ k : Fin N, if x k then wk k (idx k) else 1) * Wᴴ) =
          (S.parityOp * W) * ((mabkCoeff N x : ℂ) •
            Matrix.diagonal (fun idx : TensorIdx S.dim =>
              ∏ k : Fin N, if x k then wk k (idx k) else 1)) * Wᴴ :=
        fun x => by rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      simp_rw [hsm]
      rw [← Matrix.sum_mul, ← Matrix.mul_sum]
      congr 1; congr 1
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, mabkP_eq_sum, mabkCoeff, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        push_cast; ring
      · simp [hij]
    have hz : (z : ℂ) • S.parityOp =
        (S.parityOp * W) * Matrix.diagonal (fun _ : TensorIdx S.dim => (z : ℂ)) * Wᴴ := by
      rw [show Matrix.diagonal (fun _ : TensorIdx S.dim => (z : ℂ)) = (z : ℂ) • (1 : Matrix _ _ ℂ) by
            ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply],
        Matrix.mul_smul, Matrix.smul_mul, mul_one, Matrix.mul_assoc, hW_unitary_r, mul_one]
    rw [hP, hz, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  have hnorm_le := norm_trace_density_mul_unitary_diag_le S.state (S.parityOp * W) W
    (fun idx => mabkP N (fun k => wk k (idx k)) - (z : ℂ)) M hV1_unitary hW_unitary_r hM0
    (fun idx => hbound (fun k => wk k (idx k)) (fun k => hwk_norm k (idx k)))
  rw [← hshift_fac, ← S.mabkScore_sub_z_parityExp_eq z, Complex.norm_real, Real.norm_eq_abs] at hnorm_le
  exact hnorm_le

/-- Exact shifted MABK operator bound for ANY finite-dimensional tensor-product quantum strategy
(arbitrary local dimensions, arbitrary binary POVMs, arbitrary mixed state). -/
theorem shifted_mabk_quantum_bound {N : ℕ} (S : QuantumStrategy N)
    (z M : ℝ) (hM0 : 0 ≤ M)
    (hbound : ∀ w : Fin N → ℂ, (∀ k, ‖w k‖ = 1) → ‖mabkP N w - (z : ℂ)‖ ≤ M) :
    |S.mabkScore - z * S.parityExp| ≤ M := by
  rw [← S.halmosDilation_mabkScore, ← S.halmosDilation_parityExp]
  exact shifted_mabk_projective_bound S.halmosDilation S.halmosDilation_isProjective z M hM0 hbound

/-- Negate a quantum strategy by swapping outcomes `E₀ ↔ E₁` on party `0`, sending
`(γ, s) ↦ (-γ, -s)` while preserving all Hilbert-space dimensions and state. -/
abbrev QuantumStrategy.negate {N : ℕ} (hN : 1 ≤ N) (S : QuantumStrategy N) : QuantumStrategy N where
  dim := S.dim
  dim_pos := S.dim_pos
  povm := fun k x =>
    if k = ⟨0, hN⟩ then
      { E0 := (S.povm k x).E1
        E1 := (S.povm k x).E0
        pos0 := (S.povm k x).pos1
        pos1 := (S.povm k x).pos0
        sum_eq_one := by rw [add_comm]; exact (S.povm k x).sum_eq_one }
    else S.povm k x
  state := S.state

lemma QuantumStrategy.negate_correlatorOp {N : ℕ} (hN : 1 ≤ N) (S : QuantumStrategy N)
    (x : Fin N → Bool) :
    (S.negate hN).correlatorOp x = -S.correlatorOp x := by
  let k0 : Fin N := ⟨0, hN⟩
  ext i j
  simp only [correlatorOp, tensorProd_apply, Matrix.neg_apply, obsOp, BinaryPOVM.obs]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0)]
  have hk0 : (((S.negate hN).povm k0 (x k0)).E0 - ((S.negate hN).povm k0 (x k0)).E1) (i k0) (j k0) =
      -((S.povm k0 (x k0)).E0 - (S.povm k0 (x k0)).E1) (i k0) (j k0) := by
    simp [k0]
  have hrest : ∀ k ∈ Finset.univ.erase k0,
      (((S.negate hN).povm k (x k)).E0 - ((S.negate hN).povm k (x k)).E1) (i k) (j k) =
      ((S.povm k (x k)).E0 - (S.povm k (x k)).E1) (i k) (j k) := by
    intro k hk
    have hne : k ≠ ⟨0, hN⟩ := Finset.ne_of_mem_erase hk
    simp [hne]
  rw [hk0, Finset.prod_congr rfl hrest, neg_mul]

lemma QuantumStrategy.negate_parityExp {N : ℕ} (hN : 1 ≤ N) (S : QuantumStrategy N) :
    (S.negate hN).parityExp = -S.parityExp := by
  unfold parityExp parityOp
  rw [S.negate_correlatorOp hN, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re]

lemma QuantumStrategy.negate_mabkScore {N : ℕ} (hN : 1 ≤ N) (S : QuantumStrategy N) :
    (S.negate hN).mabkScore = -S.mabkScore := by
  unfold mabkScore mabkOp
  have hM : ∑ x : Fin N → Bool, (mabkCoeff N x : ℂ) • (S.negate hN).correlatorOp x =
      -(∑ x : Fin N → Bool, (mabkCoeff N x : ℂ) • S.correlatorOp x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [S.negate_correlatorOp hN, smul_neg]
  rw [hM, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re]

/-- **Upper quantum parity-score boundary (Theorem 1(a), upper half):**
For ALL even `N ≥ 2` and EVERY finite-dimensional tensor-product quantum strategy `S`,
`⟨M_N⟩ ≤ F(⟨A_0⟩)`. -/
theorem quantum_parity_boundary_upper (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N)
    (S : QuantumStrategy N) :
    S.mabkScore ≤ mabkF N S.parityExp := by
  have habs := S.abs_parityExp_le_one
  rw [abs_le] at habs
  apply parity_boundary_of_supporting_lines N hNeven hN habs.1 habs.2
  intro ψ hψ0 hψpi
  have htor := (shifted_torus_bound N hNeven hN hψ0 hψpi).1
  have hMpos : 0 ≤ mabkS N * (mabkH N (mabkU N ψ) - mabkQ N ψ * Real.cos ψ) :=
    mul_nonneg (mabkS_pos N).le (shifted_support_pos N hNeven hN hψ0 hψpi).le
  have hq := shifted_mabk_quantum_bound S (mabkS N * mabkDelta N * mabkQ N ψ)
    (mabkS N * (mabkH N (mabkU N ψ) - mabkQ N ψ * Real.cos ψ)) hMpos htor
  exact (abs_le.mp hq).2

/-- **Lower quantum parity-score boundary (Theorem 1(a), lower half):**
For ALL even `N ≥ 2` and EVERY finite-dimensional tensor-product quantum strategy `S`,
`-F(-⟨A_0⟩) ≤ ⟨M_N⟩`. -/
theorem quantum_parity_boundary_lower (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N)
    (S : QuantumStrategy N) :
    -mabkF N (-S.parityExp) ≤ S.mabkScore := by
  have h := quantum_parity_boundary_upper N hNeven hN (S.negate (by omega))
  rw [S.negate_mabkScore (by omega), S.negate_parityExp (by omega)] at h
  linarith

lemma quantum_mabkScore_le_mabkS (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N)
    (S : QuantumStrategy N) :
    S.mabkScore ≤ mabkS N :=
  (quantum_parity_boundary_upper N hNeven hN S).trans (mabkF_le_mabkS N hNeven hN S.parityExp)

-- ============================================================================
-- Section 6: Explicit N-Qubit GHZ Realizations & Convex Mixtures
-- ============================================================================

/-- Equatorial qubit Pauli observable `cos θ X + sin θ Y = [[0, e^{-iθ}], [e^{iθ}, 0]]`. -/
noncomputable def pauliEq (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, Complex.exp (-(Complex.I * (θ : ℂ))); Complex.exp (Complex.I * (θ : ℂ)), 0]

lemma pauliEq_isHermitian (θ : ℝ) : (pauliEq θ).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliEq, Matrix.conjTranspose_apply, conj_cexp_I_mul_ofReal]
  rw [← Complex.exp_conj]
  simp [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]

lemma pauliEq_sq (θ : ℝ) : pauliEq θ * pauliEq θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliEq, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add]

/-- Projective binary POVM for equatorial qubit measurement `cos θ X + sin θ Y`. -/
noncomputable def pauliEqPOVM (θ : ℝ) : BinaryPOVM 2 :=
  BinaryPOVM.ofReflection (pauliEq θ) (pauliEq_isHermitian θ) (pauliEq_sq θ)

lemma pauliEqPOVM_obs (θ : ℝ) : (pauliEqPOVM θ).obs = pauliEq θ :=
  BinaryPOVM.ofReflection_obs _ _ _

/-- All-zero basis state index `|0^N⟩`. -/
def ket0 (N : ℕ) : TensorIdx (fun _ : Fin N => 2) := fun _ => (0 : Fin 2)

/-- All-one basis state index `|1^N⟩`. -/
def ket1 (N : ℕ) : TensorIdx (fun _ : Fin N => 2) := fun _ => (1 : Fin 2)

lemma ket0_ne_ket1 {N : ℕ} (hN : 1 ≤ N) : ket0 N ≠ ket1 N := by
  intro h
  have hk := congrFun h ⟨0, hN⟩
  simp [ket0, ket1] at hk

/-- Phase-twisted `N`-qubit GHZ state vector `|Ψ_χ⟩ = (|0^N⟩ + e^{iχ} |1^N⟩) / √2`. -/
noncomputable def ghzVec (N : ℕ) (χ : ℝ) : TensorIdx (fun _ : Fin N => 2) → ℂ :=
  fun i =>
    if i = ket0 N then (1 / (Real.sqrt 2 : ℂ))
    else if i = ket1 N then Complex.exp (Complex.I * (χ : ℂ)) / (Real.sqrt 2 : ℂ)
    else 0

/-- Pure `N`-qubit GHZ density matrix `|Ψ_χ⟩⟨Ψ_χ|`. -/
noncomputable def ghzDensity (N : ℕ) (hN : 1 ≤ N) (χ : ℝ) :
    DensityMatrix (TensorIdx (fun _ : Fin N => 2)) where
  mat := Matrix.vecMulVec (ghzVec N χ) (star (ghzVec N χ))
  pos := Matrix.posSemidef_vecMulVec_self_star _
  trace_eq_one := by
    have hne : ket0 N ≠ ket1 N := ket0_ne_ket1 hN
    have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hne2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)).ne'
    simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def]
    rw [Finset.sum_eq_add (ket0 N) (ket1 N) hne]
    · simp only [ghzVec, ↓reduceIte, hne.symm, map_div₀, map_one, Complex.conj_ofReal,
        conj_cexp_I_mul_ofReal]
      have hexp : Complex.exp (Complex.I * (χ : ℂ)) * Complex.exp (-(Complex.I * (χ : ℂ))) = 1 := by
        rw [← Complex.exp_add]; simp
      field_simp [hne2]
      linear_combination hexp - hsq2
    · intro i _ ⟨h0, h1⟩; simp [ghzVec, h0, h1]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h

lemma trace_ghzDensity_mul {N : ℕ} (hN : 1 ≤ N) (χ : ℝ)
    (X : Matrix (TensorIdx (fun _ : Fin N => 2)) (TensorIdx (fun _ : Fin N => 2)) ℂ) :
    ((ghzDensity N hN χ).mat * X).trace =
      (1 / 2 : ℂ) * (X (ket0 N) (ket0 N) +
        Complex.exp (Complex.I * (χ : ℂ)) * X (ket0 N) (ket1 N) +
        Complex.exp (-(Complex.I * (χ : ℂ))) * X (ket1 N) (ket0 N) +
        X (ket1 N) (ket1 N)) := by
  have hne : ket0 N ≠ ket1 N := ket0_ne_ket1 hN
  have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hne2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)).ne'
  simp only [ghzDensity, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, Complex.star_def]
  rw [Finset.sum_eq_add (ket0 N) (ket1 N) hne]
  · rw [Finset.sum_eq_add (ket0 N) (ket1 N) hne, Finset.sum_eq_add (ket0 N) (ket1 N) hne]
    · simp only [ghzVec, ↓reduceIte, hne.symm, map_div₀, map_one, Complex.conj_ofReal,
        conj_cexp_I_mul_ofReal]
      have hexp : Complex.exp (Complex.I * (χ : ℂ)) * Complex.exp (-(Complex.I * (χ : ℂ))) = 1 := by
        rw [← Complex.exp_add]; simp
      field_simp [hne2]
      linear_combination
        (X (ket0 N) (ket0 N) + Complex.exp (Complex.I * (χ : ℂ)) * X (ket0 N) (ket1 N) +
          Complex.exp (-(Complex.I * (χ : ℂ))) * X (ket1 N) (ket0 N) +
          X (ket1 N) (ket1 N)) * (-hsq2) +
        2 * X (ket1 N) (ket1 N) * hexp
    · intro j _ ⟨h0, h1⟩; simp [ghzVec, h0, h1]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ ⟨h0, h1⟩; simp [ghzVec, h0, h1]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ ⟨h0, h1⟩
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [ghzVec, h0, h1]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

/-- General pure `N`-qubit equatorial-Pauli GHZ strategy on `ℂ^{2^N}` with state phase `χ`
and local measurement angles `θ0 k` (setting `0`) and `θ1 k` (setting `1`). -/
noncomputable def ghzStrategy (N : ℕ) (hN : 1 ≤ N) (χ : ℝ) (θ0 θ1 : Fin N → ℝ) :
    QuantumStrategy N where
  dim := fun _ => 2
  dim_pos := fun _ => by norm_num
  povm := fun k x => pauliEqPOVM (if x then θ1 k else θ0 k)
  state := ghzDensity N hN χ

lemma ghzStrategy_isProjective (N : ℕ) (hN : 1 ≤ N) (χ : ℝ) (θ0 θ1 : Fin N → ℝ) :
    (ghzStrategy N hN χ θ0 θ1).IsProjective := by
  intro k x
  change (pauliEqPOVM _).obs * (pauliEqPOVM _).obs = 1
  rw [pauliEqPOVM_obs]
  exact pauliEq_sq _

lemma ghzStrategy_correlator_trace (N : ℕ) (hN : 1 ≤ N) (χ : ℝ) (θ0 θ1 : Fin N → ℝ)
    (x : Fin N → Bool) :
    ((ghzStrategy N hN χ θ0 θ1).state.mat * (ghzStrategy N hN χ θ0 θ1).correlatorOp x).trace =
      (Real.cos (χ - ∑ k : Fin N, if x k then θ1 k else θ0 k) : ℂ) := by
  change ((ghzDensity N hN χ).mat *
    tensorProd (d := fun _ => 2) (fun k => (pauliEqPOVM (if x k then θ1 k else θ0 k)).obs)).trace = _
  simp_rw [pauliEqPOVM_obs]
  rw [trace_ghzDensity_mul]
  let φ : Fin N → ℝ := fun k => if x k then θ1 k else θ0 k
  have h00 : tensorProd (fun k => pauliEq (φ k)) (ket0 N) (ket0 N) = 0 := by
    rw [tensorProd_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hN⟩ : Fin N)) (by simp [pauliEq, ket0])
  have h11 : tensorProd (fun k => pauliEq (φ k)) (ket1 N) (ket1 N) = 0 := by
    rw [tensorProd_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hN⟩ : Fin N)) (by simp [pauliEq, ket1])
  have h01 : tensorProd (fun k => pauliEq (φ k)) (ket0 N) (ket1 N) =
      Complex.exp (-(Complex.I * ((∑ k : Fin N, φ k : ℝ) : ℂ))) := by
    rw [tensorProd_apply]
    have hprod : ∏ k : Fin N, pauliEq (φ k) (ket0 N k) (ket1 N k) =
        ∏ k : Fin N, Complex.exp (-(Complex.I * (φ k : ℂ))) := by
      refine Finset.prod_congr rfl fun k _ => ?_
      simp [pauliEq, ket0, ket1]
    rw [hprod, ← Complex.exp_sum]
    congr 1; simp [Finset.mul_sum]
  have h10 : tensorProd (fun k => pauliEq (φ k)) (ket1 N) (ket0 N) =
      Complex.exp (Complex.I * ((∑ k : Fin N, φ k : ℝ) : ℂ)) := by
    rw [tensorProd_apply]
    have hprod : ∏ k : Fin N, pauliEq (φ k) (ket1 N k) (ket0 N k) =
        ∏ k : Fin N, Complex.exp (Complex.I * (φ k : ℂ)) := by
      refine Finset.prod_congr rfl fun k _ => ?_
      simp [pauliEq, ket0, ket1]
    rw [hprod, ← Complex.exp_sum]
    congr 1; simp [Finset.mul_sum]
  rw [h00, h11, h01, h10, ← Complex.exp_add, ← Complex.exp_add]
  have ha1 : Complex.I * (χ : ℂ) + -(Complex.I * ((∑ k : Fin N, φ k : ℝ) : ℂ)) =
      Complex.I * ((χ - ∑ k : Fin N, φ k : ℝ) : ℂ) := by push_cast; ring
  have ha2 : -(Complex.I * (χ : ℂ)) + Complex.I * ((∑ k : Fin N, φ k : ℝ) : ℂ) =
      -(Complex.I * ((χ - ∑ k : Fin N, φ k : ℝ) : ℂ)) := by push_cast; ring
  rw [ha1, ha2, ofReal_cos_eq_exp]
  ring

lemma ghzStrategy_parityExp (N : ℕ) (hN : 1 ≤ N) (χ : ℝ) (θ0 θ1 : Fin N → ℝ) :
    (ghzStrategy N hN χ θ0 θ1).parityExp = Real.cos (χ - ∑ k : Fin N, θ0 k) := by
  unfold QuantumStrategy.parityExp QuantumStrategy.parityOp
  rw [ghzStrategy_correlator_trace]
  simp only [Complex.ofReal_re, Bool.false_eq_true, ↓reduceIte]

lemma ghzStrategy_mabkScore (N : ℕ) (hN : 1 ≤ N) (χ : ℝ) (θ0 θ1 : Fin N → ℝ) :
    (ghzStrategy N hN χ θ0 θ1).mabkScore =
      (Complex.exp (-(Complex.I * ((χ - ∑ k : Fin N, θ0 k : ℝ) : ℂ))) *
        mabkP N (fun k => Complex.exp (Complex.I * ((θ1 k - θ0 k : ℝ) : ℂ)))).re := by
  unfold QuantumStrategy.mabkScore QuantumStrategy.mabkOp
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, mabkP_eq_sum]
  rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, Finset.mul_sum, Finset.mul_sum,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ghzStrategy_correlator_trace]
  have hprod : ∏ k : Fin N, (if x k then Complex.exp (Complex.I * ((θ1 k - θ0 k : ℝ) : ℂ)) else 1) =
      Complex.exp (Complex.I * ((∑ k : Fin N, if x k then θ1 k - θ0 k else 0 : ℝ) : ℂ)) := by
    have h1 : ∀ k : Fin N,
        (if x k then Complex.exp (Complex.I * ((θ1 k - θ0 k : ℝ) : ℂ)) else 1) =
          Complex.exp (Complex.I * ((if x k then θ1 k - θ0 k else 0 : ℝ) : ℂ)) := by
      intro k; cases x k <;> simp
    simp_rw [h1]
    rw [← Complex.exp_sum]
    congr 1; simp [Finset.mul_sum]
  rw [hprod]
  have hre_exp : (Complex.exp (-(Complex.I * ((χ - ∑ k : Fin N, θ0 k : ℝ) : ℂ))) *
      Complex.exp (Complex.I * ((∑ k : Fin N, if x k then θ1 k - θ0 k else 0 : ℝ) : ℂ))).re =
      Real.cos (χ - ∑ k : Fin N, if x k then θ1 k else θ0 k) := by
    rw [← Complex.exp_add]
    have hsum : (∑ k : Fin N, θ0 k) + (∑ k : Fin N, if x k then θ1 k - θ0 k else 0) =
        ∑ k : Fin N, if x k then θ1 k else θ0 k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      cases x k <;> simp
    have harg : -(Complex.I * ((χ - ∑ k : Fin N, θ0 k : ℝ) : ℂ)) +
        Complex.I * ((∑ k : Fin N, if x k then θ1 k - θ0 k else 0 : ℝ) : ℂ) =
        ((-(χ - ∑ k : Fin N, if x k then θ1 k else θ0 k) : ℝ) : ℂ) * Complex.I := by
      rw [← hsum]; push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero]; ring
  have hreal_factor : ((mabkS N : ℂ)⁻¹ *
      (Real.cos (mabkBeta N - Real.pi * (hammingWeight x : ℝ) / 2) : ℂ)) =
      (mabkCoeff N x : ℂ) := by
    unfold mabkCoeff; push_cast; rfl
  have hrearr : (mabkS N : ℂ)⁻¹ *
      (Complex.exp (-(Complex.I * ((χ - ∑ k : Fin N, θ0 k : ℝ) : ℂ))) *
        ((Real.cos (mabkBeta N - Real.pi * (hammingWeight x : ℝ) / 2) : ℂ) *
          Complex.exp (Complex.I * ((∑ k : Fin N, if x k then θ1 k - θ0 k else 0 : ℝ) : ℂ)))) =
      (mabkCoeff N x : ℂ) *
        (Complex.exp (-(Complex.I * ((χ - ∑ k : Fin N, θ0 k : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((∑ k : Fin N, if x k then θ1 k - θ0 k else 0 : ℝ) : ℂ))) := by
    rw [← hreal_factor]; ring
  rw [hrearr]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre_exp]

lemma ghzStrategy_prob_zero (N : ℕ) (hN : 1 ≤ N) (χ : ℝ) (θ0 θ1 : Fin N → ℝ)
    (a : Fin N → Bool) :
    (ghzStrategy N hN χ θ0 θ1).prob (fun _ => false) a =
      (1 + paritySign a * Real.cos (χ - ∑ k : Fin N, θ0 k)) / (2 : ℝ) ^ N := by
  change ((ghzDensity N hN χ).mat *
    tensorProd (d := fun _ => 2) (fun k => (pauliEqPOVM (θ0 k)).effect (a k))).trace.re = _
  rw [trace_ghzDensity_mul]
  let s : Fin N → ℂ := fun k => if a k then -1 else 1
  have heff : ∀ k : Fin N,
      (pauliEqPOVM (θ0 k)).effect (a k) 0 0 = (1 / 2 : ℂ) ∧
      (pauliEqPOVM (θ0 k)).effect (a k) 1 1 = (1 / 2 : ℂ) ∧
      (pauliEqPOVM (θ0 k)).effect (a k) 0 1 =
        (1 / 2 : ℂ) * s k * Complex.exp (-(Complex.I * (θ0 k : ℂ))) ∧
      (pauliEqPOVM (θ0 k)).effect (a k) 1 0 =
        (1 / 2 : ℂ) * s k * Complex.exp (Complex.I * (θ0 k : ℂ)) := by
    intro k
    cases ha : a k <;> simp [pauliEqPOVM, BinaryPOVM.ofReflection, BinaryPOVM.effect, pauliEq, s, ha]
  have h00 : tensorProd (fun k => (pauliEqPOVM (θ0 k)).effect (a k)) (ket0 N) (ket0 N) =
      (1 / 2 : ℂ) ^ N := by
    rw [tensorProd_apply]
    trans ∏ _k : Fin N, (1 / 2 : ℂ)
    · refine Finset.prod_congr rfl fun k _ => (heff k).1
    · simp
  have h11 : tensorProd (fun k => (pauliEqPOVM (θ0 k)).effect (a k)) (ket1 N) (ket1 N) =
      (1 / 2 : ℂ) ^ N := by
    rw [tensorProd_apply]
    trans ∏ _k : Fin N, (1 / 2 : ℂ)
    · refine Finset.prod_congr rfl fun k _ => (heff k).2.1
    · simp
  have h01 : tensorProd (fun k => (pauliEqPOVM (θ0 k)).effect (a k)) (ket0 N) (ket1 N) =
      (1 / 2 : ℂ) ^ N * (paritySign a : ℂ) *
        Complex.exp (-(Complex.I * ((∑ k : Fin N, θ0 k : ℝ) : ℂ))) := by
    rw [tensorProd_apply]
    trans ∏ k : Fin N, ((1 / 2 : ℂ) * s k * Complex.exp (-(Complex.I * (θ0 k : ℂ))))
    · refine Finset.prod_congr rfl fun k _ => (heff k).2.2.1
    · rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← paritySign_ofReal_eq_prod a, ← Complex.exp_sum]
      congr 2; simp [Finset.mul_sum]
  have h10 : tensorProd (fun k => (pauliEqPOVM (θ0 k)).effect (a k)) (ket1 N) (ket0 N) =
      (1 / 2 : ℂ) ^ N * (paritySign a : ℂ) *
        Complex.exp (Complex.I * ((∑ k : Fin N, θ0 k : ℝ) : ℂ)) := by
    rw [tensorProd_apply]
    trans ∏ k : Fin N, ((1 / 2 : ℂ) * s k * Complex.exp (Complex.I * (θ0 k : ℂ)))
    · refine Finset.prod_congr rfl fun k _ => (heff k).2.2.2
    · rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← paritySign_ofReal_eq_prod a, ← Complex.exp_sum]
      congr 2; simp [Finset.mul_sum]
  rw [h00, h11, h01, h10]
  have he1 : Complex.exp (Complex.I * (χ : ℂ)) *
      ((1 / 2 : ℂ) ^ N * (paritySign a : ℂ) * Complex.exp (-(Complex.I * ((∑ k : Fin N, θ0 k : ℝ) : ℂ)))) =
      (1 / 2 : ℂ) ^ N * (paritySign a : ℂ) * Complex.exp (Complex.I * ((χ - ∑ k : Fin N, θ0 k : ℝ) : ℂ)) := by
    have hmul : Complex.exp (Complex.I * (χ : ℂ)) * Complex.exp (-(Complex.I * ((∑ k : Fin N, θ0 k : ℝ) : ℂ))) =
        Complex.exp (Complex.I * ((χ - ∑ k : Fin N, θ0 k : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← hmul]; ring
  have he2 : Complex.exp (-(Complex.I * (χ : ℂ))) *
      ((1 / 2 : ℂ) ^ N * (paritySign a : ℂ) * Complex.exp (Complex.I * ((∑ k : Fin N, θ0 k : ℝ) : ℂ))) =
      (1 / 2 : ℂ) ^ N * (paritySign a : ℂ) * Complex.exp (-(Complex.I * ((χ - ∑ k : Fin N, θ0 k : ℝ) : ℂ))) := by
    have hmul : Complex.exp (-(Complex.I * (χ : ℂ))) * Complex.exp (Complex.I * ((∑ k : Fin N, θ0 k : ℝ) : ℂ)) =
        Complex.exp (-(Complex.I * ((χ - ∑ k : Fin N, θ0 k : ℝ) : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← hmul]; ring
  rw [he1, he2]
  have hcomb : (1 / 2 : ℂ) *
      ((1 / 2 : ℂ) ^ N +
        (1 / 2 : ℂ) ^ N * (paritySign a : ℂ) * Complex.exp (Complex.I * ((χ - ∑ k : Fin N, θ0 k : ℝ) : ℂ)) +
        (1 / 2 : ℂ) ^ N * (paritySign a : ℂ) * Complex.exp (-(Complex.I * ((χ - ∑ k : Fin N, θ0 k : ℝ) : ℂ))) +
        (1 / 2 : ℂ) ^ N) =
      (((1 + paritySign a * Real.cos (χ - ∑ k : Fin N, θ0 k)) / (2 : ℝ) ^ N : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_ofNat, ofReal_cos_eq_exp]
    have h2N : (2 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
    rw [one_div, inv_pow]
    field_simp [h2N]; ring
  rw [hcomb, Complex.ofReal_re]

/-- Explicit pure `N`-qubit GHZ strategy attaining the upper boundary point `(γ, F(γ))`
for EVERY `γ ∈ [-1, 1]` and EVERY even `N ≥ 2`. -/
noncomputable def upperBoundaryStrategy (N : ℕ) (hN : 2 ≤ N) (γ : ℝ) : QuantumStrategy N :=
  let ψ := Real.arccos (mabkDelta N * γ)
  let χ := if mabkDelta N = 1 then ψ else Real.pi - ψ
  ghzStrategy N (by omega) χ (fun _ => 0) (fun _ => alphaDiag N (mabkU N ψ))

theorem upperBoundaryStrategy_spec (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N)
    {γ : ℝ} (hlo : -1 ≤ γ) (hhi : γ ≤ 1) :
    (upperBoundaryStrategy N hN γ).IsProjective ∧
    (∀ k, (upperBoundaryStrategy N hN γ).dim k = 2) ∧
    (upperBoundaryStrategy N hN γ).parityExp = γ ∧
    (upperBoundaryStrategy N hN γ).mabkScore = mabkF N γ ∧
    (∀ a : Fin N → Bool,
      (upperBoundaryStrategy N hN γ).prob (fun _ => false) a =
        (1 + paritySign a * γ) / (2 : ℝ) ^ N) := by
  set ψ := Real.arccos (mabkDelta N * γ)
  set χ := if mabkDelta N = 1 then ψ else Real.pi - ψ
  have hδ2 : (mabkDelta N) ^ 2 = 1 := mabkDelta_sq N hNeven hN
  have hδγ_lo : -1 ≤ mabkDelta N * γ := by
    rcases mabkDelta_eq_one_or_neg_one N hNeven hN with h | h <;> rw [h] <;> linarith
  have hδγ_hi : mabkDelta N * γ ≤ 1 := by
    rcases mabkDelta_eq_one_or_neg_one N hNeven hN with h | h <;> rw [h] <;> linarith
  have hcosψ : Real.cos ψ = mabkDelta N * γ := Real.cos_arccos hδγ_lo hδγ_hi
  have hcosχ : Real.cos χ = γ := by
    rcases mabkDelta_eq_one_or_neg_one N hNeven hN with hδ | hδ
    · simp only [χ, hδ, ↓reduceIte, hcosψ, one_mul]
    · have hχ : χ = Real.pi - ψ := by dsimp only [χ]; rw [hδ]; norm_num
      rw [hχ, Real.cos_pi_sub, hcosψ, hδ]; ring
  have hexpχ : Complex.exp (Complex.I * (χ : ℂ)) =
      reflectDelta (mabkDelta N) (Complex.exp (Complex.I * (ψ : ℂ))) := by
    rcases mabkDelta_eq_one_or_neg_one N hNeven hN with hδ | hδ
    · simp [χ, hδ, reflectDelta_one]
    · have hχ : χ = Real.pi - ψ := by dsimp only [χ]; rw [hδ]; norm_num
      rw [hχ, hδ, reflectDelta_neg_one]
      apply Complex.ext
      · rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_pi_sub, Real.sin_pi_sub]
        rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.neg_re, Complex.conj_re, Complex.add_re, Complex.ofReal_re,
          Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero]; ring
      · rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_pi_sub, Real.sin_pi_sub]
        rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.neg_im, Complex.conj_im, Complex.add_im, Complex.ofReal_im,
          Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one]; ring
  refine ⟨ghzStrategy_isProjective N (by omega) χ _ _, fun _ => rfl, ?_, ?_, ?_⟩
  · unfold upperBoundaryStrategy
    rw [ghzStrategy_parityExp]
    simpa only [Finset.sum_const_zero, sub_zero] using hcosχ
  · unfold upperBoundaryStrategy
    rw [ghzStrategy_mabkScore]
    simp only [Finset.sum_const_zero, sub_zero]
    rw [mabkP_alphaDiag N hNeven hN (mabkU N ψ), ← conj_cexp_I_mul_ofReal, hexpχ]
    have hmul_S : conj (reflectDelta (mabkDelta N) (Complex.exp (Complex.I * (ψ : ℂ)))) *
        ((mabkS N : ℂ) * reflectDelta (mabkDelta N) (mabkFcurve N (mabkU N ψ))) =
        (mabkS N : ℂ) * (conj (reflectDelta (mabkDelta N) (Complex.exp (Complex.I * (ψ : ℂ)))) *
          reflectDelta (mabkDelta N) (mabkFcurve N (mabkU N ψ))) := by ring
    rw [hmul_S, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      re_conj_mul_reflectDelta hδ2, conj_cexp_I_mul_ofReal]
    change mabkS N * projF N ψ (mabkU N ψ) = mabkF N γ
    rw [projF_at_u0]
    rfl
  · intro a
    unfold upperBoundaryStrategy
    rw [ghzStrategy_prob_zero]
    change (1 + paritySign a * Real.cos (χ - ∑ _k : Fin N, (0 : ℝ))) / (2 : ℝ) ^ N = _
    simp only [Finset.sum_const_zero, sub_zero, hcosχ]

/-- Literal Wooltorton-Brown-Colbeck Eq. (31) pure `N`-qubit GHZ strategy:
state `|Ψ_{π/2}⟩ = (|0^N⟩ + i|1^N⟩) / √2`, setting-0 angle `-φ`, setting-1 angle `θ_N(φ)`. -/
noncomputable def wbcStrategy (N : ℕ) (hN : 1 ≤ N) (φ : ℝ) : QuantumStrategy N :=
  ghzStrategy N hN (Real.pi / 2) (fun _ => -φ) (fun _ => wbcTheta N φ)

theorem wbcStrategy_spec (N : ℕ) (hN : 1 ≤ N) (φ : ℝ) :
    (wbcStrategy N hN φ).IsProjective ∧
    (∀ k, (wbcStrategy N hN φ).dim k = 2) ∧
    (wbcStrategy N hN φ).parityExp = -Real.sin ((N : ℝ) * φ) ∧
    (wbcStrategy N hN φ).mabkScore = wbcScore N φ ∧
    (∀ a : Fin N → Bool,
      (wbcStrategy N hN φ).prob (fun _ => false) a =
        (1 + paritySign a * (-Real.sin ((N : ℝ) * φ))) / (2 : ℝ) ^ N) ∧
    jointEntropy N ((wbcStrategy N hN φ).prob (fun _ => false)) =
      ((N : ℝ) - 1) + binEntropy ((1 - Real.sin ((N : ℝ) * φ)) / 2) := by
  have hsum : Real.pi / 2 - ∑ _k : Fin N, (-φ) = Real.pi / 2 + (N : ℝ) * φ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hcos : Real.cos (Real.pi / 2 + (N : ℝ) * φ) = -Real.sin ((N : ℝ) * φ) := by
    rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  refine ⟨ghzStrategy_isProjective N hN _ _ _, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · unfold wbcStrategy; rw [ghzStrategy_parityExp, hsum, hcos]
  · unfold wbcStrategy wbcScore
    rw [ghzStrategy_mabkScore, hsum]
    simp only [sub_neg_eq_add]
  · intro a
    unfold wbcStrategy
    rw [ghzStrategy_prob_zero, hsum, hcos]
  · have hprob : (wbcStrategy N hN φ).prob (fun _ => false) =
        fun a => (1 + paritySign a * (-Real.sin ((N : ℝ) * φ))) / (2 : ℝ) ^ N := by
      ext a; unfold wbcStrategy; rw [ghzStrategy_prob_zero, hsum, hcos]
    rw [hprob, jointEntropy_parity_uniform N hN]
    congr 2

/-- Pure `N`-qubit GHZ realization with uniform outputs (`p(a | 0^N) = 2^{-N}`, entropy `N`)
for EVERY MABK score `s ∈ [0, m_N^*]`. -/
theorem exists_uniform_ghzStrategy (N : ℕ) (_hNeven : Even N) (hN : 2 ≤ N)
    {s : ℝ} (hs0 : 0 ≤ s) (hsm : s ≤ mStar N) :
    ∃ α : ℝ,
      let S := ghzStrategy N (by omega) (Real.pi / 2) (fun _ => 0) (fun _ => α)
      S.IsProjective ∧ (∀ k, S.dim k = 2) ∧
      S.mabkScore = s ∧ S.parityExp = 0 ∧
      (∀ a : Fin N → Bool, S.prob (fun _ => false) a = 1 / (2 : ℝ) ^ N) ∧
      jointEntropy N (S.prob (fun _ => false)) = (N : ℝ) := by
  let g : ℝ → ℝ := fun α =>
    (Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) *
      mabkP N (fun _ => Complex.exp (Complex.I * (α : ℂ)))).re
  have hg_cont : Continuous g := by
    dsimp only [g]; unfold mabkP; fun_prop
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    have h1 : (fun _ : Fin N => Complex.exp (Complex.I * ((0 : ℝ) : ℂ))) = fun _ => (1 : ℂ) := by
      ext _; simp
    rw [h1]
    have hconj : conj (mabkP N (fun _ => (1 : ℂ))) = mabkP N (fun _ => (1 : ℂ)) := by
      rw [← mabkP_conj]; simp
    have him : (mabkP N (fun _ => (1 : ℂ))).im = 0 := by
      have h := congrArg Complex.im hconj
      simp only [Complex.conj_im] at h; linarith
    have hexp : Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) = -Complex.I := by
      rw [show -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -((Real.pi / 2 : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    rw [hexp]
    simp [him]
  have hg_star : g (wbcThetaStar N) = mStar N := by
    dsimp only [g, mStar, wbcScore, wbcTheta]
    simp
  have hmem : s ∈ Set.uIcc (g 0) (g (wbcThetaStar N)) := by
    rw [hg0, hg_star, Set.uIcc_of_le (hs0.trans hsm)]
    exact ⟨hs0, hsm⟩
  obtain ⟨α, _, hα⟩ := intermediate_value_uIcc hg_cont.continuousOn hmem
  refine ⟨α, ghzStrategy_isProjective N (by omega) _ _ _, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · rw [ghzStrategy_mabkScore]
    simpa only [Finset.sum_const_zero, sub_zero] using hα
  · rw [ghzStrategy_parityExp]
    simp [Real.cos_pi_div_two]
  · intro a
    rw [ghzStrategy_prob_zero]
    simp [Real.cos_pi_div_two]
  · have hprob : (ghzStrategy N (by omega) (Real.pi / 2) (fun _ => 0) (fun _ => α)).prob
        (fun _ => false) = fun _ => (1 : ℝ) / (2 : ℝ) ^ N := by
      ext a; rw [ghzStrategy_prob_zero]; simp [Real.cos_pi_div_two]
    rw [hprob, jointEntropy_uniform]

/-- Canonical bijection `Fin (m₁ + m₂) ≃ Fin m₁ ⊕ Fin m₂` for convex strategy mixtures. -/
def finAddEquiv (m₁ m₂ : ℕ) : Fin (m₁ + m₂) ≃ Fin m₁ ⊕ Fin m₂ where
  toFun i := if h : i.val < m₁ then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - m₁, by omega⟩
  invFun s := match s with
    | Sum.inl i => ⟨i.val, by omega⟩
    | Sum.inr j => ⟨m₁ + j.val, by omega⟩
  left_inv i := by
    dsimp only; split_ifs with h
    · ext; rfl
    · ext; dsimp only; omega
  right_inv s := by
    cases s with
    | inl i => simp [i.isLt]
    | inr j =>
      have h : ¬(m₁ + j.val < m₁) := by omega
      simp [h]

lemma posSemidef_fromBlocks_diag {m₁ m₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin m₁) ℂ} {B : Matrix (Fin m₂) (Fin m₂) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.fromBlocks A 0 0 B).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · simp only [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hA.isHermitian.eq,
      hB.isHermitian.eq, Matrix.conjTranspose_zero]
  · intro x
    let x₁ : Fin m₁ → ℂ := fun i => x (Sum.inl i)
    let x₂ : Fin m₂ → ℂ := fun j => x (Sum.inr j)
    have hsplit : star x ⬝ᵥ (Matrix.fromBlocks A 0 0 B *ᵥ x) =
        star x₁ ⬝ᵥ (A *ᵥ x₁) + star x₂ ⬝ᵥ (B *ᵥ x₂) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Pi.star_apply, x₁, x₂]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        congr 1; simp [Matrix.fromBlocks]
      · refine Finset.sum_congr rfl fun j _ => ?_
        congr 1; simp [Matrix.fromBlocks]
    rw [hsplit]
    exact add_nonneg (hA.dotProduct_mulVec_nonneg x₁) (hB.dotProduct_mulVec_nonneg x₂)

/-- Direct-sum binary POVM `P₁ ⊕ P₂` on `ℂ^{m₁ + m₂}`. -/
def BinaryPOVM.directSum {m₁ m₂ : ℕ} (P₁ : BinaryPOVM m₁) (P₂ : BinaryPOVM m₂) :
    BinaryPOVM (m₁ + m₂) where
  E0 := (Matrix.fromBlocks P₁.E0 0 0 P₂.E0).submatrix (finAddEquiv m₁ m₂) (finAddEquiv m₁ m₂)
  E1 := (Matrix.fromBlocks P₁.E1 0 0 P₂.E1).submatrix (finAddEquiv m₁ m₂) (finAddEquiv m₁ m₂)
  pos0 := by
    rw [Matrix.posSemidef_submatrix_equiv]
    exact posSemidef_fromBlocks_diag P₁.pos0 P₂.pos0
  pos1 := by
    rw [Matrix.posSemidef_submatrix_equiv]
    exact posSemidef_fromBlocks_diag P₁.pos1 P₂.pos1
  sum_eq_one := by
    ext i j
    simp only [Matrix.add_apply, Matrix.submatrix_apply, Matrix.one_apply,
      ← Equiv.apply_eq_iff_eq (finAddEquiv m₁ m₂)]
    cases finAddEquiv m₁ m₂ i <;> cases finAddEquiv m₁ m₂ j <;>
      simp [Matrix.fromBlocks, ← Matrix.add_apply, P₁.sum_eq_one, P₂.sum_eq_one, Matrix.one_apply]

/-- Convex mixture `(1 - t) S₁ + t S₂` of two finite-dimensional `N`-party quantum strategies
on block-sum local Hilbert spaces `ℂ^{d₁(k) + d₂(k)}`. -/
noncomputable def mixStrategy {N : ℕ} (S₁ S₂ : QuantumStrategy N) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : QuantumStrategy N :=
  let liftL : TensorIdx S₁.dim → TensorIdx (fun k => S₁.dim k + S₂.dim k) :=
    fun i k => ⟨(i k).val, by have := (i k).isLt; dsimp only; omega⟩
  let liftR : TensorIdx S₂.dim → TensorIdx (fun k => S₁.dim k + S₂.dim k) :=
    fun j k => ⟨S₁.dim k + (j k).val, by have := (j k).isLt; dsimp only; omega⟩
  have hL_inj : Function.Injective liftL := by
    intro i j h; ext k
    have hk := congrArg Fin.val (congrFun h k)
    exact hk
  have hR_inj : Function.Injective liftR := by
    intro i j h; ext k
    have hk := congrArg Fin.val (congrFun h k)
    simp only [liftR] at hk; omega
  { dim := fun k => S₁.dim k + S₂.dim k
    dim_pos := fun k => by have := S₁.dim_pos k; omega
    povm := fun k x => (S₁.povm k x).directSum (S₂.povm k x)
    state :=
      { mat := ((1 - t : ℝ) : ℂ) • (isometryMat liftL * S₁.state.mat * (isometryMat liftL)ᴴ) +
          (t : ℂ) • (isometryMat liftR * S₂.state.mat * (isometryMat liftR)ᴴ)
        pos :=
          ((S₁.state.pos.mul_mul_conjTranspose_same _).smul
            (Complex.nonneg_iff.mpr ⟨by simp; linarith, by simp⟩)).add
          ((S₂.state.pos.mul_mul_conjTranspose_same _).smul
            (Complex.nonneg_iff.mpr ⟨by simp; linarith, by simp⟩))
        trace_eq_one := by
          rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
            Matrix.trace_mul_cycle, isometryMat_conjTranspose_mul_self hL_inj, one_mul,
            S₁.state.trace_eq_one,
            Matrix.trace_mul_cycle, isometryMat_conjTranspose_mul_self hR_inj, one_mul,
            S₂.state.trace_eq_one]
          push_cast; ring } }

lemma mixStrategy_correlator_trace {N : ℕ} (S₁ S₂ : QuantumStrategy N) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x : Fin N → Bool) :
    ((mixStrategy S₁ S₂ ht0 ht1).state.mat * (mixStrategy S₁ S₂ ht0 ht1).correlatorOp x).trace =
      ((1 - t : ℝ) : ℂ) * (S₁.state.mat * S₁.correlatorOp x).trace +
        (t : ℂ) * (S₂.state.mat * S₂.correlatorOp x).trace := by
  unfold mixStrategy
  dsimp only
  rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
    trace_isometry_lift, trace_isometry_lift]
  congr 2
  · congr 2; ext i j
    simp only [Matrix.submatrix_apply, QuantumStrategy.correlatorOp, QuantumStrategy.obsOp,
      tensorProd_apply, BinaryPOVM.obs, BinaryPOVM.directSum, Matrix.sub_apply]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hL : finAddEquiv (S₁.dim k) (S₂.dim k) ⟨(i k).val, by omega⟩ = Sum.inl (i k) := by
      simp [finAddEquiv, (i k).isLt]
    have hLj : finAddEquiv (S₁.dim k) (S₂.dim k) ⟨(j k).val, by omega⟩ = Sum.inl (j k) := by
      simp [finAddEquiv, (j k).isLt]
    simp [hL, hLj]
  · congr 2; ext i j
    simp only [Matrix.submatrix_apply, QuantumStrategy.correlatorOp, QuantumStrategy.obsOp,
      tensorProd_apply, BinaryPOVM.obs, BinaryPOVM.directSum, Matrix.sub_apply]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hR : finAddEquiv (S₁.dim k) (S₂.dim k) ⟨S₁.dim k + (i k).val, by omega⟩ = Sum.inr (i k) := by
      have h : ¬(S₁.dim k + (i k).val < S₁.dim k) := by omega
      simp [finAddEquiv, h]
    have hRj : finAddEquiv (S₁.dim k) (S₂.dim k) ⟨S₁.dim k + (j k).val, by omega⟩ = Sum.inr (j k) := by
      have h : ¬(S₁.dim k + (j k).val < S₁.dim k) := by omega
      simp [finAddEquiv, h]
    simp [hR, hRj]

lemma mixStrategy_parityExp {N : ℕ} (S₁ S₂ : QuantumStrategy N) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (mixStrategy S₁ S₂ ht0 ht1).parityExp = (1 - t) * S₁.parityExp + t * S₂.parityExp := by
  unfold QuantumStrategy.parityExp QuantumStrategy.parityOp
  rw [mixStrategy_correlator_trace]
  simp [Complex.add_re, Complex.mul_re]

lemma mixStrategy_mabkScore {N : ℕ} (S₁ S₂ : QuantumStrategy N) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (mixStrategy S₁ S₂ ht0 ht1).mabkScore = (1 - t) * S₁.mabkScore + t * S₂.mabkScore := by
  unfold QuantumStrategy.mabkScore QuantumStrategy.mabkOp
  simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  simp_rw [mixStrategy_correlator_trace]
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.add_re]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_; ring

/-- **Full-region quantum attainability (Theorem 1(b)):**
Every pair `(γ, s)` with `γ ∈ [-1, 1]` and `-F(-γ) ≤ s ≤ F(γ)` is attained by an explicit
finite-dimensional `N`-party quantum strategy. -/
theorem exists_strategy_of_mem_region (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N)
    {γ s : ℝ} (hlo : -1 ≤ γ) (hhi : γ ≤ 1)
    (hs_lo : -mabkF N (-γ) ≤ s) (hs_hi : s ≤ mabkF N γ) :
    ∃ S : QuantumStrategy N, S.parityExp = γ ∧ S.mabkScore = s := by
  let S_hi := upperBoundaryStrategy N hN γ
  let S_lo := (upperBoundaryStrategy N hN (-γ)).negate (by omega)
  have hS_hi := upperBoundaryStrategy_spec N hNeven hN hlo hhi
  have hS_lo_base := upperBoundaryStrategy_spec N hNeven hN (γ := -γ) (by linarith) (by linarith)
  have hS_lo_par : S_lo.parityExp = γ := by
    dsimp only [S_lo]; rw [QuantumStrategy.negate_parityExp, hS_lo_base.2.2.1]; ring
  have hS_lo_sc : S_lo.mabkScore = -mabkF N (-γ) := by
    dsimp only [S_lo]; rw [QuantumStrategy.negate_mabkScore, hS_lo_base.2.2.2.1]
  by_cases hgap : mabkF N γ = -mabkF N (-γ)
  · refine ⟨S_hi, hS_hi.2.2.1, ?_⟩; linarith
  · have hden : 0 < mabkF N γ - (-mabkF N (-γ)) := by
      have hge : -mabkF N (-γ) ≤ mabkF N γ := by linarith
      exact lt_of_le_of_ne (by linarith) (by intro h0; exact hgap (by linarith))
    set t := (s - (-mabkF N (-γ))) / (mabkF N γ - (-mabkF N (-γ)))
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
    refine ⟨mixStrategy S_lo S_hi ht0 ht1, ?_, ?_⟩
    · rw [mixStrategy_parityExp, hS_lo_par, hS_hi.2.2.1]; ring
    · rw [mixStrategy_mabkScore, hS_lo_sc, hS_hi.2.2.2.1]
      dsimp only [t]; field_simp [hden.ne']; ring

end WooltortonMabk
