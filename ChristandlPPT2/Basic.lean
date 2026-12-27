module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Core Definitions and Matrix-Analysis Primitives for `ChristandlPPT2`

This module defines the fundamental objects of the `d = 4` Clifford-`sp(2)` `PPT^2` framework:
- `Mat d`, `BiMat d₁ d₂`, Loewner order `LoewnerLE`, Kronecker products `kron` and `kronRect`,
- partial transposes `partialTransposeB`/`partialTransposeA`, partial traces `partialTraceB`/`partialTraceA`,
- unnormalized Choi matrix `choi`, Hilbert-Schmidt adjoint `adjointMap`, congruence `adMap`,
- `IsCP`, `IsCoCP`, `IsPPT`, `IsSeparable`, `IsEntanglementBreaking`,
- spectral functional calculus (`hermFunc`, `psdSqrt`, `psdPinv`, `psdInvSqrt`, `psdProj`) and
  canonical spectral range compression onto `ran(M)`,
- nuclear norm `nuclearNorm`, realignment `realign`, `ccnrNorm`, and `cmcVal`.
-/

@[expose] public section

namespace ChristandlPPT2

open scoped Matrix BigOperators ComplexOrder

/-- Complex `d × d` matrices. -/
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- Complex bipartite `(d₁ × d₂) × (d₁ × d₂)` matrices. -/
abbrev BiMat (d₁ d₂ : ℕ) := Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ

/-- Loewner order `X ≼ Y` defined by `(Y - X).PosSemidef`. -/
def LoewnerLE {n : Type*} [Fintype n] [DecidableEq n]
    (X Y : Matrix n n ℂ) : Prop :=
  (Y - X).PosSemidef

/-- Rectangular Kronecker product `A ⊗ B`. -/
def kronRect {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ) :
    Matrix (Fin m₁ × Fin m₂) (Fin n₁ × Fin n₂) ℂ :=
  Matrix.kroneckerMap (· * ·) A B

/-- Square Kronecker product `A ⊗ B` on `BiMat d₁ d₂`. -/
def kron {d₁ d₂ : ℕ} (A : Mat d₁) (B : Mat d₂) : BiMat d₁ d₂ :=
  kronRect A B

/-- Partial transpose on the second subsystem `X^{T_B}`. -/
def partialTransposeB {d₁ d₂ : ℕ} (X : BiMat d₁ d₂) : BiMat d₁ d₂ :=
  fun (i, a) (j, b) => X (i, b) (j, a)

/-- Partial transpose on the first subsystem `X^{T_A}`. -/
def partialTransposeA {d₁ d₂ : ℕ} (X : BiMat d₁ d₂) : BiMat d₁ d₂ :=
  fun (i, a) (j, b) => X (j, a) (i, b)

/-- Partial trace over the second subsystem `Tr_B(X)`. -/
def partialTraceB {d₁ d₂ : ℕ} (X : BiMat d₁ d₂) : Mat d₁ :=
  fun i j => ∑ a : Fin d₂, X (i, a) (j, a)

/-- Partial trace over the first subsystem `Tr_A(X)`. -/
def partialTraceA {d₁ d₂ : ℕ} (X : BiMat d₁ d₂) : Mat d₂ :=
  fun a b => ∑ i : Fin d₁, X (i, a) (i, b)

/-- Tensor-factor swap on `BiMat d₁ d₂ → BiMat d₂ d₁`. -/
def swapBi {d₁ d₂ : ℕ} (X : BiMat d₁ d₂) : BiMat d₂ d₁ :=
  fun (a, i) (b, j) => X (i, a) (j, b)

/-- Unnormalized Choi matrix `C_Φ = ∑_{i,j} E_{ij} ⊗ Φ(E_{ij})`. -/
def choi {d₁ d₂ : ℕ} (Φ : Mat d₁ →ₗ[ℂ] Mat d₂) : BiMat d₁ d₂ :=
  fun (i, a) (j, b) => Φ (Matrix.single i j 1) a b

/-- Hilbert-Schmidt adjoint `Φ^* : Mat d₂ →ₗ[ℂ] Mat d₁` satisfying
`Tr(Yᴴ Φ(X)) = Tr((Φ^* Y)ᴴ X)`. -/
def adjointMap {d₁ d₂ : ℕ} (Φ : Mat d₁ →ₗ[ℂ] Mat d₂) : Mat d₂ →ₗ[ℂ] Mat d₁ where
  toFun Y i j := ((Φ (Matrix.single i j 1))ᴴ * Y).trace
  map_add' Y₁ Y₂ := by
    ext i j
    change ((Φ (Matrix.single i j 1))ᴴ * (Y₁ + Y₂)).trace =
      ((Φ (Matrix.single i j 1))ᴴ * Y₁).trace + ((Φ (Matrix.single i j 1))ᴴ * Y₂).trace
    rw [Matrix.mul_add, Matrix.trace_add]
  map_smul' c Y := by
    ext i j
    change ((Φ (Matrix.single i j 1))ᴴ * (c • Y)).trace =
      c * ((Φ (Matrix.single i j 1))ᴴ * Y).trace
    simp [Matrix.trace_smul]

/-- Congruence linear map `Ad_T(X) = T X Tᴴ`. -/
def adMap {m n : ℕ} (T : Matrix (Fin m) (Fin n) ℂ) : Mat n →ₗ[ℂ] Mat m where
  toFun X := T * X * Tᴴ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp [Matrix.mul_smul, Matrix.smul_mul]

/-- Transpose linear map `X ↦ Xᵀ`. -/
def transposeMap (d : ℕ) : Mat d →ₗ[ℂ] Mat d where
  toFun X := Xᵀ
  map_add' _ _ := Matrix.transpose_add _ _
  map_smul' _ _ := Matrix.transpose_smul _ _

/-- Complete positivity (`C_Φ ⪰ 0`). -/
def IsCP {d₁ d₂ : ℕ} (Φ : Mat d₁ →ₗ[ℂ] Mat d₂) : Prop :=
  (choi Φ).PosSemidef

/-- Complete copositivity (`C_Φ^{T_B} ⪰ 0`). -/
def IsCoCP {d₁ d₂ : ℕ} (Φ : Mat d₁ →ₗ[ℂ] Mat d₂) : Prop :=
  (partialTransposeB (choi Φ)).PosSemidef

/-- Positive-partial-transpose (PPT) linear map: both CP and co-CP. -/
def IsPPT {d₁ d₂ : ℕ} (Φ : Mat d₁ →ₗ[ℂ] Mat d₂) : Prop :=
  IsCP Φ ∧ IsCoCP Φ

/-- Separability of a bipartite operator `W ∈ Sep(ℂ^{d₁} ⊗ ℂ^{d₂})`. -/
def IsSeparable {d₁ d₂ : ℕ} (W : BiMat d₁ d₂) : Prop :=
  ∃ (N : ℕ) (P : Fin N → Mat d₁) (Q : Fin N → Mat d₂),
    (∀ ℓ, (P ℓ).PosSemidef) ∧ (∀ ℓ, (Q ℓ).PosSemidef) ∧
    W = ∑ ℓ : Fin N, kron (P ℓ) (Q ℓ)

/-- Entanglement-breaking linear map (`C_Φ ∈ Sep`). -/
def IsEntanglementBreaking {d₁ d₂ : ℕ} (Φ : Mat d₁ →ₗ[ℂ] Mat d₂) : Prop :=
  IsSeparable (choi Φ)

/-- Realignment map `R(X)_{(i,j),(a,b)} = X_{(i,a),(j,b)}` for CCNR / CMC. -/
def realign {d₁ d₂ : ℕ} (X : BiMat d₁ d₂) : Matrix (Fin d₁ × Fin d₁) (Fin d₂ × Fin d₂) ℂ :=
  fun (i, j) (a, b) => X (i, a) (j, b)

/-- Schatten-1 nuclear norm `‖A‖₁ = ∑_i √(λ_i(Aᴴ A))`. -/
noncomputable def nuclearNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : ℝ :=
  ∑ i : n, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i)

/-- Computable Cross-Norm / Realignment (CCNR) value `‖R(ρ)‖₁`. -/
noncomputable def ccnrNorm {d₁ d₂ : ℕ} (ρ : BiMat d₁ d₂) : ℝ :=
  nuclearNorm (realign ρ)

/-- Covariance Matrix Criterion (CMC) value
`‖R(ρ - ρ_A ⊗ ρ_B)‖₁ - √((1 - Tr(ρ_A²))(1 - Tr(ρ_B²)))`. -/
noncomputable def cmcVal {d₁ d₂ : ℕ} (ρ : BiMat d₁ d₂) : ℝ :=
  ccnrNorm (ρ - kron (partialTraceB ρ) (partialTraceA ρ)) -
    Real.sqrt ((1 - Complex.re ((partialTraceB ρ * partialTraceB ρ).trace)) *
      (1 - Complex.re ((partialTraceA ρ * partialTraceA ρ).trace)))

/-! ### Complex order helpers and basic Loewner order lemmas -/

lemma complex_ofReal_nonneg {c : ℝ} (hc : 0 ≤ c) : (0 : ℂ) ≤ (c : ℂ) := by
  rw [Complex.le_def]; exact ⟨by simpa using hc, by simp⟩

lemma complex_ofReal_pos {c : ℝ} (hc : 0 < c) : (0 : ℂ) < (c : ℂ) := by
  rw [Complex.lt_def]; exact ⟨by simpa using hc, by simp⟩

lemma loewnerLE_refl {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) :
    LoewnerLE X X := by
  simp [LoewnerLE, Matrix.PosSemidef.zero]

lemma loewnerLE_trans {n : Type*} [Fintype n] [DecidableEq n] {X Y Z : Matrix n n ℂ}
    (h1 : LoewnerLE X Y) (h2 : LoewnerLE Y Z) : LoewnerLE X Z := by
  have h : Z - X = (Z - Y) + (Y - X) := by abel
  rw [LoewnerLE, h]
  exact h2.add h1

lemma loewnerLE_add {n : Type*} [Fintype n] [DecidableEq n] {X₁ Y₁ X₂ Y₂ : Matrix n n ℂ}
    (h1 : LoewnerLE X₁ Y₁) (h2 : LoewnerLE X₂ Y₂) : LoewnerLE (X₁ + X₂) (Y₁ + Y₂) := by
  have h : (Y₁ + Y₂) - (X₁ + X₂) = (Y₁ - X₁) + (Y₂ - X₂) := by abel
  rw [LoewnerLE, h]
  exact h1.add h2

lemma loewnerLE_smul_of_nonneg {n : Type*} [Fintype n] [DecidableEq n] {X Y : Matrix n n ℂ}
    {c : ℝ} (hc : 0 ≤ c) (h : LoewnerLE X Y) : LoewnerLE (c • X) (c • Y) := by
  have hsub : c • Y - c • X = (c : ℂ) • (Y - X) := by
    ext i j
    simp [Matrix.smul_apply, Complex.real_smul]
    ring
  rw [LoewnerLE, hsub]
  exact h.smul (complex_ofReal_nonneg hc)

lemma loewnerLE_conj {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {X Y : Matrix n n ℂ} (h : LoewnerLE X Y) (B : Matrix m n ℂ) :
    LoewnerLE (B * X * Bᴴ) (B * Y * Bᴴ) := by
  have hsub : B * Y * Bᴴ - B * X * Bᴴ = B * (Y - X) * Bᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [LoewnerLE, hsub]
  exact h.mul_mul_conjTranspose_same B

lemma loewnerLE_conj' {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {X Y : Matrix m m ℂ} (h : LoewnerLE X Y) (B : Matrix m n ℂ) :
    LoewnerLE (Bᴴ * X * B) (Bᴴ * Y * B) := by
  have hsub : Bᴴ * Y * B - Bᴴ * X * B = Bᴴ * (Y - X) * B := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [LoewnerLE, hsub]
  exact h.conjTranspose_mul_mul_same B

lemma loewnerLE_transpose {n : Type*} [Fintype n] [DecidableEq n] {X Y : Matrix n n ℂ}
    (h : LoewnerLE X Y) : LoewnerLE Xᵀ Yᵀ := by
  rw [LoewnerLE, ← Matrix.transpose_sub]
  exact h.transpose

lemma loewnerLE_of_posSemidef_zero {n : Type*} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ}
    (h : X.PosSemidef) : LoewnerLE 0 X := by
  simpa [LoewnerLE] using h

lemma posSemidef_of_loewnerLE_zero {n : Type*} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ}
    (h : LoewnerLE 0 X) : X.PosSemidef := by
  simpa [LoewnerLE] using h

lemma posSemidef_real_smul {n : Type*} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ}
    {c : ℝ} (hc : 0 ≤ c) (hX : X.PosSemidef) : (c • X).PosSemidef := by
  have h : c • X = (c : ℂ) • X := by ext i j; simp [Complex.real_smul]
  rw [h]
  exact hX.smul (complex_ofReal_nonneg hc)

lemma posSemidef_re_dotProduct_eq_dotProduct {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) (x : n → ℂ) :
    ((Complex.re (star x ⬝ᵥ (M *ᵥ x)) : ℝ) : ℂ) = star x ⬝ᵥ (M *ᵥ x) := by
  have hstar : star (star x ⬝ᵥ (M *ᵥ x)) = star x ⬝ᵥ (M *ᵥ x) := by
    calc
      star (star x ⬝ᵥ (M *ᵥ x)) = star (M *ᵥ x) ⬝ᵥ x := by
        rw [Matrix.star_dotProduct, star_star]
      _ = (star x ᵥ* Mᴴ) ⬝ᵥ x := by rw [Matrix.star_mulVec]
      _ = (star x ᵥ* M) ⬝ᵥ x := by rw [hM.eq]
      _ = star x ⬝ᵥ (M *ᵥ x) := (Matrix.dotProduct_mulVec (star x) M x).symm
  have him : Complex.im (star x ⬝ᵥ (M *ᵥ x)) = 0 := by
    have hconj : starRingEnd ℂ (star x ⬝ᵥ (M *ᵥ x)) = star x ⬝ᵥ (M *ᵥ x) := hstar
    have := congrArg Complex.im hconj
    simp only [Complex.conj_im] at this
    linarith
  exact Complex.ext rfl (by simp [him])

lemma posSemidef_iff_re_dotProduct_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} :
    M.PosSemidef ↔ M.IsHermitian ∧ ∀ x : n → ℂ, 0 ≤ Complex.re (star x ⬝ᵥ (M *ᵥ x)) := by
  constructor
  · intro hM
    exact ⟨hM.isHermitian, fun x => hM.re_dotProduct_nonneg x⟩
  · rintro ⟨hH, hre⟩
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
    rw [← posSemidef_re_dotProduct_eq_dotProduct hH x]
    exact complex_ofReal_nonneg (hre x)

lemma posDef_iff_re_dotProduct_pos {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} :
    M.PosDef ↔ M.IsHermitian ∧ ∀ x : n → ℂ, x ≠ 0 → 0 < Complex.re (star x ⬝ᵥ (M *ᵥ x)) := by
  constructor
  · intro hM
    exact ⟨hM.isHermitian, fun x hx => hM.re_dotProduct_pos hx⟩
  · rintro ⟨hH, hre⟩
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx => ?_
    rw [← posSemidef_re_dotProduct_eq_dotProduct hH x]
    exact complex_ofReal_pos (hre x hx)

lemma loewnerLE_antisymm {n : Type*} [Fintype n] [DecidableEq n] {X Y : Matrix n n ℂ}
    (h1 : LoewnerLE X Y) (h2 : LoewnerLE Y X) : X = Y := by
  have htr : (Y - X).trace = 0 := by
    have hneg : X - Y = -(Y - X) := by abel
    have htr1 : 0 ≤ (Y - X).trace := h1.trace_nonneg
    have htr2 : 0 ≤ (-(Y - X)).trace := hneg ▸ h2.trace_nonneg
    rw [Matrix.trace_neg] at htr2
    exact le_antisymm (neg_nonneg.mp htr2) htr1
  have hz : Y - X = 0 := (Matrix.PosSemidef.trace_eq_zero_iff h1).mp htr
  exact (sub_eq_zero.mp hz).symm

lemma continuous_matrix_entry {m n : Type*} (i : m) (j : n) :
    Continuous (fun M : Matrix m n ℂ => M i j) :=
  (continuous_apply j).comp (continuous_apply (A := fun _ : m => n → ℂ) i)

lemma isClosed_posSemidef (n : Type*) [Fintype n] [DecidableEq n] :
    IsClosed {M : Matrix n n ℂ | M.PosSemidef} := by
  have heq : {M : Matrix n n ℂ | M.PosSemidef} =
      {M : Matrix n n ℂ | Mᴴ = M} ∩
      ⋂ x : n → ℂ, {M : Matrix n n ℂ | 0 ≤ Complex.re (star x ⬝ᵥ (M *ᵥ x))} := by
    ext M
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      posSemidef_iff_re_dotProduct_nonneg, Matrix.IsHermitian]
  rw [heq]
  refine IsClosed.inter ?_ (isClosed_iInter fun x => ?_)
  · have hcont : Continuous (fun M : Matrix n n ℂ => Mᴴ) :=
      continuous_pi fun i => continuous_pi fun j =>
        continuous_star.comp (continuous_matrix_entry j i)
    exact isClosed_eq hcont continuous_id
  · have hcont : Continuous (fun M : Matrix n n ℂ => Complex.re (star x ⬝ᵥ (M *ᵥ x))) := by
      refine Complex.continuous_re.comp ?_
      simp only [dotProduct, Matrix.mulVec]
      refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
      refine continuous_finsetSum _ fun j _ => ?_
      exact (continuous_matrix_entry i j).mul continuous_const
    exact isClosed_le continuous_const hcont

/-! ### Spectral functional calculus and range compression for PSD matrices -/

/-- Real functional calculus `f(M)` for a Hermitian matrix `M` via its eigenvector unitary. -/
noncomputable def hermFunc {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.IsHermitian) (f : ℝ → ℝ) : Matrix n n ℂ :=
  (hM.eigenvectorUnitary : Matrix n n ℂ) *
    Matrix.diagonal (fun i => (f (hM.eigenvalues i) : ℂ)) *
    (hM.eigenvectorUnitary : Matrix n n ℂ)ᴴ

/-- Principal square root `M^{1/2}` of a PSD matrix. -/
noncomputable def psdSqrt {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.PosSemidef) : Matrix n n ℂ :=
  hermFunc M hM.isHermitian Real.sqrt

/-- Moore-Penrose pseudoinverse `M^+` of a PSD matrix. -/
noncomputable def psdPinv {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.PosSemidef) : Matrix n n ℂ :=
  hermFunc M hM.isHermitian (fun x => if 0 < x then x⁻¹ else 0)

/-- Pseudoinverse square root `M^{+1/2}` of a PSD matrix. -/
noncomputable def psdInvSqrt {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.PosSemidef) : Matrix n n ℂ :=
  hermFunc M hM.isHermitian (fun x => if 0 < x then (Real.sqrt x)⁻¹ else 0)

/-- Orthogonal projection `P_{ran(M)}` onto the range of a PSD matrix. -/
noncomputable def psdProj {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.PosSemidef) : Matrix n n ℂ :=
  hermFunc M hM.isHermitian (fun x => if 0 < x then 1 else 0)

lemma hermFunc_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.IsHermitian) (f : ℝ → ℝ) :
    (hermFunc M hM f).IsHermitian := by
  change (hermFunc M hM f)ᴴ = hermFunc M hM f
  unfold hermFunc
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2
  ext i j
  by_cases hij : i = j <;> simp [hij]

lemma hermFunc_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ i, 0 ≤ f (hM.eigenvalues i)) : (hermFunc M hM f).PosSemidef := by
  unfold hermFunc
  have hdiag : (Matrix.diagonal (fun i => (f (hM.eigenvalues i) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact complex_ofReal_nonneg (hf i)
  exact hdiag.mul_mul_conjTranspose_same _

lemma hermFunc_mul {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.IsHermitian) (f g : ℝ → ℝ) :
    hermFunc M hM f * hermFunc M hM g = hermFunc M hM (fun x => f x * g x) := by
  unfold hermFunc
  let U : Matrix n n ℂ := hM.eigenvectorUnitary
  have hUU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hM.eigenvectorUnitary
  calc
    U * Matrix.diagonal (fun i => (f (hM.eigenvalues i) : ℂ)) * Uᴴ *
      (U * Matrix.diagonal (fun i => (g (hM.eigenvalues i) : ℂ)) * Uᴴ)
      = U * Matrix.diagonal (fun i => (f (hM.eigenvalues i) : ℂ)) * (Uᴴ * U) *
          Matrix.diagonal (fun i => (g (hM.eigenvalues i) : ℂ)) * Uᴴ := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i => (f (hM.eigenvalues i) : ℂ)) *
          Matrix.diagonal (fun i => (g (hM.eigenvalues i) : ℂ))) * Uᴴ := by
          rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => ((f (hM.eigenvalues i) * g (hM.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2; ext i j; by_cases hij : i = j <;> simp [hij]

lemma hermFunc_sub {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.IsHermitian) (f g : ℝ → ℝ) :
    hermFunc M hM f - hermFunc M hM g = hermFunc M hM (fun x => f x - g x) := by
  unfold hermFunc
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

lemma hermFunc_id {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.IsHermitian) : hermFunc M hM id = M := by
  have hspec := hM.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  simpa [hermFunc, Matrix.star_eq_conjTranspose, Function.comp_def] using hspec.symm

lemma hermFunc_one {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.IsHermitian) : hermFunc M hM (fun _ => 1) = 1 := by
  unfold hermFunc
  have hdiag : Matrix.diagonal (fun _ : n => ((1 : ℝ) : ℂ)) = (1 : Matrix n n ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [hdiag, Matrix.mul_one]
  simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hM.eigenvectorUnitary

lemma hermFunc_congr {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.IsHermitian) {f g : ℝ → ℝ}
    (h : ∀ i, f (hM.eigenvalues i) = g (hM.eigenvalues i)) :
    hermFunc M hM f = hermFunc M hM g := by
  unfold hermFunc
  congr 2
  ext i j
  by_cases hij : i = j <;> simp [hij, h]

lemma psdSqrt_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.PosSemidef) : (psdSqrt M hM).IsHermitian :=
  hermFunc_isHermitian M hM.isHermitian _

lemma psdSqrt_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.PosSemidef) : (psdSqrt M hM).PosSemidef :=
  hermFunc_posSemidef M hM.isHermitian fun _ => Real.sqrt_nonneg _

lemma psdSqrt_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.PosSemidef) : psdSqrt M hM * psdSqrt M hM = M := by
  rw [psdSqrt, hermFunc_mul]
  rw [hermFunc_congr M hM.isHermitian (g := id) fun i => Real.mul_self_sqrt (hM.eigenvalues_nonneg i)]
  exact hermFunc_id M hM.isHermitian

lemma psdPinv_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.PosSemidef) : (psdPinv M hM).IsHermitian :=
  hermFunc_isHermitian M hM.isHermitian _

lemma psdPinv_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.PosSemidef) : (psdPinv M hM).PosSemidef :=
  hermFunc_posSemidef M hM.isHermitian fun i => by
    split_ifs with h
    · exact inv_nonneg.mpr (le_of_lt h)
    · exact le_rfl

lemma psdInvSqrt_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.PosSemidef) : (psdInvSqrt M hM).IsHermitian :=
  hermFunc_isHermitian M hM.isHermitian _

lemma psdInvSqrt_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.PosSemidef) : psdInvSqrt M hM * psdInvSqrt M hM = psdPinv M hM := by
  rw [psdInvSqrt, hermFunc_mul, psdPinv]
  refine hermFunc_congr M hM.isHermitian fun i => ?_
  split_ifs with h
  · rw [← mul_inv, Real.mul_self_sqrt (le_of_lt h)]
  · ring

lemma psdProj_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.PosSemidef) : (psdProj M hM).IsHermitian :=
  hermFunc_isHermitian M hM.isHermitian _

lemma psdSqrt_mul_psdInvSqrt {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.PosSemidef) : psdSqrt M hM * psdInvSqrt M hM = psdProj M hM := by
  rw [psdSqrt, psdInvSqrt, hermFunc_mul, psdProj]
  refine hermFunc_congr M hM.isHermitian fun i => ?_
  split_ifs with h
  · exact mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr h))
  · simp

lemma psdInvSqrt_mul_psdSqrt {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.PosSemidef) : psdInvSqrt M hM * psdSqrt M hM = psdProj M hM := by
  rw [psdSqrt, psdInvSqrt, hermFunc_mul, psdProj]
  refine hermFunc_congr M hM.isHermitian fun i => ?_
  split_ifs with h
  · exact inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr h))
  · simp

lemma psdPinv_mul_self_mul_psdPinv {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.PosSemidef) :
    psdPinv M hM * M * psdPinv M hM = psdPinv M hM := by
  conv_lhs => arg 1; arg 2; rw [← hermFunc_id M hM.isHermitian]
  rw [psdPinv, hermFunc_mul, hermFunc_mul]
  refine hermFunc_congr M hM.isHermitian fun i => ?_
  split_ifs with h
  · change (hM.1.eigenvalues i)⁻¹ * hM.1.eigenvalues i * (hM.1.eigenvalues i)⁻¹ = (hM.1.eigenvalues i)⁻¹
    field_simp [ne_of_gt h]
  · simp

lemma psdPinv_mul_self_eq_psdProj {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.PosSemidef) :
    psdPinv M hM * M = psdProj M hM := by
  conv_lhs => arg 2; rw [← hermFunc_id M hM.isHermitian]
  rw [psdPinv, hermFunc_mul, psdProj]
  refine hermFunc_congr M hM.isHermitian fun i => ?_
  split_ifs with h
  · exact inv_mul_cancel₀ (ne_of_gt h)
  · simp

lemma self_mul_psdPinv_eq_psdProj {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.PosSemidef) :
    M * psdPinv M hM = psdProj M hM := by
  conv_lhs => arg 1; rw [← hermFunc_id M hM.isHermitian]
  rw [psdPinv, hermFunc_mul, psdProj]
  refine hermFunc_congr M hM.isHermitian fun i => ?_
  split_ifs with h
  · exact mul_inv_cancel₀ (ne_of_gt h)
  · simp

lemma psdPinv_eq_inv_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.PosDef) :
    psdPinv M hM.posSemidef = M⁻¹ := by
  have h1 : psdPinv M hM.posSemidef * M = 1 := by
    rw [psdPinv_mul_self_eq_psdProj, psdProj]
    rw [hermFunc_congr M hM.isHermitian (g := fun _ => 1) fun i => by
      simp [hM.eigenvalues_pos i]]
    exact hermFunc_one M hM.isHermitian
  exact (Matrix.inv_eq_left_inv h1).symm

/-- For a PSD matrix `M`, `⟨x, M x⟩ = 0` iff `M x = 0`. -/
lemma posSemidef_mulVec_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) (x : n → ℂ) :
    star x ⬝ᵥ (M *ᵥ x) = 0 ↔ M *ᵥ x = 0 := by
  constructor
  · intro h0
    let S := psdSqrt M hM
    have hS_sq : S * S = M := psdSqrt_mul_self M hM
    have hSH : Sᴴ = S := (psdSqrt_isHermitian M hM).eq
    have hnorm : star (S *ᵥ x) ⬝ᵥ (S *ᵥ x) = 0 := by
      calc
        star (S *ᵥ x) ⬝ᵥ (S *ᵥ x) = (star x ᵥ* Sᴴ) ⬝ᵥ (S *ᵥ x) := by
          rw [Matrix.star_mulVec]
        _ = star x ⬝ᵥ (Sᴴ *ᵥ (S *ᵥ x)) := (Matrix.dotProduct_mulVec (star x) Sᴴ (S *ᵥ x)).symm
        _ = star x ⬝ᵥ ((Sᴴ * S) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
        _ = star x ⬝ᵥ (M *ᵥ x) := by rw [hSH, hS_sq]
        _ = 0 := h0
    have hSx : S *ᵥ x = 0 := by
      have hsum : ∑ i : n, Complex.normSq ((S *ᵥ x) i) = 0 := by
        have hre := congrArg Complex.re hnorm
        simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at hre
        have hterm : ∀ i : n, Complex.re (star ((S *ᵥ x) i) * (S *ᵥ x) i) =
            Complex.normSq ((S *ᵥ x) i) := fun i => by
          rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
          ring
        simpa only [hterm] using hre
      ext i
      exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => Complex.normSq_nonneg _)).mp hsum i (Finset.mem_univ i))
    calc
      M *ᵥ x = (S * S) *ᵥ x := by rw [hS_sq]
      _ = S *ᵥ (S *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hSx, Matrix.mulVec_zero]
  · intro h0; rw [h0, dotProduct_zero]

lemma psdProj_mul_eq_self_of_ker_le {n : Type*} [Fintype n] [DecidableEq n]
    {M A : Matrix n n ℂ} (hM : M.PosSemidef) (hA : A.IsHermitian)
    (hker : ∀ v, M *ᵥ v = 0 → A *ᵥ v = 0) :
    A * psdProj M hM = A ∧ psdProj M hM * A = A := by
  have h1 : A * (1 - psdProj M hM) = 0 := by
    ext i j
    have hcol : (A * (1 - psdProj M hM)) *ᵥ Pi.single j 1 = 0 := by
      rw [← Matrix.mulVec_mulVec]
      apply hker
      rw [Matrix.mulVec_mulVec]
      have hM0 : M * (1 - psdProj M hM) = 0 := by
        rw [Matrix.mul_sub, Matrix.mul_one]
        conv_lhs => arg 1; rw [← hermFunc_id M hM.isHermitian]
        conv_lhs => arg 2; arg 1; rw [← hermFunc_id M hM.isHermitian]
        rw [psdProj, hermFunc_mul]
        have hcongr : hermFunc M hM.isHermitian (fun x => id x * if 0 < x then 1 else 0) =
            hermFunc M hM.isHermitian id := by
          refine hermFunc_congr M hM.isHermitian fun i => ?_
          have hnn := hM.eigenvalues_nonneg i
          split_ifs with hp
          · simp
          · have hz : hM.1.eigenvalues i = 0 := le_antisymm (not_lt.mp hp) hnn
            simp [hz]
        rw [hcongr, sub_self]
      rw [hM0, Matrix.zero_mulVec]
    have hent := congrFun hcol i
    simpa [Matrix.mulVec_single_one] using hent
  have hright : A * psdProj M hM = A := by
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h1
    exact h1.symm
  have hleft : psdProj M hM * A = A := by
    have := congrArg Matrix.conjTranspose hright
    rw [Matrix.conjTranspose_mul, (psdProj_isHermitian M hM).eq, hA.eq] at this
    exact this
  exact ⟨hright, hleft⟩

/-- Canonical spectral range compression of a PSD matrix `M : Mat d` onto `Fin r`,
where `r = Fintype.card {i : Fin d // 0 < λ_i(M)}`. -/
noncomputable def psdRank {d : ℕ} (M : Mat d) (hM : M.PosSemidef) : ℕ :=
  Fintype.card {i : Fin d // 0 < hM.1.eigenvalues i}

noncomputable def psdPosEquiv {d : ℕ} (M : Mat d) (hM : M.PosSemidef) :
    {i : Fin d // 0 < hM.1.eigenvalues i} ≃ Fin (psdRank M hM) :=
  Fintype.equivFin {i : Fin d // 0 < hM.1.eigenvalues i}

/-- Column isometry `U₀ : Matrix (Fin d) (Fin r) ℂ` onto `ran(M)`. -/
noncomputable def psdRangeIso {d : ℕ} (M : Mat d) (hM : M.PosSemidef) :
    Matrix (Fin d) (Fin (psdRank M hM)) ℂ :=
  fun i j => (hM.1.eigenvectorUnitary : Mat d) i ((psdPosEquiv M hM).symm j).1

/-- Positive eigenvalues indexed on `Fin r`. -/
noncomputable def psdPosEig {d : ℕ} (M : Mat d) (hM : M.PosSemidef) (j : Fin (psdRank M hM)) : ℝ :=
  hM.1.eigenvalues ((psdPosEquiv M hM).symm j).1

lemma psdPosEig_pos {d : ℕ} (M : Mat d) (hM : M.PosSemidef) (j : Fin (psdRank M hM)) :
    0 < psdPosEig M hM j :=
  ((psdPosEquiv M hM).symm j).2

/-- Compressed positive-definite diagonal matrix `M_hat : Mat r`. -/
noncomputable def psdRangeDiag {d : ℕ} (M : Mat d) (hM : M.PosSemidef) :
    Mat (psdRank M hM) :=
  Matrix.diagonal (fun j => (psdPosEig M hM j : ℂ))

/-- Compressed square root `M_hat^{1/2}` on `Fin r`. -/
noncomputable def psdRangeSqrt {d : ℕ} (M : Mat d) (hM : M.PosSemidef) :
    Mat (psdRank M hM) :=
  Matrix.diagonal (fun j => (Real.sqrt (psdPosEig M hM j) : ℂ))

/-- Compressed inverse square root `M_hat^{-1/2}` on `Fin r`. -/
noncomputable def psdRangeInvSqrt {d : ℕ} (M : Mat d) (hM : M.PosSemidef) :
    Mat (psdRank M hM) :=
  Matrix.diagonal (fun j => ((Real.sqrt (psdPosEig M hM j))⁻¹ : ℂ))

lemma psdRangeIso_conjTranspose_mul_self {d : ℕ} (M : Mat d) (hM : M.PosSemidef) :
    (psdRangeIso M hM)ᴴ * psdRangeIso M hM = 1 := by
  let U : Mat d := hM.1.eigenvectorUnitary
  have hUU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hM.1.eigenvectorUnitary
  ext a b
  have hent := congrFun (congrFun hUU ((psdPosEquiv M hM).symm a).1) ((psdPosEquiv M hM).symm b).1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hent ⊢
  change ∑ k : Fin d, star (U k ((psdPosEquiv M hM).symm a).1) * U k ((psdPosEquiv M hM).symm b).1 = _
  rw [hent]
  by_cases hab : a = b
  · subst hab; simp
  · have hne : ((psdPosEquiv M hM).symm a).1 ≠ ((psdPosEquiv M hM).symm b).1 := by
      intro hval
      apply hab
      have hsub : (psdPosEquiv M hM).symm a = (psdPosEquiv M hM).symm b := Subtype.ext hval
      exact (psdPosEquiv M hM).symm.injective hsub
    simp [hab, hne]

lemma psdRangeIso_mul_diag_mul_conjTranspose {d : ℕ} (M : Mat d) (hM : M.PosSemidef)
    (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    psdRangeIso M hM * Matrix.diagonal (fun j => (f (psdPosEig M hM j) : ℂ)) *
      (psdRangeIso M hM)ᴴ = hermFunc M hM.isHermitian f := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, hermFunc,
    psdRangeIso, psdPosEig]
  have hL : ∑ j : Fin (psdRank M hM),
      (∑ k : Fin (psdRank M hM),
        (hM.1.eigenvectorUnitary : Mat d) p ((psdPosEquiv M hM).symm k).1 *
          if k = j then (f (hM.1.eigenvalues ((psdPosEquiv M hM).symm k).1) : ℂ) else 0) *
      star ((hM.1.eigenvectorUnitary : Mat d) q ((psdPosEquiv M hM).symm j).1) =
      ∑ j : Fin (psdRank M hM),
        (hM.1.eigenvectorUnitary : Mat d) p ((psdPosEquiv M hM).symm j).1 *
        (f (hM.1.eigenvalues ((psdPosEquiv M hM).symm j).1) : ℂ) *
        star ((hM.1.eigenvectorUnitary : Mat d) q ((psdPosEquiv M hM).symm j).1) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hR : ∑ x : Fin d,
      (∑ y : Fin d,
        (hM.1.eigenvectorUnitary : Mat d) p y *
          if y = x then (f (hM.1.eigenvalues y) : ℂ) else 0) *
      star ((hM.1.eigenvectorUnitary : Mat d) q x) =
      ∑ x : Fin d,
        (hM.1.eigenvectorUnitary : Mat d) p x *
        (f (hM.1.eigenvalues x) : ℂ) *
        star ((hM.1.eigenvectorUnitary : Mat d) q x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx; simp [hyx]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  rw [hL, hR]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin d => 0 < hM.1.eigenvalues x)]
  have hzero : ∑ x ∈ Finset.univ.filter (fun x : Fin d => ¬ 0 < hM.1.eigenvalues x),
      (hM.1.eigenvectorUnitary : Mat d) p x * (f (hM.1.eigenvalues x) : ℂ) *
        star ((hM.1.eigenvectorUnitary : Mat d) q x) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have hle : hM.1.eigenvalues x ≤ 0 := not_lt.mp (Finset.mem_filter.mp hx).2
    have h0 : hM.1.eigenvalues x = 0 := le_antisymm hle (hM.eigenvalues_nonneg x)
    simp [h0, hf0]
  rw [hzero, add_zero]
  refine Finset.sum_bij
    (fun x hx => psdPosEquiv M hM ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro x₁ hx₁ x₂ hx₂ heq
    have := (psdPosEquiv M hM).injective heq
    exact congrArg Subtype.val this
  · intro j _
    refine ⟨((psdPosEquiv M hM).symm j).1,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((psdPosEquiv M hM).symm j).2⟩, ?_⟩
    simp
  · intro x hx
    simp

lemma psdRangeIso_mul_conjTranspose {d : ℕ} (M : Mat d) (hM : M.PosSemidef) :
    psdRangeIso M hM * (psdRangeIso M hM)ᴴ = psdProj M hM := by
  have h := psdRangeIso_mul_diag_mul_conjTranspose M hM (fun x => if 0 < x then 1 else 0) (by simp)
  rw [psdProj, ← h]
  have h1 : Matrix.diagonal (fun j : Fin (psdRank M hM) =>
      (((if 0 < psdPosEig M hM j then (1 : ℝ) else 0) : ℝ) : ℂ)) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [psdPosEig_pos]
    · simp [hij]
  rw [h1, Matrix.mul_one]

lemma psdRange_eq_self {d : ℕ} (M : Mat d) (hM : M.PosSemidef) :
    psdRangeIso M hM * psdRangeDiag M hM * (psdRangeIso M hM)ᴴ = M := by
  have h := psdRangeIso_mul_diag_mul_conjTranspose M hM id rfl
  simpa [psdRangeDiag, hermFunc_id] using h

lemma psdRange_pinv {d : ℕ} (M : Mat d) (hM : M.PosSemidef) :
    psdRangeIso M hM * Matrix.diagonal (fun j => ((psdPosEig M hM j)⁻¹ : ℂ)) *
      (psdRangeIso M hM)ᴴ = psdPinv M hM := by
  have h := psdRangeIso_mul_diag_mul_conjTranspose M hM (fun x => if 0 < x then x⁻¹ else 0) (by simp)
  rw [psdPinv, ← h]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij; simp [psdPosEig_pos]
  · simp [hij]

lemma psdRangeSqrt_isHermitian {d : ℕ} (M : Mat d) (hM : M.PosSemidef) :
    (psdRangeSqrt M hM).IsHermitian := by
  change (psdRangeSqrt M hM)ᴴ = psdRangeSqrt M hM
  ext i j; by_cases hij : i = j
  · subst hij; simp [psdRangeSqrt]
  · simp [psdRangeSqrt, hij, Ne.symm hij]

lemma psdRangeInvSqrt_isHermitian {d : ℕ} (M : Mat d) (hM : M.PosSemidef) :
    (psdRangeInvSqrt M hM).IsHermitian := by
  change (psdRangeInvSqrt M hM)ᴴ = psdRangeInvSqrt M hM
  ext i j; by_cases hij : i = j
  · subst hij; simp [psdRangeInvSqrt]
  · simp [psdRangeInvSqrt, hij, Ne.symm hij]

lemma psdRangeSqrt_mul_invSqrt {d : ℕ} (M : Mat d) (hM : M.PosSemidef) :
    psdRangeSqrt M hM * psdRangeInvSqrt M hM = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [psdRangeSqrt, psdRangeInvSqrt, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.one_apply, ↓reduceIte]
    have hne : ((Real.sqrt (psdPosEig M hM i) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (psdPosEig_pos M hM i)))
    exact mul_inv_cancel₀ hne
  · simp [psdRangeSqrt, psdRangeInvSqrt, hij]

lemma psdRangeInvSqrt_mul_sqrt {d : ℕ} (M : Mat d) (hM : M.PosSemidef) :
    psdRangeInvSqrt M hM * psdRangeSqrt M hM = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [psdRangeSqrt, psdRangeInvSqrt, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.one_apply, ↓reduceIte]
    have hne : ((Real.sqrt (psdPosEig M hM i) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (psdPosEig_pos M hM i)))
    exact inv_mul_cancel₀ hne
  · simp [psdRangeSqrt, psdRangeInvSqrt, hij]

lemma psdRangeSqrt_sq {d : ℕ} (M : Mat d) (hM : M.PosSemidef) :
    psdRangeSqrt M hM * psdRangeSqrt M hM = psdRangeDiag M hM := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [psdRangeSqrt, psdRangeDiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, ↓reduceIte]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (psdPosEig_pos M hM i))]
  · simp [psdRangeSqrt, psdRangeDiag, hij]

lemma psdRangeInvSqrt_sq {d : ℕ} (M : Mat d) (hM : M.PosSemidef) :
    psdRangeInvSqrt M hM * psdRangeInvSqrt M hM =
      Matrix.diagonal (fun j => ((psdPosEig M hM j)⁻¹ : ℂ)) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [psdRangeInvSqrt, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, ↓reduceIte]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (psdPosEig_pos M hM i))]
  · simp [psdRangeInvSqrt, hij]

lemma psdRange_whitened_eq_one {d : ℕ} (M : Mat d) (hM : M.PosSemidef) :
    psdRangeInvSqrt M hM * (psdRangeIso M hM)ᴴ * M * (psdRangeIso M hM * psdRangeInvSqrt M hM) = 1 := by
  calc
    psdRangeInvSqrt M hM * (psdRangeIso M hM)ᴴ * M * (psdRangeIso M hM * psdRangeInvSqrt M hM)
      = psdRangeInvSqrt M hM * ((psdRangeIso M hM)ᴴ * psdRangeIso M hM) * psdRangeDiag M hM *
          ((psdRangeIso M hM)ᴴ * psdRangeIso M hM) * psdRangeInvSqrt M hM := by
          conv_lhs => arg 1; arg 2; rw [← psdRange_eq_self M hM]
          simp only [Matrix.mul_assoc]
    _ = psdRangeInvSqrt M hM * (psdRangeSqrt M hM * psdRangeSqrt M hM) * psdRangeInvSqrt M hM := by
          rw [psdRangeIso_conjTranspose_mul_self, Matrix.mul_one, Matrix.mul_one, ← psdRangeSqrt_sq]
    _ = (psdRangeInvSqrt M hM * psdRangeSqrt M hM) * (psdRangeSqrt M hM * psdRangeInvSqrt M hM) := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [psdRangeInvSqrt_mul_sqrt, psdRangeSqrt_mul_invSqrt, Matrix.mul_one]

lemma psdRange_compress_reconstruct {d : ℕ} {M A : Mat d} (hM : M.PosSemidef)
    (hA : A.IsHermitian) (hker : ∀ v, M *ᵥ v = 0 → A *ᵥ v = 0) :
    psdRangeIso M hM * ((psdRangeIso M hM)ᴴ * A * psdRangeIso M hM) * (psdRangeIso M hM)ᴴ = A := by
  have ⟨hr, hl⟩ := psdProj_mul_eq_self_of_ker_le hM hA hker
  calc
    psdRangeIso M hM * ((psdRangeIso M hM)ᴴ * A * psdRangeIso M hM) * (psdRangeIso M hM)ᴴ
      = (psdRangeIso M hM * (psdRangeIso M hM)ᴴ) * A * (psdRangeIso M hM * (psdRangeIso M hM)ᴴ) := by
          simp only [Matrix.mul_assoc]
    _ = psdProj M hM * A * psdProj M hM := by rw [psdRangeIso_mul_conjTranspose]
    _ = A := by rw [hl, hr]

lemma psdRange_reconstruct_quad {d : ℕ} {M A : Mat d} (hM : M.PosSemidef)
    (hA : A.IsHermitian) (hker : ∀ v, M *ᵥ v = 0 → A *ᵥ v = 0) :
    let U := psdRangeIso M hM
    let S := psdRangeSqrt M hM
    let Si := psdRangeInvSqrt M hM
    let A_tilde := Si * (Uᴴ * A * U) * Si
    (U * S) * (A_tilde * A_tilde) * (U * S)ᴴ = A * psdPinv M hM * A := by
  intro U S Si A_tilde
  have hS_H : Sᴴ = S := (psdRangeSqrt_isHermitian M hM).eq
  have hrec := psdRange_compress_reconstruct hM hA hker
  calc
    (U * S) * (A_tilde * A_tilde) * (U * S)ᴴ
      = U * (S * Si) * (Uᴴ * A * U) * (Si * Si) * (Uᴴ * A * U) * (Si * S) * Uᴴ := by
          simp only [A_tilde, Matrix.conjTranspose_mul, hS_H, Matrix.mul_assoc]
    _ = (U * (Uᴴ * A * U) * Uᴴ) * (U * (Si * Si) * Uᴴ) * (U * (Uᴴ * A * U) * Uᴴ) := by
          rw [psdRangeSqrt_mul_invSqrt, psdRangeInvSqrt_mul_sqrt, Matrix.mul_one, Matrix.mul_one]
          have hUU : Uᴴ * U = 1 := psdRangeIso_conjTranspose_mul_self M hM
          calc
            U * (Uᴴ * A * U) * (Si * Si) * (Uᴴ * A * U) * Uᴴ
              = U * (Uᴴ * A * U) * (Uᴴ * U) * (Si * Si) * (Uᴴ * U) * (Uᴴ * A * U) * Uᴴ := by
                  rw [hUU, Matrix.mul_one, Matrix.mul_one]
            _ = (U * (Uᴴ * A * U) * Uᴴ) * (U * (Si * Si) * Uᴴ) * (U * (Uᴴ * A * U) * Uᴴ) := by
                  simp only [Matrix.mul_assoc]
    _ = A * psdPinv M hM * A := by
          rw [hrec, psdRangeInvSqrt_sq, psdRange_pinv]

/-! ### Kronecker product, partial trace, partial transpose, and swap lemmas -/

lemma kronRect_mul {m₁ k₁ n₁ m₂ k₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin k₁) ℂ) (B : Matrix (Fin k₁) (Fin n₁) ℂ)
    (C : Matrix (Fin m₂) (Fin k₂) ℂ) (D : Matrix (Fin k₂) (Fin n₂) ℂ) :
    kronRect A C * kronRect B D = kronRect (A * B) (C * D) := by
  simpa [kronRect] using (Matrix.mul_kronecker_mul A B C D).symm

lemma kron_mul {d₁ d₂ : ℕ} (A₁ A₂ : Mat d₁) (B₁ B₂ : Mat d₂) :
    kron A₁ B₁ * kron A₂ B₂ = kron (A₁ * A₂) (B₁ * B₂) :=
  kronRect_mul A₁ A₂ B₁ B₂

lemma kronRect_conjTranspose {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ) :
    (kronRect A B)ᴴ = kronRect Aᴴ Bᴴ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [kronRect, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]

lemma kron_conjTranspose {d₁ d₂ : ℕ} (A : Mat d₁) (B : Mat d₂) :
    (kron A B)ᴴ = kron Aᴴ Bᴴ :=
  kronRect_conjTranspose A B

lemma kron_transpose {d₁ d₂ : ℕ} (A : Mat d₁) (B : Mat d₂) :
    (kron A B)ᵀ = kron Aᵀ Bᵀ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [kron, kronRect, Matrix.transpose_apply, Matrix.kroneckerMap_apply]

lemma kron_one_one (d₁ d₂ : ℕ) : kron (1 : Mat d₁) (1 : Mat d₂) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hi : i = j <;> by_cases ha : a = b <;>
    simp [kron, kronRect, Matrix.kroneckerMap_apply, Matrix.one_apply, hi, ha]

lemma kron_add_left {d₁ d₂ : ℕ} (A₁ A₂ : Mat d₁) (B : Mat d₂) :
    kron (A₁ + A₂) B = kron A₁ B + kron A₂ B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [kron, kronRect, Matrix.kroneckerMap_apply, add_mul]

lemma kron_add_right {d₁ d₂ : ℕ} (A : Mat d₁) (B₁ B₂ : Mat d₂) :
    kron A (B₁ + B₂) = kron A B₁ + kron A B₂ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [kron, kronRect, Matrix.kroneckerMap_apply, mul_add]

lemma kron_sub_left {d₁ d₂ : ℕ} (A₁ A₂ : Mat d₁) (B : Mat d₂) :
    kron (A₁ - A₂) B = kron A₁ B - kron A₂ B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [kron, kronRect, Matrix.kroneckerMap_apply, sub_mul]

lemma kron_sub_right {d₁ d₂ : ℕ} (A : Mat d₁) (B₁ B₂ : Mat d₂) :
    kron A (B₁ - B₂) = kron A B₁ - kron A B₂ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [kron, kronRect, Matrix.kroneckerMap_apply, mul_sub]

lemma kron_neg_left {d₁ d₂ : ℕ} (A : Mat d₁) (B : Mat d₂) :
    kron (-A) B = -kron A B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [kron, kronRect, Matrix.kroneckerMap_apply]

lemma kron_neg_right {d₁ d₂ : ℕ} (A : Mat d₁) (B : Mat d₂) :
    kron A (-B) = -kron A B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [kron, kronRect, Matrix.kroneckerMap_apply]

lemma kron_zero_left {d₁ d₂ : ℕ} (B : Mat d₂) : kron (0 : Mat d₁) B = 0 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [kron, kronRect, Matrix.kroneckerMap_apply]

lemma kron_zero_right {d₁ d₂ : ℕ} (A : Mat d₁) : kron A (0 : Mat d₂) = 0 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [kron, kronRect, Matrix.kroneckerMap_apply]

lemma kron_smul_left {d₁ d₂ : ℕ} (c : ℂ) (A : Mat d₁) (B : Mat d₂) :
    kron (c • A) B = c • kron A B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [kron, kronRect, Matrix.kroneckerMap_apply, mul_assoc]

lemma kron_smul_right {d₁ d₂ : ℕ} (c : ℂ) (A : Mat d₁) (B : Mat d₂) :
    kron A (c • B) = c • kron A B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [kron, kronRect, Matrix.kroneckerMap_apply]; ring

lemma kron_rsmul_left {d₁ d₂ : ℕ} (c : ℝ) (A : Mat d₁) (B : Mat d₂) :
    kron (c • A) B = c • kron A B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [kron, kronRect, Matrix.kroneckerMap_apply, Complex.real_smul, mul_assoc]

lemma kron_rsmul_right {d₁ d₂ : ℕ} (c : ℝ) (A : Mat d₁) (B : Mat d₂) :
    kron A (c • B) = c • kron A B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [kron, kronRect, Matrix.kroneckerMap_apply, Complex.real_smul]; ring

lemma kron_sum_left {ι : Type*} {d₁ d₂ : ℕ} (s : Finset ι) (A : ι → Mat d₁) (B : Mat d₂) :
    kron (∑ i ∈ s, A i) B = ∑ i ∈ s, kron (A i) B := by
  ext ⟨p, a⟩ ⟨q, b⟩
  simp [kron, kronRect, Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

lemma kron_sum_right {ι : Type*} {d₁ d₂ : ℕ} (s : Finset ι) (A : Mat d₁) (B : ι → Mat d₂) :
    kron A (∑ i ∈ s, B i) = ∑ i ∈ s, kron A (B i) := by
  ext ⟨p, a⟩ ⟨q, b⟩
  simp [kron, kronRect, Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

lemma kron_trace {d₁ d₂ : ℕ} (A : Mat d₁) (B : Mat d₂) :
    (kron A B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, kron, kronRect,
    Matrix.kroneckerMap_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

lemma kron_isHermitian {d₁ d₂ : ℕ} {A : Mat d₁} {B : Mat d₂}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (kron A B).IsHermitian := by
  change (kron A B)ᴴ = kron A B
  rw [kron_conjTranspose, hA.eq, hB.eq]

lemma kron_posSemidef {d₁ d₂ : ℕ} {A : Mat d₁} {B : Mat d₂}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (kron A B).PosSemidef := by
  have hkron : kron A B = kron (psdSqrt A hA) (psdSqrt B hB) * (kron (psdSqrt A hA) (psdSqrt B hB))ᴴ := by
    rw [kron_conjTranspose, (psdSqrt_isHermitian A hA).eq, (psdSqrt_isHermitian B hB).eq,
      kron_mul, psdSqrt_mul_self, psdSqrt_mul_self]
  rw [hkron]
  exact Matrix.posSemidef_self_mul_conjTranspose _

lemma partialTransposeB_involutive {d₁ d₂ : ℕ} (X : BiMat d₁ d₂) :
    partialTransposeB (partialTransposeB X) = X := by
  ext ⟨i, a⟩ ⟨j, b⟩; rfl

lemma partialTransposeA_involutive {d₁ d₂ : ℕ} (X : BiMat d₁ d₂) :
    partialTransposeA (partialTransposeA X) = X := by
  ext ⟨i, a⟩ ⟨j, b⟩; rfl

lemma partialTransposeA_eq_transpose_partialTransposeB {d₁ d₂ : ℕ} (X : BiMat d₁ d₂) :
    partialTransposeA X = (partialTransposeB X)ᵀ := by
  ext ⟨i, a⟩ ⟨j, b⟩; rfl

lemma partialTransposeB_posSemidef_iff_partialTransposeA {d₁ d₂ : ℕ} (X : BiMat d₁ d₂) :
    (partialTransposeB X).PosSemidef ↔ (partialTransposeA X).PosSemidef := by
  rw [partialTransposeA_eq_transpose_partialTransposeB, Matrix.posSemidef_transpose_iff]

lemma partialTransposeB_kron {d₁ d₂ : ℕ} (A : Mat d₁) (B : Mat d₂) :
    partialTransposeB (kron A B) = kron A Bᵀ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [partialTransposeB, kron, kronRect, Matrix.kroneckerMap_apply, Matrix.transpose_apply]

lemma partialTransposeA_kron {d₁ d₂ : ℕ} (A : Mat d₁) (B : Mat d₂) :
    partialTransposeA (kron A B) = kron Aᵀ B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [partialTransposeA, kron, kronRect, Matrix.kroneckerMap_apply, Matrix.transpose_apply]

lemma partialTransposeB_add {d₁ d₂ : ℕ} (X Y : BiMat d₁ d₂) :
    partialTransposeB (X + Y) = partialTransposeB X + partialTransposeB Y := by
  ext ⟨i, a⟩ ⟨j, b⟩; rfl

lemma partialTransposeB_sub {d₁ d₂ : ℕ} (X Y : BiMat d₁ d₂) :
    partialTransposeB (X - Y) = partialTransposeB X - partialTransposeB Y := by
  ext ⟨i, a⟩ ⟨j, b⟩; rfl

lemma partialTransposeB_smul {d₁ d₂ : ℕ} (c : ℂ) (X : BiMat d₁ d₂) :
    partialTransposeB (c • X) = c • partialTransposeB X := by
  ext ⟨i, a⟩ ⟨j, b⟩; rfl

lemma partialTransposeB_rsmul {d₁ d₂ : ℕ} (c : ℝ) (X : BiMat d₁ d₂) :
    partialTransposeB (c • X) = c • partialTransposeB X := by
  ext ⟨i, a⟩ ⟨j, b⟩; rfl

lemma partialTransposeB_sum {ι : Type*} {d₁ d₂ : ℕ} (s : Finset ι) (X : ι → BiMat d₁ d₂) :
    partialTransposeB (∑ i ∈ s, X i) = ∑ i ∈ s, partialTransposeB (X i) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [partialTransposeB, Matrix.sum_apply]

lemma partialTransposeA_add {d₁ d₂ : ℕ} (X Y : BiMat d₁ d₂) :
    partialTransposeA (X + Y) = partialTransposeA X + partialTransposeA Y := by
  ext ⟨i, a⟩ ⟨j, b⟩; rfl

lemma partialTransposeA_smul {d₁ d₂ : ℕ} (c : ℂ) (X : BiMat d₁ d₂) :
    partialTransposeA (c • X) = c • partialTransposeA X := by
  ext ⟨i, a⟩ ⟨j, b⟩; rfl

lemma partialTransposeA_sum {ι : Type*} {d₁ d₂ : ℕ} (s : Finset ι) (X : ι → BiMat d₁ d₂) :
    partialTransposeA (∑ i ∈ s, X i) = ∑ i ∈ s, partialTransposeA (X i) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [partialTransposeA, Matrix.sum_apply]

lemma partialTransposeB_conj_kronRect {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ) (X : BiMat n₁ n₂) :
    partialTransposeB (kronRect A B * X * (kronRect A B)ᴴ) =
      kronRect A (B.map star) * partialTransposeB X * (kronRect A (B.map star))ᴴ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [partialTransposeB, Matrix.mul_apply, kronRect, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.map_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_lhs =>
    rw [Finset.sum_comm]
    arg 2; ext l
    rw [Finset.sum_comm]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2; ext l
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [star_mul', star_star]
  ring

lemma partialTransposeB_posSemidef_conj_kronRect {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ) {X : BiMat n₁ n₂}
    (hX : (partialTransposeB X).PosSemidef) :
    (partialTransposeB (kronRect A B * X * (kronRect A B)ᴴ)).PosSemidef := by
  rw [partialTransposeB_conj_kronRect]
  exact hX.mul_mul_conjTranspose_same _

lemma partialTraceB_add {d₁ d₂ : ℕ} (X Y : BiMat d₁ d₂) :
    partialTraceB (X + Y) = partialTraceB X + partialTraceB Y := by
  ext i j
  simp [partialTraceB, Finset.sum_add_distrib]

lemma partialTraceB_sub {d₁ d₂ : ℕ} (X Y : BiMat d₁ d₂) :
    partialTraceB (X - Y) = partialTraceB X - partialTraceB Y := by
  ext i j
  simp [partialTraceB, Finset.sum_sub_distrib]

lemma partialTraceB_smul {d₁ d₂ : ℕ} (c : ℂ) (X : BiMat d₁ d₂) :
    partialTraceB (c • X) = c • partialTraceB X := by
  ext i j
  simp [partialTraceB, Finset.mul_sum]

lemma partialTraceB_rsmul {d₁ d₂ : ℕ} (c : ℝ) (X : BiMat d₁ d₂) :
    partialTraceB (c • X) = c • partialTraceB X := by
  ext i j
  simp [partialTraceB, Complex.real_smul, Finset.mul_sum]

lemma partialTraceB_sum {ι : Type*} {d₁ d₂ : ℕ} (s : Finset ι) (X : ι → BiMat d₁ d₂) :
    partialTraceB (∑ i ∈ s, X i) = ∑ i ∈ s, partialTraceB (X i) := by
  ext p q
  simp only [partialTraceB, Matrix.sum_apply]
  exact Finset.sum_comm

lemma partialTraceB_kron {d₁ d₂ : ℕ} (A : Mat d₁) (B : Mat d₂) :
    partialTraceB (kron A B) = B.trace • A := by
  ext i j
  simp only [partialTraceB, kron, kronRect, Matrix.kroneckerMap_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.trace, Matrix.diag]
  rw [← Finset.mul_sum, mul_comm]

lemma partialTraceA_kron {d₁ d₂ : ℕ} (A : Mat d₁) (B : Mat d₂) :
    partialTraceA (kron A B) = A.trace • B := by
  ext a b
  simp only [partialTraceA, kron, kronRect, Matrix.kroneckerMap_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.trace, Matrix.diag]
  rw [← Finset.sum_mul]

lemma partialTraceB_isHermitian {d₁ d₂ : ℕ} {X : BiMat d₁ d₂} (hX : X.IsHermitian) :
    (partialTraceB X).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, partialTraceB, star_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := congrFun (congrFun hX.eq (i, a)) (j, a)
  simpa [Matrix.conjTranspose_apply] using h

lemma partialTraceA_isHermitian {d₁ d₂ : ℕ} {X : BiMat d₁ d₂} (hX : X.IsHermitian) :
    (partialTraceA X).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, partialTraceA, star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrFun (congrFun hX.eq (i, a)) (i, b)
  simpa [Matrix.conjTranspose_apply] using h

lemma partialTraceB_posSemidef {d₁ d₂ : ℕ} {X : BiMat d₁ d₂} (hX : X.PosSemidef) :
    (partialTraceB X).PosSemidef := by
  rw [posSemidef_iff_re_dotProduct_nonneg]
  refine ⟨partialTraceB_isHermitian hX.isHermitian, fun v => ?_⟩
  have hsum : star v ⬝ᵥ (partialTraceB X *ᵥ v) =
      ∑ a : Fin d₂,
        star (fun p : Fin d₁ × Fin d₂ => if p.2 = a then v p.1 else 0) ⬝ᵥ
          (X *ᵥ (fun p : Fin d₁ × Fin d₂ => if p.2 = a then v p.1 else 0)) := by
    have hterm : ∀ a : Fin d₂,
        star (fun p : Fin d₁ × Fin d₂ => if p.2 = a then v p.1 else 0) ⬝ᵥ
          (X *ᵥ (fun p : Fin d₁ × Fin d₂ => if p.2 = a then v p.1 else 0)) =
        ∑ i : Fin d₁, star (v i) * ∑ j : Fin d₁, X (i, a) (j, a) * v j := by
      intro a
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single a]
        · simp
        · intro c _ hca; simp [hca]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · intro b _ hba; simp [hba]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    calc
      star v ⬝ᵥ (partialTraceB X *ᵥ v)
        = ∑ i : Fin d₁, ∑ j : Fin d₁, ∑ a : Fin d₂, star (v i) * (X (i, a) (j, a) * v j) := by
          simp only [dotProduct, Matrix.mulVec, partialTraceB, Pi.star_apply, Finset.sum_mul,
            Finset.mul_sum]
      _ = ∑ a : Fin d₂, ∑ i : Fin d₁, star (v i) * ∑ j : Fin d₁, X (i, a) (j, a) * v j := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
      _ = ∑ a : Fin d₂,
            star (fun p : Fin d₁ × Fin d₂ => if p.2 = a then v p.1 else 0) ⬝ᵥ
              (X *ᵥ (fun p : Fin d₁ × Fin d₂ => if p.2 = a then v p.1 else 0)) :=
          Finset.sum_congr rfl fun a _ => (hterm a).symm
  rw [hsum, Complex.re_sum]
  exact Finset.sum_nonneg fun a _ => hX.re_dotProduct_nonneg _

lemma partialTraceB_loewnerLE {d₁ d₂ : ℕ} {X Y : BiMat d₁ d₂} (h : LoewnerLE X Y) :
    LoewnerLE (partialTraceB X) (partialTraceB Y) := by
  rw [LoewnerLE, ← partialTraceB_sub]
  exact partialTraceB_posSemidef h

lemma swapBi_posSemidef_iff {d₁ d₂ : ℕ} (X : BiMat d₁ d₂) :
    (swapBi X).PosSemidef ↔ X.PosSemidef := by
  have heq : swapBi X = X.submatrix (Equiv.prodComm (Fin d₂) (Fin d₁)) (Equiv.prodComm (Fin d₂) (Fin d₁)) := by
    ext ⟨a, i⟩ ⟨b, j⟩; rfl
  rw [heq]
  exact Matrix.posSemidef_submatrix_equiv (M := X) (Equiv.prodComm (Fin d₂) (Fin d₁))

lemma swapBi_kron {d₁ d₂ : ℕ} (A : Mat d₁) (B : Mat d₂) :
    swapBi (kron A B) = kron B A := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp [swapBi, kron, kronRect, Matrix.kroneckerMap_apply, mul_comm]

lemma swapBi_partialTransposeB {d₁ d₂ : ℕ} (X : BiMat d₁ d₂) :
    swapBi (partialTransposeB X) = partialTransposeA (swapBi X) := by
  ext ⟨a, i⟩ ⟨b, j⟩; rfl

lemma partialTraceA_eq_partialTraceB_swapBi {d₁ d₂ : ℕ} (X : BiMat d₁ d₂) :
    partialTraceA X = partialTraceB (swapBi X) := by
  ext a b; rfl

lemma partialTraceA_posSemidef {d₁ d₂ : ℕ} {X : BiMat d₁ d₂} (hX : X.PosSemidef) :
    (partialTraceA X).PosSemidef := by
  rw [partialTraceA_eq_partialTraceB_swapBi]
  exact partialTraceB_posSemidef ((swapBi_posSemidef_iff X).mpr hX)

lemma partialTraceB_mul_kron_right_isHermitian {d₁ d₂ : ℕ} {X : BiMat d₁ d₂} {B : Mat d₂}
    (hX : X.IsHermitian) (hB : B.IsHermitian) :
    (partialTraceB (X * kron 1 B)).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, partialTraceB, Matrix.mul_apply, kron, kronRect,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  have h1 : ∀ x y : Fin d₁,
      ∑ a : Fin d₂, ∑ k : Fin d₁, ∑ b : Fin d₂, X (x, a) (k, b) * ((if k = y then (1 : ℂ) else 0) * B b a) =
      ∑ a : Fin d₂, ∑ b : Fin d₂, X (x, a) (y, b) * B b a := by
    intro x y
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single y]
    · simp
    · intro k _ hky; simp [hky]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  rw [h1 j i, h1 i j, star_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hX' := congrFun (congrFun hX.eq (i, b)) (j, a)
  have hB' := congrFun (congrFun hB.eq a) b
  simp only [Matrix.conjTranspose_apply] at hX' hB'
  rw [star_mul', hX', hB']

lemma partialTraceB_mul_kron_left_right {d₁ d₂ : ℕ} (A₁ A₂ : Mat d₁) (X : BiMat d₁ d₂) :
    partialTraceB (kron A₁ 1 * X * kron A₂ 1) = A₁ * partialTraceB X * A₂ := by
  ext i j
  simp only [partialTraceB, Matrix.mul_apply, kron, kronRect, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  have hL : ∀ a : Fin d₂,
      ∑ k : Fin d₁, ∑ b : Fin d₂,
        (∑ l : Fin d₁, ∑ c : Fin d₂, (A₁ i l * if a = c then (1 : ℂ) else 0) * X (l, c) (k, b)) *
        (A₂ k j * if b = a then (1 : ℂ) else 0) =
      ∑ k : Fin d₁, (∑ l : Fin d₁, A₁ i l * X (l, a) (k, a)) * A₂ k j := by
    intro a
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hca; simp [Ne.symm hca]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · intro b _ hba; simp [hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  simp_rw [hL]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.mul_sum]

lemma partialTraceB_conj_kronRect {m n d₂ : ℕ} (U : Matrix (Fin m) (Fin n) ℂ) (X : BiMat n d₂) :
    partialTraceB (kronRect U (1 : Mat d₂) * X * (kronRect U (1 : Mat d₂))ᴴ) =
      U * partialTraceB X * Uᴴ := by
  ext i j
  simp only [partialTraceB, Matrix.mul_apply, kronRect, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  have hL : ∀ a : Fin d₂,
      ∑ k : Fin n, ∑ b : Fin d₂,
        (∑ l : Fin n, ∑ c : Fin d₂, (U i l * if a = c then (1 : ℂ) else 0) * X (l, c) (k, b)) *
        star (U j k * if a = b then (1 : ℂ) else 0) =
      ∑ k : Fin n, (∑ l : Fin n, U i l * X (l, a) (k, a)) * star (U j k) := by
    intro a
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hca; simp [Ne.symm hca]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · intro b _ hba; simp [Ne.symm hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  simp_rw [hL]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.mul_sum]

lemma trace_partialTraceB {d₁ d₂ : ℕ} (X : BiMat d₁ d₂) :
    (partialTraceB X).trace = X.trace := by
  simp [Matrix.trace, Matrix.diag, partialTraceB, Fintype.sum_prod_type]

lemma trace_partialTraceA {d₁ d₂ : ℕ} (X : BiMat d₁ d₂) :
    (partialTraceA X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, partialTraceA, Fintype.sum_prod_type]
  exact Finset.sum_comm

lemma trace_mul_kron_one_eq_trace_partialTraceB_mul {d₁ d₂ : ℕ} (X : BiMat d₁ d₂) (A : Mat d₁) :
    (X * kron A 1).trace = (partialTraceB X * A).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTraceB, kron, kronRect,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hL : ∑ a : Fin d₂, ∑ j : Fin d₁, ∑ b : Fin d₂,
      X (i, a) (j, b) * (A j i * if b = a then (1 : ℂ) else 0) =
      ∑ a : Fin d₂, ∑ j : Fin d₁, X (i, a) (j, a) * A j i := by
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]

/-! ### Choi matrix, adjoint, congruence, and separability lemmas -/

lemma mat_eq_sum_single {d : ℕ} (X : Mat d) :
    X = ∑ i : Fin d, ∑ j : Fin d, X i j • Matrix.single i j (1 : ℂ) := by
  ext p q
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single]
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · simp
    · intro j _ hjq; simp [hjq]
    · intro hq; exact absurd (Finset.mem_univ q) hq
  · intro i _ hip
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [hip]
  · intro hp; exact absurd (Finset.mem_univ p) hp

lemma choi_apply_eq {d₁ d₂ : ℕ} (Φ : Mat d₁ →ₗ[ℂ] Mat d₂) (X : Mat d₁) :
    Φ X = partialTraceA (choi Φ * kron Xᵀ 1) := by
  ext a b
  conv_lhs => rw [mat_eq_sum_single X]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    partialTraceA, Matrix.mul_apply, choi, kron, kronRect, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, Matrix.one_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single b]
  · simp [mul_comm]
  · intro c _ hcb; simp [hcb]
  · intro hb; exact absurd (Finset.mem_univ b) hb

lemma choi_apply_entry {d₁ d₂ : ℕ} (Φ : Mat d₁ →ₗ[ℂ] Mat d₂) (X : Mat d₁) (a b : Fin d₂) :
    Φ X a b = ∑ i : Fin d₁, ∑ j : Fin d₁, X i j * choi Φ (i, a) (j, b) := by
  conv_lhs => rw [mat_eq_sum_single X]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, choi]

lemma choi_injective {d₁ d₂ : ℕ} {Φ Ψ : Mat d₁ →ₗ[ℂ] Mat d₂} (h : choi Φ = choi Ψ) :
    Φ = Ψ := by
  ext X a b
  rw [choi_apply_entry, choi_apply_entry, h]

lemma choi_comp_entry {d₁ d₂ d₃ : ℕ} (Φ₁ : Mat d₁ →ₗ[ℂ] Mat d₂) (Φ₂ : Mat d₂ →ₗ[ℂ] Mat d₃)
    (i j : Fin d₁) (a b : Fin d₃) :
    choi (Φ₂.comp Φ₁) (i, a) (j, b) =
      ∑ r : Fin d₂, ∑ s : Fin d₂, choi Φ₁ (i, r) (j, s) * choi Φ₂ (r, a) (s, b) := by
  simp only [choi, LinearMap.comp_apply]
  rw [choi_apply_entry Φ₂ (Φ₁ (Matrix.single i j 1)) a b]
  rfl

lemma trace_adjointMap {d₁ d₂ : ℕ} (Φ : Mat d₁ →ₗ[ℂ] Mat d₂) (X : Mat d₁) (Y : Mat d₂) :
    (Yᴴ * Φ X).trace = ((adjointMap Φ Y)ᴴ * X).trace := by
  conv_lhs => rw [mat_eq_sum_single X]
  simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul]
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  have hadj : adjointMap Φ Y j i = ((Φ (Matrix.single j i 1))ᴴ * Y).trace := rfl
  have hstar : star (((Φ (Matrix.single j i 1))ᴴ * Y).trace) = (Yᴴ * Φ (Matrix.single j i 1)).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [hadj, hstar, mul_comm]

lemma choi_adMap_comp {d₁ m n : ℕ} (T : Matrix (Fin m) (Fin n) ℂ) (Φ : Mat d₁ →ₗ[ℂ] Mat n) :
    choi ((adMap T).comp Φ) = kronRect (1 : Mat d₁) T * choi Φ * (kronRect (1 : Mat d₁) T)ᴴ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [choi, LinearMap.comp_apply, adMap, LinearMap.coe_mk,
    Matrix.mul_apply, kronRect, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  symm
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte, one_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    rw [Finset.sum_eq_single i]
    · simp [Matrix.mul_apply]
    · intro k _ hki; simp [Ne.symm hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro l _ hlj
    refine Finset.sum_eq_zero fun s _ => ?_
    simp [Ne.symm hlj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma choi_comp_adMap {m n d₂ : ℕ} (Φ : Mat m →ₗ[ℂ] Mat d₂) (T : Matrix (Fin m) (Fin n) ℂ) :
    choi (Φ.comp (adMap T)) = kronRect Tᵀ (1 : Mat d₂) * choi Φ * (kronRect Tᵀ (1 : Mat d₂))ᴴ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  change Φ (T * Matrix.single i j (1 : ℂ) * Tᴴ) a b = _
  rw [choi_apply_entry Φ]
  simp only [Matrix.mul_apply, kronRect, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  have hsingle : ∀ r s : Fin m,
      ∑ x : Fin n, (∑ y : Fin n, T r y * (Matrix.single i j (1 : ℂ) y x)) * star (T s x) =
      T r i * star (T s j) := by
    intro r s
    rw [Finset.sum_eq_single j]
    · congr 1
      rw [Finset.sum_eq_single i]
      · simp [Matrix.single]
      · intro y _ hyi; simp [Matrix.single, Ne.symm hyi]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro x _ hxj
      have h0 : ∑ y : Fin n, T r y * Matrix.single i j (1 : ℂ) y x = 0 :=
        Finset.sum_eq_zero fun y _ => by simp [Matrix.single, Ne.symm hxj]
      rw [h0, zero_mul]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [hsingle]
  rw [Finset.sum_comm]
  symm
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single b]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte, mul_one]
      ring
    · intro c _ hca; simp [Ne.symm hca]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · intro d _ hdb; simp [Ne.symm hdb]
  · intro hb; exact absurd (Finset.mem_univ b) hb

lemma isPPT_adMap_comp {d₁ m n : ℕ} (T : Matrix (Fin m) (Fin n) ℂ) {Φ : Mat d₁ →ₗ[ℂ] Mat n}
    (hΦ : IsPPT Φ) : IsPPT ((adMap T).comp Φ) := by
  constructor
  · rw [IsCP, choi_adMap_comp]
    exact hΦ.1.mul_mul_conjTranspose_same _
  · rw [IsCoCP, choi_adMap_comp]
    exact partialTransposeB_posSemidef_conj_kronRect _ _ hΦ.2

lemma isPPT_comp_adMap {m n d₂ : ℕ} {Φ : Mat m →ₗ[ℂ] Mat d₂} (T : Matrix (Fin m) (Fin n) ℂ)
    (hΦ : IsPPT Φ) : IsPPT (Φ.comp (adMap T)) := by
  constructor
  · rw [IsCP, choi_comp_adMap]
    exact hΦ.1.mul_mul_conjTranspose_same _
  · rw [IsCoCP, choi_comp_adMap]
    exact partialTransposeB_posSemidef_conj_kronRect _ _ hΦ.2

lemma adMap_comp_adMap {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℂ) (B : Matrix (Fin k) (Fin n) ℂ) :
    (adMap A).comp (adMap B) = adMap (A * B) := by
  ext X i j
  simp [adMap, Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma adMap_one (d : ℕ) : adMap (1 : Mat d) = LinearMap.id := by
  ext X i j
  simp [adMap]

lemma isSeparable_zero (d₁ d₂ : ℕ) : IsSeparable (0 : BiMat d₁ d₂) :=
  ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩

lemma isSeparable_kron {d₁ d₂ : ℕ} {P : Mat d₁} {Q : Mat d₂}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) : IsSeparable (kron P Q) :=
  ⟨1, fun _ => P, fun _ => Q, fun _ => hP, fun _ => hQ, by simp⟩

lemma isSeparable_add {d₁ d₂ : ℕ} {W₁ W₂ : BiMat d₁ d₂}
    (h₁ : IsSeparable W₁) (h₂ : IsSeparable W₂) : IsSeparable (W₁ + W₂) := by
  rcases h₁ with ⟨N₁, P₁, Q₁, hP₁, hQ₁, rfl⟩
  rcases h₂ with ⟨N₂, P₂, Q₂, hP₂, hQ₂, rfl⟩
  refine ⟨N₁ + N₂,
    fun r => match finSumFinEquiv.symm r with | Sum.inl i => P₁ i | Sum.inr j => P₂ j,
    fun r => match finSumFinEquiv.symm r with | Sum.inl i => Q₁ i | Sum.inr j => Q₂ j,
    ?_, ?_, ?_⟩
  · intro r
    dsimp only
    cases h : finSumFinEquiv.symm r with
    | inl i => exact hP₁ i
    | inr j => exact hP₂ j
  · intro r
    dsimp only
    cases h : finSumFinEquiv.symm r with
    | inl i => exact hQ₁ i
    | inr j => exact hQ₂ j
  · rw [← Equiv.sum_comp finSumFinEquiv]
    simp [Fintype.sum_sum_type]

lemma isSeparable_smul {d₁ d₂ : ℕ} {W : BiMat d₁ d₂} {c : ℝ} (hc : 0 ≤ c)
    (hW : IsSeparable W) : IsSeparable (c • W) := by
  rcases hW with ⟨N, P, Q, hP, hQ, rfl⟩
  refine ⟨N, fun ℓ => c • P ℓ, Q, fun ℓ => posSemidef_real_smul hc (hP ℓ), hQ, ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => (kron_rsmul_left c (P ℓ) (Q ℓ)).symm

lemma isSeparable_local_cong {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ)
    {W : BiMat n₁ n₂} (hW : IsSeparable W) :
    IsSeparable (kronRect A B * W * (kronRect A B)ᴴ) := by
  rcases hW with ⟨N, P, Q, hP, hQ, rfl⟩
  refine ⟨N, fun ℓ => A * P ℓ * Aᴴ, fun ℓ => B * Q ℓ * Bᴴ,
    fun ℓ => (hP ℓ).mul_mul_conjTranspose_same A,
    fun ℓ => (hQ ℓ).mul_mul_conjTranspose_same B, ?_⟩
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [kronRect_conjTranspose, kron, kronRect_mul, kronRect_mul]
  rfl

lemma isSeparable_partialTransposeB {d₁ d₂ : ℕ} {W : BiMat d₁ d₂} (hW : IsSeparable W) :
    IsSeparable (partialTransposeB W) := by
  rcases hW with ⟨N, P, Q, hP, hQ, rfl⟩
  refine ⟨N, P, fun ℓ => (Q ℓ)ᵀ, hP, fun ℓ => (hQ ℓ).transpose, ?_⟩
  rw [partialTransposeB_sum]
  refine Finset.sum_congr rfl fun ℓ _ => partialTransposeB_kron (P ℓ) (Q ℓ)

lemma isSeparable_posSemidef {d₁ d₂ : ℕ} {W : BiMat d₁ d₂} (hW : IsSeparable W) :
    W.PosSemidef := by
  rcases hW with ⟨N, P, Q, hP, hQ, rfl⟩
  exact Matrix.posSemidef_sum Finset.univ fun ℓ _ => kron_posSemidef (hP ℓ) (hQ ℓ)

lemma isEntanglementBreaking_adMap_comp {d₁ m n : ℕ} (T : Matrix (Fin m) (Fin n) ℂ)
    {Φ : Mat d₁ →ₗ[ℂ] Mat n} (hΦ : IsEntanglementBreaking Φ) :
    IsEntanglementBreaking ((adMap T).comp Φ) := by
  rw [IsEntanglementBreaking, choi_adMap_comp]
  exact isSeparable_local_cong 1 T hΦ

lemma isEntanglementBreaking_comp_adMap {m n d₂ : ℕ} {Φ : Mat m →ₗ[ℂ] Mat d₂}
    (T : Matrix (Fin m) (Fin n) ℂ) (hΦ : IsEntanglementBreaking Φ) :
    IsEntanglementBreaking (Φ.comp (adMap T)) := by
  rw [IsEntanglementBreaking, choi_comp_adMap]
  exact isSeparable_local_cong Tᵀ 1 hΦ

lemma isEntanglementBreaking_comp_left {d₁ d₂ d₃ : ℕ}
    {Φ₁ : Mat d₁ →ₗ[ℂ] Mat d₂} {Φ₂ : Mat d₂ →ₗ[ℂ] Mat d₃}
    (h₁ : IsEntanglementBreaking Φ₁) (h₂ : IsCP Φ₂) :
    IsEntanglementBreaking (Φ₂.comp Φ₁) := by
  rcases h₁ with ⟨N, P, Q, hP, hQ, hchoi⟩
  refine ⟨N, P, fun ℓ => Φ₂ (Q ℓ), hP, ?_, ?_⟩
  · intro ℓ
    have hQT : (Q ℓ)ᵀ.PosSemidef := (hQ ℓ).transpose
    let S : Mat d₂ := psdSqrt (Q ℓ)ᵀ hQT
    have hSH : Sᴴ = S := (psdSqrt_isHermitian (Q ℓ)ᵀ hQT).eq
    have hSQ : S * Sᴴ = (Q ℓ)ᵀ := by rw [hSH, psdSqrt_mul_self]
    have hPhi : Φ₂ (Q ℓ) = partialTraceA (kron Sᴴ 1 * choi Φ₂ * (kron Sᴴ 1)ᴴ) := by
      rw [choi_apply_eq]
      ext a b
      simp only [partialTraceA, Matrix.mul_apply, kron, kronRect, Matrix.conjTranspose_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
      rw [← hSQ]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      have hL : ∑ i : Fin d₂, ∑ j : Fin d₂, ∑ c : Fin d₃,
          choi Φ₂ (i, a) (j, c) * ((∑ k : Fin d₂, S j k * star (S i k)) * if c = b then (1 : ℂ) else 0) =
          ∑ k : Fin d₂, ∑ j : Fin d₂, ∑ i : Fin d₂,
            star (S i k) * choi Φ₂ (i, a) (j, b) * S j k := by
        have h1 : ∀ i j : Fin d₂,
            ∑ c : Fin d₃, choi Φ₂ (i, a) (j, c) *
              ((∑ k : Fin d₂, S j k * star (S i k)) * if c = b then (1 : ℂ) else 0) =
            ∑ k : Fin d₂, star (S i k) * choi Φ₂ (i, a) (j, b) * S j k := by
          intro i j
          rw [Finset.sum_eq_single b]
          · simp only [↓reduceIte, mul_one, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
          · intro c _ hcb; simp [hcb]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        simp_rw [h1]
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext j
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      rw [hL]
      symm
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single b]
      · simp only [↓reduceIte, mul_one, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single a]
        · simp
        · intro c _ hca; simp [Ne.symm hca]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · intro d _ hdb; simp [Ne.symm hdb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    dsimp only
    rw [hPhi]
    exact partialTraceA_posSemidef (h₂.mul_mul_conjTranspose_same _)
  · ext ⟨i, a⟩ ⟨j, b⟩
    rw [choi_comp_entry, hchoi]
    simp only [Matrix.sum_apply, kron, kronRect, Matrix.kroneckerMap_apply, Finset.sum_mul]
    have hRHS : ∑ ℓ : Fin N, P ℓ i j * Φ₂ (Q ℓ) a b =
        ∑ ℓ : Fin N, ∑ r : Fin d₂, ∑ s : Fin d₂, P ℓ i j * Q ℓ r s * choi Φ₂ (r, a) (s, b) := by
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [choi_apply_entry Φ₂ (Q ℓ) a b]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hRHS]
    conv_rhs =>
      rw [Finset.sum_comm]
      arg 2; ext r
      rw [Finset.sum_comm]

lemma isEntanglementBreaking_comp_right {d₁ d₂ d₃ : ℕ}
    {Φ₁ : Mat d₁ →ₗ[ℂ] Mat d₂} {Φ₂ : Mat d₂ →ₗ[ℂ] Mat d₃}
    (h₁ : IsCP Φ₁) (h₂ : IsEntanglementBreaking Φ₂) :
    IsEntanglementBreaking (Φ₂.comp Φ₁) := by
  rcases h₂ with ⟨N, P, Q, hP, hQ, hchoi⟩
  refine ⟨N, fun ℓ => partialTraceB (choi Φ₁ * kron 1 (P ℓ)ᵀ), Q, ?_, hQ, ?_⟩
  · intro ℓ
    have hPT : (P ℓ)ᵀ.PosSemidef := (hP ℓ).transpose
    let S : Mat d₂ := psdSqrt (P ℓ)ᵀ hPT
    have hSH : Sᴴ = S := (psdSqrt_isHermitian (P ℓ)ᵀ hPT).eq
    have hSP : S * Sᴴ = (P ℓ)ᵀ := by rw [hSH, psdSqrt_mul_self]
    have hTrB : partialTraceB (choi Φ₁ * kron 1 (P ℓ)ᵀ) =
        partialTraceB (kron 1 Sᴴ * choi Φ₁ * (kron 1 Sᴴ)ᴴ) := by
      ext i j
      simp only [partialTraceB, Matrix.mul_apply, kron, kronRect, Matrix.conjTranspose_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
      rw [← hSP]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      have hL : ∑ a : Fin d₂, ∑ k : Fin d₁, ∑ b : Fin d₂,
          choi Φ₁ (i, a) (k, b) * ((if k = j then (1 : ℂ) else 0) * ∑ c : Fin d₂, S b c * star (S a c)) =
          ∑ c : Fin d₂, ∑ b : Fin d₂, ∑ a : Fin d₂,
            star (S a c) * choi Φ₁ (i, a) (j, b) * S b c := by
        have h1 : ∀ a : Fin d₂,
            ∑ k : Fin d₁, ∑ b : Fin d₂,
              choi Φ₁ (i, a) (k, b) * ((if k = j then (1 : ℂ) else 0) * ∑ c : Fin d₂, S b c * star (S a c)) =
            ∑ b : Fin d₂, ∑ c : Fin d₂, star (S a c) * choi Φ₁ (i, a) (j, b) * S b c := by
          intro a
          rw [Finset.sum_eq_single j]
          · simp only [↓reduceIte, one_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => by ring
          · intro k _ hkj; simp [hkj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        simp_rw [h1]
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext b
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      rw [hL]
      symm
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, one_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, one_mul, Finset.sum_mul, star_star]
        · intro k _ hki
          refine Finset.sum_eq_zero fun a _ => by simp [Ne.symm hki]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro k _ hkj
        refine Finset.sum_eq_zero fun b _ => by simp [Ne.symm hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    dsimp only
    rw [hTrB]
    exact partialTraceB_posSemidef (h₁.mul_mul_conjTranspose_same _)
  · ext ⟨i, a⟩ ⟨j, b⟩
    rw [choi_comp_entry, hchoi]
    simp only [Matrix.sum_apply, kron, kronRect, Matrix.kroneckerMap_apply, partialTraceB,
      Matrix.mul_apply, Matrix.one_apply, Matrix.transpose_apply, Fintype.sum_prod_type]
    have hR : ∀ ℓ : Fin N,
        (∑ r : Fin d₂, ∑ k : Fin d₁, ∑ s : Fin d₂,
          choi Φ₁ (i, r) (k, s) * ((if k = j then (1 : ℂ) else 0) * P ℓ r s)) * Q ℓ a b =
        ∑ r : Fin d₂, ∑ s : Fin d₂, choi Φ₁ (i, r) (j, s) * (P ℓ r s * Q ℓ a b) := by
      intro ℓ
      have h1 : ∀ r : Fin d₂,
          ∑ k : Fin d₁, ∑ s : Fin d₂,
            choi Φ₁ (i, r) (k, s) * ((if k = j then (1 : ℂ) else 0) * P ℓ r s) =
          ∑ s : Fin d₂, choi Φ₁ (i, r) (j, s) * P ℓ r s := by
        intro r
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      simp_rw [h1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      refine Finset.sum_congr rfl fun s _ => by ring
    simp_rw [hR, Finset.mul_sum]
    conv_rhs =>
      rw [Finset.sum_comm]
      arg 2; ext r
      rw [Finset.sum_comm]

/-! ### Projection, operator-square, trace, and Schatten-1 inequalities -/

/-- If `Rᴴ * R = 1`, then `R * Rᴴ ≼ 1`. -/
lemma loewner_proj_le_one_of_iso {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (R : Matrix m n ℂ) (hR : Rᴴ * R = 1) : LoewnerLE (R * Rᴴ) 1 := by
  rw [LoewnerLE]
  have hsq : (1 - R * Rᴴ)ᴴ * (1 - R * Rᴴ) = 1 - R * Rᴴ := by
    have hH : (1 - R * Rᴴ)ᴴ = 1 - R * Rᴴ := by
      simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
    rw [hH, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul]
    have hidem : (R * Rᴴ) * (R * Rᴴ) = R * Rᴴ := by
      calc
        R * Rᴴ * (R * Rᴴ) = R * (Rᴴ * R) * Rᴴ := by simp only [Matrix.mul_assoc]
        _ = R * Rᴴ := by rw [hR, Matrix.mul_one]
    rw [hidem]; abel
  rw [← hsq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- If `U * Uᴴ = 1`, then `Uᴴ * U ≼ 1`. -/
lemma loewner_proj_le_one_of_coiso {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (U : Matrix m n ℂ) (hU : U * Uᴴ = 1) : LoewnerLE (Uᴴ * U) 1 := by
  have h := loewner_proj_le_one_of_iso Uᴴ (by simpa using hU)
  simpa using h

/-- If `0 ≼ C ≼ 1`, then `C * C ≼ C`. -/
lemma loewner_sq_le_self {n : Type*} [Fintype n] [DecidableEq n] {C : Matrix n n ℂ}
    (h0 : C.PosSemidef) (h1 : LoewnerLE C 1) : LoewnerLE (C * C) C := by
  let S := psdSqrt C h0
  have hS : S * S = C := psdSqrt_mul_self C h0
  have hSH : Sᴴ = S := (psdSqrt_isHermitian C h0).eq
  have hsub : C - C * C = S * (1 - C) * Sᴴ := by
    rw [hSH, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hS]
    have hcomm : S * C * S = C * C := by
      calc
        S * C * S = S * (S * S) * S := by rw [← hS]
        _ = (S * S) * (S * S) := by simp only [Matrix.mul_assoc]
        _ = C * C := by rw [hS]
    rw [hcomm]
  rw [LoewnerLE, hsub]
  exact h1.mul_mul_conjTranspose_same S

/-- If `-1 ≼ H ≼ 1` (i.e. `(1 - H).PosSemidef ∧ (1 + H).PosSemidef`), then `H * H ≼ 1`. -/
lemma loewner_sq_le_one {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
    (hpos : (1 - H).PosSemidef) (hneg : (1 + H).PosSemidef) : LoewnerLE (H * H) 1 := by
  have hH : H.IsHermitian := by
    have h1 := hpos.isHermitian
    change Hᴴ = H
    have := congrArg (fun X => (1 : Matrix n n ℂ) - X) h1.eq
    simpa [Matrix.conjTranspose_sub] using this
  have hsub : 1 - H * H = hermFunc H hH (fun x => 1 - x * x) := by
    rw [← hermFunc_one H hH]
    conv_lhs => arg 2; rw [← hermFunc_id H hH]
    rw [hermFunc_mul, hermFunc_sub]
    rfl
  rw [LoewnerLE, hsub]
  refine hermFunc_posSemidef H hH fun i => ?_
  let v : n → ℂ := ⇑(hH.eigenvectorBasis i)
  have hv_norm : star v ⬝ᵥ v = 1 := by
    have h1 : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
    have h2 : @inner ℂ _ _ (hH.eigenvectorBasis i) (hH.eigenvectorBasis i) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, h1]; simp
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h2
    exact h2
  have hv_eig : H *ᵥ v = (hH.eigenvalues i : ℂ) • v := by
    simpa [v, RCLike.real_smul_eq_coe_smul] using hH.mulVec_eigenvectorBasis i
  have hle1 : hH.eigenvalues i ≤ 1 := by
    have hnn := hpos.re_dotProduct_nonneg v
    have hcalc : star v ⬝ᵥ ((1 - H) *ᵥ v) = ((1 - hH.eigenvalues i : ℝ) : ℂ) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv_eig, dotProduct_sub, dotProduct_smul,
        hv_norm, smul_eq_mul, mul_one]
      simp
    rw [hcalc] at hnn
    have hnn' : 0 ≤ 1 - hH.eigenvalues i := by simpa using hnn
    linarith
  have hge_neg1 : -1 ≤ hH.eigenvalues i := by
    have hnn := hneg.re_dotProduct_nonneg v
    have hcalc : star v ⬝ᵥ ((1 + H) *ᵥ v) = ((1 + hH.eigenvalues i : ℝ) : ℂ) := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, hv_eig, dotProduct_add, dotProduct_smul,
        hv_norm, smul_eq_mul, mul_one]
      simp
    rw [hcalc] at hnn
    have hnn' : 0 ≤ 1 + hH.eigenvalues i := by simpa using hnn
    linarith
  nlinarith

/-- For PSD `A, B`, `0 ≤ Re Tr(A * B)`. -/
lemma trace_mul_posSemidef_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ Complex.re (A * B).trace := by
  let S := psdSqrt A hA
  have hS : S * S = A := psdSqrt_mul_self A hA
  have hSH : Sᴴ = S := (psdSqrt_isHermitian A hA).eq
  have htr : (A * B).trace = (S * B * Sᴴ).trace := by
    rw [hSH, ← hS, Matrix.mul_assoc, Matrix.trace_mul_comm S (S * B), Matrix.mul_assoc]
  rw [htr]
  exact (Complex.le_def.mp (hB.mul_mul_conjTranspose_same S).trace_nonneg).1

lemma trace_mul_isHermitian_im_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Complex.im (A * B).trace = 0 := by
  have hstar : starRingEnd ℂ (A * B).trace = (A * B).trace := by
    change star (A * B).trace = (A * B).trace
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
      Matrix.trace_mul_comm]
  have hconj := congrArg Complex.im hstar
  rw [Complex.conj_im] at hconj
  linarith

lemma trace_mul_le_of_loewnerLE {n : Type*} [Fintype n] [DecidableEq n]
    {D X Y : Matrix n n ℂ} (hD : D.PosSemidef) (hXY : LoewnerLE X Y) :
    Complex.re (D * X).trace ≤ Complex.re (D * Y).trace := by
  have h := trace_mul_posSemidef_nonneg hD hXY
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at h
  linarith

/-- Frobenius Cauchy-Schwarz for finite families of complex matrices:
`(∑_k Re Tr(U_kᴴ V_k))^2 ≤ (∑_k Re Tr(U_kᴴ U_k)) * (∑_k Re Tr(V_kᴴ V_k))`. -/
lemma frobenius_sum_cauchy_schwarz {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]
    (U V : ι → Matrix m n ℂ) :
    (∑ k : ι, Complex.re ((U k)ᴴ * V k).trace) ^ 2 ≤
      (∑ k : ι, Complex.re ((U k)ᴴ * U k).trace) *
      (∑ k : ι, Complex.re ((V k)ᴴ * V k).trace) := by
  have hre : ∀ (P Q : Matrix m n ℂ), Complex.re (Pᴴ * Q).trace =
      ∑ i : m, ∑ j : n,
        (Complex.re (P i j) * Complex.re (Q i j) +
         Complex.im (P i j) * Complex.im (Q i j)) := by
    intro P Q
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Complex.mul_re]
  have hU : ∀ k : ι, Complex.re ((U k)ᴴ * U k).trace =
      ∑ i : m, ∑ j : n, (Complex.re (U k i j) ^ 2 + Complex.im (U k i j) ^ 2) := by
    intro k
    rw [hre (U k) (U k)]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => by ring
  have hV : ∀ k : ι, Complex.re ((V k)ᴴ * V k).trace =
      ∑ i : m, ∑ j : n, (Complex.re (V k i j) ^ 2 + Complex.im (V k i j) ^ 2) := by
    intro k
    rw [hre (V k) (V k)]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => by ring
  have hUV : ∀ k : ι, Complex.re ((U k)ᴴ * V k).trace =
      ∑ i : m, ∑ j : n,
        (Complex.re (U k i j) * Complex.re (V k i j) +
         Complex.im (U k i j) * Complex.im (V k i j)) := fun k => hre (U k) (V k)
  simp_rw [hUV, hU, hV]
  let a : ((ι × m × n) × Bool) → ℝ := fun p =>
    if p.2 then Complex.re (U p.1.1 p.1.2.1 p.1.2.2) else Complex.im (U p.1.1 p.1.2.1 p.1.2.2)
  let b : ((ι × m × n) × Bool) → ℝ := fun p =>
    if p.2 then Complex.re (V p.1.1 p.1.2.1 p.1.2.2) else Complex.im (V p.1.1 p.1.2.1 p.1.2.2)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ((ι × m × n) × Bool)) a b
  have hsum_ab : ∑ p : (ι × m × n) × Bool, a p * b p =
      ∑ k : ι, ∑ i : m, ∑ j : n,
        (Complex.re (U k i j) * Complex.re (V k i j) +
         Complex.im (U k i j) * Complex.im (V k i j)) := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, a, b, ↓reduceIte, Bool.false_eq_true]
  have hsum_aa : ∑ p : (ι × m × n) × Bool, a p ^ 2 =
      ∑ k : ι, ∑ i : m, ∑ j : n, (Complex.re (U k i j) ^ 2 + Complex.im (U k i j) ^ 2) := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, a, ↓reduceIte, Bool.false_eq_true]
  have hsum_bb : ∑ p : (ι × m × n) × Bool, b p ^ 2 =
      ∑ k : ι, ∑ i : m, ∑ j : n, (Complex.re (V k i j) ^ 2 + Complex.im (V k i j) ^ 2) := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, b, ↓reduceIte, Bool.false_eq_true]
  rwa [hsum_ab, hsum_aa, hsum_bb] at hcs

/-- Rank-1 decomposition equivalence for `IsSeparable`: every separable operator is a finite sum
of pure product rank-1 projectors `|a_t⟩⟨a_t| ⊗ |b_t⟩⟨b_t|`. -/
lemma isSeparable_iff_sum_rankOne {d₁ d₂ : ℕ} (W : BiMat d₁ d₂) :
    IsSeparable W ↔
      ∃ (N : ℕ) (a : Fin N → Fin d₁ → ℂ) (b : Fin N → Fin d₂ → ℂ),
        W = ∑ t : Fin N, kron (Matrix.vecMulVec (a t) (star (a t)))
          (Matrix.vecMulVec (b t) (star (b t))) := by
  constructor
  · rintro ⟨N, P, Q, hP, hQ, rfl⟩
    have hrank1 : ∀ {d : ℕ} (M : Mat d) (hM : M.PosSemidef),
        M = ∑ i : Fin d, Matrix.vecMulVec
          (fun x => (Real.sqrt (hM.1.eigenvalues i) : ℂ) * (hM.1.eigenvectorUnitary : Mat d) x i)
          (star (fun x => (Real.sqrt (hM.1.eigenvalues i) : ℂ) * (hM.1.eigenvectorUnitary : Mat d) x i)) := by
      intro d M hM
      have hspec := hM.1.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hspec
      ext x y
      have hent := congrFun (congrFun hspec x) y
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        Function.comp_apply, RCLike.ofReal_eq_complex_ofReal] at hent ⊢
      rw [hent]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, star_mul', Complex.star_def, Complex.conj_ofReal]
        have hsq : ((Real.sqrt (hM.1.eigenvalues i) : ℂ) * (Real.sqrt (hM.1.eigenvalues i) : ℂ)) =
            (hM.1.eigenvalues i : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hM.eigenvalues_nonneg i)]
        calc
          (hM.1.eigenvectorUnitary : Mat d) x i * (hM.1.eigenvalues i : ℂ) *
              (starRingEnd ℂ) ((hM.1.eigenvectorUnitary : Mat d) y i)
            = (hM.1.eigenvectorUnitary : Mat d) x i *
                ((Real.sqrt (hM.1.eigenvalues i) : ℂ) * (Real.sqrt (hM.1.eigenvalues i) : ℂ)) *
                (starRingEnd ℂ) ((hM.1.eigenvectorUnitary : Mat d) y i) := by rw [hsq]
          _ = _ := by ring
      · intro k _ hki; simp [hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    let idx := (Fintype.equivFin (Fin N × Fin d₁ × Fin d₂)).symm
    let aFun : Fin N × Fin d₁ × Fin d₂ → Fin d₁ → ℂ := fun p x =>
      (Real.sqrt ((hP p.1).1.eigenvalues p.2.1) : ℂ) *
        ((hP p.1).1.eigenvectorUnitary : Mat d₁) x p.2.1
    let bFun : Fin N × Fin d₁ × Fin d₂ → Fin d₂ → ℂ := fun p y =>
      (Real.sqrt ((hQ p.1).1.eigenvalues p.2.2) : ℂ) *
        ((hQ p.1).1.eigenvectorUnitary : Mat d₂) y p.2.2
    refine ⟨Fintype.card (Fin N × Fin d₁ × Fin d₂), fun t => aFun (idx t), fun t => bFun (idx t), ?_⟩
    rw [Equiv.sum_comp idx (fun p => kron (Matrix.vecMulVec (aFun p) (star (aFun p)))
      (Matrix.vecMulVec (bFun p) (star (bFun p))))]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    conv_lhs => rw [hrank1 (P ℓ) (hP ℓ), hrank1 (Q ℓ) (hQ ℓ), kron_sum_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [kron_sum_right]
  · rintro ⟨N, a, b, rfl⟩
    exact ⟨N, fun t => Matrix.vecMulVec (a t) (star (a t)),
      fun t => Matrix.vecMulVec (b t) (star (b t)),
      fun t => Matrix.posSemidef_vecMulVec_self_star (a t),
      fun t => Matrix.posSemidef_vecMulVec_self_star (b t), rfl⟩

/-! ### Nuclear norm factorization upper bound (for CCNR and CMC certification) -/

/-- Exact polar trace representation of the nuclear norm: there exists `W : Matrix n m ℂ`
with `W * Wᴴ ≼ 1` such that `‖A‖₁ = Re Tr(W * A)`. -/
lemma exists_polar_trace_eq_nuclearNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) :
    ∃ W : Matrix n m ℂ, LoewnerLE (W * Wᴴ) 1 ∧
      nuclearNorm A = Complex.re (W * A).trace := by
  let H := Aᴴ * A
  have hH : H.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  let Si := psdInvSqrt H hH
  refine ⟨Si * Aᴴ, ?_, ?_⟩
  · have hmul : (Si * Aᴴ) * (Si * Aᴴ)ᴴ = psdProj H hH := by
      calc
        Si * Aᴴ * (Si * Aᴴ)ᴴ = Si * (Aᴴ * A) * Siᴴ := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
        _ = Si * H * Si := by rw [(psdInvSqrt_isHermitian H hH).eq]
        _ = (Si * psdSqrt H hH) * (psdSqrt H hH * Si) := by
          have hsq : psdSqrt H hH * psdSqrt H hH = H := psdSqrt_mul_self H hH
          calc
            Si * H * Si = Si * (psdSqrt H hH * psdSqrt H hH) * Si := by rw [hsq]
            _ = (Si * psdSqrt H hH) * (psdSqrt H hH * Si) := by simp only [Matrix.mul_assoc]
        _ = psdProj H hH * psdProj H hH := by
          rw [psdInvSqrt_mul_psdSqrt, psdSqrt_mul_psdInvSqrt]
        _ = psdProj H hH := by
          rw [psdProj, hermFunc_mul]
          refine hermFunc_congr H hH.isHermitian fun i => by split_ifs <;> simp
    rw [hmul, LoewnerLE]
    have hsub : 1 - psdProj H hH = hermFunc H hH.isHermitian (fun x => if 0 < x then 0 else 1) := by
      rw [← hermFunc_one H hH.isHermitian, psdProj, hermFunc_sub]
      refine hermFunc_congr H hH.isHermitian fun i => by split_ifs <;> norm_num
    rw [hsub]
    exact hermFunc_posSemidef H hH.isHermitian fun i => by split_ifs <;> norm_num
  · have hWA : Si * Aᴴ * A = psdSqrt H hH := by
      rw [Matrix.mul_assoc]
      change psdInvSqrt H hH * H = psdSqrt H hH
      conv_lhs => arg 2; rw [← hermFunc_id H hH.isHermitian]
      rw [psdInvSqrt, hermFunc_mul, psdSqrt]
      refine hermFunc_congr H hH.isHermitian fun i => ?_
      have hnn := hH.eigenvalues_nonneg i
      split_ifs with hp
      · have hsq : Real.sqrt (hH.1.eigenvalues i) * Real.sqrt (hH.1.eigenvalues i) =
            hH.1.eigenvalues i := Real.mul_self_sqrt (le_of_lt hp)
        have hpos : Real.sqrt (hH.1.eigenvalues i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
        calc
          (Real.sqrt (hH.1.eigenvalues i))⁻¹ * id (hH.1.eigenvalues i)
            = (Real.sqrt (hH.1.eigenvalues i))⁻¹ *
                (Real.sqrt (hH.1.eigenvalues i) * Real.sqrt (hH.1.eigenvalues i)) := by
                simp [hsq]
          _ = Real.sqrt (hH.1.eigenvalues i) := by field_simp [hpos]
      · have hz : hH.1.eigenvalues i = 0 := le_antisymm (not_lt.mp hp) hnn
        simp [hz]
    rw [hWA]
    have htr : (psdSqrt H hH).trace =
        ∑ i : n, (Real.sqrt (hH.1.eigenvalues i) : ℂ) := by
      unfold psdSqrt hermFunc
      rw [Matrix.trace_mul_cycle]
      have hUU : (hH.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
          (hH.1.eigenvectorUnitary : Matrix n n ℂ) = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.1.eigenvectorUnitary
      rw [hUU, Matrix.one_mul, Matrix.trace_diagonal]
    rw [htr, Complex.re_sum]
    simp [nuclearNorm, H]

/-- Schatten-1 factorization + remainder bound: for any `A, X, Y`,
`‖A‖₁ ≤ ‖X‖_F * ‖Y‖_F + √|n| * ‖A - X * Y‖_F`. -/
lemma nuclearNorm_le_frob_mul_add_err {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    [DecidableEq m] [DecidableEq k] [DecidableEq n]
    (A : Matrix m n ℂ) (X : Matrix m k ℂ) (Y : Matrix k n ℂ) :
    nuclearNorm A ≤
      Real.sqrt (Complex.re (Xᴴ * X).trace) * Real.sqrt (Complex.re (Yᴴ * Y).trace) +
      Real.sqrt (Fintype.card n : ℝ) *
        Real.sqrt (Complex.re ((A - X * Y)ᴴ * (A - X * Y)).trace) := by
  obtain ⟨W, hW_le, hW_eq⟩ := exists_polar_trace_eq_nuclearNorm A
  have hsplit : W * A = W * (X * Y) + W * (A - X * Y) := by
    rw [← Matrix.mul_add]; simp
  rw [hW_eq, hsplit, Matrix.trace_add, Complex.add_re]
  have h1 : Complex.re (W * (X * Y)).trace ≤
      Real.sqrt (Complex.re (Xᴴ * X).trace) * Real.sqrt (Complex.re (Yᴴ * Y).trace) := by
    have heq : (W * (X * Y)).trace = (Xᴴᴴ * (Y * W)ᴴᴴ).trace := by
      simp only [Matrix.conjTranspose_conjTranspose]
      rw [Matrix.trace_mul_comm W (X * Y), Matrix.mul_assoc]
    have heq' : (W * (X * Y)).trace = ((Xᴴ)ᴴ * (Y * W)).trace := by
      simpa [Matrix.conjTranspose_conjTranspose] using heq
    rw [heq']
    have hcs := frobenius_sum_cauchy_schwarz (ι := Unit) (fun _ => Xᴴ) (fun _ => Y * W)
    simp only [Fintype.sum_unique] at hcs
    have hX_tr : Complex.re (Xᴴᴴ * Xᴴ).trace = Complex.re (Xᴴ * X).trace := by
      simp only [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm X Xᴴ]
    have hYW : Complex.re ((Y * W)ᴴ * (Y * W)).trace ≤ Complex.re (Yᴴ * Y).trace := by
      have htr1 : ((Y * W)ᴴ * (Y * W)).trace = ((Yᴴ * Y) * (W * Wᴴ)).trace := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm Wᴴ, Matrix.mul_assoc]
        simp only [Matrix.mul_assoc]
      have htr2 : (Yᴴ * Y).trace = ((Yᴴ * Y) * 1).trace := by rw [Matrix.mul_one]
      rw [htr1, htr2]
      exact trace_mul_le_of_loewnerLE (Matrix.posSemidef_conjTranspose_mul_self Y) hW_le
    have hX_nn : 0 ≤ Complex.re (Xᴴ * X).trace :=
      (Complex.le_def.mp (Matrix.posSemidef_conjTranspose_mul_self X).trace_nonneg).1
    have hsq : (Complex.re ((Xᴴ)ᴴ * (Y * W)).trace) ^ 2 ≤
        Complex.re (Xᴴ * X).trace * Complex.re (Yᴴ * Y).trace := by
      rw [hX_tr] at hcs
      exact le_trans hcs (mul_le_mul_of_nonneg_left hYW hX_nn)
    rw [← Real.sqrt_mul hX_nn]
    exact le_trans (le_abs_self _) (by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq)
  have h2 : Complex.re (W * (A - X * Y)).trace ≤
      Real.sqrt (Fintype.card n : ℝ) *
        Real.sqrt (Complex.re ((A - X * Y)ᴴ * (A - X * Y)).trace) := by
    have heq : (W * (A - X * Y)).trace = (Wᴴᴴ * (A - X * Y)).trace := by simp
    rw [heq]
    have hcs := frobenius_sum_cauchy_schwarz (ι := Unit) (fun _ => Wᴴ) (fun _ => A - X * Y)
    simp only [Fintype.sum_unique, Matrix.conjTranspose_conjTranspose] at hcs
    have hW_tr : Complex.re (W * Wᴴ).trace ≤ (Fintype.card n : ℝ) := by
      have hle := trace_mul_le_of_loewnerLE (Matrix.PosSemidef.one (n := n) (R := ℂ)) hW_le
      simpa [Matrix.trace_one] using hle
    have hE_nn : 0 ≤ Complex.re ((A - X * Y)ᴴ * (A - X * Y)).trace :=
      (Complex.le_def.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1
    have hsq : (Complex.re (Wᴴᴴ * (A - X * Y)).trace) ^ 2 ≤
        (Fintype.card n : ℝ) * Complex.re ((A - X * Y)ᴴ * (A - X * Y)).trace := by
      rw [Matrix.conjTranspose_conjTranspose]
      exact le_trans hcs (mul_le_mul_of_nonneg_right hW_tr hE_nn)
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact le_trans (le_abs_self _) (by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq)
  linarith

end ChristandlPPT2
