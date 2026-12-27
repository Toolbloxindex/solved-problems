module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Open-Neighborhood Clifford-Symplectic Theorems for Christandl's Complex PPT^2 Conjecture in Dimension Four

Statements of the main results from [the manuscript](https://doi.org/10.5281/zenodo.25098858):
Lemmas 1.4 and 1.5 (singular-marginal Clifford matrix-ball inequality and master operator-ball
separability criterion), Theorem D and Corollary 1.7 (universal reduction-map ball and
qubit-wire `PPT^2`), Theorems A, B, and E (one-sided spin-factor, open-neighborhood `(c, s)`,
one-sided `A^+`, and pure-`sp(2)` dual `A'` entanglement-breaking theorems), Theorem F
(Horodecki Hadamard private-bit channel square `Φ_pbit ∘ Φ_pbit ∈ EB`), Theorem G (universal
Breuer-Hall complete positivity), and Theorem H (sharp nonlinear `sp(2)` separability bound
`S_E ≼ 2 F_0` and strict-interior `16 × 16` PPT witness escaping Breuer-Hall, CCNR, and CMC).
-/

@[expose] public section

set_option warn.sorry false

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

/-- Partial trace over the second subsystem `Tr_B(X)`. -/
def partialTraceB {d₁ d₂ : ℕ} (X : BiMat d₁ d₂) : Mat d₁ :=
  fun i j => ∑ a : Fin d₂, X (i, a) (j, a)

/-- Partial trace over the first subsystem `Tr_A(X)`. -/
def partialTraceA {d₁ d₂ : ℕ} (X : BiMat d₁ d₂) : Mat d₂ :=
  fun a b => ∑ i : Fin d₁, X (i, a) (i, b)

/-- Unnormalized Choi matrix `C_Φ = ∑_{i,j} E_{ij} ⊗ Φ(E_{ij})`. -/
def choi {d₁ d₂ : ℕ} (Φ : Mat d₁ →ₗ[ℂ] Mat d₂) : BiMat d₁ d₂ :=
  fun (i, a) (j, b) => Φ (Matrix.single i j 1) a b

/-- Hilbert-Schmidt adjoint `Φ^* : Mat d₂ →ₗ[ℂ] Mat d₁`. -/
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

/-- Covariance Matrix Criterion (CMC) value. -/
noncomputable def cmcVal {d₁ d₂ : ℕ} (ρ : BiMat d₁ d₂) : ℝ :=
  ccnrNorm (ρ - kron (partialTraceB ρ) (partialTraceA ρ)) -
    Real.sqrt ((1 - Complex.re ((partialTraceB ρ * partialTraceB ρ).trace)) *
      (1 - Complex.re ((partialTraceA ρ * partialTraceA ρ).trace)))

/-- Real functional calculus `f(M)` for a Hermitian matrix `M`. -/
noncomputable def hermFunc {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.IsHermitian) (f : ℝ → ℝ) : Matrix n n ℂ :=
  (hM.eigenvectorUnitary : Matrix n n ℂ) *
    Matrix.diagonal (fun i => (f (hM.eigenvalues i) : ℂ)) *
    (hM.eigenvectorUnitary : Matrix n n ℂ)ᴴ

/-- Moore-Penrose pseudoinverse `M^+` of a PSD matrix. -/
noncomputable def psdPinv {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.PosSemidef) : Matrix n n ℂ :=
  hermFunc M hM.isHermitian (fun x => if 0 < x then x⁻¹ else 0)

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

/-- The ten Hermitian unitary generators `L_a = -i γ_i γ_j` of `i sp(2)`. -/
def Lgen (a : Fin 10) : Mat 4 :=
  (-Complex.I) • (gamma (sp2Pair a).1 * gamma (sp2Pair a).2)

/-- The six-dimensional complex spin factor `S_ℂ = span_ℂ {I_4, γ₁, ..., γ₅}`. -/
def spinFactor : Submodule ℂ (Mat 4) :=
  Submodule.span ℂ ({(1 : Mat 4)} ∪ Set.range gamma)

/-- Gauge-transformed left map `Φ̃₁ = Ad_{T⁻¹} ∘ Φ₁`. -/
noncomputable def tildePhi1 {d₁ : ℕ} (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 4) (T : GL (Fin 4) ℂ) :
    Mat d₁ →ₗ[ℂ] Mat 4 :=
  (adMap (T⁻¹ : Mat 4)).comp Φ₁

/-- Gauge-transformed right map `Φ̃₂ = Φ₂ ∘ Ad_T`. -/
def tildePhi2 {d₂ : ℕ} (Φ₂ : Mat 4 →ₗ[ℂ] Mat d₂) (T : GL (Fin 4) ℂ) :
    Mat 4 →ₗ[ℂ] Mat d₂ :=
  Φ₂.comp (adMap (T : Mat 4))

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

/-- Single-qubit Pauli matrices `{I, X, Y, Z}` indexed by `Fin 4`. -/
def pauli1Q (a : Fin 4) : Mat 2 :=
  if a = 0 then pauliI
  else if a = 1 then pauliX
  else if a = 2 then pauliY
  else pauliZ

/-- Two-qubit Pauli basis `σ_a ⊗ σ_b ∈ M_4(ℂ)`. -/
def pauli2Q (a b : Fin 4) : Mat 4 :=
  kron2 (pauli1Q a) (pauli1Q b)

/-- Key weight `p = 2 - √2` of the Horodecki Hadamard private-bit state. -/
noncomputable def pbitKeyWeight : ℝ := 2 - Real.sqrt 2

/-- Unnormalized `16 ρ_pbit` Horodecki Hadamard private-bit state. -/
noncomputable def rhoPbit16 : BiMat 4 4 :=
  let p : ℝ := pbitKeyWeight
  let q : ℝ := p / Real.sqrt 2
  let h : ℝ := p / 2
  kron (pauli2Q 0 0) (pauli2Q 0 0) +
  ((2 * p - 1 : ℝ) : ℂ) • kron (pauli2Q 3 0) (pauli2Q 3 0) +
  (q : ℂ) • (kron (pauli2Q 0 3) (pauli2Q 0 3) - kron (pauli2Q 3 3) (pauli2Q 3 3)) +
  (h : ℂ) • (kron (pauli2Q 1 0) (pauli2Q 1 3) + kron (pauli2Q 1 3) (pauli2Q 1 0) +
    kron (pauli2Q 1 1) (pauli2Q 1 1) + kron (pauli2Q 1 2) (pauli2Q 1 2)) -
  (h : ℂ) • (kron (pauli2Q 2 0) (pauli2Q 2 3) + kron (pauli2Q 2 3) (pauli2Q 2 0) +
    kron (pauli2Q 2 1) (pauli2Q 2 1) + kron (pauli2Q 2 2) (pauli2Q 2 2))

lemma phiPbit_map_add (X Y : Mat 4) :
    partialTraceA (((1 / 4 : ℂ) • rhoPbit16) * kron (X + Y)ᵀ 1) =
      partialTraceA (((1 / 4 : ℂ) • rhoPbit16) * kron Xᵀ 1) +
      partialTraceA (((1 / 4 : ℂ) • rhoPbit16) * kron Yᵀ 1) := by
  rw [Matrix.transpose_add]
  have hka : kron (Xᵀ + Yᵀ) (1 : Mat 4) = kron Xᵀ 1 + kron Yᵀ 1 := by
    ext ⟨i, a⟩ ⟨j, b⟩; simp only [kron, kronRect, Matrix.kroneckerMap_apply, Matrix.add_apply, add_mul]
  rw [hka, Matrix.mul_add]
  ext a b; simp only [partialTraceA, Matrix.add_apply, Finset.sum_add_distrib]

lemma phiPbit_map_smul (c : ℂ) (X : Mat 4) :
    partialTraceA (((1 / 4 : ℂ) • rhoPbit16) * kron (c • X)ᵀ 1) =
      c • partialTraceA (((1 / 4 : ℂ) • rhoPbit16) * kron Xᵀ 1) := by
  rw [Matrix.transpose_smul]
  have hks : kron (c • Xᵀ) (1 : Mat 4) = c • kron Xᵀ 1 := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [kron, kronRect, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [hks, Matrix.mul_smul]
  ext a b; simp only [partialTraceA, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- The Horodecki Hadamard private-bit channel `Φ_pbit : M_4(ℂ) → M_4(ℂ)`. -/
noncomputable def phiPbit : Mat 4 →ₗ[ℂ] Mat 4 where
  toFun X := partialTraceA (((1 / 4 : ℂ) • rhoPbit16) * kron Xᵀ 1)
  map_add' := phiPbit_map_add
  map_smul' := phiPbit_map_smul

/-- Breuer-Hall indecomposable positive map `R_BH(X) = Tr(X) I_4 - X - Vᴴ Xᵀ V` on `M_4(ℂ)`. -/
def breuerHallMap : Mat 4 →ₗ[ℂ] Mat 4 where
  toFun X := X.trace • (1 : Mat 4) - X - Vsympᴴ * Xᵀ * Vsymp
  map_add' X Y := by
    rw [Matrix.trace_add, add_smul, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul,
      add_sub_add_comm, add_sub_add_comm]
  map_smul' c X := by
    simp only [Matrix.trace_smul, smul_eq_mul, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul,
      smul_sub, smul_smul]; rfl

/-- `O(5)`-rotated Breuer-Hall witness `W_O = (1/2) (I_4 ⊗ I_4 - ∑_k γ_kᵀ ⊗ (O γ)_k)`. -/
noncomputable def breuerHallWitnessO (O : Matrix (Fin 5) (Fin 5) ℝ) : BiMat 4 4 :=
  (1 / 2 : ℂ) • (kron (1 : Mat 4) (1 : Mat 4) -
    ∑ k : Fin 5, kron (gamma k)ᵀ (∑ j : Fin 5, (O k j : ℂ) • gamma j))

/-- Canonical Breuer-Hall witness `W_BH = W_{I_5} = C_{R_BH}`. -/
noncomputable def breuerHallWitness : BiMat 4 4 := breuerHallWitnessO 1

/-- Gauge-transformed bipartite operator `(I_d ⊗ T⁻¹) C (I_d ⊗ T⁻¹)ᴴ`. -/
noncomputable def tildeState {d : ℕ} (C : BiMat d 4) (T : GL (Fin 4) ℂ) : BiMat d 4 :=
  kron (1 : Mat d) (T⁻¹ : Mat 4) * C * (kron (1 : Mat d) (T⁻¹ : Mat 4))ᴴ

/-- Gauge-relative marginal `F₀(C, T) = Tr_B((I_d ⊗ T⁻¹) C (I_d ⊗ T⁻¹)ᴴ)`. -/
noncomputable def stateF0 {d : ℕ} (C : BiMat d 4) (T : GL (Fin 4) ℂ) : Mat d :=
  partialTraceB (tildeState C T)

/-- Gauge-relative `i sp(2)` coefficient `E_a(C, T) = Tr_B(C̃ (I_d ⊗ L_a))`. -/
noncomputable def stateEa {d : ℕ} (C : BiMat d 4) (T : GL (Fin 4) ℂ) (a : Fin 10) : Mat d :=
  partialTraceB (tildeState C T * kron 1 (Lgen a))

end ChristandlPPT2

open ChristandlPPT2
open scoped Matrix BigOperators ComplexOrder

/-- Lemmas 1.4-1.5, Theorem D, and Corollary 1.7: singular-marginal Clifford matrix-ball
inequality, master operator-ball separability criterion, universal `m`-dimensional
reduction-map PPT ball, and qubit-wire `PPT^2` in arbitrary outer dimensions. -/
theorem christandl_lemmas_and_reduction_ball :
    (∀ {d : ℕ} (F₀ : Mat d) (F : Fin 5 → Mat d),
      F₀.IsHermitian → (∀ k, (F k).IsHermitian) →
      (kron F₀ 1 + ∑ k : Fin 5, kron (F k) (gamma k)).PosSemidef →
      ∃ hF0 : F₀.PosSemidef,
        (∀ k v, F₀ *ᵥ v = 0 → F k *ᵥ v = 0) ∧
        LoewnerLE (∑ k : Fin 5, F k * psdPinv F₀ hF0 * F k) F₀) ∧
    (∀ {dA dB m : ℕ} (P : Mat dA) (Q : Mat dB) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
      (A : Fin m → Mat dA) (B : Fin m → Mat dB),
      (∀ k, (A k).IsHermitian) → (∀ k, (B k).IsHermitian) →
      (∀ k v, P *ᵥ v = 0 → A k *ᵥ v = 0) → (∀ k v, Q *ᵥ v = 0 → B k *ᵥ v = 0) →
      ∀ (α β : ℝ), 0 ≤ α → 0 ≤ β → α * β ≤ 1 →
      LoewnerLE (∑ k : Fin m, A k * psdPinv P hP * A k) (α • P) →
      LoewnerLE (∑ k : Fin m, B k * psdPinv Q hQ * B k) (β • Q) →
      IsSeparable (kron P Q + ∑ k : Fin m, kron (A k) (B k))) ∧
    (∀ {d m : ℕ}, 0 < m → ∀ (C : BiMat d m), C.PosSemidef → (partialTransposeB C).PosSemidef →
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι], Fintype.card ι = m * m - 1 →
      ∀ (B : ι → Mat m), (∀ α, (B α).IsHermitian) → (∀ α, (B α).trace = 0) →
      (∀ α β, (B α * B β).trace = if α = β then (m : ℂ) else 0) →
      ∃ hF0 : (partialTraceB C).PosSemidef,
        let A : ι → Mat d := fun α => partialTraceB (C * kron 1 (B α))
        (∀ α v, partialTraceB C *ᵥ v = 0 → A α *ᵥ v = 0) ∧
        LoewnerLE (∑ α : ι, A α * psdPinv (partialTraceB C) hF0 * A α)
          (((m : ℝ) - 1) • partialTraceB C)) ∧
    (∀ {d₁ d₂ : ℕ} (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 2) (Φ₂ : Mat 2 →ₗ[ℂ] Mat d₂),
      IsPPT Φ₁ → IsPPT Φ₂ → IsEntanglementBreaking (Φ₂.comp Φ₁)) := by
  sorry

/-- Theorems A, B, and E: one-sided spin-factor × arbitrary PPT entanglement breaking,
open-neighborhood `(c, s)` criterion, one-sided `A^+` neighborhood × arbitrary PPT
partner, and pure-`sp(2)` dual `A'`. -/
theorem christandl_theoremsA_B_and_E :
    (∀ {d₁ d₂ : ℕ} (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 4) (Φ₂ : Mat 4 →ₗ[ℂ] Mat d₂),
      IsPPT Φ₁ → IsPPT Φ₂ →
      (∃ T : GL (Fin 4) ℂ,
        (∀ X : Mat d₁, ∃ S ∈ spinFactor, Φ₁ X = (T : Mat 4) * S * (T : Mat 4)ᴴ) ∨
        (∀ Y : Mat d₂, (T : Mat 4)ᴴ * adjointMap Φ₂ Y * (T : Mat 4) ∈ spinFactor)) →
      IsEntanglementBreaking (Φ₂.comp Φ₁)) ∧
    (∀ {d₁ d₂ : ℕ} (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 4) (Φ₂ : Mat 4 →ₗ[ℂ] Mat d₂),
      IsPPT Φ₁ → IsPPT Φ₂ → ∀ (T : GL (Fin 4) ℂ) (c s : ℝ), 0 < c → 0 < s →
      ∀ (hF0 : (F0 Φ₁ T).PosSemidef) (hG0 : (G0 Φ₂ T).PosSemidef),
      LoewnerLE ((c ^ 2) • (∑ k : Fin 5, Fk Φ₁ T k * psdPinv (F0 Φ₁ T) hF0 * Fk Φ₁ T k) +
                 (s ^ 2) • (∑ a : Fin 10, Ea Φ₁ T a * psdPinv (F0 Φ₁ T) hF0 * Ea Φ₁ T a))
        (F0 Φ₁ T) →
      LoewnerLE ((c⁻¹ ^ 2) • (∑ k : Fin 5, Gk Φ₂ T k * psdPinv (G0 Φ₂ T) hG0 * Gk Φ₂ T k) +
                 (s⁻¹ ^ 2) • (∑ a : Fin 10, Ha Φ₂ T a * psdPinv (G0 Φ₂ T) hG0 * Ha Φ₂ T a))
        (G0 Φ₂ T) →
      IsEntanglementBreaking (Φ₂.comp Φ₁)) ∧
    (∀ {d₁ d₂ : ℕ} (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 4) (Φ₂ : Mat 4 →ₗ[ℂ] Mat d₂),
      IsPPT Φ₁ → IsPPT Φ₂ → ∀ (T : GL (Fin 4) ℂ) (θ : ℝ), 0 < θ → θ ≤ 1 →
      ∀ (hF0 : (F0 Φ₁ T).PosSemidef),
      LoewnerLE ((1 - 2 * θ / 3)⁻¹ • (∑ k : Fin 5, Fk Φ₁ T k * psdPinv (F0 Φ₁ T) hF0 * Fk Φ₁ T k) +
                 (3 / θ) • (∑ a : Fin 10, Ea Φ₁ T a * psdPinv (F0 Φ₁ T) hF0 * Ea Φ₁ T a))
        (F0 Φ₁ T) →
      IsEntanglementBreaking (Φ₂.comp Φ₁)) ∧
    (∀ {d₁ d₂ : ℕ} (Φ₁ : Mat d₁ →ₗ[ℂ] Mat 4) (Φ₂ : Mat 4 →ₗ[ℂ] Mat d₂),
      IsPPT Φ₁ → IsPPT Φ₂ → ∀ (T : GL (Fin 4) ℂ),
      (∀ k : Fin 5, Fk Φ₁ T k = 0) → (∀ k : Fin 5, Gk Φ₂ T k = 0) →
      (∃ hF0 : (F0 Φ₁ T).PosSemidef,
        LoewnerLE (∑ a : Fin 10, Ea Φ₁ T a * psdPinv (F0 Φ₁ T) hF0 * Ea Φ₁ T a) (F0 Φ₁ T)) ∧
      (∃ hG0 : (G0 Φ₂ T).PosSemidef,
        LoewnerLE (∑ a : Fin 10, Ha Φ₂ T a * psdPinv (G0 Φ₂ T) hG0 * Ha Φ₂ T a) (G0 Φ₂ T)) ∧
      IsEntanglementBreaking (Φ₂.comp Φ₁)) := by
  sorry

/-- Theorem F(2): The squared Horodecki Hadamard private-bit channel `Φ_pbit ∘ Φ_pbit`
is entanglement breaking. -/
theorem christandl_theoremF_horodecki_pbit_sq :
    IsEntanglementBreaking (phiPbit.comp phiPbit) := by
  sorry

/-- Theorem G(1): Universal Breuer-Hall complete positivity and PPT preservation for
every PPT composition `M_{d₁} → M_m → M_4`. -/
theorem christandl_theoremG_breuer_hall_cp_ppt {d₁ m : ℕ}
    (Φ₁ : Mat d₁ →ₗ[ℂ] Mat m) (Φ₂ : Mat m →ₗ[ℂ] Mat 4)
    (hΦ₁ : IsPPT Φ₁) (hΦ₂ : IsPPT Φ₂) :
    IsCP (breuerHallMap.comp (Φ₂.comp Φ₁)) ∧
    IsPPT (breuerHallMap.comp (Φ₂.comp Φ₁)) := by
  sorry

/-- Theorem H: Universal nonlinear `sp(2)` separability bound `S_E(C, T) ≼ 2 F₀(C, T)` on
`Sep(ℂ^d ⊗ ℂ^4)` for every `d ≥ 1` and `T ∈ GL_4(ℂ)`, together with an explicit strict-interior
`16 × 16` PPT witness `C` of trace `80034` violating `S_E ≼ 2 F₀` (hence entangled) while
escaping Breuer-Hall, CCNR (`< 1`), and CMC (`< 0`). -/
theorem christandl_theoremH_sp2_bound_and_witness :
    (∀ {d : ℕ} (C : BiMat d 4), IsSeparable C → ∀ (T : GL (Fin 4) ℂ),
      ∃ hF0 : (stateF0 C T).PosSemidef,
        LoewnerLE (∑ a : Fin 10, stateEa C T a * psdPinv (stateF0 C T) hF0 * stateEa C T a)
          ((2 : ℝ) • stateF0 C T)) ∧
    (∃ C : BiMat 4 4,
      C.PosDef ∧
      (partialTransposeB C).PosDef ∧
      C.trace = 80034 ∧
      (∀ hF0 : (stateF0 C 1).PosSemidef,
        ¬ LoewnerLE (∑ a : Fin 10, stateEa C 1 a * psdPinv (stateF0 C 1) hF0 * stateEa C 1 a)
          ((2 : ℝ) • stateF0 C 1)) ∧
      ¬ IsSeparable C ∧
      0 < Complex.re (breuerHallWitness * C).trace ∧
      0 < Complex.re (partialTransposeB breuerHallWitness * C).trace ∧
      ccnrNorm ((80034 : ℂ)⁻¹ • C) < 1 ∧
      cmcVal ((80034 : ℂ)⁻¹ • C) < 0) := by
  sorry
