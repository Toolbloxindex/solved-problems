module

public import TranspositionAlpha.MatrixAnalysis
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

/-!
# Bipartite Quantum Operations, Partial Transpose, Diamond Norm, and Core Constants

This module defines all bipartite linear-algebraic and quantum-information primitives from
Sections 1 and 2 of the paper:

- Matrix transposition `transposeMap`, ampliation `ampliate` (`Psi ⊗ id_n`), partial transpose
  `partialTranspose` (`Γ = Θ_d ⊗ id`), partial traces `partialTrace₁` and `partialTrace₂`,
  the swap matrix `swapMat` (`F_sw`), pure states `ketBra` / `pureState`, and maximally entangled
  projector `maxEntangled` (`Ω_d`).
- Fundamental identities: local unitary covariance of partial transpose, partial trace transpose
  adjointness `Tr_1(M^Γ N) = Tr_1(M N^Γ)`, block operator Cauchy-Schwarz
  `(Tr_1 Y)^2 ≤ d Tr_1(Y^2)`, exact single pure-state partial transpose trace norm
  `‖(|a⟩⟨a|)^Γ‖_1 = (∑ σ_j(a))^2` (Eq. (3.2)), and the block triangle inequality.
- Map classes `IsHermiticityPreserving`, `IsTraceAnnihilating`, `IsHPTA`, `IsTracePreserving`,
  `IsCompletelyPositive`, `IsCPTP`, `adUnitary`, the diamond norm `diamondNorm`, the normalized
  transposition ratio `transpositionRatio` (`a(Φ)`), and the constants `tVal` (`t_d`), `kVal`
  (`k_d`), `alphaUnitary`, `alphaCPTP`, `alphaHPTA`, `alphaCPTPStar`, `alphaHPTAStar`,
  `beta`, `betaOne`, and `betaRankTwo`.
-/

open scoped Matrix MatrixOrder Kronecker ComplexOrder BigOperators
open Matrix

namespace TranspositionAlpha

lemma posSemidef_sum {ι n : Type*} [Fintype n] (s : Finset ι)
    (f : ι → Matrix n n ℂ) (hf : ∀ x ∈ s, (f x).PosSemidef) :
    (∑ x ∈ s, f x).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero (n := n) (R := ℂ)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

section Cotangent

/-- Real cotangent `cot x = cos x / sin x`. -/
noncomputable def cot (x : ℝ) : ℝ := Real.cos x / Real.sin x

/-- `t_d := cot(π / (2d))`. -/
noncomputable def tVal (d : ℕ) : ℝ := cot (Real.pi / (2 * (d : ℝ)))

/-- `k_d := t_d / d = cot(π / (2d)) / d`. -/
noncomputable def kVal (d : ℕ) : ℝ := tVal d / (d : ℝ)

lemma cot_eq_inv_tan {x : ℝ} : cot x = (Real.tan x)⁻¹ := by
  rw [cot, Real.tan_eq_sin_div_cos, inv_div]

end Cotangent

section BipartiteOps

/-- Matrix transposition linear map `Θ_d : M_d(ℂ) → M_d(ℂ)`. -/
def transposeMap (d : ℕ) : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ where
  toFun := Matrix.transpose
  map_add' _ _ := Matrix.transpose_add _ _
  map_smul' _ _ := Matrix.transpose_smul _ _

@[simp]
lemma transposeMap_apply {d : ℕ} (Z : Matrix (Fin d) (Fin d) ℂ) :
    transposeMap d Z = Zᵀ := rfl

/-- Ampliation `(Ψ ⊗ id_n)` acting on `M_d(ℂ) ⊗ M_n(ℂ) ≃ M_{d × n}(ℂ)`. -/
def ampliate {d₁ d₂ : ℕ}
    (Ψ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ) (n : ℕ) :
    Matrix (Fin d₁ × Fin n) (Fin d₁ × Fin n) ℂ →ₗ[ℂ]
      Matrix (Fin d₂ × Fin n) (Fin d₂ × Fin n) ℂ where
  toFun Z := Matrix.of fun (i, j) (k, l) => Ψ (Matrix.of fun a b => Z (a, j) (b, l)) i k
  map_add' X Y := by
    ext ⟨i, j⟩ ⟨k, l⟩
    have hfun : Matrix.of (fun a b => (X + Y) (a, j) (b, l)) =
        Matrix.of (fun a b => X (a, j) (b, l)) + Matrix.of (fun a b => Y (a, j) (b, l)) := rfl
    change Ψ (Matrix.of fun a b => (X + Y) (a, j) (b, l)) i k =
      Ψ (Matrix.of fun a b => X (a, j) (b, l)) i k + Ψ (Matrix.of fun a b => Y (a, j) (b, l)) i k
    rw [hfun, map_add, Matrix.add_apply]
  map_smul' c X := by
    ext ⟨i, j⟩ ⟨k, l⟩
    have hfun : Matrix.of (fun a b => (c • X) (a, j) (b, l)) =
        c • Matrix.of (fun a b => X (a, j) (b, l)) := rfl
    change Ψ (Matrix.of fun a b => (c • X) (a, j) (b, l)) i k =
      c * Ψ (Matrix.of fun a b => X (a, j) (b, l)) i k
    rw [hfun, map_smul, Matrix.smul_apply, smul_eq_mul]

@[simp]
lemma ampliate_apply {d₁ d₂ n : ℕ}
    (Ψ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ)
    (Z : Matrix (Fin d₁ × Fin n) (Fin d₁ × Fin n) ℂ) (i k : Fin d₂) (j l : Fin n) :
    ampliate Ψ n Z (i, j) (k, l) = Ψ (Matrix.of fun a b => Z (a, j) (b, l)) i k := rfl

lemma ampliate_comp {d₁ d₂ d₃ n : ℕ}
    (Ψ₂ : Matrix (Fin d₂) (Fin d₂) ℂ →ₗ[ℂ] Matrix (Fin d₃) (Fin d₃) ℂ)
    (Ψ₁ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ) :
    ampliate (Ψ₂.comp Ψ₁) n = (ampliate Ψ₂ n).comp (ampliate Ψ₁ n) := by
  ext Z ⟨i, j⟩ ⟨k, l⟩
  rfl

lemma ampliate_id {d n : ℕ} :
    ampliate (LinearMap.id : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) n =
      LinearMap.id := by
  ext Z ⟨i, j⟩ ⟨k, l⟩
  rfl

lemma ampliate_kronecker {d₁ d₂ n : ℕ}
    (Ψ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ)
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    ampliate Ψ n (A ⊗ₖ B) = (Ψ A) ⊗ₖ B := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [ampliate_apply, Matrix.kroneckerMap_apply]
  have hfun : Matrix.of (fun a b => A a b * B j l) = B j l • A := by
    ext a b; simp [mul_comm]
  rw [hfun, map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]

/-- Partial transposition `Γ = Θ_d ⊗ id_n` on the first factor. -/
def partialTranspose {m n : Type*} (X : Matrix (m × n) (m × n) ℂ) :
    Matrix (m × n) (m × n) ℂ :=
  fun (i, j) (k, l) => X (k, j) (i, l)

@[simp]
lemma partialTranspose_apply {m n : Type*} (X : Matrix (m × n) (m × n) ℂ)
    (i k : m) (j l : n) : partialTranspose X (i, j) (k, l) = X (k, j) (i, l) := rfl

lemma ampliate_transposeMap {d n : ℕ} (X : Matrix (Fin d × Fin n) (Fin d × Fin n) ℂ) :
    ampliate (transposeMap d) n X = partialTranspose X := by
  ext ⟨i, j⟩ ⟨k, l⟩; rfl

@[simp]
lemma partialTranspose_involutive {m n : Type*} (X : Matrix (m × n) (m × n) ℂ) :
    partialTranspose (partialTranspose X) = X := by
  ext ⟨i, j⟩ ⟨k, l⟩; rfl

lemma partialTranspose_add {m n : Type*} (X Y : Matrix (m × n) (m × n) ℂ) :
    partialTranspose (X + Y) = partialTranspose X + partialTranspose Y := by
  ext ⟨i, j⟩ ⟨k, l⟩; rfl

lemma partialTranspose_sub {m n : Type*} (X Y : Matrix (m × n) (m × n) ℂ) :
    partialTranspose (X - Y) = partialTranspose X - partialTranspose Y := by
  ext ⟨i, j⟩ ⟨k, l⟩; rfl

lemma partialTranspose_neg {m n : Type*} (X : Matrix (m × n) (m × n) ℂ) :
    partialTranspose (-X) = -partialTranspose X := by
  ext ⟨i, j⟩ ⟨k, l⟩; rfl

lemma partialTranspose_smul {m n : Type*} (c : ℂ) (X : Matrix (m × n) (m × n) ℂ) :
    partialTranspose (c • X) = c • partialTranspose X := by
  ext ⟨i, j⟩ ⟨k, l⟩; rfl

lemma partialTranspose_zero {m n : Type*} :
    partialTranspose (0 : Matrix (m × n) (m × n) ℂ) = 0 := by
  ext ⟨i, j⟩ ⟨k, l⟩; rfl

lemma partialTranspose_conjTranspose {m n : Type*} (X : Matrix (m × n) (m × n) ℂ) :
    (partialTranspose X)ᴴ = partialTranspose Xᴴ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [Matrix.conjTranspose_apply]

lemma partialTranspose_isHermitian {m n : Type*} {X : Matrix (m × n) (m × n) ℂ}
    (hX : X.IsHermitian) : (partialTranspose X).IsHermitian := by
  change (partialTranspose X)ᴴ = partialTranspose X
  rw [partialTranspose_conjTranspose, hX.eq]

lemma partialTranspose_kronecker {m n : Type*} (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    partialTranspose (A ⊗ₖ B) = Aᵀ ⊗ₖ B := by
  ext ⟨i, j⟩ ⟨k, l⟩; simp

lemma hsNorm_partialTranspose {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix (m × n) (m × n) ℂ) :
    hsNorm (partialTranspose X) = hsNorm X := by
  rw [hsNorm, hsNorm]
  congr 1
  simp only [Fintype.sum_prod_type, partialTranspose_apply]
  calc ∑ i, ∑ j, ∑ k, ∑ l, ‖X (k, j) (i, l)‖ ^ 2
      = ∑ i, ∑ k, ∑ j, ∑ l, ‖X (k, j) (i, l)‖ ^ 2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, ∑ l, ‖X (k, j) (i, l)‖ ^ 2 := Finset.sum_comm
    _ = ∑ k, ∑ j, ∑ i, ∑ l, ‖X (k, j) (i, l)‖ ^ 2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Partial trace `Tr_1` over the first subsystem. -/
def partialTrace₁ {m n : Type*} [Fintype m] (X : Matrix (m × n) (m × n) ℂ) :
    Matrix n n ℂ :=
  fun j l => ∑ i : m, X (i, j) (i, l)

/-- Partial trace `Tr_2` over the second subsystem. -/
def partialTrace₂ {m n : Type*} [Fintype n] (X : Matrix (m × n) (m × n) ℂ) :
    Matrix m m ℂ :=
  fun i k => ∑ j : n, X (i, j) (k, j)

@[simp]
lemma partialTrace₁_apply {m n : Type*} [Fintype m] (X : Matrix (m × n) (m × n) ℂ)
    (j l : n) : partialTrace₁ X j l = ∑ i : m, X (i, j) (i, l) := rfl

@[simp]
lemma partialTrace₂_apply {m n : Type*} [Fintype n] (X : Matrix (m × n) (m × n) ℂ)
    (i k : m) : partialTrace₂ X i k = ∑ j : n, X (i, j) (k, j) := rfl

lemma partialTrace₁_add {m n : Type*} [Fintype m] (X Y : Matrix (m × n) (m × n) ℂ) :
    partialTrace₁ (X + Y) = partialTrace₁ X + partialTrace₁ Y := by
  ext j l; simp [Finset.sum_add_distrib]

lemma partialTrace₁_sub {m n : Type*} [Fintype m] (X Y : Matrix (m × n) (m × n) ℂ) :
    partialTrace₁ (X - Y) = partialTrace₁ X - partialTrace₁ Y := by
  ext j l; simp [Finset.sum_sub_distrib]

lemma partialTrace₁_neg {m n : Type*} [Fintype m] (X : Matrix (m × n) (m × n) ℂ) :
    partialTrace₁ (-X) = -partialTrace₁ X := by
  ext j l; simp [Finset.sum_neg_distrib]

lemma partialTrace₁_smul {m n : Type*} [Fintype m] (c : ℂ) (X : Matrix (m × n) (m × n) ℂ) :
    partialTrace₁ (c • X) = c • partialTrace₁ X := by
  ext j l; simp [Finset.mul_sum]

lemma partialTrace₁_zero {m n : Type*} [Fintype m] :
    partialTrace₁ (0 : Matrix (m × n) (m × n) ℂ) = 0 := by
  ext j l; simp

lemma partialTrace₁_sum {ι m n : Type*} [Fintype m] (s : Finset ι)
    (f : ι → Matrix (m × n) (m × n) ℂ) :
    partialTrace₁ (∑ x ∈ s, f x) = ∑ x ∈ s, partialTrace₁ (f x) := by
  ext j l
  simp only [partialTrace₁_apply, Matrix.sum_apply]
  exact Finset.sum_comm

lemma partialTrace₁_conjTranspose {m n : Type*} [Fintype m] (X : Matrix (m × n) (m × n) ℂ) :
    (partialTrace₁ X)ᴴ = partialTrace₁ Xᴴ := by
  ext j l
  simp [Matrix.conjTranspose_apply]

lemma partialTrace₁_isHermitian {m n : Type*} [Fintype m] {X : Matrix (m × n) (m × n) ℂ}
    (hX : X.IsHermitian) : (partialTrace₁ X).IsHermitian := by
  change (partialTrace₁ X)ᴴ = partialTrace₁ X
  rw [partialTrace₁_conjTranspose, hX.eq]

lemma partialTrace₁_posSemidef {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {X : Matrix (m × n) (m × n) ℂ} (hX : X.PosSemidef) : (partialTrace₁ X).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨partialTrace₁_isHermitian hX.isHermitian, fun v => ?_⟩
  have hsum : star v ⬝ᵥ (partialTrace₁ X *ᵥ v) =
      ∑ i : m, star (fun p : m × n => if p.1 = i then v p.2 else 0) ⬝ᵥ
        (X *ᵥ (fun p : m × n => if p.1 = i then v p.2 else 0)) := by
    have hinner : ∀ i : m,
        star (fun p : m × n => if p.1 = i then v p.2 else 0) ⬝ᵥ
          (X *ᵥ (fun p : m × n => if p.1 = i then v p.2 else 0)) =
        ∑ j : n, star (v j) * ∑ l : n, X (i, j) (i, l) * v l := by
      intro i
      simp only [dotProduct, mulVec, Pi.star_apply, Fintype.sum_prod_type]
      have h1 : ∀ a : m,
          ∑ b : n, star (if a = i then v b else (0 : ℂ)) *
              ∑ c : m, ∑ d : n, X (a, b) (c, d) * (if c = i then v d else 0) =
          if a = i then ∑ b : n, star (v b) * ∑ d : n, X (i, b) (i, d) * v d else 0 := by
        intro a
        by_cases ha : a = i
        · subst ha
          simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun b _ => ?_
          congr 1
          have h2 : ∀ c : m, ∑ d : n, X (a, b) (c, d) * (if c = a then v d else 0) =
              if c = a then ∑ d : n, X (a, b) (a, d) * v d else 0 := by
            intro c; by_cases hc : c = a <;> simp [hc]
          simp_rw [h2]
          simp
        · simp [ha]
      simp_rw [h1]
      simp
    simp_rw [hinner]
    calc star v ⬝ᵥ (partialTrace₁ X *ᵥ v)
        = ∑ j : n, ∑ l : n, ∑ i : m, star (v j) * (X (i, j) (i, l) * v l) := by
            simp only [dotProduct, mulVec, partialTrace₁_apply, Pi.star_apply, Finset.sum_mul,
              Finset.mul_sum]
      _ = ∑ j : n, ∑ i : m, ∑ l : n, star (v j) * (X (i, j) (i, l) * v l) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : m, ∑ j : n, ∑ l : n, star (v j) * (X (i, j) (i, l) * v l) := Finset.sum_comm
      _ = ∑ i : m, ∑ j : n, star (v j) * ∑ l : n, X (i, j) (i, l) * v l :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              (Finset.mul_sum _ _ _).symm
  rw [hsum]
  exact Finset.sum_nonneg fun i _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hX).2 _

lemma partialTrace₁_le_partialTrace₁ {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {X Y : Matrix (m × n) (m × n) ℂ} (h : X ≤ Y) : partialTrace₁ X ≤ partialTrace₁ Y := by
  rw [Matrix.le_iff, ← partialTrace₁_sub]
  exact partialTrace₁_posSemidef (Matrix.le_iff.mp h)

lemma trace_partialTrace₁ {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix (m × n) (m × n) ℂ) : (partialTrace₁ X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, partialTrace₁_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

lemma trace_partialTrace₂ {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix (m × n) (m × n) ℂ) : (partialTrace₂ X).trace = X.trace := by
  simp [Matrix.trace, Matrix.diag, partialTrace₂_apply, Fintype.sum_prod_type]

lemma partialTrace₁_kronecker {m n : Type*} [Fintype m] (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    partialTrace₁ (A ⊗ₖ B) = A.trace • B := by
  ext j l
  simp [Matrix.trace, Matrix.diag, Finset.sum_mul]

lemma partialTrace₁_kronecker_one_mul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (Λ : Matrix n n ℂ) (X : Matrix (m × n) (m × n) ℂ) :
    partialTrace₁ (((1 : Matrix m m ℂ) ⊗ₖ Λ) * X) = Λ * partialTrace₁ X := by
  ext j l
  simp only [partialTrace₁_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Finset.mul_sum]
  have h1 : ∀ i a : m,
      ∑ b : n, (if i = a then (1 : ℂ) else 0) * Λ j b * X (a, b) (i, l) =
      if i = a then ∑ b : n, Λ j b * X (i, b) (i, l) else 0 := by
    intro i a; by_cases h : i = a
    · subst h; simp
    · simp [h]
  simp_rw [h1]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_comm

lemma partialTrace₁_mul_kronecker_one {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (X : Matrix (m × n) (m × n) ℂ) (Λ : Matrix n n ℂ) :
    partialTrace₁ (X * ((1 : Matrix m m ℂ) ⊗ₖ Λ)) = partialTrace₁ X * Λ := by
  ext j l
  simp only [partialTrace₁_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  have h1 : ∀ i a : m,
      ∑ b : n, X (i, j) (a, b) * ((if a = i then (1 : ℂ) else 0) * Λ b l) =
      if a = i then ∑ b : n, X (i, j) (i, b) * Λ b l else 0 := by
    intro i a; by_cases h : a = i
    · subst h; simp
    · simp [h]
  simp_rw [h1]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_comm

/-- Noncommuting block identity from Section 4: `Tr_1(M^Γ N) = Tr_1(M N^Γ)`. -/
lemma partialTrace₁_partialTranspose_mul {m n : Type*} [Fintype m] [Fintype n]
    (M N : Matrix (m × n) (m × n) ℂ) :
    partialTrace₁ (partialTranspose M * N) = partialTrace₁ (M * partialTranspose N) := by
  ext j l
  simp only [partialTrace₁_apply, Matrix.mul_apply, partialTranspose_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

lemma trace_partialTranspose_mul {m n : Type*} [Fintype m] [Fintype n]
    (M N : Matrix (m × n) (m × n) ℂ) :
    (partialTranspose M * N).trace = (M * partialTranspose N).trace := by
  rw [← trace_partialTrace₁, partialTrace₁_partialTranspose_mul, trace_partialTrace₁]

lemma partialTrace₁_partialTranspose_sq {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix (m × n) (m × n) ℂ) :
    partialTrace₁ (partialTranspose X * partialTranspose X) = partialTrace₁ (X * X) := by
  rw [partialTrace₁_partialTranspose_mul, partialTranspose_involutive]

lemma partialTrace₁_local_unitary_conj {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ)
    (X : Matrix (m × n) (m × n) ℂ) :
    partialTrace₁ ((U ⊗ₖ (1 : Matrix n n ℂ)) * X * (Uᴴ ⊗ₖ (1 : Matrix n n ℂ))) =
      partialTrace₁ X := by
  ext j l
  simp only [partialTrace₁_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq]
  have h1 : ∑ i : m, ∑ a : m, (∑ b : m, U i b * X (b, j) (a, l)) * Uᴴ a i =
      ∑ a : m, ∑ b : m, (∑ i : m, Uᴴ a i * U i b) * X (b, j) (a, l) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  rw [h1]
  have hU1 : ∀ a b : m, (∑ i : m, Uᴴ a i * U i b) = if a = b then 1 else 0 := by
    intro a b
    have := congrFun (congrFun (unitary_conjTranspose_mul_self hU) a) b
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  simp_rw [hU1]
  simp

/-- Block operator Cauchy-Schwarz inequality (Section 4):
for any Hermitian bipartite `Y`, `(Tr_1 Y)^2 ≤ d • Tr_1(Y^2)`. -/
lemma partialTrace₁_sq_le_card_smul_partialTrace₁_mul_self {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {Y : Matrix (m × n) (m × n) ℂ} (hY : Y.IsHermitian) :
    partialTrace₁ Y * partialTrace₁ Y ≤ ((Fintype.card m : ℝ) : ℂ) • partialTrace₁ (Y * Y) := by
  by_cases hcard : Fintype.card m = 0
  · have : IsEmpty m := Fintype.card_eq_zero_iff.mp hcard
    have h0 : partialTrace₁ Y = 0 := by ext j l; simp
    have h0' : partialTrace₁ (Y * Y) = 0 := by ext j l; simp
    rw [h0, h0']; simp
  · have hd_pos : (0 : ℝ) < (Fintype.card m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    have hd_ne : ((Fintype.card m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    let Ybar : Matrix n n ℂ := (((Fintype.card m : ℝ) : ℂ)⁻¹) • partialTrace₁ Y
    let B : m → m → Matrix n n ℂ := fun a b => Matrix.of fun j l => Y (a, j) (b, l)
    have hB_adj : ∀ a b, (B a b)ᴴ = B b a := by
      intro a b; ext j l
      have h := congrFun (congrFun hY.eq (b, j)) (a, l)
      simpa [B, Matrix.conjTranspose_apply] using h
    have hY_sum : partialTrace₁ Y = ∑ a : m, B a a := by
      ext j l; simp [B, Matrix.sum_apply]
    have hYsq_sum : partialTrace₁ (Y * Y) = ∑ a : m, ∑ b : m, B a b * B b a := by
      ext j l
      simp only [partialTrace₁_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply, B,
        Matrix.of_apply]
    have hvar : ((Fintype.card m : ℝ) : ℂ) • partialTrace₁ (Y * Y) -
        partialTrace₁ Y * partialTrace₁ Y =
        ((Fintype.card m : ℝ) : ℂ) •
          ((∑ a : m, (B a a - Ybar) * (B a a - Ybar)ᴴ) +
           ∑ a : m, ∑ b ∈ Finset.univ.filter (fun b => b ≠ a), B a b * (B a b)ᴴ) := by
      have hdiag_expand :
          ∑ a : m, (B a a - Ybar) * (B a a - Ybar)ᴴ =
            (∑ a : m, B a a * B a a) -
              (((Fintype.card m : ℝ) : ℂ)⁻¹) • (partialTrace₁ Y * partialTrace₁ Y) := by
        have hYbar_h : Ybarᴴ = Ybar := by
          rw [Matrix.conjTranspose_smul, (partialTrace₁_isHermitian hY).eq]
          simp [Ybar]
        have hpt : ∀ a : m, (B a a - Ybar) * (B a a - Ybar)ᴴ =
            B a a * B a a - B a a * Ybar - Ybar * B a a + Ybar * Ybar := by
          intro a
          rw [Matrix.conjTranspose_sub, hB_adj a a, hYbar_h, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.mul_sub]
          abel
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum, ← hY_sum, Finset.sum_const, Finset.card_univ]
        have hYY : (Fintype.card m) • (Ybar * Ybar) =
            (((Fintype.card m : ℝ) : ℂ)⁻¹) • (partialTrace₁ Y * partialTrace₁ Y) := by
          rw [← Nat.cast_smul_eq_nsmul ℂ]
          simp only [Ybar, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          have hsc : (Fintype.card m : ℂ) * (((Fintype.card m : ℝ) : ℂ)⁻¹ *
              ((Fintype.card m : ℝ) : ℂ)⁻¹) = ((Fintype.card m : ℝ) : ℂ)⁻¹ := by
            rw [← mul_assoc]
            have hcast : (Fintype.card m : ℂ) = ((Fintype.card m : ℝ) : ℂ) := by norm_cast
            rw [hcast, mul_inv_cancel₀ hd_ne, one_mul]
          rw [hsc]
        have h1 : partialTrace₁ Y * Ybar =
            (((Fintype.card m : ℝ) : ℂ)⁻¹) • (partialTrace₁ Y * partialTrace₁ Y) := by
          simp [Ybar]
        have h2 : Ybar * partialTrace₁ Y =
            (((Fintype.card m : ℝ) : ℂ)⁻¹) • (partialTrace₁ Y * partialTrace₁ Y) := by
          simp [Ybar]
        rw [h1, h2]
        have hns : (Fintype.card m • Ybar) * Ybar = Fintype.card m • (Ybar * Ybar) := by
          rw [smul_mul_assoc]
        rw [hns, hYY]
        abel
      have hsplit_off : ∀ a : m,
          ∑ b : m, B a b * B b a =
            B a a * B a a + ∑ b ∈ Finset.univ.filter (fun b => b ≠ a), B a b * (B a b)ᴴ := by
        intro a
        have hmem : a ∈ (Finset.univ : Finset m) := Finset.mem_univ a
        rw [← Finset.add_sum_erase _ _ hmem]
        congr 1
        have hfil : Finset.univ.filter (fun b => b ≠ a) = Finset.univ.erase a := by
          ext b; simp [Finset.mem_erase]
        rw [hfil]
        exact Finset.sum_congr rfl fun b _ => by rw [hB_adj]
      rw [hYsq_sum, hdiag_expand]
      simp_rw [hsplit_off, Finset.sum_add_distrib]
      rw [smul_add, smul_add, smul_sub, smul_smul, mul_inv_cancel₀ hd_ne, one_smul]
      abel
    rw [Matrix.le_iff, hvar]
    have hpsd1 : (∑ a : m, (B a a - Ybar) * (B a a - Ybar)ᴴ).PosSemidef :=
      posSemidef_sum Finset.univ _ fun a _ => Matrix.posSemidef_self_mul_conjTranspose _
    have hpsd2 : (∑ a : m, ∑ b ∈ Finset.univ.filter (fun b => b ≠ a), B a b * (B a b)ᴴ).PosSemidef :=
      posSemidef_sum Finset.univ _ fun a _ =>
        posSemidef_sum _ _ fun b _ => Matrix.posSemidef_self_mul_conjTranspose _
    have hnn : (0 : ℂ) ≤ ((Fintype.card m : ℝ) : ℂ) := by exact_mod_cast hd_pos.le
    exact (hpsd1.add hpsd2).smul hnn

lemma partialTranspose_local_unitary_conj {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (U : Matrix m m ℂ) (X : Matrix (m × n) (m × n) ℂ) :
    partialTranspose ((U ⊗ₖ (1 : Matrix n n ℂ)) * X * (Uᴴ ⊗ₖ (1 : Matrix n n ℂ))) =
      ((U.map star) ⊗ₖ (1 : Matrix n n ℂ)) * partialTranspose X * (Uᵀ ⊗ₖ (1 : Matrix n n ℂ)) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [partialTranspose_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq,
    Matrix.map_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma traceNorm_partialTranspose_local_unitary_left {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ)
    (X : Matrix (m × n) (m × n) ℂ) :
    traceNorm (partialTranspose ((U ⊗ₖ (1 : Matrix n n ℂ)) * X * (Uᴴ ⊗ₖ (1 : Matrix n n ℂ)))) =
      traceNorm (partialTranspose X) := by
  rw [partialTranspose_local_unitary_conj]
  have hUc : U.map star ∈ Matrix.unitaryGroup m ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    have heq : (U.map star)ᴴ * U.map star = (Uᴴ * U).map star := by
      ext a b; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [heq, unitary_conjTranspose_mul_self hU]
    ext a b; by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  have hUt : Uᵀ ∈ Matrix.unitaryGroup m ℂ := by
    have : Uᵀ = (U.map star)ᴴ := by ext a b; simp [Matrix.conjTranspose_apply]
    rw [this]
    exact unitary_conjTranspose_mem hUc
  have hK1 : ((U.map star) ⊗ₖ (1 : Matrix n n ℂ)) ∈ Matrix.unitaryGroup (m × n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, unitary_conjTranspose_mul_self hUc,
      Matrix.one_mul, Matrix.one_kronecker_one]
  have hK2 : (Uᵀ ⊗ₖ (1 : Matrix n n ℂ)) ∈ Matrix.unitaryGroup (m × n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, unitary_conjTranspose_mul_self hUt,
      Matrix.one_mul, Matrix.one_kronecker_one]
  rw [traceNorm_mul_unitary _ hK2, traceNorm_unitary_mul hK1]

lemma partialTranspose_local_unitary_right {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (V : Matrix n n ℂ) (X : Matrix (m × n) (m × n) ℂ) :
    partialTranspose (((1 : Matrix m m ℂ) ⊗ₖ V) * X * ((1 : Matrix m m ℂ) ⊗ₖ Vᴴ)) =
      ((1 : Matrix m m ℂ) ⊗ₖ V) * partialTranspose X * ((1 : Matrix m m ℂ) ⊗ₖ Vᴴ) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [partialTranspose_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  have h1 : ∀ c : m,
      ∑ d : n, (∑ a : m, ∑ b : n,
        (if k = a then (1 : ℂ) else 0) * V j b * X (a, b) (c, d)) *
        ((if c = i then (1 : ℂ) else 0) * Vᴴ d l) =
      if c = i then ∑ d : n, (∑ b : n, V j b * X (k, b) (i, d)) * Vᴴ d l else 0 := by
    intro c
    by_cases hc : c = i
    · subst hc
      simp only [↓reduceIte, one_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      congr 1
      have h2 : ∀ a : m, ∑ b : n, (if k = a then (1 : ℂ) else 0) * V j b * X (a, b) (c, d) =
          if k = a then ∑ b : n, V j b * X (k, b) (c, d) else 0 := by
        intro a; by_cases ha : k = a
        · subst ha; simp
        · simp [ha]
      simp_rw [h2]; simp
    · simp [hc]
  have h2 : ∀ c : m,
      ∑ d : n, (∑ a : m, ∑ b : n,
        (if i = a then (1 : ℂ) else 0) * V j b * X (c, b) (a, d)) *
        ((if c = k then (1 : ℂ) else 0) * Vᴴ d l) =
      if c = k then ∑ d : n, (∑ b : n, V j b * X (k, b) (i, d)) * Vᴴ d l else 0 := by
    intro c
    by_cases hc : c = k
    · subst hc
      simp only [↓reduceIte, one_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      congr 1
      have h3 : ∀ a : m, ∑ b : n, (if i = a then (1 : ℂ) else 0) * V j b * X (c, b) (a, d) =
          if i = a then ∑ b : n, V j b * X (c, b) (i, d) else 0 := by
        intro a; by_cases ha : i = a
        · subst ha; simp
        · simp [ha]
      simp_rw [h3]; simp
    · simp [hc]
  simp_rw [h1, h2]
  simp

lemma traceNorm_partialTranspose_local_unitary_right {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {V : Matrix n n ℂ} (hV : V ∈ Matrix.unitaryGroup n ℂ)
    (X : Matrix (m × n) (m × n) ℂ) :
    traceNorm (partialTranspose (((1 : Matrix m m ℂ) ⊗ₖ V) * X * ((1 : Matrix m m ℂ) ⊗ₖ Vᴴ))) =
      traceNorm (partialTranspose X) := by
  rw [partialTranspose_local_unitary_right]
  have hK1 : ((1 : Matrix m m ℂ) ⊗ₖ V) ∈ Matrix.unitaryGroup (m × n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      unitary_conjTranspose_mul_self hV, Matrix.one_kronecker_one]
  have hK2 : ((1 : Matrix m m ℂ) ⊗ₖ Vᴴ) ∈ Matrix.unitaryGroup (m × n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      unitary_conjTranspose_mul_self (unitary_conjTranspose_mem hV), Matrix.one_kronecker_one]
  rw [traceNorm_mul_unitary _ hK2, traceNorm_unitary_mul hK1]

/-- Outer product `|a><b|`. -/
def ketBra {ι : Type*} (a b : ι → ℂ) : Matrix ι ι ℂ := vecMulVec a (star b)

/-- Unnormalized pure state projector `|a><a|`. -/
def pureState {ι : Type*} (a : ι → ℂ) : Matrix ι ι ℂ := ketBra a a

lemma pureState_posSemidef {ι : Type*} [Fintype ι] (a : ι → ℂ) :
    (pureState a).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext i j; simp [pureState, ketBra, Matrix.conjTranspose_apply, vecMulVec_apply, mul_comm]
  · have h1 : star v ⬝ᵥ (pureState a *ᵥ v) = star (star a ⬝ᵥ v) * (star a ⬝ᵥ v) := by
      have hmv : pureState a *ᵥ v = (star a ⬝ᵥ v) • a := by
        ext i
        simp only [pureState, ketBra, mulVec, dotProduct, vecMulVec_apply, Pi.star_apply,
          Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_; ring
      have h2 : star v ⬝ᵥ a = star (star a ⬝ᵥ v) := by simp [dotProduct, mul_comm]
      rw [hmv, dotProduct_smul, smul_eq_mul, h2, mul_comm]
    rw [h1, Complex.star_def, Complex.conj_mul']
    exact_mod_cast sq_nonneg ‖star a ⬝ᵥ v‖

lemma trace_pureState {ι : Type*} [Fintype ι] (a : ι → ℂ) :
    (pureState a).trace = ((vecNorm a ^ 2 : ℝ) : ℂ) := by
  rw [← star_dotProduct_self_eq_vecNorm_sq]
  simp [pureState, ketBra, Matrix.trace, Matrix.diag, vecMulVec_apply, dotProduct, mul_comm]

lemma traceNorm_pureState {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℂ) :
    traceNorm (pureState a) = vecNorm a ^ 2 := by
  rw [pureState, ketBra, traceNorm_vecMulVec, vecNorm_star, sq]

lemma pureState_mulVec_conj {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (a : ι → ℂ) :
    M * pureState a * Mᴴ = pureState (M *ᵥ a) := by
  ext i j
  simp only [pureState, ketBra, Matrix.mul_apply, vecMulVec_apply, Matrix.conjTranspose_apply,
    mulVec, dotProduct, Pi.star_apply]
  calc ∑ k : ι, (∑ l : ι, M i l * (a l * star (a k))) * star (M j k)
      = ∑ k : ι, ∑ l : ι, M i l * a l * (star (M j k) * star (a k)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ l : ι, ∑ k : ι, M i l * a l * (star (M j k) * star (a k)) := Finset.sum_comm
    _ = (∑ l : ι, M i l * a l) * ∑ k : ι, star (M j k) * star (a k) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
    _ = (∑ l : ι, M i l * a l) * star (∑ k : ι, M j k * a k) := by
          congr 1; simp [star_sum, star_mul, mul_comm]

/-- Swap unitary `F_sw` on `ℂ^d ⊗ ℂ^d`. -/
def swapMat (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun (i, j) (k, l) => if i = l ∧ j = k then 1 else 0

lemma swapMat_isHermitian (d : ℕ) : (swapMat d).IsHermitian := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.conjTranspose_apply, swapMat, apply_ite star, star_one, star_zero]
  by_cases h : i = l ∧ j = k
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h' : ¬(k = j ∧ l = i) := fun ⟨h1, h2⟩ => h ⟨h2.symm, h1.symm⟩
    simp [h, h']

lemma swapMat_mul_self (d : ℕ) : swapMat d * swapMat d = 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.mul_apply, swapMat, Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq]
  have hterm : ∀ a b : Fin d,
      (if i = b ∧ j = a then (1 : ℂ) else 0) * (if a = l ∧ b = k then 1 else 0) =
        if (a = j ∧ b = i) ∧ (i = k ∧ j = l) then 1 else 0 := by
    intro a b
    by_cases h1 : i = b ∧ j = a
    · rcases h1 with ⟨rfl, rfl⟩
      by_cases h2 : j = l ∧ i = k
      · rcases h2 with ⟨rfl, rfl⟩; simp
      · have h3 : ¬(i = k ∧ j = l) := fun ⟨ha, hb⟩ => h2 ⟨hb, ha⟩
        simp [h2, h3]
    · have h3 : ¬(a = j ∧ b = i) := fun ⟨ha, hb⟩ => h1 ⟨hb.symm, ha.symm⟩
      simp [h1, h3]
  simp_rw [hterm]
  by_cases hik : i = k ∧ j = l
  · rcases hik with ⟨rfl, rfl⟩
    have h1 : ∀ a : Fin d, ∑ b : Fin d, (if (a = j ∧ b = i) ∧ True then (1 : ℂ) else 0) =
        if a = j then 1 else 0 := by
      intro a; by_cases ha : a = j
      · subst ha; simp
      · simp [ha]
    simp only [and_self, ↓reduceIte]
    simp_rw [h1]
    simp
  · simp [hik]

lemma swapMat_mem_unitaryGroup (d : ℕ) :
    swapMat d ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, (swapMat_isHermitian d).eq,
    swapMat_mul_self]

/-- Normalized maximally entangled vector `d^{-1/2} ∑_j |j, j⟩`. -/
noncomputable def maxEntangledVec (d : ℕ) : Fin d × Fin d → ℂ :=
  fun (i, j) => if i = j then ((Real.sqrt (d : ℝ))⁻¹ : ℂ) else 0

/-- Maximally entangled pure state `Ω_d`. -/
noncomputable def maxEntangled (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  pureState (maxEntangledVec d)

lemma vecNorm_maxEntangledVec {d : ℕ} (hd : 0 < d) : vecNorm (maxEntangledVec d) = 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsq : vecNorm (maxEntangledVec d) ^ 2 = 1 := by
    rw [vecNorm_sq, Fintype.sum_prod_type]
    have h1 : ∀ i : Fin d, ∑ j : Fin d, ‖maxEntangledVec d (i, j)‖ ^ 2 = (d : ℝ)⁻¹ := by
      intro i
      have hterm : ∀ j : Fin d, ‖maxEntangledVec d (i, j)‖ ^ 2 =
          if i = j then (d : ℝ)⁻¹ else 0 := by
        intro j
        by_cases hij : i = j
        · subst hij
          simp only [maxEntangledVec, ↓reduceIte]
          rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            inv_pow, Real.sq_sqrt hd_pos.le]
        · simp [maxEntangledVec, hij]
      simp_rw [hterm]
      simp
    simp_rw [h1]
    simp [mul_inv_cancel₀ hd_pos.ne']
  exact (sq_eq_sq₀ (vecNorm_nonneg _) zero_le_one).mp (by simpa using hsq)

lemma partialTranspose_swapMat {d : ℕ} (hd : 0 < d) :
    partialTranspose (swapMat d) = ((d : ℝ) : ℂ) • maxEntangled d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [partialTranspose_apply, swapMat, Matrix.smul_apply, maxEntangled, pureState, ketBra,
    vecMulVec_apply, maxEntangledVec, Pi.star_apply, smul_eq_mul]
  by_cases h : k = l ∧ j = i
  · rcases h with ⟨rfl, rfl⟩
    simp only [↓reduceIte, Complex.star_def, map_inv₀, Complex.conj_ofReal]
    have hreal : (d : ℝ) * ((Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (d : ℝ))⁻¹) = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt hd_pos.le, mul_inv_cancel₀ hd_pos.ne']
    have hcast : ((d : ℝ) : ℂ) * (((Real.sqrt (d : ℝ) : ℂ))⁻¹ * ((Real.sqrt (d : ℝ) : ℂ))⁻¹) = 1 := by
      exact_mod_cast hreal
    exact hcast.symm
  · have h' : ¬(i = j ∧ k = l) := fun ⟨h1, h2⟩ => h ⟨h2, h1.symm⟩
    by_cases hij : i = j
    · have hkl : k ≠ l := fun h2 => h' ⟨hij, h2⟩
      simp [hkl]
    · simp [h, hij]

/-- Matrix representation of a bipartite vector `a : m × n → ℂ` with first index as row. -/
def matOfVec {m n : Type*} (a : m × n → ℂ) : Matrix m n ℂ := fun i j => a (i, j)

/-- Bipartite vector from a matrix `A : Matrix m n ℂ` with first index as row. -/
def vecOfMat {m n : Type*} (A : Matrix m n ℂ) : m × n → ℂ := fun (i, j) => A i j

lemma hsNorm_matOfVec {m n : Type*} [Fintype m] [Fintype n] (a : m × n → ℂ) :
    hsNorm (matOfVec a) = vecNorm a := by
  rw [hsNorm, vecNorm_eq_sqrt, Fintype.sum_prod_type]
  rfl

lemma vecNorm_vecOfMat {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    vecNorm (vecOfMat A) = hsNorm A := (hsNorm_matOfVec (vecOfMat A)).symm

lemma partialTrace₁_pureState_vecOfMat {m n : Type*} [Fintype m] (A : Matrix m n ℂ) :
    partialTrace₁ (pureState (vecOfMat A)) = (Aᴴ * A)ᵀ := by
  ext j l
  simp only [partialTrace₁_apply, pureState, ketBra, vecMulVec_apply, vecOfMat, Pi.star_apply,
    Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma kronecker_mulVec_vecOfMat {m n : Type*} [Fintype m] [Fintype n]
    (U : Matrix m m ℂ) (V : Matrix n n ℂ) (A : Matrix m n ℂ) :
    (U ⊗ₖ V) *ᵥ vecOfMat A = vecOfMat (U * A * Vᵀ) := by
  ext ⟨i, j⟩
  simp only [mulVec, dotProduct, Matrix.kroneckerMap_apply, vecOfMat, Fintype.sum_prod_type,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_; ring

/-- Exact single pure-state partial transpose trace norm (Eq. (3.2) of `paper.tex`):
`‖(|a⟩⟨a|)^Γ‖_1 = (∑_j σ_j(a))^2 = ‖matOfVec a‖_1^2`. -/
theorem traceNorm_partialTranspose_pureState {d : ℕ} (a : Fin d × Fin d → ℂ) :
    traceNorm (partialTranspose (pureState a)) = (traceNorm (matOfVec a)) ^ 2 := by
  obtain ⟨U, V, σ, hU, hV, hσ, hA⟩ := exists_svd (matOfVec a)
  rw [traceNorm_of_svd hU hV hσ hA]
  let w : Fin d × Fin d → ℂ := vecOfMat (diagonal (fun i => (σ i : ℂ)))
  have hVc : V.map star ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    have heq : (V.map star)ᴴ * V.map star = (Vᴴ * V).map star := by
      ext i j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [heq, unitary_conjTranspose_mul_self hV]
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have ha_eq : a = (U ⊗ₖ V.map star) *ᵥ w := by
    have h1 : (V.map star)ᵀ = Vᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
    rw [kronecker_mulVec_vecOfMat, h1, ← hA]
    rfl
  have hpure : pureState a =
      (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *
        (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ V.map star) * pureState w *
          ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (V.map star)ᴴ)) *
        (Uᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) := by
    rw [ha_eq, ← pureState_mulVec_conj]
    have hUV : U ⊗ₖ V.map star =
        (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ V.map star) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [hUV, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    simp only [Matrix.mul_assoc]
  rw [hpure, traceNorm_partialTranspose_local_unitary_left hU,
    traceNorm_partialTranspose_local_unitary_right hVc]
  let M := partialTranspose (pureState w)
  have hMM : Mᴴ * M = diagonal (fun p : Fin d × Fin d => ((σ p.1 * σ p.2 : ℝ) : ℂ) ^ 2) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    have hM_entry : ∀ a b c e : Fin d,
        M (a, b) (c, e) = (if c = b then (σ c : ℂ) else 0) * (if a = e then (σ a : ℂ) else 0) := by
      intro a b c e
      simp only [M, partialTranspose_apply, pureState, ketBra, vecMulVec_apply, w, vecOfMat,
        Matrix.diagonal_apply, Pi.star_apply]
      congr 1
      by_cases h : a = e
      · subst h; simp
      · simp [h]
    have hM_term : ∀ r s : Fin d,
        star (M (r, s) (i, j)) * M (r, s) (k, l) =
          if (r = j ∧ s = i) ∧ (i = k ∧ j = l) then ((σ i * σ j : ℝ) : ℂ) ^ 2 else 0 := by
      intro r s
      rw [hM_entry r s i j, hM_entry r s k l]
      by_cases h1 : (r = j ∧ s = i) ∧ (i = k ∧ j = l)
      · rcases h1 with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        simp only [and_self, ↓reduceIte, Complex.star_def, map_mul, Complex.conj_ofReal,
          Complex.ofReal_mul]
        ring
      · by_cases his : i = s
        · subst his
          by_cases hrj : r = j
          · subst hrj
            by_cases hks : k = i
            · subst hks
              have hrl : r ≠ l := fun h => h1 ⟨⟨rfl, rfl⟩, ⟨rfl, h⟩⟩
              simp [hrl]
            · simp [hks, Ne.symm hks]
          · simp [hrj]
        · simp [his, Ne.symm his]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    simp_rw [hM_term]
    by_cases hpair : (i, j) = (k, l)
    · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      simp only [Matrix.diagonal_apply, ↓reduceIte, and_self, and_true]
      have h1 : ∀ r : Fin d,
          ∑ s : Fin d, (if r = j ∧ s = i then ((σ i * σ j : ℝ) : ℂ) ^ 2 else 0) =
          if r = j then ((σ i * σ j : ℝ) : ℂ) ^ 2 else 0 := by
        intro r; by_cases hr : r = j
        · subst hr; simp
        · simp [hr]
      simp_rw [h1]; simp
    · have hneg : ¬(i = k ∧ j = l) := fun ⟨h1, h2⟩ => hpair (Prod.ext h1 h2)
      simp [hpair, hneg]
  have hAbs : absMat M = diagonal (fun p : Fin d × Fin d => ((σ p.1 * σ p.2 : ℝ) : ℂ)) := by
    refine sqrtMat_unique ?_ ?_
    · rw [Matrix.posSemidef_diagonal_iff]
      intro p; exact_mod_cast mul_nonneg (hσ p.1) (hσ p.2)
    · rw [Matrix.diagonal_mul_diagonal, hMM]
      congr 1; ext p; simp [sq]
  rw [traceNorm, hAbs, Matrix.trace_diagonal]
  simp only [Fintype.sum_prod_type, Complex.re_sum, Complex.ofReal_re]
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

/-- Embedding a single `(i, j)` block into a bipartite matrix `M_{m × n}(ℂ)`. -/
def embedBlock {m n : Type*} [DecidableEq m] (i j : m) (B : Matrix n n ℂ) :
    Matrix (m × n) (m × n) ℂ :=
  Matrix.of fun (a, b) (c, e) => if a = i ∧ c = j then B b e else 0

@[simp]
lemma embedBlock_apply {m n : Type*} [DecidableEq m] (i j : m) (B : Matrix n n ℂ)
    (a c : m) (b e : n) :
    embedBlock i j B (a, b) (c, e) = if a = i ∧ c = j then B b e else 0 := rfl

/-- Extracting the `(i, j)` block of a bipartite matrix `X : M_{m × n}(ℂ)`. -/
def getBlock {m n : Type*} (i j : m) (X : Matrix (m × n) (m × n) ℂ) : Matrix n n ℂ :=
  Matrix.of fun b e => X (i, b) (j, e)

@[simp]
lemma getBlock_apply {m n : Type*} (i j : m) (X : Matrix (m × n) (m × n) ℂ) (b e : n) :
    getBlock i j X b e = X (i, b) (j, e) := rfl

lemma sum_embedBlock_getBlock {m n : Type*} [Fintype m] [DecidableEq m]
    (X : Matrix (m × n) (m × n) ℂ) :
    X = ∑ i : m, ∑ j : m, embedBlock i j (getBlock i j X) := by
  ext ⟨a, b⟩ ⟨c, e⟩
  simp only [Matrix.sum_apply, embedBlock_apply, getBlock_apply]
  have h1 : ∀ i : m, ∑ j : m, (if a = i ∧ c = j then X (i, b) (j, e) else 0) =
      if a = i then X (i, b) (c, e) else 0 := by
    intro i; by_cases hi : a = i
    · subst hi; simp
    · simp [hi]
  simp_rw [h1]
  simp

lemma traceNorm_embedBlock {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (i j : m) (B : Matrix n n ℂ) :
    traceNorm (embedBlock i j B) = traceNorm B := by
  let M := embedBlock i j B
  have hMM : Mᴴ * M = embedBlock j j (Bᴴ * B) := by
    ext ⟨a, b⟩ ⟨c, e⟩
    simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, embedBlock_apply,
      Fintype.sum_prod_type]
    by_cases h : a = j ∧ c = j
    · rcases h with ⟨ha, hc⟩
      simp only [ha, hc, and_self, and_true, ↓reduceIte]
      have hsum'' : ∀ r : m, ∑ s : n,
          star (if r = i then B s b else 0) * (if r = i then B s e else 0) =
          if r = i then ∑ s : n, star (B s b) * B s e else 0 := by
        intro r
        by_cases hr : r = i
        · subst hr; simp only [↓reduceIte]
        · simp only [hr, ↓reduceIte, star_zero, mul_zero, Finset.sum_const_zero]
      rw [Finset.sum_congr rfl fun r _ => hsum'' r, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
      by_cases haj : a = j
      · have hcj : c ≠ j := fun hc => h ⟨haj, hc⟩
        simp [hcj]
      · simp [haj]
  have hAbs : absMat M = embedBlock j j (absMat B) := by
    let AB : Matrix n n ℂ := absMat B
    change absMat M = embedBlock j j AB
    refine sqrtMat_unique ?_ ?_
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v => ?_⟩
      · ext ⟨a, b⟩ ⟨c, e⟩
        simp only [Matrix.conjTranspose_apply, embedBlock_apply]
        by_cases h : a = j ∧ c = j
        · rcases h with ⟨ha, hc⟩
          have hbh := congrFun (congrFun (absMat_posSemidef B).isHermitian.eq b) e
          simpa [AB, Matrix.conjTranspose_apply, ha, hc] using hbh
        · have h' : ¬(c = j ∧ a = j) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
          simp [h, h']
      · have hq : star v ⬝ᵥ (embedBlock j j AB *ᵥ v) =
            star (fun b => v (j, b)) ⬝ᵥ (AB *ᵥ (fun b => v (j, b))) := by
          simp only [dotProduct, mulVec, embedBlock_apply, Pi.star_apply, Fintype.sum_prod_type]
          have h1 : ∀ a : m,
              ∑ b : n, star (v (a, b)) * ∑ c : m, ∑ e : n,
                (if a = j ∧ c = j then AB b e else 0) * v (c, e) =
              if a = j then ∑ b : n, star (v (j, b)) * ∑ e : n, AB b e * v (j, e) else 0 := by
            intro a
            by_cases ha : a = j
            · subst ha
              simp only [↓reduceIte, true_and]
              refine Finset.sum_congr rfl fun b _ => ?_
              congr 1
              have h2 : ∀ c : m, ∑ e : n, (if c = a then AB b e else 0) * v (c, e) =
                  if c = a then ∑ e : n, AB b e * v (a, e) else 0 := by
                intro c; by_cases hc : c = a
                · subst hc; simp only [↓reduceIte]
                · simp only [hc, ↓reduceIte, zero_mul, Finset.sum_const_zero]
              rw [Finset.sum_congr rfl fun c _ => h2 c, Finset.sum_ite_eq']
              simp only [Finset.mem_univ, ↓reduceIte]
            · simp only [ha, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero, mul_zero]
          rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
        rw [hq]
        exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp (absMat_posSemidef B)).2 _
    · rw [hMM]
      ext ⟨a, b⟩ ⟨c, e⟩
      simp only [Matrix.mul_apply, embedBlock_apply, Fintype.sum_prod_type]
      by_cases h : a = j ∧ c = j
      · rcases h with ⟨ha, hc⟩
        have hmul := congrFun (congrFun (absMat_mul_self B) b) e
        simp only [Matrix.mul_apply] at hmul
        simp only [ha, hc, and_self, ↓reduceIte, ← hmul, true_and, and_true]
        have h1' : ∀ r : m, ∑ s : n,
            (if r = j then AB b s else 0) * (if r = j then AB s e else 0) =
            if r = j then ∑ s : n, AB b s * AB s e else 0 := by
          intro r; by_cases hr : r = j
          · subst hr; simp
          · simp [hr]
        simp_rw [h1']
        simp [AB]
      · simp only [h, ↓reduceIte]
        refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
        by_cases haj : a = j
        · have hcj : c ≠ j := fun hc => h ⟨haj, hc⟩
          simp [hcj]
        · simp [haj]
  rw [traceNorm, hAbs]
  have htr : (embedBlock j j (absMat B)).trace = (absMat B).trace := by
    simp only [Matrix.trace, Matrix.diag, embedBlock_apply, Fintype.sum_prod_type]
    have h1 : ∀ r : m, ∑ s : n, (if r = j ∧ r = j then absMat B s s else 0) =
        if r = j then ∑ s : n, absMat B s s else 0 := by
      intro r; by_cases hr : r = j
      · subst hr; simp
      · simp [hr]
    simp_rw [h1]
    simp
  rw [htr, ← traceNorm]

lemma traceNorm_sum_le {ι k : Type*} [Fintype k] [DecidableEq k]
    (s : Finset ι) (f : ι → Matrix k k ℂ) :
    traceNorm (∑ x ∈ s, f x) ≤ ∑ x ∈ s, traceNorm (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [traceNorm_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (traceNorm_add_le (f a) (∑ x ∈ s, f x)).trans (add_le_add le_rfl ih)

/-- Block triangle inequality for trace norm. -/
lemma traceNorm_le_sum_blocks {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (X : Matrix (m × n) (m × n) ℂ) :
    traceNorm X ≤ ∑ i : m, ∑ j : m, traceNorm (getBlock i j X) := by
  calc traceNorm X
      = traceNorm (∑ i : m, ∑ j : m, embedBlock i j (getBlock i j X)) := by
          conv_lhs => rw [sum_embedBlock_getBlock X]
    _ ≤ ∑ i : m, traceNorm (∑ j : m, embedBlock i j (getBlock i j X)) := traceNorm_sum_le _ _
    _ ≤ ∑ i : m, ∑ j : m, traceNorm (embedBlock i j (getBlock i j X)) :=
          Finset.sum_le_sum fun i _ => traceNorm_sum_le _ _
    _ = ∑ i : m, ∑ j : m, traceNorm (getBlock i j X) := by
          simp_rw [traceNorm_embedBlock]

/-- Swapping the two tensor factors of a bipartite matrix `M_{m × n}(ℂ) → M_{n × m}(ℂ)`. -/
def swapFactors {m n : Type*} (X : Matrix (m × n) (m × n) ℂ) : Matrix (n × m) (n × m) ℂ :=
  fun (j, i) (l, k) => X (i, j) (k, l)

lemma partialTrace₁_swapFactors {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix (m × n) (m × n) ℂ) :
    partialTrace₁ (swapFactors X) = partialTrace₂ X := by
  ext i k; rfl

lemma partialTranspose_swapFactors {m n : Type*} (X : Matrix (m × n) (m × n) ℂ) :
    partialTranspose (swapFactors X) = (swapFactors (partialTranspose X))ᵀ := by
  ext ⟨j, i⟩ ⟨l, k⟩; rfl

lemma traceNorm_swapFactors {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (X : Matrix (m × n) (m × n) ℂ) :
    traceNorm (swapFactors X) = traceNorm X := by
  let e : (n × m) ≃ (m × n) := Equiv.prodComm n m
  have h1 : swapFactors X = X.submatrix e e := rfl
  obtain ⟨U, V, σ, hU, hV, hσ, hX⟩ := exists_svd X
  rw [traceNorm_of_svd hU hV hσ hX]
  have hUe : U.submatrix e e ∈ Matrix.unitaryGroup (n × m) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext a b
    have hmul := congrFun (congrFun (unitary_conjTranspose_mul_self hU) (e a)) (e b)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      Matrix.one_apply] at hmul ⊢
    rw [← e.sum_comp] at hmul
    simpa [e.injective.eq_iff] using hmul
  have hVe : V.submatrix e e ∈ Matrix.unitaryGroup (n × m) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext a b
    have hmul := congrFun (congrFun (unitary_conjTranspose_mul_self hV) (e a)) (e b)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      Matrix.one_apply] at hmul ⊢
    rw [← e.sum_comp] at hmul
    simpa [e.injective.eq_iff] using hmul
  have hXe : swapFactors X =
      U.submatrix e e * diagonal (fun p => (σ (e p) : ℂ)) * (V.submatrix e e)ᴴ := by
    ext a b
    have hx := congrFun (congrFun hX (e a)) (e b)
    simp only [h1, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hx ⊢
    rw [← e.sum_comp] at hx
    exact hx
  rw [traceNorm_of_svd hUe hVe (fun p => hσ (e p)) hXe]
  exact e.sum_comp σ

lemma traceNorm_partialTranspose_swapFactors {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (X : Matrix (m × n) (m × n) ℂ) :
    traceNorm (partialTranspose (swapFactors X)) = traceNorm (partialTranspose X) := by
  rw [partialTranspose_swapFactors, traceNorm_transpose, traceNorm_swapFactors]

end BipartiteOps

section QuantumChannelsAndConstants

/-- A linear map `Ψ : M_{d₁}(ℂ) → M_{d₂}(ℂ)` is Hermiticity-preserving if `Ψ(Zᴴ) = (Ψ Z)ᴴ`. -/
def IsHermiticityPreserving {d₁ d₂ : ℕ}
    (Ψ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ) : Prop :=
  ∀ Z, (Ψ Z)ᴴ = Ψ Zᴴ

/-- A linear map `Φ : M_{d₁}(ℂ) → M_{d₂}(ℂ)` is trace-annihilating if `Tr(Φ Z) = 0` for all `Z`. -/
def IsTraceAnnihilating {d₁ d₂ : ℕ}
    (Φ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ) : Prop :=
  ∀ Z, (Φ Z).trace = 0

/-- Hermiticity-preserving trace-annihilating (HPTA) linear map. -/
def IsHPTA {d₁ d₂ : ℕ}
    (Φ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ) : Prop :=
  IsHermiticityPreserving Φ ∧ IsTraceAnnihilating Φ

/-- Trace-preserving linear map. -/
def IsTracePreserving {d₁ d₂ : ℕ}
    (T : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ) : Prop :=
  ∀ Z, (T Z).trace = Z.trace

/-- Completely positive linear map: `(T ⊗ id_n)(Z) ≥ 0` for every `n` and every `Z ≥ 0`. -/
def IsCompletelyPositive {d₁ d₂ : ℕ}
    (T : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ) : Prop :=
  ∀ (n : ℕ) (Z : Matrix (Fin d₁ × Fin n) (Fin d₁ × Fin n) ℂ),
    Z.PosSemidef → (ampliate T n Z).PosSemidef

/-- Completely positive trace-preserving (CPTP) quantum channel. -/
def IsCPTP {d₁ d₂ : ℕ}
    (T : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ) : Prop :=
  IsCompletelyPositive T ∧ IsTracePreserving T

/-- Unitary conjugation channel `Ad_U(Z) = U Z Uᴴ`. -/
def adUnitary {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ where
  toFun Z := U * Z * Uᴴ
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp

@[simp]
lemma adUnitary_apply {d : ℕ} (U Z : Matrix (Fin d) (Fin d) ℂ) :
    adUnitary U Z = U * Z * Uᴴ := rfl

lemma ampliate_adUnitary {d n : ℕ} (U : Matrix (Fin d) (Fin d) ℂ)
    (Z : Matrix (Fin d × Fin n) (Fin d × Fin n) ℂ) :
    ampliate (adUnitary U) n Z =
      (U ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * Z * (Uᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [ampliate_apply, adUnitary_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq]

lemma adUnitary_isCPTP {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) : IsCPTP (adUnitary U) := by
  refine ⟨fun n Z hZ => ?_, fun Z => ?_⟩
  · rw [ampliate_adUnitary]
    have hKr : (U ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ = Uᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    rw [← hKr]
    exact hZ.mul_mul_conjTranspose_same (U ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))
  · simp [adUnitary_apply, Matrix.trace_mul_cycle, unitary_conjTranspose_mul_self hU]

lemma isHermiticityPreserving_of_isCompletelyPositive {d₁ d₂ : ℕ}
    {T : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ}
    (hT : IsCompletelyPositive T) : IsHermiticityPreserving T := by
  have hpos : ∀ A : Matrix (Fin d₁) (Fin d₁) ℂ, A.PosSemidef → (T A).PosSemidef := by
    intro A hA
    let Z : Matrix (Fin d₁ × Fin 1) (Fin d₁ × Fin 1) ℂ := Matrix.of fun p q => A p.1 q.1
    have hZ : Z.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v => ?_⟩
      · ext ⟨i, j⟩ ⟨k, l⟩
        have h := congrFun (congrFun hA.isHermitian.eq i) k
        simpa [Z, Matrix.conjTranspose_apply] using h
      · have hv : star v ⬝ᵥ (Z *ᵥ v) = star (fun i => v (i, 0)) ⬝ᵥ (A *ᵥ (fun i => v (i, 0))) := by
          simp [dotProduct, mulVec, Z, Fintype.sum_prod_type]
        rw [hv]
        exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 _
    have hTZ := hT 1 Z hZ
    have hTZ_eq : ∀ i k, ampliate T 1 Z (i, 0) (k, 0) = T A i k := fun _ _ => rfl
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · ext i k
      have h := congrFun (congrFun hTZ.isHermitian.eq (i, 0)) (k, 0)
      simpa [Matrix.conjTranspose_apply, hTZ_eq] using h
    · have hv : star v ⬝ᵥ (T A *ᵥ v) =
          star (fun p : Fin d₂ × Fin 1 => v p.1) ⬝ᵥ
            (ampliate T 1 Z *ᵥ (fun p : Fin d₂ × Fin 1 => v p.1)) := by
        simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_one, hTZ_eq]
        rfl
      rw [hv]
      exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hTZ).2 _
  have hherm : ∀ H : Matrix (Fin d₁) (Fin d₁) ℂ, H.IsHermitian → (T H).IsHermitian := by
    intro H hH
    have hdecomp : H = posPartMat H - negPartMat H := (posPartMat_sub_negPartMat hH).symm
    rw [hdecomp, map_sub]
    exact (hpos _ (posPartMat_posSemidef hH)).isHermitian.sub
      (hpos _ (negPartMat_posSemidef hH)).isHermitian
  intro Z
  let H₁ : Matrix (Fin d₁) (Fin d₁) ℂ := ((2 : ℂ)⁻¹) • (Z + Zᴴ)
  let H₂ : Matrix (Fin d₁) (Fin d₁) ℂ := ((2 * Complex.I)⁻¹) • (Z - Zᴴ)
  have hH₁ : H₁.IsHermitian := by
    ext i j; simp [H₁, Matrix.conjTranspose_apply]; ring
  have hH₂ : H₂.IsHermitian := by
    ext i j; simp [H₂, Matrix.conjTranspose_apply]; ring
  have hZ : Z = H₁ + Complex.I • H₂ := by
    ext i j
    simp only [H₁, H₂, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp
    ring
  have hZh : Zᴴ = H₁ - Complex.I • H₂ := by
    calc Zᴴ = (H₁ + Complex.I • H₂)ᴴ := congrArg Matrix.conjTranspose hZ
      _ = H₁ᴴ + (Complex.I • H₂)ᴴ := Matrix.conjTranspose_add _ _
      _ = H₁ + star Complex.I • H₂ᴴ := by rw [hH₁.eq, Matrix.conjTranspose_smul]
      _ = H₁ - Complex.I • H₂ := by
          rw [hH₂.eq, Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
  calc (T Z)ᴴ = (T (H₁ + Complex.I • H₂))ᴴ := by rw [hZ]
    _ = (T H₁ + Complex.I • T H₂)ᴴ := by rw [T.map_add H₁ (Complex.I • H₂), T.map_smul Complex.I H₂]
    _ = (T H₁)ᴴ + (Complex.I • T H₂)ᴴ := Matrix.conjTranspose_add _ _
    _ = T H₁ + star Complex.I • (T H₂)ᴴ := by
        rw [(hherm H₁ hH₁).eq, Matrix.conjTranspose_smul]
    _ = T H₁ - Complex.I • T H₂ := by
        rw [(hherm H₂ hH₂).eq, Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
    _ = T (H₁ - Complex.I • H₂) := by rw [T.map_sub H₁ (Complex.I • H₂), T.map_smul Complex.I H₂]
    _ = T Zᴴ := by rw [← hZh]

lemma id_sub_isHPTA_of_isCPTP {d : ℕ}
    {T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ} (hT : IsCPTP T) :
    IsHPTA (LinearMap.id - T) := by
  refine ⟨fun Z => ?_, fun Z => ?_⟩
  · simp [isHermiticityPreserving_of_isCompletelyPositive hT.1 Z]
  · simp [hT.2 Z]

lemma ampliate_isHermiticityPreserving {d₁ d₂ n : ℕ}
    {Ψ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ}
    (hΨ : IsHermiticityPreserving Ψ) (Z : Matrix (Fin d₁ × Fin n) (Fin d₁ × Fin n) ℂ) :
    (ampliate Ψ n Z)ᴴ = ampliate Ψ n Zᴴ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  have h := congrFun (congrFun (hΨ (Matrix.of fun a b => Z (a, l) (b, j))) i) k
  have hblk : (Matrix.of fun a b => Z (a, l) (b, j))ᴴ = Matrix.of fun a b => Zᴴ (a, j) (b, l) := by
    ext a b; simp [Matrix.conjTranspose_apply]
  rw [hblk] at h
  simpa [Matrix.conjTranspose_apply] using h

lemma partialTrace₁_ampliate_of_isTraceAnnihilating {d₁ d₂ n : ℕ}
    {Φ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ}
    (hΦ : IsTraceAnnihilating Φ) (Z : Matrix (Fin d₁ × Fin n) (Fin d₁ × Fin n) ℂ) :
    partialTrace₁ (ampliate Φ n Z) = 0 := by
  ext j l
  exact hΦ (Matrix.of fun a b => Z (a, j) (b, l))

lemma transposeMap_isHermiticityPreserving (d : ℕ) :
    IsHermiticityPreserving (transposeMap d) := by
  intro Z; ext i j; simp [Matrix.conjTranspose_apply]

lemma comp_isHermiticityPreserving {d₁ d₂ d₃ : ℕ}
    {Ψ₂ : Matrix (Fin d₂) (Fin d₂) ℂ →ₗ[ℂ] Matrix (Fin d₃) (Fin d₃) ℂ}
    {Ψ₁ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ}
    (h₂ : IsHermiticityPreserving Ψ₂) (h₁ : IsHermiticityPreserving Ψ₁) :
    IsHermiticityPreserving (Ψ₂.comp Ψ₁) := by
  intro Z
  change (Ψ₂ (Ψ₁ Z))ᴴ = Ψ₂ (Ψ₁ Zᴴ)
  rw [h₂, h₁]

/-- Diamond norm `‖Ψ‖_◇ := sup_{n ≥ 1} sup_{‖Z‖_1 = 1} ‖(Ψ ⊗ id_n)(Z)‖_1` over finite ancillas. -/
noncomputable def diamondNorm {d₁ d₂ : ℕ}
    (Ψ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ) : ℝ :=
  sSup {r : ℝ | ∃ (n : ℕ) (_ : 1 ≤ n) (Z : Matrix (Fin d₁ × Fin n) (Fin d₁ × Fin n) ℂ),
    traceNorm Z = 1 ∧ r = traceNorm (ampliate Ψ n Z)}

/-- Normalized transposition ratio `a(Φ) := ‖Θ_d ∘ Φ‖_◇ / (d ‖Φ‖_◇)`. -/
noncomputable def transpositionRatio {d : ℕ}
    (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  diamondNorm ((transposeMap d).comp Φ) / ((d : ℝ) * diamondNorm Φ)

/-- `α_HPTA(d)`: supremum of `a(Φ)` over all nonzero HPTA maps on `M_d(ℂ)`. -/
noncomputable def alphaHPTA (d : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ,
    IsHPTA Φ ∧ Φ ≠ 0 ∧ r = transpositionRatio Φ}

/-- `α_CPTP(d)`: supremum of `a(id - T)` over all non-identity CPTP channels `T` on `M_d(ℂ)`. -/
noncomputable def alphaCPTP (d : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ,
    IsCPTP T ∧ T ≠ LinearMap.id ∧ r = transpositionRatio (LinearMap.id - T)}

/-- `α_unitary(d)`: supremum of `a(id - Ad_U)` over all non-identity unitary channels `Ad_U`. -/
noncomputable def alphaUnitary (d : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ U ∈ Matrix.unitaryGroup (Fin d) ℂ,
    adUnitary U ≠ LinearMap.id ∧ r = transpositionRatio (LinearMap.id - adUnitary U)}

/-- `α_CPTP^*`: universal supremum of `α_CPTP(d)` over all `d ≥ 2`. -/
noncomputable def alphaCPTPStar : ℝ :=
  sSup {r : ℝ | ∃ d : ℕ, 2 ≤ d ∧ r = alphaCPTP d}

/-- `α_HPTA^*`: universal supremum of `α_HPTA(d)` over all `d ≥ 2`. -/
noncomputable def alphaHPTAStar : ℝ :=
  sSup {r : ℝ | ∃ d : ℕ, 2 ≤ d ∧ r = alphaHPTA d}

/-- `β(d)`: supremum of `‖X^Γ‖_1 / (d ‖X‖_1)` over nonzero Hermitian `X` with `Tr_1 X = 0`. -/
noncomputable def beta (d : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
    X.IsHermitian ∧ X ≠ 0 ∧ partialTrace₁ X = 0 ∧
      r = traceNorm (partialTranspose X) / ((d : ℝ) * traceNorm X)}

/-- `β_1(d)`: same supremum restricted to Hermitian `X` with `Tr_1 X = 0` having exactly one
positive eigenvalue, counting multiplicity. -/
noncomputable def betaOne (d : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (hX : X.IsHermitian),
    partialTrace₁ X = 0 ∧ posEigCount hX = 1 ∧
      r = traceNorm (partialTranspose X) / ((d : ℝ) * traceNorm X)}

/-- Rank-two restriction of `β(d)`. -/
noncomputable def betaRankTwo (d : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
    X.IsHermitian ∧ X ≠ 0 ∧ partialTrace₁ X = 0 ∧ X.rank = 2 ∧
      r = traceNorm (partialTranspose X) / ((d : ℝ) * traceNorm X)}

end QuantumChannelsAndConstants

end TranspositionAlpha
