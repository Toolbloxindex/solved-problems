module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Uniform 0.6578 Transposition Bound for Trace-Annihilating Quantum Perturbations

Theorem 1, Corollary 1.1, and Corollary 1.2 of
[the manuscript](https://doi.org/10.5281/zenodo.25365219) establish the universal
diamond-norm transposition bound `2/π ≤ α_CPTP^* ≤ α_HPTA^* ≤ 3289/5000 = 0.6578 < 2/3 < 1/√2`,
exact operator reductions in every dimension `d ≥ 2`, rotated regular `d`-gon unitary maximizer
classification for `d ≥ 3`, sharper finite-dimensional bounds for `2 ≤ d ≤ 6`, and consequences
for the Holevo-Werner converse and shared-marginal negativity continuity.
-/

@[expose] public section

open scoped Matrix MatrixOrder Kronecker ComplexOrder BigOperators
open Matrix

namespace TranspositionAlpha

section BasicHelpers

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]

/-- Standard Euclidean inner product norm of a complex vector `x : n -> C`. -/
noncomputable def vecNorm (x : n → ℂ) : ℝ :=
  ‖WithLp.toLp 2 x‖

end BasicHelpers

section FunctionalCalculusAndOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Matrix square root via continuous functional calculus (`CFC.sqrt`). -/
noncomputable def sqrtMat (A : Matrix n n ℂ) : Matrix n n ℂ :=
  open scoped Matrix.Norms.L2Operator in CFC.sqrt A

/-- Matrix absolute value `|A| = sqrt(Aᴴ * A)`. -/
noncomputable def absMat (A : Matrix n n ℂ) : Matrix n n ℂ :=
  sqrtMat (Aᴴ * A)

end FunctionalCalculusAndOrder

section SVDAndTraceNorm

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Trace norm (Schatten-1 norm) `‖A‖_1 = Tr(|A|)`. -/
noncomputable def traceNorm (A : Matrix n n ℂ) : ℝ :=
  (absMat A).trace.re

/-- Number of strictly positive eigenvalues of a Hermitian matrix `X`, counting multiplicity. -/
noncomputable def posEigCount {X : Matrix n n ℂ} (hX : X.IsHermitian) : ℕ :=
  (Finset.univ.filter (fun i => 0 < hX.eigenvalues i)).card

end SVDAndTraceNorm

section Cotangent

/-- Real cotangent `cot x = cos x / sin x`. -/
noncomputable def cot (x : ℝ) : ℝ := Real.cos x / Real.sin x

/-- `t_d := cot(π / (2d))`. -/
noncomputable def tVal (d : ℕ) : ℝ := cot (Real.pi / (2 * (d : ℝ)))

/-- `k_d := t_d / d = cot(π / (2d)) / d`. -/
noncomputable def kVal (d : ℕ) : ℝ := tVal d / (d : ℝ)

end Cotangent

section BipartiteOps

/-- Matrix transposition linear map `Θ_d : M_d(ℂ) → M_d(ℂ)`. -/
def transposeMap (d : ℕ) : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ where
  toFun := Matrix.transpose
  map_add' _ _ := Matrix.transpose_add _ _
  map_smul' _ _ := Matrix.transpose_smul _ _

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

/-- Partial transposition `Γ = Θ_d ⊗ id_n` on the first factor. -/
def partialTranspose {m n : Type*} (X : Matrix (m × n) (m × n) ℂ) :
    Matrix (m × n) (m × n) ℂ :=
  fun (i, j) (k, l) => X (k, j) (i, l)

/-- Partial trace `Tr_1` over the first subsystem. -/
def partialTrace₁ {m n : Type*} [Fintype m] (X : Matrix (m × n) (m × n) ℂ) :
    Matrix n n ℂ :=
  fun j l => ∑ i : m, X (i, j) (i, l)

/-- Partial trace `Tr_2` over the second subsystem. -/
def partialTrace₂ {m n : Type*} [Fintype n] (X : Matrix (m × n) (m × n) ℂ) :
    Matrix m m ℂ :=
  fun i k => ∑ j : n, X (i, j) (k, j)

/-- Outer product `|a><b|`. -/
def ketBra {ι : Type*} (a b : ι → ℂ) : Matrix ι ι ℂ := vecMulVec a (star b)

/-- Unnormalized pure state projector `|a><a|`. -/
def pureState {ι : Type*} (a : ι → ℂ) : Matrix ι ι ℂ := ketBra a a

/-- Swapping the two tensor factors of a bipartite matrix `M_{m × n}(ℂ) → M_{n × m}(ℂ)`. -/
def swapFactors {m n : Type*} (X : Matrix (m × n) (m × n) ℂ) : Matrix (n × m) (n × m) ℂ :=
  fun (j, i) (l, k) => X (i, j) (k, l)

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

section MaximizerClassification

/-- A unitary matrix `U` has rotated regular `d`-gon spectrum if it is unitarily similar to
`diag(exp(i (φ + 2 π j / d)))`. -/
def IsRotatedRegularPolygon {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ (φ : ℝ) (V : Matrix (Fin d) (Fin d) ℂ),
    V ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
    U = V * diagonal (fun j : Fin d =>
      Complex.exp (Complex.I * ((φ + 2 * Real.pi * (j.1 : ℝ) / (d : ℝ) : ℝ) : ℂ))) * Vᴴ

/-- A unit bipartite vector `a ∈ ℂ^d ⊗ ℂ^d` is maximally entangled if its reduced marginal
on the second system is the maximally mixed state `(1/d) I`. -/
def IsMaximallyEntangled {d : ℕ} (a : Fin d × Fin d → ℂ) : Prop :=
  vecNorm a = 1 ∧
  partialTrace₁ (pureState a) = (((d : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)

end MaximizerClassification

section ChannelOperations

/-- Tensor product `Φ ⊗ Ψ : M_{a₁ b₁}(ℂ) → M_{a₂ b₂}(ℂ)` of two linear superoperators,
indexed via `finProdFinEquiv : Fin a × Fin b ≃ Fin (a * b)`. -/
def tensorProd {a₁ a₂ b₁ b₂ : ℕ}
    (Φ : Matrix (Fin a₁) (Fin a₁) ℂ →ₗ[ℂ] Matrix (Fin a₂) (Fin a₂) ℂ)
    (Ψ : Matrix (Fin b₁) (Fin b₁) ℂ →ₗ[ℂ] Matrix (Fin b₂) (Fin b₂) ℂ) :
    Matrix (Fin (a₁ * b₁)) (Fin (a₁ * b₁)) ℂ →ₗ[ℂ]
      Matrix (Fin (a₂ * b₂)) (Fin (a₂ * b₂)) ℂ where
  toFun Z :=
    let e₁ : Fin a₁ × Fin b₁ ≃ Fin (a₁ * b₁) := finProdFinEquiv
    let e₂ : Fin a₂ × Fin b₂ ≃ Fin (a₂ * b₂) := finProdFinEquiv
    (ampliate Φ b₂ (swapFactors (ampliate Ψ a₁ (swapFactors (Z.submatrix e₁ e₁))))).submatrix
      e₂.symm e₂.symm
  map_add' X Y := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.add_apply]
    have h1 : (X + Y).submatrix finProdFinEquiv finProdFinEquiv =
        X.submatrix finProdFinEquiv finProdFinEquiv +
        Y.submatrix finProdFinEquiv finProdFinEquiv := rfl
    have h2 : ∀ M N : Matrix (Fin a₁ × Fin b₁) (Fin a₁ × Fin b₁) ℂ,
        swapFactors (M + N) = swapFactors M + swapFactors N := fun _ _ => rfl
    have h3 : ∀ M N : Matrix (Fin b₂ × Fin a₁) (Fin b₂ × Fin a₁) ℂ,
        swapFactors (M + N) = swapFactors M + swapFactors N := fun _ _ => rfl
    rw [h1, h2, map_add, h3, map_add]
    rfl
  map_smul' c X := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    have h1 : (c • X).submatrix finProdFinEquiv finProdFinEquiv =
        c • X.submatrix finProdFinEquiv finProdFinEquiv := rfl
    have h2 : ∀ M : Matrix (Fin a₁ × Fin b₁) (Fin a₁ × Fin b₁) ℂ,
        swapFactors (c • M) = c • swapFactors M := fun _ => rfl
    have h3 : ∀ M : Matrix (Fin b₂ × Fin a₁) (Fin b₂ × Fin a₁) ℂ,
        swapFactors (c • M) = c • swapFactors M := fun _ => rfl
    rw [h1, h2, map_smul, h3, map_smul]
    rfl

/-- `n`-fold tensor power `Φ^⊗n : M_{d₁^n}(ℂ) → M_{d₂^n}(ℂ)` of a linear superoperator. -/
def tensorPow {d₁ d₂ : ℕ}
    (Φ : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ) :
    ∀ n : ℕ, Matrix (Fin (d₁ ^ n)) (Fin (d₁ ^ n)) ℂ →ₗ[ℂ]
      Matrix (Fin (d₂ ^ n)) (Fin (d₂ ^ n)) ℂ
  | 0 => LinearMap.id
  | n + 1 => tensorProd (tensorPow Φ n) Φ

/-- Negativity `N(ρ) = (‖ρ^Γ‖₁ - 1) / 2`. -/
noncomputable def negativity {d : ℕ} (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : ℝ :=
  (traceNorm (partialTranspose ρ) - 1) / 2

/-- Logarithmic negativity `E_N(ρ) = log₂ ‖ρ^Γ‖₁ = log ‖ρ^Γ‖₁ / log 2`. -/
noncomputable def logNegativity {d : ℕ} (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : ℝ :=
  Real.log (traceNorm (partialTranspose ρ)) / Real.log 2

end ChannelOperations

end TranspositionAlpha

open TranspositionAlpha

set_option warn.sorry false

/-- Theorem 1, Eq. (1.1): Exact operator reductions and the strict uniform upper bound
`k_d = α_unitary(d) ≤ α_CPTP(d) = β_1(d) ≤ α_HPTA(d) = β(d) < 3289/5000 = 0.6578`
in every dimension `d ≥ 2`. -/
theorem transposition_dimension_chain (d : ℕ) (hd : 2 ≤ d) :
    kVal d = alphaUnitary d ∧
    alphaUnitary d ≤ alphaCPTP d ∧
    alphaCPTP d = betaOne d ∧
    betaOne d ≤ alphaHPTA d ∧
    alphaHPTA d = beta d ∧
    beta d < 3289 / 5000 := by sorry

/-- Theorem 1, Part (i): For every `d ≥ 3`, complete classification of maximizing non-identity
unitary channels via rotated regular `d`-gon spectra, exact rank-two value `β_rank2(d) = k_d`,
and classification of all rank-two extremizers. -/
theorem transposition_unitary_classification (d : ℕ) (hd : 3 ≤ d) :
    (∀ U ∈ Matrix.unitaryGroup (Fin d) ℂ, adUnitary U ≠ LinearMap.id →
      (transpositionRatio (LinearMap.id - adUnitary U) = kVal d ↔
        IsRotatedRegularPolygon U)) ∧
    betaRankTwo d = kVal d ∧
    (∀ X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      X.IsHermitian → X ≠ 0 → partialTrace₁ X = 0 → X.rank = 2 →
      traceNorm (partialTranspose X) / ((d : ℝ) * traceNorm X) = kVal d →
      ∃ (p q : Fin d × Fin d → ℂ) (U : Matrix (Fin d) (Fin d) ℂ),
        U ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
        IsRotatedRegularPolygon U ∧
        IsMaximallyEntangled p ∧
        IsMaximallyEntangled q ∧
        q = (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ p ∧
        X = (((traceNorm X / 2 : ℝ) : ℂ)) • (pureState p - pureState q)) := by sorry

/-- Theorem 1, Part (ii): Exact qubit identity `1/2` attained by every non-identity qubit
unitary, together with sharper finite-dimensional upper bounds for `3 ≤ d ≤ 6` including
`β(3) < 0.63275 < 2/π`. -/
theorem transposition_low_dim_bounds :
    (kVal 2 = 1 / 2 ∧ alphaUnitary 2 = 1 / 2 ∧ alphaCPTP 2 = 1 / 2 ∧
      betaOne 2 = 1 / 2 ∧ alphaHPTA 2 = 1 / 2 ∧ beta 2 = 1 / 2) ∧
    (∀ U ∈ Matrix.unitaryGroup (Fin 2) ℂ, adUnitary U ≠ LinearMap.id →
      transpositionRatio (LinearMap.id - adUnitary U) = 1 / 2) ∧
    (beta 3 < 63275 / 100000 ∧ (63275 / 100000 : ℝ) < 2 / Real.pi) ∧
    beta 4 < 64568 / 100000 ∧
    beta 5 < 65122 / 100000 ∧
    beta 6 < 65402 / 100000 := by sorry

/-- Theorem 1, Part (iii) and Abstract gap closure: Universally over all `d ≥ 2`,
`2/π ≤ α_CPTP^* ≤ α_HPTA^* ≤ 3289/5000 < 2/3 < 1/√2`, closing more than `69.95%` of the gap
between `1/√2` and `2/π`. -/
theorem transposition_universal_bound :
    2 / Real.pi ≤ alphaCPTPStar ∧
    alphaCPTPStar ≤ alphaHPTAStar ∧
    alphaHPTAStar ≤ 3289 / 5000 ∧
    (3289 / 5000 : ℝ) < 2 / 3 ∧
    (2 / 3 : ℝ) < 1 / Real.sqrt 2 ∧
    (6995 / 10000 : ℝ) < (1 / Real.sqrt 2 - 3289 / 5000) / (1 / Real.sqrt 2 - 2 / Real.pi) := by
  sorry

/-- Corollary 1.1: Triangle-inequality Holevo-Werner converse `d (1 - 2 C ε) ≤ g^n` and
achievable rate bound for `ε < 1 / (2 C)` whenever `α_CPTP(d) ≤ C`. -/
theorem transposition_holevo_werner_converse (d d_in d_out n : ℕ)
    (hd : 2 ≤ d) (hd_in : 1 ≤ d_in) (hd_out : 1 ≤ d_out)
    (M : Matrix (Fin d_in) (Fin d_in) ℂ →ₗ[ℂ] Matrix (Fin d_out) (Fin d_out) ℂ)
    (E : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin (d_in ^ n)) (Fin (d_in ^ n)) ℂ)
    (D : Matrix (Fin (d_out ^ n)) (Fin (d_out ^ n)) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (hM : IsCPTP M) (hE : IsCPTP E) (hD : IsCPTP D)
    (C : ℝ) (hC : alphaCPTP d ≤ C) :
    let L_code := D.comp ((tensorPow M n).comp E)
    let g := diamondNorm ((transposeMap d_out).comp M)
    let ε := (1 / 2 : ℝ) * diamondNorm (LinearMap.id - L_code)
    (d : ℝ) * (1 - 2 * C * ε) ≤ g ^ n ∧
    (0 < n → ε < 1 / (2 * C) → 0 < C →
      (Real.log (d : ℝ) / Real.log 2) / (n : ℝ) ≤
        Real.log g / Real.log 2 +
        (1 / (n : ℝ)) * (Real.log (1 / (1 - 2 * C * ε)) / Real.log 2)) := by sorry

/-- Corollary 1.2: Shared-marginal Lipschitz continuity of partial-transpose trace norm,
negativity, and logarithmic negativity when two bipartite states share a marginal on either
subsystem. -/
theorem transposition_negativity_continuity (d : ℕ) (hd : 2 ≤ d)
    (ρ₁ ρ₂ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hρ₁ : ρ₁.PosSemidef) (hρ₁_tr : ρ₁.trace = 1)
    (hρ₂ : ρ₂.PosSemidef) (hρ₂_tr : ρ₂.trace = 1)
    (hmarg : partialTrace₁ ρ₁ = partialTrace₁ ρ₂ ∨ partialTrace₂ ρ₁ = partialTrace₂ ρ₂)
    (C : ℝ) (hC : beta d ≤ C) :
    let Z := ρ₁ - ρ₂
    let rΓ : ℕ := (partialTranspose Z).rank
    let L := min (C * (d : ℝ)) (Real.sqrt ((rΓ : ℝ) / 2))
    |traceNorm (partialTranspose ρ₁) - traceNorm (partialTranspose ρ₂)| ≤
      traceNorm (partialTranspose Z) ∧
    traceNorm (partialTranspose Z) ≤ L * traceNorm Z ∧
    |negativity ρ₁ - negativity ρ₂| ≤ (1 / 2 : ℝ) * L * traceNorm Z ∧
    |logNegativity ρ₁ - logNegativity ρ₂| ≤ (1 / Real.log 2) * L * traceNorm Z := by sorry
