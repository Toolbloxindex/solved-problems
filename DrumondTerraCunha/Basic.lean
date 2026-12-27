module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Star.Module
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators Matrix ComplexOrder
open Matrix

namespace DrumondTerraCunha

/-!
# Bipartite Quantum Operators, Separable Cone, and Schmidt Decomposition

Core definitions and foundational properties for finite-dimensional bipartite
quantum systems on `H_A ⊗ H_B = ℂ^{dA} ⊗ ℂ^{dB}`:
- Bipartite index type `Bip dA dB := Fin dA × Fin dB` and operator algebra `Op dA dB`.
- Vector and matrix Kronecker products, rank-one projectors, partial transpose.
- Real vector space `HermOp dA dB` of Hermitian operators and affine hyperplane
  `TraceOneHerm dA dB` of trace-one Hermitian operators with subspace topology.
- Separable cone `IsSeparableCone`, separable states `IsSeparable`, entangled
  density operators `IsEntangled`, and interior separability `IsInteriorSeparable`.
- Compactness and closedness of the separable states (via Caratheodory).
- Explicit interiority of the identity `I_D` in the separable cone and of the
  maximally mixed state `I_D / D` in the separable states.
- Equivalence of trace-one slice interior and cone interior, convex blending,
  rank-one separability characterization, spectral decomposition, and
  finite-dimensional Schmidt decomposition.
-/

/-- Bipartite computational basis index type `Fin dA × Fin dB`. -/
abbrev Bip (dA dB : ℕ) := Fin dA × Fin dB

/-- Linear operators on `ℂ^{dA} ⊗ ℂ^{dB}` represented as matrices over `Fin dA × Fin dB`. -/
abbrev Op (dA dB : ℕ) := Matrix (Bip dA dB) (Bip dA dB) ℂ

/-- Real vector space of Hermitian operators on `ℂ^{dA} ⊗ ℂ^{dB}`. -/
abbrev HermOp (dA dB : ℕ) := selfAdjoint (Op dA dB)

instance instContinuousSMulHermOp (dA dB : ℕ) : ContinuousSMul ℝ (HermOp dA dB) :=
  ⟨continuous_induced_rng.mpr (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd))⟩

lemma real_smul_op {ι : Type*} (r : ℝ) (M : Matrix ι ι ℂ) :
    r • M = (r : ℂ) • M := by
  ext i j
  simp [Complex.real_smul]

/-- Affine space of trace-one Hermitian operators on `ℂ^{dA} ⊗ ℂ^{dB}`,
equipped with the subspace topology inherited from `HermOp dA dB`. -/
abbrev TraceOneHerm (dA dB : ℕ) := { X : HermOp dA dB // X.1.trace = 1 }

/-- Product vector `x ⊗ y` on `Fin dA × Fin dB`. -/
def vecKron {dA dB : ℕ} (x : Fin dA → ℂ) (y : Fin dB → ℂ) : Bip dA dB → ℂ :=
  fun p => x p.1 * y p.2

/-- Tensor product (Kronecker product) of operators `A ⊗ B`. -/
def matKron {dA dB : ℕ} (A : Matrix (Fin dA) (Fin dA) ℂ)
    (B : Matrix (Fin dB) (Fin dB) ℂ) : Op dA dB :=
  Matrix.of fun i j => A i.1 j.1 * B i.2 j.2

/-- Rank-one outer product `|v⟩⟨v|`. -/
def projVec {ι : Type*} (v : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => v i * star (v j)

/-- Squared Euclidean norm `‖v‖^2 = ∑ i, ‖v i‖^2`. -/
noncomputable def vecNormSq {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ :=
  ∑ i, ‖v i‖ ^ 2

/-- Unit vector predicate `‖v‖^2 = 1`. -/
def IsUnitVec {ι : Type*} [Fintype ι] (v : ι → ℂ) : Prop :=
  vecNormSq v = 1

/-- Partial transpose on the second subsystem `B`. -/
def partialTranspose {dA dB : ℕ} (M : Op dA dB) : Op dA dB :=
  Matrix.of fun i j => M (i.1, j.2) (j.1, i.2)

/-- Density operator: positive semidefinite with unit trace. -/
def IsDensityOp {dA dB : ℕ} (ρ : Op dA dB) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Separable cone: finite sums of unnormalized product projectors `|x_r ⊗ y_r⟩⟨x_r ⊗ y_r|`. -/
def IsSeparableCone {dA dB : ℕ} (M : Op dA dB) : Prop :=
  ∃ (k : ℕ) (x : Fin k → Fin dA → ℂ) (y : Fin k → Fin dB → ℂ),
    M = ∑ r : Fin k, projVec (vecKron (x r) (y r))

/-- Separable density operator (state). -/
def IsSeparable {dA dB : ℕ} (ρ : Op dA dB) : Prop :=
  IsDensityOp ρ ∧ IsSeparableCone ρ

/-- Entangled density operator (state): a density operator outside the separable cone. -/
def IsEntangled {dA dB : ℕ} (ρ : Op dA dB) : Prop :=
  IsDensityOp ρ ∧ ¬ IsSeparableCone ρ

/-- The separable cone as a subset of the real space `HermOp dA dB`. -/
def sepConeSet (dA dB : ℕ) : Set (HermOp dA dB) :=
  { X | IsSeparableCone X.1 }

/-- The set of separable states as a subset of the affine space `TraceOneHerm dA dB`. -/
def sepStatesSet (dA dB : ℕ) : Set (TraceOneHerm dA dB) :=
  { X | IsSeparableCone X.1.1 }

/-- Interior separability in the affine space `TraceOneHerm dA dB` of trace-one Hermitian operators. -/
def IsInteriorSeparable {dA dB : ℕ} (ρ : Op dA dB) : Prop :=
  ∃ (hH : ρ.IsHermitian) (hT : ρ.trace = 1),
    (⟨⟨ρ, hH⟩, hT⟩ : TraceOneHerm dA dB) ∈ interior (sepStatesSet dA dB)

/-- Maximally mixed state `I_D / D` on `ℂ^{dA} ⊗ ℂ^{dB}`. -/
noncomputable def maxMixed (dA dB : ℕ) : Op dA dB :=
  (((dA * dB : ℕ) : ℂ)⁻¹) • (1 : Op dA dB)

/-- Canonical two-level maximally entangled vector `(|00⟩ + |11⟩) / √2`. -/
noncomputable def bell0 (dA dB : ℕ) (hA : 2 ≤ dA) (hB : 2 ≤ dB) : Bip dA dB → ℂ :=
  fun p =>
    if p = (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hA⟩,
            ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hB⟩) ∨
       p = (⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hA⟩,
            ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hB⟩) then
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    else 0

/-- Canonical antisymmetric partner `(|01⟩ - |10⟩) / √2`. -/
noncomputable def psiMinus (dA dB : ℕ) (hA : 2 ≤ dA) (hB : 2 ≤ dB) : Bip dA dB → ℂ :=
  fun p =>
    if p = (⟨0, by omega⟩, ⟨1, by omega⟩) then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    else if p = (⟨1, by omega⟩, ⟨0, by omega⟩) then -((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    else 0

/-- The manifold `M_2` of rank-one projectors with Schmidt coefficients `(1/√2, 1/√2)`:
the local-unitary orbit of `|bell0⟩⟨bell0|`. -/
def IsM2 {dA dB : ℕ} (hA : 2 ≤ dA) (hB : 2 ≤ dB) (ρ : Op dA dB) : Prop :=
  ∃ (U : Matrix.unitaryGroup (Fin dA) ℂ) (V : Matrix.unitaryGroup (Fin dB) ℂ),
    ρ = matKron U.1 V.1 * projVec (bell0 dA dB hA hB) * (matKron U.1 V.1)ᴴ

/-! ### Basic algebraic properties of `vecKron`, `matKron`, `projVec`, `partialTranspose` -/

@[simp] lemma vecKron_apply {dA dB : ℕ} (x : Fin dA → ℂ) (y : Fin dB → ℂ) (p : Bip dA dB) :
    vecKron x y p = x p.1 * y p.2 := rfl

@[simp] lemma matKron_apply {dA dB : ℕ} (A : Matrix (Fin dA) (Fin dA) ℂ)
    (B : Matrix (Fin dB) (Fin dB) ℂ) (i j : Bip dA dB) :
    matKron A B i j = A i.1 j.1 * B i.2 j.2 := rfl

@[simp] lemma projVec_apply {ι : Type*} (v : ι → ℂ) (i j : ι) :
    projVec v i j = v i * star (v j) := rfl

@[simp] lemma partialTranspose_apply {dA dB : ℕ} (M : Op dA dB) (i j : Bip dA dB) :
    partialTranspose M i j = M (i.1, j.2) (j.1, i.2) := rfl

lemma matKron_one {dA dB : ℕ} :
    matKron (1 : Matrix (Fin dA) (Fin dA) ℂ) (1 : Matrix (Fin dB) (Fin dB) ℂ) = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [matKron_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : a = c <;> by_cases h2 : b = d <;> simp [h1, h2]

lemma matKron_mul {dA dB : ℕ} (A₁ A₂ : Matrix (Fin dA) (Fin dA) ℂ)
    (B₁ B₂ : Matrix (Fin dB) (Fin dB) ℂ) :
    matKron A₁ B₁ * matKron A₂ B₂ = matKron (A₁ * A₂) (B₁ * B₂) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.mul_apply, matKron_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma matKron_conjTranspose {dA dB : ℕ} (A : Matrix (Fin dA) (Fin dA) ℂ)
    (B : Matrix (Fin dB) (Fin dB) ℂ) :
    (matKron A B)ᴴ = matKron Aᴴ Bᴴ := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [matKron_apply]

lemma matKron_add_left {dA dB : ℕ} (A₁ A₂ : Matrix (Fin dA) (Fin dA) ℂ)
    (B : Matrix (Fin dB) (Fin dB) ℂ) :
    matKron (A₁ + A₂) B = matKron A₁ B + matKron A₂ B := by
  ext i j; simp [matKron_apply, add_mul]

lemma matKron_add_right {dA dB : ℕ} (A : Matrix (Fin dA) (Fin dA) ℂ)
    (B₁ B₂ : Matrix (Fin dB) (Fin dB) ℂ) :
    matKron A (B₁ + B₂) = matKron A B₁ + matKron A B₂ := by
  ext i j; simp [matKron_apply, mul_add]

lemma matKron_smul_left {dA dB : ℕ} (c : ℂ) (A : Matrix (Fin dA) (Fin dA) ℂ)
    (B : Matrix (Fin dB) (Fin dB) ℂ) :
    matKron (c • A) B = c • matKron A B := by
  ext i j; simp [matKron_apply, mul_assoc]

lemma matKron_smul_right {dA dB : ℕ} (c : ℂ) (A : Matrix (Fin dA) (Fin dA) ℂ)
    (B : Matrix (Fin dB) (Fin dB) ℂ) :
    matKron A (c • B) = c • matKron A B := by
  ext i j; simp [matKron_apply]; ring

lemma matKron_mulVec_vecKron {dA dB : ℕ} (A : Matrix (Fin dA) (Fin dA) ℂ)
    (B : Matrix (Fin dB) (Fin dB) ℂ) (x : Fin dA → ℂ) (y : Fin dB → ℂ) :
    matKron A B *ᵥ vecKron x y = vecKron (A *ᵥ x) (B *ᵥ y) := by
  ext ⟨a, b⟩
  simp only [Matrix.mulVec, dotProduct, matKron_apply, vecKron_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma matKron_trace {dA dB : ℕ} (A : Matrix (Fin dA) (Fin dA) ℂ)
    (B : Matrix (Fin dB) (Fin dB) ℂ) :
    (matKron A B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag, matKron_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

lemma matKron_mem_unitary {dA dB : ℕ} (U : Matrix.unitaryGroup (Fin dA) ℂ)
    (V : Matrix.unitaryGroup (Fin dB) ℂ) :
    matKron U.1 V.1 ∈ Matrix.unitaryGroup (Bip dA dB) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, matKron_conjTranspose,
    matKron_mul]
  have hU : U.1 * U.1ᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  have hV : V.1 * V.1ᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp V.2
  rw [hU, hV, matKron_one]

lemma unitary_conj_mem_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) :
    U.1.map star ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hU : U.1 * U.1ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  ext i j
  have hij := congr_arg (fun M : Matrix n n ℂ => star (M i j)) hU
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    Matrix.map_apply, star_sum, star_mul', star_star] at hij ⊢
  have h1 : star (if i = j then (1 : ℂ) else 0) = if i = j then (1 : ℂ) else 0 := by
    split_ifs <;> simp
  rw [← h1, ← hij]

lemma vecKron_normSq {dA dB : ℕ} (x : Fin dA → ℂ) (y : Fin dB → ℂ) :
    vecNormSq (vecKron x y) = vecNormSq x * vecNormSq y := by
  simp only [vecNormSq, vecKron_apply, Fintype.sum_prod_type, norm_mul, mul_pow]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

lemma vecNormSq_nonneg {ι : Type*} [Fintype ι] (v : ι → ℂ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma vecNormSq_eq_zero_iff {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    vecNormSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    ext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖v j‖)).mp h i
      (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  · rintro rfl
    simp [vecNormSq]

lemma star_dotProduct_self {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    star v ⬝ᵥ v = (vecNormSq v : ℂ) := by
  simp only [dotProduct, Pi.star_apply, vecNormSq, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow]

lemma projVec_isHermitian {ι : Type*} (v : ι → ℂ) : (projVec v).IsHermitian := by
  ext i j
  simp [projVec_apply, mul_comm]

lemma projVec_posSemidef {ι : Type*} [Fintype ι] (v : ι → ℂ) : (projVec v).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (projVec_isHermitian v) fun x => ?_
  have h : star x ⬝ᵥ (projVec v *ᵥ x) = star (star v ⬝ᵥ x) * (star v ⬝ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, projVec_apply, Pi.star_apply, star_sum, star_mul',
      star_star, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h, mul_comm, Complex.star_def, Complex.mul_conj]
  exact Complex.zero_le_real.mpr (Complex.normSq_nonneg _)

lemma projVec_trace {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (projVec v).trace = (vecNormSq v : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, projVec_apply, vecNormSq, Complex.ofReal_sum,
    Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

lemma projVec_vecKron {dA dB : ℕ} (x : Fin dA → ℂ) (y : Fin dB → ℂ) :
    projVec (vecKron x y) = matKron (projVec x) (projVec y) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [projVec_apply, vecKron_apply, matKron_apply, star_mul']
  ring

lemma projVec_smul {ι : Type*} (c : ℂ) (v : ι → ℂ) :
    projVec (c • v) = (Complex.normSq c : ℂ) • projVec v := by
  ext i j
  simp only [projVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, star_mul',
    Complex.star_def]
  rw [← Complex.mul_conj]
  ring

lemma mul_projVec_mul_conjTranspose {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    A * projVec v * Aᴴ = projVec (A *ᵥ v) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, projVec_apply, Matrix.mulVec,
    dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma trace_mul_projVec {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (v : ι → ℂ) :
    (M * projVec v).trace = star v ⬝ᵥ (M *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, projVec_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma projVec_mulVec {ι : Type*} [Fintype ι] (v w : ι → ℂ) :
    projVec v *ᵥ w = (star v ⬝ᵥ w) • v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, projVec_apply, Pi.smul_apply, Pi.star_apply,
    smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma projVec_mul_projVec {ι : Type*} [Fintype ι] (v w : ι → ℂ) :
    projVec v * projVec w = (star v ⬝ᵥ w) • Matrix.of (fun i j => v i * star (w j)) := by
  ext i j
  simp only [Matrix.mul_apply, projVec_apply, Matrix.smul_apply, Matrix.of_apply,
    dotProduct, Pi.star_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma projVec_sq_of_unit {ι : Type*} [Fintype ι] {v : ι → ℂ} (hv : IsUnitVec v) :
    projVec v * projVec v = projVec v := by
  rw [projVec_mul_projVec, star_dotProduct_self, hv]
  ext i j
  simp [projVec_apply]

lemma projVec_eq_projVec_iff {ι : Type*} [Fintype ι] {u v : ι → ℂ}
    (hu : IsUnitVec u) (hv : IsUnitVec v) :
    projVec u = projVec v ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ v = c • u := by
  constructor
  · intro h
    have hmul : projVec u *ᵥ v = projVec v *ᵥ v := by rw [h]
    rw [projVec_mulVec, projVec_mulVec, star_dotProduct_self, hv, Complex.ofReal_one, one_smul] at hmul
    refine ⟨star u ⬝ᵥ v, ?_, hmul.symm⟩
    have hn : vecNormSq v = ‖star u ⬝ᵥ v‖ ^ 2 * vecNormSq u := by
      conv_lhs => rw [← hmul]
      simp only [vecNormSq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]
    rw [hv, hu, mul_one] at hn
    have hnn : 0 ≤ ‖star u ⬝ᵥ v‖ := norm_nonneg _
    nlinarith
  · rintro ⟨c, hc, rfl⟩
    rw [projVec_smul, Complex.normSq_eq_norm_sq, hc]
    simp

lemma partialTranspose_involutive {dA dB : ℕ} (M : Op dA dB) :
    partialTranspose (partialTranspose M) = M := by
  ext ⟨a, b⟩ ⟨c, d⟩; rfl

lemma partialTranspose_add {dA dB : ℕ} (A B : Op dA dB) :
    partialTranspose (A + B) = partialTranspose A + partialTranspose B := by
  ext i j; rfl

lemma partialTranspose_smul {dA dB : ℕ} (c : ℂ) (A : Op dA dB) :
    partialTranspose (c • A) = c • partialTranspose A := by
  ext i j; rfl

lemma partialTranspose_sum {dA dB : ℕ} {α : Type*} (s : Finset α) (f : α → Op dA dB) :
    partialTranspose (∑ a ∈ s, f a) = ∑ a ∈ s, partialTranspose (f a) := by
  ext i j
  simp [partialTranspose_apply, Matrix.sum_apply]

lemma partialTranspose_one {dA dB : ℕ} :
    partialTranspose (1 : Op dA dB) = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [partialTranspose_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : a = c <;> by_cases h2 : b = d <;> simp [h1, h2, eq_comm]

lemma partialTranspose_matKron {dA dB : ℕ} (A : Matrix (Fin dA) (Fin dA) ℂ)
    (B : Matrix (Fin dB) (Fin dB) ℂ) :
    partialTranspose (matKron A B) = matKron A Bᵀ := by
  ext ⟨a, b⟩ ⟨c, d⟩; rfl

lemma partialTranspose_conjTranspose {dA dB : ℕ} (M : Op dA dB) :
    partialTranspose Mᴴ = (partialTranspose M)ᴴ := by
  ext ⟨a, b⟩ ⟨c, d⟩; rfl

lemma partialTranspose_isHermitian {dA dB : ℕ} {M : Op dA dB} (hM : M.IsHermitian) :
    (partialTranspose M).IsHermitian := by
  change (partialTranspose M)ᴴ = partialTranspose M
  rw [← partialTranspose_conjTranspose, hM.eq]

lemma partialTranspose_trace {dA dB : ℕ} (M : Op dA dB) :
    (partialTranspose M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, partialTranspose_apply]

lemma trace_partialTranspose_mul {dA dB : ℕ} (A B : Op dA dB) :
    (partialTranspose A * B).trace = (A * partialTranspose B).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTranspose_apply,
    Fintype.sum_prod_type]
  calc ∑ a : Fin dA, ∑ b : Fin dB, ∑ c : Fin dA, ∑ d : Fin dB, A (a, d) (c, b) * B (c, d) (a, b)
      = ∑ a : Fin dA, ∑ c : Fin dA, ∑ b : Fin dB, ∑ d : Fin dB, A (a, d) (c, b) * B (c, d) (a, b) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a : Fin dA, ∑ c : Fin dA, ∑ d : Fin dB, ∑ b : Fin dB, A (a, d) (c, b) * B (c, d) (a, b) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ a : Fin dA, ∑ d : Fin dB, ∑ c : Fin dA, ∑ b : Fin dB, A (a, d) (c, b) * B (c, d) (a, b) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm

lemma partialTranspose_conj_local_unitary {dA dB : ℕ}
    (U : Matrix (Fin dA) (Fin dA) ℂ) (V : Matrix (Fin dB) (Fin dB) ℂ) (M : Op dA dB) :
    partialTranspose (matKron U V * M * (matKron U V)ᴴ) =
      matKron U (V.map star) * partialTranspose M * (matKron U (V.map star))ᴴ := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [partialTranspose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    matKron_apply, Matrix.map_apply, Fintype.sum_prod_type, star_mul', star_star]
  have hlhs : ∀ c d,
      (∑ a : Fin dA, ∑ b : Fin dB, U i1 a * V j2 b * M (a, b) (c, d)) *
        (star (U j1 c) * star (V i2 d)) =
      ∑ a : Fin dA, ∑ b : Fin dB,
        U i1 a * V j2 b * M (a, b) (c, d) * (star (U j1 c) * star (V i2 d)) := fun c d => by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_mul _ _ _
  have hrhs : ∀ c b,
      (∑ a : Fin dA, ∑ d : Fin dB, U i1 a * star (V i2 d) * M (a, b) (c, d)) *
        (star (U j1 c) * V j2 b) =
      ∑ a : Fin dA, ∑ d : Fin dB,
        U i1 a * star (V i2 d) * M (a, b) (c, d) * (star (U j1 c) * V j2 b) := fun c b => by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_mul _ _ _
  simp_rw [hlhs, hrhs]
  calc ∑ c : Fin dA, ∑ d : Fin dB, ∑ a : Fin dA, ∑ b : Fin dB,
        U i1 a * V j2 b * M (a, b) (c, d) * (star (U j1 c) * star (V i2 d))
      = ∑ c : Fin dA, ∑ d : Fin dB, ∑ b : Fin dB, ∑ a : Fin dA,
        U i1 a * V j2 b * M (a, b) (c, d) * (star (U j1 c) * star (V i2 d)) := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => Finset.sum_comm
    _ = ∑ c : Fin dA, ∑ b : Fin dB, ∑ d : Fin dB, ∑ a : Fin dA,
        U i1 a * V j2 b * M (a, b) (c, d) * (star (U j1 c) * star (V i2 d)) := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c : Fin dA, ∑ b : Fin dB, ∑ a : Fin dA, ∑ d : Fin dB,
        U i1 a * star (V i2 d) * M (a, b) (c, d) * (star (U j1 c) * V j2 b) := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => by ring

/-! ### Elementary properties of Hermitian and PSD matrices -/

lemma hermitian_re_dotProduct_eq {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) (v : ι → ℂ) :
    ((star v ⬝ᵥ (M *ᵥ v)).re : ℂ) = star v ⬝ᵥ (M *ᵥ v) := by
  have hstar : star (star v ⬝ᵥ (M *ᵥ v)) = star v ⬝ᵥ (M *ᵥ v) := by
    have h1 : star (star v ⬝ᵥ (M *ᵥ v)) = star (M *ᵥ v) ⬝ᵥ v := by
      simp [dotProduct, star_sum, star_mul', mul_comm]
    rw [h1, Matrix.star_mulVec, hM.eq, ← Matrix.dotProduct_mulVec]
  exact Complex.conj_eq_iff_re.mp hstar

lemma hermitian_trace_re {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    (M.trace.re : ℂ) = M.trace := by
  have hstar : star M.trace = M.trace := by
    rw [← Matrix.trace_conjTranspose, hM.eq]
  exact Complex.conj_eq_iff_re.mp hstar

lemma hermitian_mul_trace_re {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((A * B).trace.re : ℂ) = (A * B).trace := by
  have hstar : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
      Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_re.mp hstar

lemma psd_of_re_dotProduct_nonneg {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hH : M.IsHermitian) (h : ∀ x : ι → ℂ, 0 ≤ (star x ⬝ᵥ (M *ᵥ x)).re) :
    M.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
  rw [← hermitian_re_dotProduct_eq hH x]
  exact Complex.zero_le_real.mpr (h x)

lemma psd_re_dotProduct_nonneg {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.PosSemidef) (x : ι → ℂ) :
    0 ≤ (star x ⬝ᵥ (M *ᵥ x)).re :=
  hM.re_dotProduct_nonneg x

/-- If a positive semidefinite matrix has zero quadratic form at `a`, then `M *ᵥ a = 0`. -/
lemma psd_mulVec_eq_zero_of_dotProduct_eq_zero {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.PosSemidef) {a : ι → ℂ} (ha : (star a ⬝ᵥ (M *ᵥ a)).re = 0) :
    M *ᵥ a = 0 := by
  have hquad : ∀ u : ι → ℂ, star u ⬝ᵥ (M *ᵥ a) = 0 := by
    intro u
    have hre : ∀ w : ι → ℂ, (star w ⬝ᵥ (M *ᵥ a)).re = 0 := by
      intro w
      have hpoly : ∀ t : ℝ,
          0 ≤ 2 * t * (star w ⬝ᵥ (M *ᵥ a)).re + t ^ 2 * (star w ⬝ᵥ (M *ᵥ w)).re := by
        intro t
        have hpos := psd_re_dotProduct_nonneg hM (a + (t : ℂ) • w)
        have hexp :
            star (a + (t : ℂ) • w) ⬝ᵥ (M *ᵥ (a + (t : ℂ) • w)) =
              star a ⬝ᵥ (M *ᵥ a) + (t : ℂ) * (star a ⬝ᵥ (M *ᵥ w)) +
              (t : ℂ) * (star w ⬝ᵥ (M *ᵥ a)) +
              ((t ^ 2 : ℝ) : ℂ) * (star w ⬝ᵥ (M *ᵥ w)) := by
          simp only [star_add, star_smul, Complex.star_def, Complex.conj_ofReal,
            Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
            smul_dotProduct, dotProduct_smul, smul_eq_mul, Complex.ofReal_pow]
          ring
        have hsym : (star a ⬝ᵥ (M *ᵥ w)) = star (star w ⬝ᵥ (M *ᵥ a)) := by
          have h1 : star (star w ⬝ᵥ (M *ᵥ a)) = star (M *ᵥ a) ⬝ᵥ w := by
            simp [dotProduct, star_sum, star_mul', mul_comm]
          rw [h1, Matrix.star_mulVec, hM.1.eq, ← Matrix.dotProduct_mulVec]
        rw [hexp, hsym] at hpos
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.star_def, Complex.conj_re, ha, zero_mul, sub_zero, zero_add] at hpos
        linarith
      by_contra hne
      set b := (star w ⬝ᵥ (M *ᵥ a)).re
      set c := (star w ⬝ᵥ (M *ᵥ w)).re
      have hc : 0 ≤ c := psd_re_dotProduct_nonneg hM w
      have ht := hpoly (-b / (c + 1))
      have hdenom : 0 < c + 1 := by linarith
      have hcalc : 2 * (-b / (c + 1)) * b + (-b / (c + 1)) ^ 2 * c =
          -(b ^ 2 * (c + 2)) / (c + 1) ^ 2 := by
        field_simp
        ring
      rw [hcalc] at ht
      have hnum : 0 < b ^ 2 * (c + 2) := by
        have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hne
        nlinarith
      have hden2 : 0 < (c + 1) ^ 2 := sq_pos_of_pos hdenom
      have hneg : -(b ^ 2 * (c + 2)) / (c + 1) ^ 2 < 0 :=
        div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden2
      linarith
    apply Complex.ext
    · exact hre u
    · have him := hre (Complex.I • u)
      simp only [star_smul, Complex.star_def, Complex.conj_I, smul_dotProduct,
        smul_eq_mul, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg] at him
      simpa using him
  have hzero := hquad (M *ᵥ a)
  rw [star_dotProduct_self] at hzero
  have hnorm : vecNormSq (M *ᵥ a) = 0 := Complex.ofReal_eq_zero.mp hzero
  exact (vecNormSq_eq_zero_iff _).mp hnorm

/-- Spectral decomposition of a positive semidefinite matrix as a sum of weighted rank-one
projectors `M = ∑ i, λ_i • projVec (v_i)` with `0 ≤ λ_i` and orthonormal `v_i`. -/
lemma psd_spectral_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}
    (hM : M.PosSemidef) :
    M = ∑ i : ι, ((hM.1.eigenvalues i : ℝ) : ℂ) • projVec (⇑(hM.1.eigenvectorBasis i)) := by
  have hspec := hM.1.spectral_theorem
  ext a b
  conv_lhs => rw [hspec]
  simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.sum_apply, Matrix.smul_apply, projVec_apply, smul_eq_mul,
    Matrix.IsHermitian.eigenvectorUnitary_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Function.comp_apply,
    RCLike.ofReal_eq_complex_ofReal]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hstar : (star (hM.1.eigenvectorUnitary : Matrix ι ι ℂ)) k b =
      star ((hM.1.eigenvectorBasis k) b) := by
    simp [Matrix.star_apply, Matrix.IsHermitian.eigenvectorUnitary_apply]
  rw [hstar]
  ring

lemma psd_eigenvector_unit {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) (k : ι) :
    IsUnitVec (⇑(hM.eigenvectorBasis k)) := by
  have hnorm := hM.eigenvectorBasis.orthonormal.1 k
  have hsq : ‖hM.eigenvectorBasis k‖ ^ 2 = vecNormSq (⇑(hM.eigenvectorBasis k)) := by
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  rw [hnorm, one_pow] at hsq
  exact hsq.symm

lemma trace_mul_posSemidef_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  rw [psd_spectral_sum hB, Matrix.mul_sum, Matrix.trace_sum]
  simp only [Complex.re_sum]
  refine Finset.sum_nonneg fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_mul_projVec]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (hB.eigenvalues_nonneg k) (psd_re_dotProduct_nonneg hA _)

/-! ### Properties of the separable cone -/

lemma isSeparableCone_zero {dA dB : ℕ} : IsSeparableCone (0 : Op dA dB) :=
  ⟨0, Fin.elim0, Fin.elim0, by simp⟩

lemma isSeparableCone_projVec_kron {dA dB : ℕ} (x : Fin dA → ℂ) (y : Fin dB → ℂ) :
    IsSeparableCone (projVec (vecKron x y)) :=
  ⟨1, fun _ => x, fun _ => y, by simp⟩

lemma isSeparableCone_add {dA dB : ℕ} {A B : Op dA dB}
    (hA : IsSeparableCone A) (hB : IsSeparableCone B) :
    IsSeparableCone (A + B) := by
  rcases hA with ⟨k₁, x₁, y₁, rfl⟩
  rcases hB with ⟨k₂, x₂, y₂, rfl⟩
  refine ⟨k₁ + k₂, Fin.append x₁ x₂, Fin.append y₁ y₂, ?_⟩
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [Fin.append_left]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [Fin.append_right]

lemma isSeparableCone_smul {dA dB : ℕ} {c : ℝ} (hc : 0 ≤ c) {A : Op dA dB}
    (hA : IsSeparableCone A) :
    IsSeparableCone ((c : ℂ) • A) := by
  rcases hA with ⟨k, x, y, rfl⟩
  refine ⟨k, fun r => ((Real.sqrt c : ℝ) : ℂ) • x r, y, ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hvk : vecKron (((Real.sqrt c : ℝ) : ℂ) • x r) (y r) =
      ((Real.sqrt c : ℝ) : ℂ) • vecKron (x r) (y r) := by
    ext p; simp [vecKron_apply, mul_assoc]
  rw [hvk, projVec_smul, Complex.normSq_ofReal, Real.mul_self_sqrt hc]

lemma isSeparableCone_sum {dA dB : ℕ} {ι : Type*} (s : Finset ι) {f : ι → Op dA dB}
    (hf : ∀ i ∈ s, IsSeparableCone (f i)) :
    IsSeparableCone (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSeparableCone_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isSeparableCone_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isSeparableCone_posSemidef {dA dB : ℕ} {M : Op dA dB} (hM : IsSeparableCone M) :
    M.PosSemidef := by
  rcases hM with ⟨k, x, y, rfl⟩
  refine Finset.sum_induction (fun r => projVec (vecKron (x r) (y r)))
    (fun A => A.PosSemidef) (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero ?_
  intro r _
  exact projVec_posSemidef _

lemma isSeparableCone_isHermitian {dA dB : ℕ} {M : Op dA dB} (hM : IsSeparableCone M) :
    M.IsHermitian :=
  (isSeparableCone_posSemidef hM).isHermitian

lemma isSeparableCone_partialTranspose {dA dB : ℕ} {M : Op dA dB} (hM : IsSeparableCone M) :
    IsSeparableCone (partialTranspose M) := by
  rcases hM with ⟨k, x, y, rfl⟩
  rw [partialTranspose_sum]
  refine ⟨k, x, fun r => star (y r), ?_⟩
  refine Finset.sum_congr rfl fun r _ => ?_
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [partialTranspose_apply, projVec_apply, vecKron_apply, star_mul']
  ring

lemma isSeparableCone_partialTranspose_posSemidef {dA dB : ℕ} {M : Op dA dB}
    (hM : IsSeparableCone M) :
    (partialTranspose M).PosSemidef :=
  isSeparableCone_posSemidef (isSeparableCone_partialTranspose hM)

lemma isEntangled_of_partialTranspose_neg {dA dB : ℕ} {ρ : Op dA dB}
    (hρ : IsDensityOp ρ) (v : Bip dA dB → ℂ)
    (hneg : (star v ⬝ᵥ (partialTranspose ρ *ᵥ v)).re < 0) :
    IsEntangled ρ := by
  refine ⟨hρ, fun hsep => ?_⟩
  have hpos := psd_re_dotProduct_nonneg (isSeparableCone_partialTranspose_posSemidef hsep) v
  linarith

lemma isSeparableCone_conj_local {dA dB : ℕ} (A : Matrix (Fin dA) (Fin dA) ℂ)
    (B : Matrix (Fin dB) (Fin dB) ℂ) {M : Op dA dB} (hM : IsSeparableCone M) :
    IsSeparableCone (matKron A B * M * (matKron A B)ᴴ) := by
  rcases hM with ⟨k, x, y, rfl⟩
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine ⟨k, fun r => A *ᵥ x r, fun r => B *ᵥ y r, ?_⟩
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_projVec_mul_conjTranspose, matKron_mulVec_vecKron]

lemma isSeparableCone_one {dA dB : ℕ} : IsSeparableCone (1 : Op dA dB) := by
  have h : (1 : Op dA dB) = ∑ p : Bip dA dB,
      projVec (vecKron (Pi.single p.1 (1 : ℂ)) (Pi.single p.2 (1 : ℂ))) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [Matrix.one_apply, Matrix.sum_apply, projVec_apply, vecKron_apply,
      Pi.single_apply, Prod.mk.injEq]
    by_cases h1 : a = c <;> by_cases h2 : b = d
    · subst h1; subst h2
      rw [Finset.sum_eq_single (a, b)]
      · simp
      · intro p _ hp
        have : a ≠ p.1 ∨ b ≠ p.2 := by
          by_contra hcon; push Not at hcon; exact hp (Prod.ext hcon.1.symm hcon.2.symm)
        rcases this with h' | h' <;> simp [h']
      · simp
    · simp only [h1, h2, and_false, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases hb : b = p.2
      · have hd : d ≠ p.2 := fun h => h2 (hb.trans h.symm)
        simp [hb, hd]
      · simp [hb]
    · simp only [h1, false_and, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases ha : a = p.1
      · have hc : c ≠ p.1 := fun h => h1 (ha.trans h.symm)
        simp [ha, hc]
      · simp [ha]
    · simp only [h1, false_and, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases ha : a = p.1
      · have hc : c ≠ p.1 := fun h => h1 (ha.trans h.symm)
        simp [ha, hc]
      · simp [ha]
  rw [h]
  exact isSeparableCone_sum Finset.univ fun p _ => isSeparableCone_projVec_kron _ _

lemma sepConeSet_convex (dA dB : ℕ) : Convex ℝ (sepConeSet dA dB) := by
  intro X hX Y hY a b ha hb _
  change IsSeparableCone ((a : ℂ) • X.1 + (b : ℂ) • Y.1)
  exact isSeparableCone_add (isSeparableCone_smul ha hX) (isSeparableCone_smul hb hY)

lemma rankOne_separable_iff {dA dB : ℕ} {v : Bip dA dB → ℂ} (hv : IsUnitVec v) :
    IsSeparableCone (projVec v) ↔ ∃ x y, v = vecKron x y := by
  constructor
  · intro hsep
    rcases hsep with ⟨k, x, y, hsum⟩
    have hv_ne : v ≠ 0 := by
      intro h0; rw [h0] at hv; simp [IsUnitVec, vecNormSq] at hv
    have hprop : ∀ r : Fin k, ∃ c : ℂ, vecKron (x r) (y r) = c • v := by
      intro r
      let w := vecKron (x r) (y r)
      let c := star v ⬝ᵥ w
      refine ⟨c, ?_⟩
      let u := w - c • v
      have hu_orth : star v ⬝ᵥ u = 0 := by
        simp only [u, c, dotProduct_sub, dotProduct_smul, smul_eq_mul, star_dotProduct_self]
        rw [hv]
        simp
      have h0 : (star u ⬝ᵥ (projVec v *ᵥ u)).re = 0 := by
        rw [projVec_mulVec, hu_orth, zero_smul, dotProduct_zero, Complex.zero_re]
      rw [hsum] at h0
      have hsum_re : (star u ⬝ᵥ ((∑ j : Fin k, projVec (vecKron (x j) (y j))) *ᵥ u)).re =
          ∑ j : Fin k, (star u ⬝ᵥ (projVec (vecKron (x j) (y j)) *ᵥ u)).re := by
        simp [Matrix.sum_mulVec, dotProduct_sum]
      rw [hsum_re] at h0
      have hr0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
        psd_re_dotProduct_nonneg (projVec_posSemidef _) u)).mp h0 r (Finset.mem_univ r)
      have hwu : star u ⬝ᵥ (projVec w *ᵥ u) = ((‖star w ⬝ᵥ u‖ ^ 2 : ℝ) : ℂ) := by
        rw [projVec_mulVec, dotProduct_smul, smul_eq_mul]
        have h1 : star u ⬝ᵥ w = star (star w ⬝ᵥ u) := by
          simp [dotProduct, star_sum, star_mul', mul_comm]
        rw [h1, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hwu_re : (star u ⬝ᵥ (projVec w *ᵥ u)).re = ‖star w ⬝ᵥ u‖ ^ 2 := by
        rw [hwu, Complex.ofReal_re]
      rw [hwu_re] at hr0
      have hwu0 : star w ⬝ᵥ u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hr0)
      have huu : star u ⬝ᵥ u = 0 := by
        have : star u ⬝ᵥ u = star w ⬝ᵥ u - star c * (star v ⬝ᵥ u) := by
          simp only [u, star_sub, star_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul]
        rw [this, hwu0, hu_orth, mul_zero, sub_zero]
      rw [star_dotProduct_self] at huu
      have hu0 : u = 0 := (vecNormSq_eq_zero_iff u).mp (Complex.ofReal_eq_zero.mp huu)
      exact sub_eq_zero.mp hu0
    have hex : ∃ r : Fin k, vecKron (x r) (y r) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hz : projVec v = 0 := by
        rw [hsum]
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [hall r]
        ext i j; simp [projVec_apply]
      have ht := congr_arg Matrix.trace hz
      rw [projVec_trace, hv, Matrix.trace_zero] at ht
      norm_num at ht
    rcases hex with ⟨r, hr⟩
    rcases hprop r with ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      rintro rfl; simp at hc; exact hr hc
    refine ⟨c⁻¹ • x r, y r, ?_⟩
    have : vecKron (c⁻¹ • x r) (y r) = c⁻¹ • vecKron (x r) (y r) := by
      ext p; simp [vecKron_apply, mul_assoc]
    rw [this, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  · rintro ⟨x, y, rfl⟩
    exact isSeparableCone_projVec_kron x y

/-! ### Explicit interiority of `I_D` in the separable cone -/

section Interiority

/-- Indexing the explicit Hermitian spanning list of `4n - 3` (actually `n + 4 * n^2`)
rank-one projectors on `ℂ^n`. -/
inductive SpanIdx (n : ℕ)
  | diag (i : Fin n)
  | plus (i j : Fin n)
  | minus (i j : Fin n)
  | iplus (i j : Fin n)
  | iminus (i j : Fin n)
  deriving DecidableEq

def spanIdxEquiv (n : ℕ) :
    (Fin n ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n)) ≃ SpanIdx n where
  toFun := fun
    | .inl i => .diag i
    | .inr (.inl p) => .plus p.1 p.2
    | .inr (.inr (.inl p)) => .minus p.1 p.2
    | .inr (.inr (.inr (.inl p))) => .iplus p.1 p.2
    | .inr (.inr (.inr (.inr p))) => .iminus p.1 p.2
  invFun := fun
    | .diag i => .inl i
    | .plus i j => .inr (.inl (i, j))
    | .minus i j => .inr (.inr (.inl (i, j)))
    | .iplus i j => .inr (.inr (.inr (.inl (i, j))))
    | .iminus i j => .inr (.inr (.inr (.inr (i, j))))
  left_inv := by rintro (i | p | p | p | p) <;> rfl
  right_inv := by rintro (i | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩) <;> rfl

private instance (n : ℕ) : Fintype (SpanIdx n) :=
  Fintype.ofEquiv _ (spanIdxEquiv n)

private lemma sum_spanIdx {n : ℕ} (f : SpanIdx n → ℂ) :
    ∑ α : SpanIdx n, f α =
      (∑ i : Fin n, f (.diag i)) +
      (∑ i : Fin n, ∑ j : Fin n, f (.plus i j)) +
      (∑ i : Fin n, ∑ j : Fin n, f (.minus i j)) +
      (∑ i : Fin n, ∑ j : Fin n, f (.iplus i j)) +
      (∑ i : Fin n, ∑ j : Fin n, f (.iminus i j)) := by
  rw [← Equiv.sum_comp (spanIdxEquiv n) f]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, spanIdxEquiv, Equiv.coe_fn_mk]
  ring

def eVec {n : ℕ} (i : Fin n) : Fin n → ℂ :=
  Pi.single (M := fun _ => ℂ) i 1

def spanVec {n : ℕ} : SpanIdx n → (Fin n → ℂ)
  | .diag i => eVec i
  | .plus i j => if i ≠ j then eVec i + eVec j else 0
  | .minus i j => if i ≠ j then eVec i - eVec j else 0
  | .iplus i j => if i ≠ j then eVec i + Complex.I • eVec j else 0
  | .iminus i j => if i ≠ j then eVec i - Complex.I • eVec j else 0

private lemma spanVec_plus {n : ℕ} (i j : Fin n) :
    spanVec (.plus i j) = if i ≠ j then eVec i + eVec j else 0 := rfl
private lemma spanVec_minus {n : ℕ} (i j : Fin n) :
    spanVec (.minus i j) = if i ≠ j then eVec i - eVec j else 0 := rfl
private lemma spanVec_iplus {n : ℕ} (i j : Fin n) :
    spanVec (.iplus i j) = if i ≠ j then eVec i + Complex.I • eVec j else 0 := rfl
private lemma spanVec_iminus {n : ℕ} (i j : Fin n) :
    spanVec (.iminus i j) = if i ≠ j then eVec i - Complex.I • eVec j else 0 := rfl

private lemma sum_spanVec_proj {n : ℕ} :
    ∑ α : SpanIdx n, projVec (spanVec α) = (((8 * n - 7 : ℤ) : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext a b
  rw [Matrix.sum_apply, sum_spanIdx]
  have hpair_real : ∀ i j : Fin n,
      projVec (spanVec (.plus i j)) a b + projVec (spanVec (.minus i j)) a b =
        if i ≠ j then 2 * (eVec i a * star (eVec i b) + eVec j a * star (eVec j b)) else 0 := by
    intro i j
    by_cases hij : i ≠ j
    · simp only [projVec_apply, spanVec_plus, spanVec_minus, ite_eq_left hij,
        Pi.add_apply, Pi.sub_apply, star_add, star_sub]
      ring
    · simp [hij, spanVec, projVec_apply]
  have hpair_imag : ∀ i j : Fin n,
      projVec (spanVec (.iplus i j)) a b + projVec (spanVec (.iminus i j)) a b =
        if i ≠ j then 2 * (eVec i a * star (eVec i b) + eVec j a * star (eVec j b)) else 0 := by
    intro i j
    by_cases hij : i ≠ j
    · simp only [projVec_apply, spanVec_iplus, spanVec_iminus, ite_eq_left hij,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, star_add, star_sub, star_mul',
        Complex.star_def, Complex.conj_I]
      ring_nf
      simp only [Complex.I_sq]
      ring
    · simp [hij, spanVec, projVec_apply]
  have hcombine :
      (∑ i : Fin n, ∑ j : Fin n, projVec (spanVec (.plus i j)) a b) +
      (∑ i : Fin n, ∑ j : Fin n, projVec (spanVec (.minus i j)) a b) =
        ∑ i : Fin n, ∑ j : Fin n,
          (if i ≠ j then 2 * (eVec i a * star (eVec i b) + eVec j a * star (eVec j b)) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => hpair_real i j
  have hcombine2 :
      (∑ i : Fin n, ∑ j : Fin n, projVec (spanVec (.iplus i j)) a b) +
      (∑ i : Fin n, ∑ j : Fin n, projVec (spanVec (.iminus i j)) a b) =
        ∑ i : Fin n, ∑ j : Fin n,
          (if i ≠ j then 2 * (eVec i a * star (eVec i b) + eVec j a * star (eVec j b)) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => hpair_imag i j
  have hdiag : ∑ i : Fin n, projVec (spanVec (.diag i)) a b =
      (1 : Matrix (Fin n) (Fin n) ℂ) a b := by
    simp only [spanVec, eVec, projVec_apply, Pi.single_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_single a]
      · simp
      · intro i _ hi; simp [Ne.symm hi]
      · simp
    · simp only [hab, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases ha : a = i
      · subst ha; simp [Ne.symm hab]
      · simp [ha]
  have hdouble :
      ∑ i : Fin n, ∑ j : Fin n,
        (if i ≠ j then 2 * (eVec i a * star (eVec i b) + eVec j a * star (eVec j b)) else 0) =
      4 * ((n : ℂ) - 1) * (1 : Matrix (Fin n) (Fin n) ℂ) a b := by
    have hn_pos : 0 < n := Fin.pos a
    by_cases hab : a = b
    · subst hab
      have hterm : ∀ i j : Fin n,
          (if i ≠ j then 2 * (eVec i a * star (eVec i a) + eVec j a * star (eVec j a)) else 0) =
          (if i = a ∧ j ≠ a then (2 : ℂ) else 0) + (if j = a ∧ i ≠ a then (2 : ℂ) else 0) := by
        intro i j
        by_cases hi : i = a <;> by_cases hj : j = a
        · subst hi; subst hj; simp
        · subst hi; simp [eVec, hj, Ne.symm hj]
        · subst hj; simp [eVec, hi, Ne.symm hi]
        · simp [eVec, hi, hj, Ne.symm hi, Ne.symm hj]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hs1 : (∑ i : Fin n, ∑ j : Fin n, if i = a ∧ j ≠ a then (2 : ℂ) else 0) =
          2 * ((n : ℂ) - 1) := by
        rw [Finset.sum_eq_single a]
        · simp only [true_and, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.filter (fun j : Fin n => j ≠ a) Finset.univ).card = n - 1 := by
            have h1 : Finset.filter (fun j : Fin n => j ≠ a) Finset.univ =
                Finset.univ.erase a := by ext j; simp
            rw [h1, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
          rw [hcard, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          ring
        · intro i _ hi; simp [hi]
        · simp
      have hs2 : (∑ i : Fin n, ∑ j : Fin n, if j = a ∧ i ≠ a then (2 : ℂ) else 0) =
          2 * ((n : ℂ) - 1) := by
        rw [Finset.sum_comm]
        exact hs1
      rw [hs1, hs2]
      simp only [Matrix.one_apply_eq, mul_one]
      ring
    · simp only [Matrix.one_apply_ne hab, mul_zero]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hij
      · have hi : eVec i a * star (eVec i b) = 0 := by
          simp only [eVec, Pi.single_apply]
          by_cases ha : a = i
          · subst ha; simp [Ne.symm hab]
          · simp [ha]
        have hj : eVec j a * star (eVec j b) = 0 := by
          simp only [eVec, Pi.single_apply]
          by_cases ha : a = j
          · subst ha; simp [Ne.symm hab]
          · simp [ha]
        rw [hi, hj]; ring
      · rfl
  have htot :
      (∑ i : Fin n, projVec (spanVec (.diag i)) a b) +
      (∑ i : Fin n, ∑ j : Fin n, projVec (spanVec (.plus i j)) a b) +
      (∑ i : Fin n, ∑ j : Fin n, projVec (spanVec (.minus i j)) a b) +
      (∑ i : Fin n, ∑ j : Fin n, projVec (spanVec (.iplus i j)) a b) +
      (∑ i : Fin n, ∑ j : Fin n, projVec (spanVec (.iminus i j)) a b) =
      (∑ i : Fin n, projVec (spanVec (.diag i)) a b) +
      ((∑ i : Fin n, ∑ j : Fin n, projVec (spanVec (.plus i j)) a b) +
       (∑ i : Fin n, ∑ j : Fin n, projVec (spanVec (.minus i j)) a b)) +
      ((∑ i : Fin n, ∑ j : Fin n, projVec (spanVec (.iplus i j)) a b) +
       (∑ i : Fin n, ∑ j : Fin n, projVec (spanVec (.iminus i j)) a b)) := by ring
  rw [htot, hdiag, hcombine, hcombine2, hdouble]
  simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
    Int.cast_natCast]
  ring

/-- Explicit linear decomposition of any matrix unit `E_{a, b}` in the spanning projectors. -/
noncomputable def spanCoeff {n : ℕ} (a b : Fin n) : SpanIdx n → ℂ
  | .diag i => if a = b ∧ i = a then 1 else 0
  | .plus i j => if a ≠ b ∧ i = a ∧ j = b then (1 : ℂ) / 4 else 0
  | .minus i j => if a ≠ b ∧ i = a ∧ j = b then -(1 : ℂ) / 4 else 0
  | .iplus i j => if a ≠ b ∧ i = a ∧ j = b then Complex.I / 4 else 0
  | .iminus i j => if a ≠ b ∧ i = a ∧ j = b then -Complex.I / 4 else 0

private lemma stdBasis_eq_sum_spanVec {n : ℕ} (a b : Fin n) :
    Matrix.single a b (1 : ℂ) = ∑ α : SpanIdx n, spanCoeff a b α • projVec (spanVec α) := by
  ext p q
  rw [Matrix.sum_apply, sum_spanIdx]
  by_cases hab : a = b
  · subst hab
    simp only [spanCoeff, ne_eq, not_true_eq_false, false_and, ↓reduceIte, Matrix.smul_apply,
      smul_eq_mul, zero_mul, Finset.sum_const_zero, add_zero, true_and]
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte, one_mul, spanVec, eVec, projVec_apply, Pi.single_apply,
        Matrix.single_apply]
      by_cases hp : p = a <;> by_cases hq : q = a
      · subst hp; subst hq; simp
      · subst hp; simp [hq, Ne.symm hq]
      · subst hq; simp [hp, Ne.symm hp]
      · simp [hp, hq, Ne.symm hp, Ne.symm hq]
    · intro i _ hi; simp [hi]
    · simp
  · have hdiag0 : ∑ i : Fin n, (spanCoeff a b (.diag i) • projVec (spanVec (.diag i))) p q = 0 := by
      simp [spanCoeff, hab]
    rw [hdiag0, zero_add]
    have hkill : ∀ (f : Fin n → Fin n → ℂ) (c : ℂ),
        (∑ i : Fin n, ∑ j : Fin n, (if a ≠ b ∧ i = a ∧ j = b then c else 0) * f i j) =
        c * f a b := by
      intro f c
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp [hab]
        · intro j _ hj; simp [hj]
        · simp
      · intro i _ hi; simp [hi]
      · simp
    simp only [Matrix.smul_apply, smul_eq_mul, spanCoeff]
    rw [hkill _ ((1 : ℂ) / 4), hkill _ (-(1 : ℂ) / 4), hkill _ (Complex.I / 4),
      hkill _ (-Complex.I / 4)]
    have hab' : a ≠ b := hab
    have hcalc :
        (1 / 4 : ℂ) * projVec (spanVec (.plus a b)) p q +
        (-(1 / 4 : ℂ)) * projVec (spanVec (.minus a b)) p q +
        (Complex.I / 4) * projVec (spanVec (.iplus a b)) p q +
        (-Complex.I / 4) * projVec (spanVec (.iminus a b)) p q =
        eVec a p * star (eVec b q) := by
      simp only [projVec_apply, spanVec_plus, spanVec_minus, spanVec_iplus, spanVec_iminus,
        ite_eq_left hab', Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        star_add, star_sub, star_mul', Complex.star_def, Complex.conj_I]
      ring_nf
      simp only [Complex.I_sq]
      ring
    have hsingle : Matrix.single a b (1 : ℂ) p q =
        eVec a p * star (eVec b q) := by
      simp only [eVec, Matrix.single_apply, Pi.single_apply]
      by_cases hpa : p = a <;> by_cases hqb : q = b
      · subst hpa; subst hqb; simp
      · subst hpa; simp [hqb, Ne.symm hqb]
      · subst hqb; simp [hpa, Ne.symm hpa]
      · simp [hpa, hqb, Ne.symm hpa, Ne.symm hqb]
    rw [hsingle, ← hcalc]
    ring

/-- Explicit real-linear continuous coefficient `c_{α, β}(H)` expanding any Hermitian bipartite
operator `H` as `∑ α β, c_{α, β}(H) • projVec (vecKron (spanVec α) (spanVec β))`. -/
noncomputable def bipSpanCoeff {dA dB : ℕ} (α : SpanIdx dA) (β : SpanIdx dB) (H : Op dA dB) : ℝ :=
  (∑ a : Fin dA, ∑ b : Fin dB, ∑ c : Fin dA, ∑ d : Fin dB,
    H (a, b) (c, d) * spanCoeff a c α * spanCoeff b d β).re

private lemma bipSpanCoeff_continuous {dA dB : ℕ} (α : SpanIdx dA) (β : SpanIdx dB) :
    Continuous (bipSpanCoeff α β : Op dA dB → ℝ) := by
  unfold bipSpanCoeff
  refine Complex.continuous_re.comp ?_
  refine continuous_finsetSum _ fun a _ =>
    continuous_finsetSum _ fun b _ =>
      continuous_finsetSum _ fun c _ =>
        continuous_finsetSum _ fun d _ => ?_
  have hcoord : Continuous (fun H : Op dA dB => H (a, b) (c, d)) :=
    (continuous_apply (c, d)).comp (continuous_apply (a, b))
  exact (hcoord.mul continuous_const).mul continuous_const

private lemma bipSpanCoeff_zero {dA dB : ℕ} (α : SpanIdx dA) (β : SpanIdx dB) :
    bipSpanCoeff α β 0 = 0 := by
  simp [bipSpanCoeff]

private lemma hermitian_eq_sum_bipSpanCoeff {dA dB : ℕ} {H : Op dA dB} (hH : H.IsHermitian) :
    H = ∑ α : SpanIdx dA, ∑ β : SpanIdx dB,
      ((bipSpanCoeff α β H : ℝ) : ℂ) • projVec (vecKron (spanVec α) (spanVec β)) := by
  have hC : H = ∑ α : SpanIdx dA, ∑ β : SpanIdx dB,
      (∑ a : Fin dA, ∑ b : Fin dB, ∑ c : Fin dA, ∑ d : Fin dB,
        H (a, b) (c, d) * spanCoeff a c α * spanCoeff b d β) •
      projVec (vecKron (spanVec α) (spanVec β)) := by
    have hbasis : H = ∑ a : Fin dA, ∑ b : Fin dB, ∑ c : Fin dA, ∑ d : Fin dB,
        H (a, b) (c, d) • matKron (Matrix.single a c (1 : ℂ)) (Matrix.single b d (1 : ℂ)) := by
      ext ⟨p, q⟩ ⟨r, s⟩
      simp only [Matrix.sum_apply, Matrix.smul_apply, matKron_apply, Matrix.single_apply,
        smul_eq_mul]
      rw [Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single q]
        · rw [Finset.sum_eq_single r]
          · rw [Finset.sum_eq_single s]
            · simp
            · intro d _ hd; simp [hd]
            · simp
          · intro c _ hc; simp [hc]
          · simp
        · intro b _ hb; simp [hb]
        · simp
      · intro a _ ha; simp [ha]
      · simp
    conv_lhs => rw [hbasis]
    have hkron : ∀ (a c : Fin dA) (b d : Fin dB),
        matKron (Matrix.single a c (1 : ℂ)) (Matrix.single b d (1 : ℂ)) =
          ∑ α : SpanIdx dA, ∑ β : SpanIdx dB,
            (spanCoeff a c α * spanCoeff b d β) •
            projVec (vecKron (spanVec α) (spanVec β)) := by
      intro a c b d
      rw [stdBasis_eq_sum_spanVec a c, stdBasis_eq_sum_spanVec b d]
      ext ⟨p, q⟩ ⟨r, s⟩
      simp only [matKron_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        projVec_vecKron]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      ring
    simp_rw [hkron, Finset.smul_sum, smul_smul]
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    simp_rw [Finset.sum_mul, mul_assoc]
    have hswap : ∀ (f : Fin dA → Fin dB → Fin dA → Fin dB → SpanIdx dA → SpanIdx dB → ℂ),
        ∑ a, ∑ b, ∑ c, ∑ d, ∑ α, ∑ β, f a b c d α β =
        ∑ α, ∑ β, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d α β := by
      intro f
      calc ∑ a, ∑ b, ∑ c, ∑ d, ∑ α, ∑ β, f a b c d α β
          = ∑ a, ∑ b, ∑ c, ∑ α, ∑ d, ∑ β, f a b c d α β := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a, ∑ b, ∑ α, ∑ c, ∑ d, ∑ β, f a b c d α β := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a, ∑ α, ∑ b, ∑ c, ∑ d, ∑ β, f a b c d α β := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ α, ∑ a, ∑ b, ∑ c, ∑ d, ∑ β, f a b c d α β := Finset.sum_comm
        _ = ∑ α, ∑ a, ∑ b, ∑ c, ∑ β, ∑ d, f a b c d α β := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ α, ∑ a, ∑ b, ∑ β, ∑ c, ∑ d, f a b c d α β := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ α, ∑ a, ∑ β, ∑ b, ∑ c, ∑ d, f a b c d α β := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ α, ∑ β, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d α β := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    exact hswap _
  have havg : H = (2 : ℂ)⁻¹ • (H + Hᴴ) := by
    rw [hH.eq]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  conv_lhs => rw [havg]
  conv_lhs => arg 2; rw [hC]
  rw [Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    (projVec_isHermitian _).eq]
  rw [← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [← add_smul, smul_smul]
  congr 1
  simp only [bipSpanCoeff, Complex.star_def, Complex.add_conj]
  push_cast
  ring

/-- The identity `I_D` lies in the interior of the separable cone inside `HermOp dA dB`
whenever `1 ≤ dA` and `1 ≤ dB`. -/
theorem one_mem_interior_sepConeSet {dA dB : ℕ} (hA : 1 ≤ dA) (hB : 1 ≤ dB) :
    (⟨1, Matrix.isHermitian_one⟩ : HermOp dA dB) ∈ interior (sepConeSet dA dB) := by
  let cA : ℝ := (8 * dA - 7 : ℤ)
  let cB : ℝ := (8 * dB - 7 : ℤ)
  have hcA : 0 < cA := by
    change (0 : ℝ) < ((8 * dA - 7 : ℤ) : ℝ)
    exact_mod_cast (by omega : (0 : ℤ) < 8 * dA - 7)
  have hcB : 0 < cB := by
    change (0 : ℝ) < ((8 * dB - 7 : ℤ) : ℝ)
    exact_mod_cast (by omega : (0 : ℤ) < 8 * dB - 7)
  have hc : 0 < cA * cB := mul_pos hcA hcB
  have hsum1 : ∑ α : SpanIdx dA, ∑ β : SpanIdx dB,
      projVec (vecKron (spanVec α) (spanVec β)) = ((cA * cB : ℝ) : ℂ) • (1 : Op dA dB) := by
    have hk : ∀ (α : SpanIdx dA) (β : SpanIdx dB),
        projVec (vecKron (spanVec α) (spanVec β)) =
          matKron (projVec (spanVec α)) (projVec (spanVec β)) :=
      fun α β => projVec_vecKron _ _
    simp_rw [hk]
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [Matrix.sum_apply, matKron_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.sum_mul_sum]
    have h1 := congr_fun (congr_fun (@sum_spanVec_proj dA) a) c
    have h2 := congr_fun (congr_fun (@sum_spanVec_proj dB) b) d
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2
    rw [h1, h2]
    have h11 : (1 : Matrix (Fin dA) (Fin dA) ℂ) a c * (1 : Matrix (Fin dB) (Fin dB) ℂ) b d =
        (1 : Op dA dB) (a, b) (c, d) := by
      simp only [Matrix.one_apply, Prod.mk.injEq]
      by_cases h1 : a = c <;> by_cases h2 : b = d <;> simp [h1, h2]
    rw [← h11]
    simp only [cA, cB, Complex.ofReal_mul, Complex.ofReal_intCast]
    ring
  let U : Set (HermOp dA dB) :=
    ⋂ (α : SpanIdx dA) (β : SpanIdx dB),
      { X : HermOp dA dB | -(cA * cB)⁻¹ < bipSpanCoeff α β (X.1 - 1) }
  have hU_open : IsOpen U := by
    refine isOpen_iInter_of_finite fun α => isOpen_iInter_of_finite fun β => ?_
    have hcont : Continuous (fun X : HermOp dA dB => bipSpanCoeff α β (X.1 - 1)) :=
      (bipSpanCoeff_continuous α β).comp (continuous_subtypeVal.sub continuous_const)
    exact isOpen_lt continuous_const hcont
  have h1_mem : (⟨1, Matrix.isHermitian_one⟩ : HermOp dA dB) ∈ U := by
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq, sub_self, bipSpanCoeff_zero]
    intro _ _
    exact neg_lt_zero.mpr (inv_pos.mpr hc)
  have hU_sub : U ⊆ sepConeSet dA dB := by
    intro X hX
    have hcoeff : ∀ α β, 0 ≤ 1 + (cA * cB) * bipSpanCoeff α β (X.1 - 1) := by
      intro α β
      have hlt : -(cA * cB)⁻¹ < bipSpanCoeff α β (X.1 - 1) := by
        simpa [U] using (Set.mem_iInter.mp (Set.mem_iInter.mp hX α) β)
      have hmul := mul_lt_mul_of_pos_left hlt hc
      rw [mul_neg, mul_inv_cancel₀ (ne_of_gt hc)] at hmul
      linarith
    have hH : (X.1 - 1).IsHermitian := X.2.sub Matrix.isHermitian_one
    have hdecomp : ((cA * cB : ℝ) : ℂ) • X.1 =
        ∑ α : SpanIdx dA, ∑ β : SpanIdx dB,
          (((1 + (cA * cB) * bipSpanCoeff α β (X.1 - 1) : ℝ) : ℂ)) •
            projVec (vecKron (spanVec α) (spanVec β)) := by
      have hXeq : ((cA * cB : ℝ) : ℂ) • X.1 =
          ((cA * cB : ℝ) : ℂ) • (1 : Op dA dB) +
          ((cA * cB : ℝ) : ℂ) • (X.1 - 1) := by
        rw [← smul_add, add_sub_cancel]
      rw [hXeq, ← hsum1]
      conv_lhs => arg 2; arg 2; rw [hermitian_eq_sum_bipSpanCoeff hH]
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [smul_smul]
      conv_lhs => arg 1; rw [← one_smul ℂ (projVec (vecKron (spanVec α) (spanVec β)))]
      rw [← add_smul]
      simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul]
    have hsep_scaled : IsSeparableCone (((cA * cB : ℝ) : ℂ) • X.1) := by
      rw [hdecomp]
      refine isSeparableCone_sum Finset.univ fun α _ =>
        isSeparableCone_sum Finset.univ fun β _ =>
          isSeparableCone_smul (hcoeff α β) (isSeparableCone_projVec_kron _ _)
    have hsep : IsSeparableCone X.1 := by
      have hinv := isSeparableCone_smul (inv_nonneg.mpr (le_of_lt hc)) hsep_scaled
      rwa [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hc),
        Complex.ofReal_one, one_smul] at hinv
    exact hsep
  exact mem_interior.mpr ⟨U, hU_sub, hU_open, h1_mem⟩

end Interiority

/-! ### Equivalence of trace-one slice interior and cone interior, and convex blending -/

lemma maxMixed_isHermitian (dA dB : ℕ) : (maxMixed dA dB).IsHermitian := by
  change (maxMixed dA dB)ᴴ = maxMixed dA dB
  simp [maxMixed, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]

lemma maxMixed_trace {dA dB : ℕ} (hA : 1 ≤ dA) (hB : 1 ≤ dB) :
    (maxMixed dA dB).trace = 1 := by
  have hD : (dA * dB : ℕ) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hDc : ((dA * dB : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD
  simp only [maxMixed, Matrix.trace_smul, Matrix.trace_one, Fintype.card_prod,
    Fintype.card_fin, smul_eq_mul, inv_mul_cancel₀ hDc]

lemma maxMixed_posSemidef (dA dB : ℕ) : (maxMixed dA dB).PosSemidef := by
  unfold maxMixed
  have hnn : (0 : ℝ) ≤ ((dA * dB : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hcoe : (((dA * dB : ℕ) : ℂ)⁻¹) = ((((dA * dB : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by simp
  rw [hcoe]
  exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hnn)

lemma maxMixed_isDensityOp {dA dB : ℕ} (hA : 1 ≤ dA) (hB : 1 ≤ dB) :
    IsDensityOp (maxMixed dA dB) :=
  ⟨maxMixed_posSemidef dA dB, maxMixed_trace hA hB⟩

/-- A trace-one Hermitian operator lies in the interior of `sepStatesSet` (in the affine slice
`TraceOneHerm`) if and only if it lies in the interior of `sepConeSet` (in `HermOp`). -/
theorem mem_interior_sepStates_iff_mem_interior_sepCone {dA dB : ℕ} (X : TraceOneHerm dA dB) :
    X ∈ interior (sepStatesSet dA dB) ↔ X.1 ∈ interior (sepConeSet dA dB) := by
  constructor
  · intro hX
    rw [mem_interior] at hX
    rcases hX with ⟨U, hUsub, hUopen, hXU⟩
    rw [isOpen_induced_iff] at hUopen
    rcases hUopen with ⟨V, hVopen, rfl⟩
    let trRe : HermOp dA dB → ℝ := fun Y => Y.1.trace.re
    have htrRe_cont : Continuous trRe := by
      refine Complex.continuous_re.comp ?_
      change Continuous (fun Y : HermOp dA dB => ∑ p : Bip dA dB, Y.1 p p)
      exact continuous_finsetSum _ fun p _ =>
        ((continuous_apply p).comp ((continuous_apply p).comp continuous_subtypeVal))
    let normMap : HermOp dA dB → HermOp dA dB := fun Y => (trRe Y)⁻¹ • Y
    have htrX : trRe X.1 = 1 := by simp [trRe, X.2]
    let W : Set (HermOp dA dB) := { Y | 0 < trRe Y } ∩ normMap ⁻¹' V
    have hW_open : IsOpen W := by
      have h1 : IsOpen { Y : HermOp dA dB | 0 < trRe Y } := isOpen_lt continuous_const htrRe_cont
      have hcont_on : ContinuousOn normMap { Y : HermOp dA dB | 0 < trRe Y } :=
        ((htrRe_cont.continuousOn).inv₀ fun Y hY => ne_of_gt hY).smul continuousOn_id
      exact hcont_on.isOpen_inter_preimage h1 hVopen
    have hXW : X.1 ∈ W := by
      refine ⟨?_, ?_⟩
      · change 0 < trRe X.1
        rw [htrX]; exact zero_lt_one
      · change (trRe X.1)⁻¹ • X.1 ∈ V
        rw [htrX, inv_one, one_smul]
        exact hXU
    have hW_sub : W ⊆ sepConeSet dA dB := by
      intro Y ⟨hpos, hYV⟩
      have htrY : (trRe Y : ℂ) = Y.1.trace := hermitian_trace_re Y.2
      have hnorm_tr : (normMap Y).1.trace = 1 := by
        change (((trRe Y)⁻¹ : ℝ) • Y.1).trace = 1
        rw [real_smul_op, Matrix.trace_smul, ← htrY, smul_eq_mul,
          ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hpos), Complex.ofReal_one]
      have hmem : (⟨normMap Y, hnorm_tr⟩ : TraceOneHerm dA dB) ∈ sepStatesSet dA dB :=
        hUsub hYV
      have hscaled := isSeparableCone_smul (le_of_lt hpos) hmem
      have heq : ((trRe Y : ℝ) : ℂ) • (normMap Y).1 = Y.1 := by
        change ((trRe Y : ℝ) : ℂ) • (((trRe Y)⁻¹ : ℝ) • Y.1) = Y.1
        rw [real_smul_op, smul_smul, ← Complex.ofReal_mul,
          mul_inv_cancel₀ (ne_of_gt hpos), Complex.ofReal_one, one_smul]
      rw [heq] at hscaled
      exact hscaled
    exact mem_interior.mpr ⟨W, hW_sub, hW_open, hXW⟩
  · intro hX
    rw [mem_interior] at hX
    rcases hX with ⟨V, hVsub, hVopen, hXV⟩
    refine mem_interior.mpr ⟨Subtype.val ⁻¹' V, fun Y hY => hVsub hY,
      hVopen.preimage continuous_subtypeVal, hXV⟩

theorem maxMixed_isInteriorSeparable {dA dB : ℕ} (hA : 1 ≤ dA) (hB : 1 ≤ dB) :
    IsInteriorSeparable (maxMixed dA dB) := by
  refine ⟨maxMixed_isHermitian dA dB, maxMixed_trace hA hB, ?_⟩
  rw [mem_interior_sepStates_iff_mem_interior_sepCone]
  have hD : (0 : ℝ) < (dA * dB : ℕ) := by
    exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have h1 := one_mem_interior_sepConeSet hA hB
  rw [mem_interior] at h1 ⊢
  rcases h1 with ⟨U, hUsub, hUopen, h1U⟩
  let c : ℝ := ((dA * dB : ℕ) : ℝ)
  have hc0 : c ≠ 0 := ne_of_gt hD
  refine ⟨(fun X : HermOp dA dB => c • X) ⁻¹' U, ?_,
    hUopen.preimage (continuous_const_smul c), ?_⟩
  · intro X hX
    have hsep : IsSeparableCone (c • X.1) := hUsub hX
    have hinv := isSeparableCone_smul (inv_nonneg.mpr (le_of_lt hD)) hsep
    have heq : ((c⁻¹ : ℝ) : ℂ) • (c • X.1) = X.1 := by
      rw [real_smul_op, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hc0,
        Complex.ofReal_one, one_smul]
    rwa [heq] at hinv
  · change c • (⟨maxMixed dA dB, maxMixed_isHermitian dA dB⟩ : HermOp dA dB) ∈ U
    have heq : c • (⟨maxMixed dA dB, maxMixed_isHermitian dA dB⟩ : HermOp dA dB) =
        ⟨1, Matrix.isHermitian_one⟩ := by
      apply Subtype.ext
      change (c : ℝ) • maxMixed dA dB = 1
      unfold maxMixed
      rw [real_smul_op, smul_smul]
      have hcc : ((c : ℝ) : ℂ) * (((dA * dB : ℕ) : ℂ)⁻¹) = 1 := by
        have hne : ((dA * dB : ℕ) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
        simpa [c] using mul_inv_cancel₀ hne
      rw [hcc, one_smul]
    rwa [heq]

/-- Mixing a point of the separable cone with a strictly positive weight of an interior point
of the separable cone lands in the interior of the separable cone. -/
theorem blend_interior_sepCone {dA dB : ℕ} {X Y : HermOp dA dB}
    (hX : X ∈ sepConeSet dA dB) (hY : Y ∈ interior (sepConeSet dA dB))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    p • X + (1 - p) • Y ∈ interior (sepConeSet dA dB) :=
  (sepConeSet_convex dA dB).combo_self_interior_mem_interior hX hY hp0 (by linarith) (by ring)

/-- Mixing a separable state with a strictly positive weight of an interior separable state
produces an interior separable state. -/
theorem blend_interior_sepStates {dA dB : ℕ} {ρ σ : Op dA dB}
    (hρ : IsSeparable ρ) (hσ : IsInteriorSeparable σ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    IsInteriorSeparable ((p : ℂ) • ρ + ((1 - p : ℝ) : ℂ) • σ) := by
  rcases hσ with ⟨hσH, hσT, hσInt⟩
  have hρH : ρ.IsHermitian := hρ.1.1.isHermitian
  have hH : ((p : ℂ) • ρ + ((1 - p : ℝ) : ℂ) • σ).IsHermitian := by
    have h1 : ((p : ℂ) • ρ).IsHermitian := by
      change ((p : ℂ) • ρ)ᴴ = (p : ℂ) • ρ
      rw [Matrix.conjTranspose_smul, hρH.eq, Complex.star_def, Complex.conj_ofReal]
    have h2 : (((1 - p : ℝ) : ℂ) • σ).IsHermitian := by
      change (((1 - p : ℝ) : ℂ) • σ)ᴴ = ((1 - p : ℝ) : ℂ) • σ
      rw [Matrix.conjTranspose_smul, hσH.eq, Complex.star_def, Complex.conj_ofReal]
    exact h1.add h2
  have hT : ((p : ℂ) • ρ + ((1 - p : ℝ) : ℂ) • σ).trace = 1 := by
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hρ.1.2, hσT]
    simp only [smul_eq_mul, mul_one, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  refine ⟨hH, hT, ?_⟩
  rw [mem_interior_sepStates_iff_mem_interior_sepCone]
  have hσCone : (⟨σ, hσH⟩ : HermOp dA dB) ∈ interior (sepConeSet dA dB) :=
    (mem_interior_sepStates_iff_mem_interior_sepCone ⟨⟨σ, hσH⟩, hσT⟩).mp hσInt
  have hblend := blend_interior_sepCone (X := ⟨ρ, hρH⟩) hρ.2 hσCone hp0 hp1
  convert hblend using 1

/-! ### Compactness and closedness of the separable states via Caratheodory -/

section Compactness

/-- The unit sphere in `Fin n → ℂ` (equipped with the product topology) is compact. -/
private lemma isCompact_unitVec (n : ℕ) :
    IsCompact { v : Fin n → ℂ | IsUnitVec v } := by
  let S : Set (Fin n → ℂ) := { v | IsUnitVec v }
  have hclosed : IsClosed S := by
    have hcont : Continuous (vecNormSq : (Fin n → ℂ) → ℝ) :=
      continuous_finsetSum _ fun i _ => (continuous_norm.comp (continuous_apply i)).pow 2
    exact isClosed_eq hcont continuous_const
  have hsub : S ⊆ Set.univ.pi fun _ : Fin n => Metric.closedBall (0 : ℂ) 1 := by
    intro v hv i _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hle : ‖v i‖ ^ 2 ≤ vecNormSq v :=
      Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i)
    rw [hv] at hle
    nlinarith [norm_nonneg (v i)]
  have hcomp : IsCompact (Set.univ.pi fun _ : Fin n => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  exact hcomp.of_isClosed_subset hclosed hsub

/-- The standard `N`-simplex `{ w : Fin N → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 }` is compact. -/
private lemma isCompact_stdSimplex (N : ℕ) :
    IsCompact { w : Fin N → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 } := by
  let Δ : Set (Fin N → ℝ) := { w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 }
  have hclosed : IsClosed Δ := by
    have h1 : IsClosed { w : Fin N → ℝ | ∀ i, 0 ≤ w i } := by
      have : { w : Fin N → ℝ | ∀ i, 0 ≤ w i } = ⋂ i : Fin N, { w | 0 ≤ w i } := by
        ext w; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed { w : Fin N → ℝ | ∑ i, w i = 1 } :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  have hsub : Δ ⊆ Set.univ.pi fun _ : Fin N => Set.Icc (0 : ℝ) 1 := by
    intro w ⟨hnn, hsum⟩ i _
    refine ⟨hnn i, ?_⟩
    have hle : w i ≤ ∑ j, w j := Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
    linarith
  have hcomp : IsCompact (Set.univ.pi fun _ : Fin N => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  exact hcomp.of_isClosed_subset hclosed hsub

/-- The separable states `sepStatesSet dA dB` form a compact subset of `TraceOneHerm dA dB`. -/
theorem sepStatesSet_isCompact (dA dB : ℕ) :
    IsCompact (sepStatesSet dA dB) := by
  -- Work in the ambient finite-dimensional real vector space `Op dA dB`.
  -- Every `X ∈ sepStatesSet dA dB` lies in the convex hull of unit product projectors,
  -- hence by Caratheodory is a convex combination of at most `N = finrank ℝ (Op dA dB) + 1`
  -- unit product projectors!
  let P : Set (Op dA dB) :=
    { M | ∃ (x : Fin dA → ℂ) (y : Fin dB → ℂ),
        IsUnitVec x ∧ IsUnitVec y ∧ M = projVec (vecKron x y) }
  have hsub_hull : Subtype.val '' (Subtype.val '' sepStatesSet dA dB) = convexHull ℝ P := by
    ext M
    constructor
    · rintro ⟨_, ⟨⟨⟨M, hH⟩, hT⟩, hsep, rfl⟩, rfl⟩
      rcases hsep with ⟨k, x, y, rfl⟩
      let S : Finset (Fin k) := Finset.univ.filter fun r => vecNormSq (x r) ≠ 0 ∧ vecNormSq (y r) ≠ 0
      let w : Fin k → ℝ := fun r => vecNormSq (x r) * vecNormSq (y r)
      have hw_nn : ∀ r ∈ S, 0 ≤ w r := fun r _ =>
        mul_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _)
      have hsum_w : ∑ r ∈ S, w r = 1 := by
        have htr : (∑ r : Fin k, projVec (vecKron (x r) (y r))).trace =
            ∑ r : Fin k, (w r : ℂ) := by
          rw [Matrix.trace_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [projVec_trace, vecKron_normSq]
        rw [hT] at htr
        have htr_re := congr_arg Complex.re htr.symm
        simp only [Complex.re_sum, Complex.ofReal_re, Complex.one_re] at htr_re
        rw [← htr_re]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hrS => ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
          not_not] at hrS
        rcases hrS with hx0 | hy0
        · simp [w, hx0]
        · simp [w, hy0]
      let z : Fin k → Op dA dB := fun r =>
        projVec (vecKron
          (((Real.sqrt (vecNormSq (x r)))⁻¹ : ℝ) • x r)
          (((Real.sqrt (vecNormSq (y r)))⁻¹ : ℝ) • y r))
      have hz_mem : ∀ r ∈ S, z r ∈ P := by
        intro r hr
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        have hxpos : 0 < vecNormSq (x r) := (vecNormSq_nonneg _).lt_of_ne' hr.1
        have hypos : 0 < vecNormSq (y r) := (vecNormSq_nonneg _).lt_of_ne' hr.2
        refine ⟨_, _, ?_, ?_, rfl⟩
        · change ∑ i, ‖(((Real.sqrt (vecNormSq (x r)))⁻¹ : ℝ) • x r) i‖ ^ 2 = 1
          simp only [Pi.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow,
            ← Finset.mul_sum, inv_pow]
          change (Real.sqrt (vecNormSq (x r)) ^ 2)⁻¹ * vecNormSq (x r) = 1
          rw [Real.sq_sqrt (le_of_lt hxpos), inv_mul_cancel₀ (ne_of_gt hxpos)]
        · change ∑ i, ‖(((Real.sqrt (vecNormSq (y r)))⁻¹ : ℝ) • y r) i‖ ^ 2 = 1
          simp only [Pi.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow,
            ← Finset.mul_sum, inv_pow]
          change (Real.sqrt (vecNormSq (y r)) ^ 2)⁻¹ * vecNormSq (y r) = 1
          rw [Real.sq_sqrt (le_of_lt hypos), inv_mul_cancel₀ (ne_of_gt hypos)]
      have hcomb : ∑ r ∈ S, w r • z r = ∑ r : Fin k, projVec (vecKron (x r) (y r)) := by
        have hterm : ∀ r ∈ S, w r • z r = projVec (vecKron (x r) (y r)) := by
          intro r hr
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          have hxpos : 0 < vecNormSq (x r) := (vecNormSq_nonneg _).lt_of_ne' hr.1
          have hypos : 0 < vecNormSq (y r) := (vecNormSq_nonneg _).lt_of_ne' hr.2
          have hvk : vecKron (((Real.sqrt (vecNormSq (x r)))⁻¹ : ℝ) • x r)
              (((Real.sqrt (vecNormSq (y r)))⁻¹ : ℝ) • y r) =
              ((((Real.sqrt (vecNormSq (x r)))⁻¹ * (Real.sqrt (vecNormSq (y r)))⁻¹ : ℝ) : ℂ)) •
                vecKron (x r) (y r) := by
            ext p; simp [vecKron_apply, Complex.real_smul]; ring
          simp only [z, hvk, projVec_smul, Complex.normSq_ofReal, w]
          rw [real_smul_op, smul_smul]
          have hcancel : (vecNormSq (x r) * vecNormSq (y r)) *
              (((Real.sqrt (vecNormSq (x r)))⁻¹ * (Real.sqrt (vecNormSq (y r)))⁻¹) *
               ((Real.sqrt (vecNormSq (x r)))⁻¹ * (Real.sqrt (vecNormSq (y r)))⁻¹)) = 1 := by
            have h1 : Real.sqrt (vecNormSq (x r)) * Real.sqrt (vecNormSq (x r)) =
                vecNormSq (x r) := Real.mul_self_sqrt (le_of_lt hxpos)
            have h2 : Real.sqrt (vecNormSq (y r)) * Real.sqrt (vecNormSq (y r)) =
                vecNormSq (y r) := Real.mul_self_sqrt (le_of_lt hypos)
            have hxne : Real.sqrt (vecNormSq (x r)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hxpos)
            have hyne : Real.sqrt (vecNormSq (y r)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hypos)
            field_simp [hxne, hyne]
            nlinarith [h1, h2]
          rw [← Complex.ofReal_mul, hcancel, Complex.ofReal_one, one_smul]
        rw [Finset.sum_congr rfl hterm]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hrS => ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
          not_not] at hrS
        rcases hrS with hx0 | hy0
        · have hx' := (vecNormSq_eq_zero_iff _).mp hx0
          ext i j; simp [projVec_apply, vecKron_apply, hx']
        · have hy' := (vecNormSq_eq_zero_iff _).mp hy0
          ext i j; simp [projVec_apply, vecKron_apply, hy']
      change (∑ r : Fin k, projVec (vecKron (x r) (y r))) ∈ convexHull ℝ P
      rw [← hcomb]
      exact (convex_convexHull ℝ P).sum_mem hw_nn hsum_w fun r hr =>
        subset_convexHull ℝ P (hz_mem r hr)
    · intro hM
      rw [convexHull_eq] at hM
      rcases hM with ⟨ι, s, w, z, hw_nn, hw_sum, hzP, rfl⟩
      have hsep : IsSeparableCone (s.centerMass w z) := by
        rw [s.centerMass_eq_of_sum_1 z hw_sum]
        refine isSeparableCone_sum s fun i hi => ?_
        rcases hzP i hi with ⟨x, y, _, _, hzi⟩
        rw [hzi, real_smul_op]
        exact isSeparableCone_smul (hw_nn i hi) (isSeparableCone_projVec_kron x y)
      have hT : (s.centerMass w z).trace = 1 := by
        rw [s.centerMass_eq_of_sum_1 z hw_sum, Matrix.trace_sum]
        have hterm : ∀ i ∈ s, (w i • z i).trace = (w i : ℂ) := by
          intro i hi
          rcases hzP i hi with ⟨x, y, hx, hy, hzi⟩
          rw [hzi, real_smul_op, Matrix.trace_smul, projVec_trace, vecKron_normSq,
            hx, hy, mul_one, Complex.ofReal_one, smul_eq_mul, mul_one]
        rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum, hw_sum, Complex.ofReal_one]
      have hH : (s.centerMass w z).IsHermitian := isSeparableCone_isHermitian hsep
      exact ⟨⟨s.centerMass w z, hH⟩, ⟨⟨⟨s.centerMass w z, hH⟩, hT⟩, hsep, rfl⟩, rfl⟩
  -- Compactness of `convexHull ℝ P` via Caratheodory + continuous image of compact product!
  have hcomp_hull : IsCompact (convexHull ℝ P) := by
    let N : ℕ := Module.finrank ℝ (Op dA dB) + 1
    let Δ : Set (Fin N → ℝ) := { w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 }
    let SA : Set (Fin dA → ℂ) := { x | IsUnitVec x }
    let SB : Set (Fin dB → ℂ) := { y | IsUnitVec y }
    let K : Set ((Fin N → ℝ) × (Fin N → Fin dA → ℂ) × (Fin N → Fin dB → ℂ)) :=
      Δ ×ˢ ((Set.univ.pi fun _ : Fin N => SA) ×ˢ (Set.univ.pi fun _ : Fin N => SB))
    let f : (Fin N → ℝ) × (Fin N → Fin dA → ℂ) × (Fin N → Fin dB → ℂ) → Op dA dB :=
      fun t => ∑ i : Fin N, (t.1 i) • projVec (vecKron (t.2.1 i) (t.2.2 i))
    have hK_comp : IsCompact K :=
      (isCompact_stdSimplex N).prod
        ((isCompact_univ_pi fun _ => isCompact_unitVec dA).prod
         (isCompact_univ_pi fun _ => isCompact_unitVec dB))
    have hf_cont : Continuous f := by
      refine continuous_finsetSum _ fun i _ => ?_
      refine Continuous.smul ((continuous_apply i).comp continuous_fst) ?_
      refine continuous_pi fun p => continuous_pi fun q => ?_
      have hx : Continuous (fun t : (Fin N → ℝ) × (Fin N → Fin dA → ℂ) × (Fin N → Fin dB → ℂ) =>
          t.2.1 i p.1) := (continuous_apply p.1).comp ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
      have hy : Continuous (fun t : (Fin N → ℝ) × (Fin N → Fin dA → ℂ) × (Fin N → Fin dB → ℂ) =>
          t.2.2 i p.2) := (continuous_apply p.2).comp ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
      have hx' : Continuous (fun t : (Fin N → ℝ) × (Fin N → Fin dA → ℂ) × (Fin N → Fin dB → ℂ) =>
          t.2.1 i q.1) := (continuous_apply q.1).comp ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
      have hy' : Continuous (fun t : (Fin N → ℝ) × (Fin N → Fin dA → ℂ) × (Fin N → Fin dB → ℂ) =>
          t.2.2 i q.2) := (continuous_apply q.2).comp ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
      exact (hx.mul hy).mul (continuous_star.comp (hx'.mul hy'))
    have hEq : convexHull ℝ P = f '' K := by
      ext M
      constructor
      · intro hM
        obtain ⟨ι, hFin, z, w, hzP, hAff, hw_pos, hw_sum, hMz⟩ :=
          eq_pos_convex_span_of_mem_convexHull hM
        have hcard : Fintype.card ι ≤ N :=
          hAff.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
        have hι_ne : Nonempty ι := by
          by_contra hempty
          rw [not_nonempty_iff] at hempty
          simp at hw_sum
        let e : ι ↪ Fin N :=
          (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEOrderEmb hcard).toEmbedding
        have hzP' : ∀ i : ι, ∃ x y, IsUnitVec x ∧ IsUnitVec y ∧ z i = projVec (vecKron x y) :=
          fun i => hzP ⟨i, rfl⟩
        choose x0 y0 hx0 hy0 hz0 using hzP'
        let i0 : ι := Classical.arbitrary ι
        let w' : Fin N → ℝ := fun j =>
          if h : ∃ i : ι, e i = j then w (Classical.choose h) else 0
        let x' : Fin N → Fin dA → ℂ := fun j =>
          if h : ∃ i : ι, e i = j then x0 (Classical.choose h) else x0 i0
        let y' : Fin N → Fin dB → ℂ := fun j =>
          if h : ∃ i : ι, e i = j then y0 (Classical.choose h) else y0 i0
        have hw'_e : ∀ i : ι, w' (e i) = w i := by
          intro i
          have hex : ∃ k : ι, e k = e i := ⟨i, rfl⟩
          simp only [w', hex, ↓reduceDIte]
          congr 1
          exact e.injective (Classical.choose_spec hex)
        have hx'_e : ∀ i : ι, x' (e i) = x0 i := by
          intro i
          have hex : ∃ k : ι, e k = e i := ⟨i, rfl⟩
          simp only [x', hex, ↓reduceDIte]
          congr 1
          exact e.injective (Classical.choose_spec hex)
        have hy'_e : ∀ i : ι, y' (e i) = y0 i := by
          intro i
          have hex : ∃ k : ι, e k = e i := ⟨i, rfl⟩
          simp only [y', hex, ↓reduceDIte]
          congr 1
          exact e.injective (Classical.choose_spec hex)
        refine ⟨(w', x', y'), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
        · intro j
          by_cases h : ∃ i : ι, e i = j
          · simp only [w', h, ↓reduceDIte]; exact le_of_lt (hw_pos _)
          · simp [w', h]
        · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e))]
          · rw [Finset.sum_image (fun a _ b _ hab => e.injective hab)]
            simp_rw [hw'_e]
            exact hw_sum
          · intro j _ hj
            have hno : ¬ ∃ i : ι, e i = j := by
              rintro ⟨i, rfl⟩; exact hj (Finset.mem_image_of_mem e (Finset.mem_univ i))
            simp [w', hno]
        · intro j _
          by_cases h : ∃ i : ι, e i = j
          · simp only [x', h, ↓reduceDIte]; exact hx0 _
          · simp only [x', h, ↓reduceDIte]; exact hx0 i0
        · intro j _
          by_cases h : ∃ i : ι, e i = j
          · simp only [y', h, ↓reduceDIte]; exact hy0 _
          · simp only [y', h, ↓reduceDIte]; exact hy0 i0
        · dsimp only [f]
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e))]
          · rw [Finset.sum_image (fun a _ b _ hab => e.injective hab)]
            rw [← hMz]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hw'_e, hx'_e, hy'_e, hz0]
          · intro j _ hj
            have hno : ¬ ∃ i : ι, e i = j := by
              rintro ⟨i, rfl⟩; exact hj (Finset.mem_image_of_mem e (Finset.mem_univ i))
            simp [w', hno]
      · rintro ⟨⟨w, x, y⟩, ⟨⟨hw_nn, hw_sum⟩, hx_mem, hy_mem⟩, rfl⟩
        exact (convex_convexHull ℝ P).sum_mem (fun i _ => hw_nn i) hw_sum fun i _ =>
          subset_convexHull ℝ P ⟨x i, y i, hx_mem i (Set.mem_univ i), hy_mem i (Set.mem_univ i), rfl⟩
    rw [hEq]
    exact hK_comp.image hf_cont
  -- Pull compactness back along the topological embedding `TraceOneHerm ↪ HermOp ↪ Op`.
  have hemb : Topology.IsInducing (fun X : TraceOneHerm dA dB => X.1.1) :=
    (Topology.IsInducing.mk (f := (Subtype.val : HermOp dA dB → Op dA dB)) rfl).comp
      (Topology.IsInducing.mk (f := (Subtype.val : TraceOneHerm dA dB → HermOp dA dB)) rfl)
  rw [hemb.isCompact_iff]
  have himg : (fun X : TraceOneHerm dA dB => X.1.1) '' sepStatesSet dA dB =
      Subtype.val '' (Subtype.val '' sepStatesSet dA dB) := by
    ext M; simp [Set.mem_image]
  rw [himg, hsub_hull]
  exact hcomp_hull

theorem sepStatesSet_isClosed (dA dB : ℕ) :
    IsClosed (sepStatesSet dA dB) :=
  (sepStatesSet_isCompact dA dB).isClosed

end Compactness

/-! ### Finite-dimensional Schmidt decomposition -/

private lemma schmidt_gram_calc {dA dB : ℕ} (v : Bip dA dB → ℂ)
    (U : Matrix (Fin dA) (Fin dA) ℂ) (i j : Fin dA) :
    let M : Matrix (Fin dA) (Fin dB) ℂ := Matrix.of fun a b => v (a, b)
    let g : Fin dA → (Fin dB → ℂ) := fun k b => ∑ a : Fin dA, star (U a k) * M a b
    star (g i) ⬝ᵥ g j =
      star (fun a => U a j) ⬝ᵥ ((M * Mᴴ) *ᵥ (fun a => U a i)) := by
  intro M g
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, g, M, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, star_sum, star_mul', star_star]
  have hlhs : ∀ b : Fin dB,
      (∑ a2 : Fin dA, U a2 i * star (v (a2, b))) * (∑ a1 : Fin dA, star (U a1 j) * v (a1, b)) =
      ∑ a2 : Fin dA, ∑ a1 : Fin dA,
        U a2 i * star (v (a2, b)) * (star (U a1 j) * v (a1, b)) := fun b => by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a2 _ => Finset.mul_sum _ _ _
  have hrhs : ∀ a1 : Fin dA,
      star (U a1 j) * ∑ a2 : Fin dA, (∑ b : Fin dB, v (a1, b) * star (v (a2, b))) * U a2 i =
      ∑ a2 : Fin dA, ∑ b : Fin dB,
        star (U a1 j) * (v (a1, b) * star (v (a2, b)) * U a2 i) := fun a1 => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a2 _ => by
      rw [Finset.sum_mul, Finset.mul_sum]
  simp_rw [hlhs, hrhs]
  calc ∑ b : Fin dB, ∑ a2 : Fin dA, ∑ a1 : Fin dA,
        U a2 i * star (v (a2, b)) * (star (U a1 j) * v (a1, b))
      = ∑ b : Fin dB, ∑ a1 : Fin dA, ∑ a2 : Fin dA,
        U a2 i * star (v (a2, b)) * (star (U a1 j) * v (a1, b)) := by
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a1 : Fin dA, ∑ b : Fin dB, ∑ a2 : Fin dA,
        U a2 i * star (v (a2, b)) * (star (U a1 j) * v (a1, b)) := Finset.sum_comm
    _ = ∑ a1 : Fin dA, ∑ a2 : Fin dA, ∑ b : Fin dB,
        star (U a1 j) * (v (a1, b) * star (v (a2, b)) * U a2 i) := by
        refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun b _ => by ring

/-- Finite-dimensional Schmidt decomposition: every unit vector `v : Fin dA × Fin dB → ℂ`
can be written as `(U ⊗ V) *ᵥ (∑_{k < min dA dB} s_k |k, k⟩)` with `U ∈ U(dA)`, `V ∈ U(dB)`,
nonnegative antitone Schmidt coefficients `s : Fin (min dA dB) → ℝ`, and `∑ s_k^2 = 1`. -/
theorem schmidt_decomposition {dA dB : ℕ} {v : Bip dA dB → ℂ} (hv : IsUnitVec v) :
    ∃ (U : Matrix.unitaryGroup (Fin dA) ℂ) (V : Matrix.unitaryGroup (Fin dB) ℂ)
      (s : Fin (min dA dB) → ℝ),
      (∀ k, 0 ≤ s k) ∧ Antitone s ∧ (∑ k, s k ^ 2 = 1) ∧
      v = matKron U.1 V.1 *ᵥ
        (fun p : Bip dA dB =>
          if h : p.1.val = p.2.val then
            ((s ⟨p.1.val, lt_min p.1.isLt (h ▸ p.2.isLt)⟩ : ℝ) : ℂ)
          else 0) := by
  -- Reshape `v` as `M : Matrix (Fin dA) (Fin dB) ℂ` and form `A = M * Mᴴ`.
  let M : Matrix (Fin dA) (Fin dB) ℂ := Matrix.of fun a b => v (a, b)
  let A : Matrix (Fin dA) (Fin dA) ℂ := M * Mᴴ
  have hA_psd : A.PosSemidef := by
    simpa [A, Matrix.conjTranspose_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self Mᴴ
  have hA_herm : A.IsHermitian := hA_psd.isHermitian
  -- Sort eigenvalues of `A` in non-increasing order using `Tuple.sort` on `-eigenvalues`.
  let ev : Fin dA → ℝ := hA_herm.eigenvalues
  let perm : Equiv.Perm (Fin dA) := Tuple.sort (fun i : Fin dA => -ev i)
  have hsorted : Antitone (ev ∘ perm) := by
    intro i j hij
    have hmono := Tuple.monotone_sort (fun k : Fin dA => -ev k) hij
    simp only [Function.comp_apply] at hmono ⊢
    linarith
  -- Columns of `U` are the reordered orthonormal eigenvectors `e_i = eigenvectorBasis (perm i)`.
  let bA : OrthonormalBasis (Fin dA) ℂ (EuclideanSpace ℂ (Fin dA)) :=
    hA_herm.eigenvectorBasis.reindex perm.symm
  have hU_exists : ∃ U : Matrix.unitaryGroup (Fin dA) ℂ,
      ∀ i a, U.1 a i = (hA_herm.eigenvectorBasis (perm i)) a := by
    refine ⟨⟨(EuclideanSpace.basisFun (Fin dA) ℂ).toBasis.toMatrix bA.toBasis,
      (EuclideanSpace.basisFun (Fin dA) ℂ).toMatrix_orthonormalBasis_mem_unitary bA⟩, ?_⟩
    intro i a
    change ((EuclideanSpace.basisFun (Fin dA) ℂ).toBasis.repr (bA i)) a = _
    simp [bA, EuclideanSpace.basisFun_repr]
  rcases hU_exists with ⟨U, hU_col⟩
  have hU_mulVec_eigen : ∀ i : Fin dA, A *ᵥ (fun a => U.1 a i) = (ev (perm i) : ℂ) • (fun a => U.1 a i) := by
    intro i
    have heig := hA_herm.mulVec_eigenvectorBasis (perm i)
    ext a
    have ha := congr_fun heig a
    simpa [hU_col, ev, Complex.real_smul] using ha
  -- Define `g i : Fin dB → ℂ` by `g i b = ∑ a, star (U a i) * M a b`.
  let g : Fin dA → (Fin dB → ℂ) := fun i b => ∑ a : Fin dA, star (U.1 a i) * M a b
  have hg_inner : ∀ i j : Fin dA, star (g i) ⬝ᵥ g j =
      if i = j then (ev (perm i) : ℂ) else 0 := by
    intro i j
    have hcalc : star (g i) ⬝ᵥ g j =
        star (fun a => U.1 a j) ⬝ᵥ (A *ᵥ (fun a => U.1 a i)) :=
      schmidt_gram_calc v U.1 i j
    rw [hcalc, hU_mulVec_eigen i, dotProduct_smul, smul_eq_mul]
    have horth : star (fun a => U.1 a j) ⬝ᵥ (fun a => U.1 a i) = if i = j then 1 else 0 := by
      have hUstar : U.1ᴴ * U.1 = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
      have hji := congr_fun (congr_fun hUstar j) i
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hji
      change (∑ a : Fin dA, star (U.1 a j) * U.1 a i) = if i = j then 1 else 0
      rw [hji]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    rw [horth]
    split_ifs <;> simp
  have hM_expand : ∀ a b, M a b = ∑ i : Fin dA, U.1 a i * g i b := by
    intro a b
    simp only [g, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hUU : U.1 * U.1ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
    have hrow : ∀ a' : Fin dA, (∑ i : Fin dA, U.1 a i * star (U.1 a' i)) = if a = a' then 1 else 0 := by
      intro a'
      have haa' := congr_fun (congr_fun hUU a) a'
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using haa'
    calc M a b = ∑ a' : Fin dA, (if a = a' then (1 : ℂ) else 0) * M a' b := by simp
      _ = ∑ a' : Fin dA, (∑ i : Fin dA, U.1 a i * star (U.1 a' i)) * M a' b := by
          refine Finset.sum_congr rfl fun a' _ => by rw [hrow a']
      _ = ∑ a' : Fin dA, ∑ i : Fin dA, U.1 a i * (star (U.1 a' i) * M a' b) := by
          refine Finset.sum_congr rfl fun a' _ => by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
  -- Nonzero eigenvalues of `A` yield an orthonormal set in `EuclideanSpace ℂ (Fin dB)`,
  -- hence at most `dB` indices have `ev (perm i) > 0`!
  let posSet : Set (Fin dA) := { i | 0 < ev (perm i) }
  let gUnit : Fin dA → EuclideanSpace ℂ (Fin dB) := fun i =>
    WithLp.toLp 2 (fun b => ((Real.sqrt (ev (perm i)))⁻¹ : ℂ) * g i b)
  have hgUnit_orth : Orthonormal ℂ (posSet.domRestrict gUnit) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.domRestrict_apply, gUnit, EuclideanSpace.inner_eq_star_dotProduct,
      Subtype.mk.injEq]
    have hdot :
        (fun b => ((Real.sqrt (ev (perm j)))⁻¹ : ℂ) * g j b) ⬝ᵥ
          star (fun b => ((Real.sqrt (ev (perm i)))⁻¹ : ℂ) * g i b) =
        ((Real.sqrt (ev (perm j)))⁻¹ : ℂ) * ((Real.sqrt (ev (perm i)))⁻¹ : ℂ) *
          (star (g i) ⬝ᵥ g j) := by
      simp only [dotProduct, Pi.star_apply, star_mul', star_inv₀, Complex.star_def,
        Complex.conj_ofReal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hdot, hg_inner i j]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hpos : 0 < ev (perm i) := hi
      have hsq : Real.sqrt (ev (perm i)) * Real.sqrt (ev (perm i)) = ev (perm i) :=
        Real.mul_self_sqrt (le_of_lt hpos)
      have hne : (Real.sqrt (ev (perm i)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hpos))
      have hsqc : (Real.sqrt (ev (perm i)) : ℂ) * (Real.sqrt (ev (perm i)) : ℂ) =
          (ev (perm i) : ℂ) := by exact_mod_cast hsq
      rw [← hsqc]
      field_simp [hne]
    · simp [hij]
  -- Every index `i : Fin dA` with `dB ≤ i.val` must have `ev (perm i) = 0`, because
  -- otherwise `0, 1, ..., dB` would be `dB + 1` orthonormal vectors in `ℂ^{dB}`!
  have hzero_ge_dB : ∀ i : Fin dA, dB ≤ i.val → ev (perm i) = 0 := by
    intro i hi
    have hnn : 0 ≤ ev (perm i) := hA_psd.eigenvalues_nonneg (perm i)
    by_contra hne
    have hpos : 0 < ev (perm i) := lt_of_le_of_ne hnn (Ne.symm hne)
    have hsub : ∀ k : Fin (dB + 1), (⟨k.val, by omega⟩ : Fin dA) ∈ posSet := by
      intro k
      have hle : (⟨k.val, by omega⟩ : Fin dA) ≤ i := Fin.mk_le_mk.mpr (by omega)
      have hge := hsorted hle
      simp only [Function.comp_apply] at hge
      exact lt_of_lt_of_le hpos hge
    let fB : Fin (dB + 1) → EuclideanSpace ℂ (Fin dB) :=
      fun k => posSet.domRestrict gUnit ⟨⟨k.val, by omega⟩, hsub k⟩
    have hfB_orth : Orthonormal ℂ fB :=
      hgUnit_orth.comp (fun k : Fin (dB + 1) => ⟨⟨k.val, by omega⟩, hsub k⟩)
        (fun a b hab => by
          simp only [Subtype.mk.injEq, Fin.mk.injEq] at hab
          exact Fin.ext hab)
    have hcard := hfB_orth.linearIndependent.fintype_card_le_finrank
    simp at hcard
  -- Build a partial orthonormal family on `Fin dB` and extend it to an orthonormal basis of `ℂ^{dB}`!
  let posB : Set (Fin dB) := { j | ∃ h : j.val < dA, 0 < ev (perm ⟨j.val, h⟩) }
  let vB : Fin dB → EuclideanSpace ℂ (Fin dB) := fun j =>
    if h : j.val < dA then gUnit ⟨j.val, h⟩ else 0
  have hvB_orth : Orthonormal ℂ (posB.domRestrict vB) := by
    rw [orthonormal_iff_ite]
    rintro ⟨j1, hj1⟩ ⟨j2, hj2⟩
    rcases hj1 with ⟨h1, hp1⟩
    rcases hj2 with ⟨h2, hp2⟩
    simp only [Set.domRestrict_apply, vB, h1, h2, ↓reduceDIte, Subtype.mk.injEq]
    have h := (orthonormal_iff_ite.mp hgUnit_orth)
      ⟨⟨j1.val, h1⟩, hp1⟩ ⟨⟨j2.val, h2⟩, hp2⟩
    simp only [Set.domRestrict_apply, Subtype.mk.injEq, Fin.mk.injEq] at h
    convert h using 1
    by_cases hjj : j1 = j2
    · subst hjj; simp
    · have : j1.val ≠ j2.val := fun hv => hjj (Fin.ext hv)
      simp [hjj, this]
  obtain ⟨bB, hbB⟩ := hvB_orth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hV_exists : ∃ V : Matrix.unitaryGroup (Fin dB) ℂ,
      ∀ (j b : Fin dB), V.1 b j = (bB j) b := by
    refine ⟨⟨(EuclideanSpace.basisFun (Fin dB) ℂ).toBasis.toMatrix bB.toBasis,
      (EuclideanSpace.basisFun (Fin dB) ℂ).toMatrix_orthonormalBasis_mem_unitary bB⟩, ?_⟩
    intro j b
    change ((EuclideanSpace.basisFun (Fin dB) ℂ).toBasis.repr (bB j)) b = _
    simp [EuclideanSpace.basisFun_repr]
  rcases hV_exists with ⟨V, hV_col⟩
  -- Define the Schmidt coefficients `s : Fin (min dA dB) → ℝ`.
  let s : Fin (min dA dB) → ℝ := fun k => Real.sqrt (ev (perm ⟨k.val, lt_of_lt_of_le k.isLt (min_le_left _ _)⟩))
  have hs_nn : ∀ k, 0 ≤ s k := fun _ => Real.sqrt_nonneg _
  have hs_anti : Antitone s := by
    intro k1 k2 hk
    refine Real.sqrt_le_sqrt ?_
    exact hsorted (Fin.mk_le_mk.mpr hk)
  have hsum_ev : ∑ i : Fin dA, ev (perm i) = 1 := by
    have hperm_sum : ∑ i : Fin dA, ev (perm i) = ∑ i : Fin dA, ev i :=
      Equiv.sum_comp perm ev
    rw [hperm_sum]
    have htrA : A.trace = ∑ i : Fin dA, (ev i : ℂ) := by
      have hspec := hA_herm.spectral_theorem
      conv_lhs => rw [hspec]
      rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
      have h1 : (star (hA_herm.eigenvectorUnitary : Matrix (Fin dA) (Fin dA) ℂ)) *
          (hA_herm.eigenvectorUnitary : Matrix (Fin dA) (Fin dA) ℂ) = 1 :=
        Unitary.coe_star_mul_self _
      rw [h1, Matrix.one_mul, Matrix.trace_diagonal]
      simp [ev]
    have htrM : A.trace = 1 := by
      have h1 : A.trace = (vecNormSq v : ℂ) := by
        simp only [A, M, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.of_apply, vecNormSq, Fintype.sum_prod_type, Complex.ofReal_sum,
          Complex.ofReal_pow]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [h1, hv, Complex.ofReal_one]
    rw [htrM] at htrA
    have hre := congr_arg Complex.re htrA.symm
    simpa using hre
  have hs_sum : ∑ k : Fin (min dA dB), s k ^ 2 = 1 := by
    have hsq : ∀ k : Fin (min dA dB), s k ^ 2 =
        ev (perm ⟨k.val, lt_of_lt_of_le k.isLt (min_le_left _ _)⟩) := by
      intro k
      exact Real.sq_sqrt (hA_psd.eigenvalues_nonneg _)
    simp_rw [hsq]
    rw [← hsum_ev]
    let emb : Fin (min dA dB) ↪ Fin dA :=
      (Fin.castLEOrderEmb (min_le_left dA dB)).toEmbedding
    change ∑ x : Fin (min dA dB), ev (perm (emb x)) = ∑ i : Fin dA, ev (perm i)
    rw [← Finset.sum_image (f := fun i : Fin dA => ev (perm i))
      (fun a _ b _ hab => emb.injective hab)]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    have hge : min dA dB ≤ i.val := by
      by_contra hlt
      push Not at hlt
      exact hi (Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    have hgeB : dB ≤ i.val := by omega
    exact hzero_ge_dB i hgeB
  -- Verify `g i b = s_i * V b i` whenever `i.val < min dA dB`, and `g i = 0` otherwise!
  have hg_zero : ∀ i : Fin dA, ev (perm i) = 0 → g i = 0 := by
    intro i hi
    have hnorm := hg_inner i i
    simp only [↓reduceIte, hi, Complex.ofReal_zero] at hnorm
    rw [star_dotProduct_self] at hnorm
    exact (vecNormSq_eq_zero_iff _).mp (Complex.ofReal_eq_zero.mp hnorm)
  have hg_eq : ∀ (k : Fin (min dA dB)) (b : Fin dB),
      g ⟨k.val, lt_of_lt_of_le k.isLt (min_le_left _ _)⟩ b =
        (s k : ℂ) * V.1 b ⟨k.val, lt_of_lt_of_le k.isLt (min_le_right _ _)⟩ := by
    intro k b
    let iA : Fin dA := ⟨k.val, lt_of_lt_of_le k.isLt (min_le_left _ _)⟩
    let jB : Fin dB := ⟨k.val, lt_of_lt_of_le k.isLt (min_le_right _ _)⟩
    by_cases hpos : 0 < ev (perm iA)
    · have hjB_mem : jB ∈ posB := ⟨iA.isLt, hpos⟩
      have hcol : V.1 b jB = ((Real.sqrt (ev (perm iA)))⁻¹ : ℂ) * g iA b := by
        rw [hV_col, hbB jB hjB_mem]
        simp [vB, iA.isLt, gUnit, jB, iA]
      rw [hcol]
      have hne : (Real.sqrt (ev (perm iA)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hpos))
      change g iA b = (Real.sqrt (ev (perm iA)) : ℂ) *
        (((Real.sqrt (ev (perm iA)))⁻¹ : ℂ) * g iA b)
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    · have h0 : ev (perm iA) = 0 :=
        le_antisymm (not_lt.mp hpos) (hA_psd.eigenvalues_nonneg _)
      have hg0 : g iA b = 0 := congr_fun (hg_zero iA h0) b
      simp [s, iA, h0, hg0]
  refine ⟨U, V, s, hs_nn, hs_anti, hs_sum, ?_⟩
  ext ⟨a, b⟩
  change M a b = (matKron U.1 V.1 *ᵥ
    (fun p : Bip dA dB =>
      if h : p.1.val = p.2.val then
        ((s ⟨p.1.val, lt_min p.1.isLt (h ▸ p.2.isLt)⟩ : ℝ) : ℂ)
      else 0)) (a, b)
  rw [hM_expand a b]
  simp only [Matrix.mulVec, dotProduct, matKron_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val < dB
  · let k : Fin (min dA dB) := ⟨i.val, lt_min i.isLt hi⟩
    let jB : Fin dB := ⟨i.val, hi⟩
    rw [Finset.sum_eq_single jB]
    · simp only [jB, ↓reduceDIte]
      have hgi := hg_eq k b
      change U.1 a i * g i b = U.1 a i * V.1 b jB * (s k : ℂ)
      rw [hgi]
      ring
    · intro j _ hj
      have hne : i.val ≠ j.val := fun hv => hj (Fin.ext hv.symm)
      simp [hne]
    · simp
  · have hge : dB ≤ i.val := not_lt.mp hi
    have hg0 : g i b = 0 := congr_fun (hg_zero i (hzero_ge_dB i hge)) b
    rw [hg0, mul_zero]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : i.val ≠ j.val := by omega
    simp [hne]

end DrumondTerraCunha

