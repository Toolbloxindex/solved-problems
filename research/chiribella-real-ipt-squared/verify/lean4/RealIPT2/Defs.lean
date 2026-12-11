import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Matrix.PosDef

/-!
# Preliminaries on Real Completely Positive Maps, IPT, and Separability

This file defines real completely positive (CP) maps via finite Kraus families,
the input-first Choi matrix `J(Φ)`, real invariance under partial transposition (IPT),
complex positive partial transpose (PPT), trace preservation, real and complex separability,
and entanglement breaking (R-EB and C-EB).

It establishes:
- Lemma 2.1 (`gramCPMap_isRealIPT`, `gramCPMap_applyC_rankOne`, `gramCPMap_applyC_rankOne_ker`):
  the symmetric Gram criterion `M_iᵀ M_j = M_jᵀ M_i` implies `L` is real IPT and
  `L̃(x x*) = M(x)* M(x)` is real symmetric PSD with `ker M(x) ≤ ker L̃(x x*)`.
- Permanence of the real IPT class under composition, nonnegative linear combinations,
  adjoints, and real compressions.
- Proposition 9.2 of Chiribella, Davidson, Paulsen, and Rahaman (2023):
  `CSEP ∩ IPT = RSEP` (`isRealSeparable_iff_isComplexSeparable_of_ipt`) and
  `IsRealEB ↔ IsComplexEB` on real IPT maps (`RealCPMap.isRealEB_iff_isComplexEB_of_ipt`).
- Local compressions preserve complex separability and complex entanglement breaking.
-/

namespace RealIPT2

open scoped Matrix BigOperators ComplexOrder

/-- A real completely positive map `M_n(ℝ) → M_m(ℝ)` represented by a finite family of
real Kraus operators `K_r : Matrix (Fin m) (Fin n) ℝ`. -/
structure RealCPMap (n m : ℕ) where
  numKraus : ℕ
  kraus : Fin numKraus → Matrix (Fin m) (Fin n) ℝ

namespace RealCPMap

/-- Action of a real CP map on real `n × n` matrices: `Φ(X) = ∑_r K_r X K_rᵀ`. -/
def apply {n m : ℕ} (Φ : RealCPMap n m) (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  ∑ r : Fin Φ.numKraus, Φ.kraus r * X * (Φ.kraus r)ᵀ

/-- Complexified Kraus operator `(K_r)_ℂ`. -/
def krausC {n m : ℕ} (Φ : RealCPMap n m) (r : Fin Φ.numKraus) :
    Matrix (Fin m) (Fin n) ℂ :=
  (Φ.kraus r).map Complex.ofReal

/-- Action of the complexification `Φ̃` on complex `n × n` matrices:
`Φ̃(X) = ∑_r K_r X K_r*`. -/
def applyC {n m : ℕ} (Φ : RealCPMap n m) (X : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  ∑ r : Fin Φ.numKraus, Φ.krausC r * X * (Φ.krausC r)ᴴ

lemma krausC_conjTranspose {n m : ℕ} (Φ : RealCPMap n m) (r : Fin Φ.numKraus) :
    (Φ.krausC r)ᴴ = ((Φ.kraus r)ᵀ).map Complex.ofReal := by
  ext i j
  simp [krausC, Matrix.conjTranspose_apply]

lemma apply_add {n m : ℕ} (Φ : RealCPMap n m) (X Y : Matrix (Fin n) (Fin n) ℝ) :
    Φ.apply (X + Y) = Φ.apply X + Φ.apply Y := by
  simp [apply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

lemma apply_smul {n m : ℕ} (Φ : RealCPMap n m) (c : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    Φ.apply (c • X) = c • Φ.apply X := by
  simp [apply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

lemma apply_sum {n m : ℕ} {ι : Type*} (Φ : RealCPMap n m) (s : Finset ι)
    (X : ι → Matrix (Fin n) (Fin n) ℝ) :
    Φ.apply (∑ i ∈ s, X i) = ∑ i ∈ s, Φ.apply (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [apply]
  | insert a s ha ih => simp [Finset.sum_insert ha, apply_add, ih]

lemma applyC_add {n m : ℕ} (Φ : RealCPMap n m) (X Y : Matrix (Fin n) (Fin n) ℂ) :
    Φ.applyC (X + Y) = Φ.applyC X + Φ.applyC Y := by
  simp [applyC, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

lemma applyC_smul {n m : ℕ} (Φ : RealCPMap n m) (c : ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    Φ.applyC (c • X) = c • Φ.applyC X := by
  simp [applyC, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

lemma applyC_map_ofReal {n m : ℕ} (Φ : RealCPMap n m) (X : Matrix (Fin n) (Fin n) ℝ) :
    Φ.applyC (X.map Complex.ofReal) = (Φ.apply X).map Complex.ofReal := by
  ext i j
  simp only [applyC, apply, krausC, Matrix.map_apply, Matrix.sum_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.ofReal_sum, Complex.ofReal_mul]

/-- Input-first Choi matrix `J(Φ) ∈ M_{nm}(ℝ)` with entry `(i, p), (j, q) ↦ Φ(E_{ij})_{pq}`. -/
def choi {n m : ℕ} (Φ : RealCPMap n m) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ :=
  fun a b => Φ.apply (Matrix.single a.1 b.1 1) a.2 b.2

/-- Complexified input-first Choi matrix `J(Φ̃) = J(Φ) ∈ M_{nm}(ℂ)`. -/
def choiC {n m : ℕ} (Φ : RealCPMap n m) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ :=
  Φ.choi.map Complex.ofReal

/-- Vectorization `vec(K) : Fin n × Fin m → ℝ` in input-first order `(i, p) ↦ K_{p, i}`. -/
def krausVec {n m : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) : Fin n × Fin m → ℝ :=
  fun a => K a.2 a.1

lemma choi_apply_eq_sum_kraus {n m : ℕ} (Φ : RealCPMap n m)
    (a b : Fin n × Fin m) :
    Φ.choi a b = ∑ r : Fin Φ.numKraus, Φ.kraus r a.2 a.1 * Φ.kraus r b.2 b.1 := by
  simp only [choi, apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.single]
  calc
    ∑ x : Fin n, (∑ y : Fin n, Φ.kraus r a.2 y * (if a.1 = y ∧ b.1 = x then (1 : ℝ) else 0)) *
        Φ.kraus r b.2 x
      = ∑ x : Fin n, (if b.1 = x then Φ.kraus r a.2 a.1 else 0) * Φ.kraus r b.2 x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hbx : b.1 = x
          · subst hbx; simp
          · simp [hbx]
    _ = Φ.kraus r a.2 a.1 * Φ.kraus r b.2 b.1 := by simp

lemma choi_eq_sum_vecMulVec {n m : ℕ} (Φ : RealCPMap n m) :
    Φ.choi = ∑ r : Fin Φ.numKraus,
      Matrix.vecMulVec (krausVec (Φ.kraus r)) (krausVec (Φ.kraus r)) := by
  ext a b
  simp [choi_apply_eq_sum_kraus, Matrix.sum_apply, Matrix.vecMulVec_apply, krausVec]

lemma choiC_apply {n m : ℕ} (Φ : RealCPMap n m) (a b : Fin n × Fin m) :
    Φ.choiC a b = Φ.applyC (Matrix.single a.1 b.1 1) a.2 b.2 := by
  have hsingle : (Matrix.single a.1 b.1 (1 : ℝ)).map Complex.ofReal =
      Matrix.single a.1 b.1 (1 : ℂ) := by
    ext x y
    by_cases h : a.1 = x ∧ b.1 = y <;> simp [Matrix.single, h]
  rw [choiC, Matrix.map_apply, choi, ← Matrix.map_apply (f := Complex.ofReal),
    ← applyC_map_ofReal, hsingle]

lemma choiC_eq_sum_vecMulVec {n m : ℕ} (Φ : RealCPMap n m) :
    Φ.choiC = ∑ r : Fin Φ.numKraus,
      Matrix.vecMulVec (fun a => (krausVec (Φ.kraus r) a : ℂ))
        (star (fun a => (krausVec (Φ.kraus r) a : ℂ))) := by
  ext a b
  simp [choiC, choi_apply_eq_sum_kraus, Matrix.sum_apply, Matrix.vecMulVec_apply, krausVec]

/-- Any real rank-1 outer product `v vᵀ` is positive semidefinite. -/
lemma posSemidef_vecMulVec_self_real {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · intro x
    have h : star x ⬝ᵥ (Matrix.vecMulVec v v *ᵥ x) = (v ⬝ᵥ x) * (v ⬝ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, star_trivial,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h]
    exact mul_self_nonneg _

/-- Any complex rank-1 outer product `v v*` is positive semidefinite. -/
lemma posSemidef_vecMulVec_self_complex {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (Matrix.vecMulVec v (star v)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · intro x
    have h : star x ⬝ᵥ (Matrix.vecMulVec v (star v) *ᵥ x) =
        star (star v ⬝ᵥ x) * (star v ⬝ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
        star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        simp only [Complex.star_def]; ring
    rw [h]
    exact star_mul_self_nonneg _

lemma choi_posSemidef {n m : ℕ} (Φ : RealCPMap n m) : Φ.choi.PosSemidef := by
  rw [choi_eq_sum_vecMulVec]
  exact Matrix.posSemidef_sum Finset.univ fun r _ => posSemidef_vecMulVec_self_real _

lemma choiC_posSemidef {n m : ℕ} (Φ : RealCPMap n m) : Φ.choiC.PosSemidef := by
  rw [choiC_eq_sum_vecMulVec]
  exact Matrix.posSemidef_sum Finset.univ fun r _ => posSemidef_vecMulVec_self_complex _

lemma choi_isSymm {n m : ℕ} (Φ : RealCPMap n m) : Φ.choiᵀ = Φ.choi := by
  ext a b
  simp [choi_apply_eq_sum_kraus, mul_comm]

/-- Partial transposition on the input subsystem of a bipartite matrix `M_{n × m}`. -/
def partialTranspose {n m : ℕ} {α : Type*}
    (C : Matrix (Fin n × Fin m) (Fin n × Fin m) α) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) α :=
  fun a b => C (b.1, a.2) (a.1, b.2)

@[simp]
lemma partialTranspose_apply {n m : ℕ} {α : Type*}
    (C : Matrix (Fin n × Fin m) (Fin n × Fin m) α) (i j : Fin n) (p q : Fin m) :
    partialTranspose C (i, p) (j, q) = C (j, p) (i, q) := rfl

lemma partialTranspose_map {n m : ℕ} {α β : Type*} (f : α → β)
    (C : Matrix (Fin n × Fin m) (Fin n × Fin m) α) :
    partialTranspose (C.map f) = (partialTranspose C).map f := by
  ext ⟨i, p⟩ ⟨j, q⟩; rfl

/-- A real CP map `Φ` is invariant under partial transposition (real IPT) if
`(τ_n ⊗ id_m)(J(Φ)) = J(Φ)`. -/
def IsRealIPT {n m : ℕ} (Φ : RealCPMap n m) : Prop :=
  partialTranspose Φ.choi = Φ.choi

/-- A real CP map `Φ` is complex PPT if `(τ_n ⊗ id_m)(J(Φ̃))` is positive semidefinite. -/
def IsComplexPPT {n m : ℕ} (Φ : RealCPMap n m) : Prop :=
  (partialTranspose Φ.choiC).PosSemidef

/-- Every real IPT map is automatically complex PPT. -/
theorem IsRealIPT.isComplexPPT {n m : ℕ} {Φ : RealCPMap n m} (h : Φ.IsRealIPT) :
    Φ.IsComplexPPT := by
  rw [IsComplexPPT, choiC, partialTranspose_map, h]
  exact Φ.choiC_posSemidef

lemma matrix_eq_sum_single {n : ℕ} {R : Type*} [Semiring R] (X : Matrix (Fin n) (Fin n) R) :
    X = ∑ i : Fin n, ∑ j : Fin n, X i j • Matrix.single i j (1 : R) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single]
  calc
    X a b = ∑ i : Fin n, if i = a then X i b else 0 := by simp
    _ = ∑ i : Fin n, ∑ j : Fin n, X i j * if i = a ∧ j = b then 1 else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hia : i = a
          · subst hia; simp
          · simp [hia]

/-- Equivalence `Φ.IsRealIPT ↔ ∀ X, Φ(Xᵀ) = Φ(X)` (Chiribella-Davidson-Paulsen-Rahaman Prop. 9.3). -/
theorem isRealIPT_iff_apply_transpose {n m : ℕ} (Φ : RealCPMap n m) :
    Φ.IsRealIPT ↔ ∀ X : Matrix (Fin n) (Fin n) ℝ, Φ.apply Xᵀ = Φ.apply X := by
  constructor
  · intro h X
    have hE : ∀ i j : Fin n, Φ.apply (Matrix.single j i 1) = Φ.apply (Matrix.single i j 1) := by
      intro i j
      ext p q
      exact congrArg (fun M => M (i, p) (j, q)) h
    conv_lhs => rw [matrix_eq_sum_single Xᵀ]
    conv_rhs => rw [matrix_eq_sum_single X]
    simp only [apply_sum, apply_smul, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hE j i]
  · intro h
    ext ⟨i, p⟩ ⟨j, q⟩
    have hsingle : (Matrix.single i j (1 : ℝ))ᵀ = Matrix.single j i 1 := by
      ext a b
      by_cases hab : j = a ∧ i = b <;> simp [Matrix.single, Matrix.transpose_apply, and_comm, hab]
    have hij := congrArg (fun M => M p q) (h (Matrix.single i j 1))
    rw [hsingle] at hij
    exact hij

/-- Bi-transpose invariance: every real IPT map outputs symmetric matrices (`(Φ(X))ᵀ = Φ(X)`). -/
theorem IsRealIPT.transpose_apply {n m : ℕ} {Φ : RealCPMap n m} (h : Φ.IsRealIPT)
    (X : Matrix (Fin n) (Fin n) ℝ) : (Φ.apply X)ᵀ = Φ.apply X := by
  have hT : (Φ.apply X)ᵀ = Φ.apply Xᵀ := by
    simp only [apply, Matrix.transpose_sum, Matrix.transpose_mul, Matrix.transpose_transpose]
    refine Finset.sum_congr rfl fun r _ => by rw [Matrix.mul_assoc]
  rw [hT, (isRealIPT_iff_apply_transpose Φ).mp h X]

/-- Complexified transpose invariance for real IPT maps. -/
theorem IsRealIPT.applyC_transpose {n m : ℕ} {Φ : RealCPMap n m} (h : Φ.IsRealIPT)
    (X : Matrix (Fin n) (Fin n) ℂ) : Φ.applyC Xᵀ = Φ.applyC X := by
  have hRe : X = (X.map Complex.re).map Complex.ofReal +
      Complex.I • (X.map Complex.im).map Complex.ofReal := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    rw [mul_comm Complex.I, Complex.re_add_im]
  have hReT : Xᵀ = ((X.map Complex.re)ᵀ).map Complex.ofReal +
      Complex.I • ((X.map Complex.im)ᵀ).map Complex.ofReal := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.transpose_apply,
      smul_eq_mul]
    rw [mul_comm Complex.I, Complex.re_add_im]
  rw [hReT, applyC_add, applyC_smul, applyC_map_ofReal, applyC_map_ofReal,
    (isRealIPT_iff_apply_transpose Φ).mp h, (isRealIPT_iff_apply_transpose Φ).mp h]
  conv_rhs => rw [hRe, applyC_add, applyC_smul, applyC_map_ofReal, applyC_map_ofReal]

/-- Adjoint `Φ*` with respect to the Hilbert-Schmidt inner product `Tr(Xᵀ Y)`. -/
def adjoint {n m : ℕ} (Φ : RealCPMap n m) : RealCPMap m n where
  numKraus := Φ.numKraus
  kraus := fun r => (Φ.kraus r)ᵀ

/-- Hilbert-Schmidt adjoint identity `Tr(Yᵀ Φ(X)) = Tr((Φ*(Y))ᵀ X)`. -/
lemma trace_transpose_mul_apply {n m : ℕ} (Φ : RealCPMap n m)
    (Y : Matrix (Fin m) (Fin m) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    (Yᵀ * Φ.apply X).trace = ((Φ.adjoint.apply Y)ᵀ * X).trace := by
  simp only [apply, adjoint, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum,
    Matrix.transpose_sum, Matrix.transpose_mul, Matrix.transpose_transpose]
  refine Finset.sum_congr rfl fun r _ => ?_
  calc
    (Yᵀ * (Φ.kraus r * X * (Φ.kraus r)ᵀ)).trace
      = ((Yᵀ * Φ.kraus r * X) * (Φ.kraus r)ᵀ).trace := by
          simp only [Matrix.mul_assoc]
    _ = ((Φ.kraus r)ᵀ * (Yᵀ * Φ.kraus r * X)).trace := Matrix.trace_mul_comm _ _
    _ = ((Φ.kraus r)ᵀ * (Yᵀ * Φ.kraus r) * X).trace := by
          simp only [Matrix.mul_assoc]

lemma trace_apply_eq_trace_adjoint_one_mul {n m : ℕ} (Φ : RealCPMap n m)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    (Φ.apply X).trace = (Φ.adjoint.apply 1 * X).trace := by
  have h := trace_transpose_mul_apply Φ 1 X
  have hsymm : (Φ.adjoint.apply 1)ᵀ = Φ.adjoint.apply 1 := by
    simp only [adjoint, apply, Matrix.transpose_sum, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_one]
  simpa [hsymm] using h

/-- A real CP map `Φ : M_n(ℝ) → M_m(ℝ)` is trace-preserving if `Tr(Φ(X)) = Tr(X)` for all `X`. -/
def IsTracePreserving {n m : ℕ} (Φ : RealCPMap n m) : Prop :=
  ∀ X : Matrix (Fin n) (Fin n) ℝ, (Φ.apply X).trace = X.trace

theorem isTracePreserving_iff_adjoint_one {n m : ℕ} (Φ : RealCPMap n m) :
    Φ.IsTracePreserving ↔ Φ.adjoint.apply 1 = 1 := by
  constructor
  · intro h
    ext i j
    have hE := h (Matrix.single j i 1)
    rw [trace_apply_eq_trace_adjoint_one_mul] at hE
    have h1 : (Φ.adjoint.apply 1 * Matrix.single j i (1 : ℝ)).trace =
        Φ.adjoint.apply 1 i j := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single]
      calc
        ∑ x : Fin n, ∑ y : Fin n, Φ.adjoint.apply 1 x y * (if j = y ∧ i = x then 1 else 0)
          = ∑ x : Fin n, if i = x then Φ.adjoint.apply 1 x j else 0 := by
              refine Finset.sum_congr rfl fun x _ => ?_
              by_cases hix : i = x
              · subst hix; simp
              · simp [hix]
        _ = Φ.adjoint.apply 1 i j := by simp
    have h2 : (Matrix.single j i (1 : ℝ)).trace = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
      simp only [Matrix.trace, Matrix.diag, Matrix.single, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [h1, h2] at hE
    exact hE
  · intro h X
    rw [trace_apply_eq_trace_adjoint_one_mul, h, Matrix.one_mul]

/-- Composition `Ψ ∘ Φ` of two real CP maps. -/
def comp {n m k : ℕ} (Ψ : RealCPMap m k) (Φ : RealCPMap n m) : RealCPMap n k where
  numKraus := Ψ.numKraus * Φ.numKraus
  kraus := fun idx =>
    let p := finProdFinEquiv.symm idx
    Ψ.kraus p.1 * Φ.kraus p.2

lemma comp_apply {n m k : ℕ} (Ψ : RealCPMap m k) (Φ : RealCPMap n m)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    (Ψ.comp Φ).apply X = Ψ.apply (Φ.apply X) := by
  change ∑ idx : Fin (Ψ.numKraus * Φ.numKraus),
      (Ψ.kraus (finProdFinEquiv.symm idx).1 * Φ.kraus (finProdFinEquiv.symm idx).2) * X *
        (Ψ.kraus (finProdFinEquiv.symm idx).1 * Φ.kraus (finProdFinEquiv.symm idx).2)ᵀ =
    Ψ.apply (Φ.apply X)
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, apply,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.transpose_mul, Matrix.mul_assoc]

lemma comp_applyC {n m k : ℕ} (Ψ : RealCPMap m k) (Φ : RealCPMap n m)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    (Ψ.comp Φ).applyC X = Ψ.applyC (Φ.applyC X) := by
  have hmul : ∀ a b, (Ψ.kraus a * Φ.kraus b).map Complex.ofReal =
      Ψ.krausC a * Φ.krausC b := by
    intro a b; ext i j
    simp [krausC, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  change ∑ idx : Fin (Ψ.numKraus * Φ.numKraus),
      ((Ψ.kraus (finProdFinEquiv.symm idx).1 * Φ.kraus (finProdFinEquiv.symm idx).2).map
        Complex.ofReal) * X *
      ((Ψ.kraus (finProdFinEquiv.symm idx).1 * Φ.kraus (finProdFinEquiv.symm idx).2).map
        Complex.ofReal)ᴴ = Ψ.applyC (Φ.applyC X)
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, hmul, applyC,
    Matrix.conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]

/-- Sum `Φ + Ψ` of two real CP maps. -/
def add {n m : ℕ} (Φ Ψ : RealCPMap n m) : RealCPMap n m where
  numKraus := Φ.numKraus + Ψ.numKraus
  kraus := fun idx =>
    match finSumFinEquiv.symm idx with
    | Sum.inl r => Φ.kraus r
    | Sum.inr s => Ψ.kraus s

lemma add_apply {n m : ℕ} (Φ Ψ : RealCPMap n m) (X : Matrix (Fin n) (Fin n) ℝ) :
    (Φ.add Ψ).apply X = Φ.apply X + Ψ.apply X := by
  change ∑ idx : Fin (Φ.numKraus + Ψ.numKraus),
      (Φ.add Ψ).kraus idx * X * ((Φ.add Ψ).kraus idx)ᵀ = Φ.apply X + Ψ.apply X
  rw [← Equiv.sum_comp finSumFinEquiv]
  simp [add, apply, Fintype.sum_sum_type]

lemma add_applyC {n m : ℕ} (Φ Ψ : RealCPMap n m) (X : Matrix (Fin n) (Fin n) ℂ) :
    (Φ.add Ψ).applyC X = Φ.applyC X + Ψ.applyC X := by
  change ∑ idx : Fin (Φ.numKraus + Ψ.numKraus),
      (Φ.add Ψ).krausC idx * X * ((Φ.add Ψ).krausC idx)ᴴ = Φ.applyC X + Ψ.applyC X
  rw [← Equiv.sum_comp finSumFinEquiv]
  simp [add, applyC, krausC, Fintype.sum_sum_type]

lemma add_choi {n m : ℕ} (Φ Ψ : RealCPMap n m) : (Φ.add Ψ).choi = Φ.choi + Ψ.choi := by
  ext a b; simp [choi, add_apply]

lemma add_choiC {n m : ℕ} (Φ Ψ : RealCPMap n m) : (Φ.add Ψ).choiC = Φ.choiC + Ψ.choiC := by
  ext a b; simp [choiC, add_choi]

/-- Nonnegative scalar multiple `c • Φ` (`0 ≤ c`) of a real CP map. -/
noncomputable def smul {n m : ℕ} (c : ℝ) (Φ : RealCPMap n m) : RealCPMap n m where
  numKraus := Φ.numKraus
  kraus := fun r => Real.sqrt c • Φ.kraus r

lemma smul_apply {n m : ℕ} {c : ℝ} (hc : 0 ≤ c) (Φ : RealCPMap n m)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    (Φ.smul c).apply X = c • Φ.apply X := by
  simp only [smul, apply, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Real.mul_self_sqrt hc, Finset.smul_sum]
  rfl

lemma smul_applyC {n m : ℕ} {c : ℝ} (hc : 0 ≤ c) (Φ : RealCPMap n m)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    (Φ.smul c).applyC X = (c : ℂ) • Φ.applyC X := by
  have h1 : ∀ r, (Φ.smul c).krausC r = (Real.sqrt c : ℂ) • Φ.krausC r := by
    intro r; ext i j; simp [smul, krausC]
  have h2 : (Real.sqrt c : ℂ) * star (Real.sqrt c : ℂ) = (c : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hc]
  simp only [applyC, h1, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_comm (star (Real.sqrt c : ℂ)), h2]

lemma smul_choi {n m : ℕ} {c : ℝ} (hc : 0 ≤ c) (Φ : RealCPMap n m) :
    (Φ.smul c).choi = c • Φ.choi := by
  ext a b; simp [choi, smul_apply hc]

lemma smul_choiC {n m : ℕ} {c : ℝ} (hc : 0 ≤ c) (Φ : RealCPMap n m) :
    (Φ.smul c).choiC = (c : ℂ) • Φ.choiC := by
  ext a b; simp [choiC, smul_choi hc]

/-- Real compression `X ↦ A * Φ(B * X * Bᵀ) * Aᵀ`. -/
def compress {n m n' m' : ℕ} (A : Matrix (Fin m') (Fin m) ℝ) (B : Matrix (Fin n) (Fin n') ℝ)
    (Φ : RealCPMap n m) : RealCPMap n' m' where
  numKraus := Φ.numKraus
  kraus := fun r => A * Φ.kraus r * B

lemma compress_apply {n m n' m' : ℕ} (A : Matrix (Fin m') (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n') ℝ) (Φ : RealCPMap n m) (X : Matrix (Fin n') (Fin n') ℝ) :
    (Φ.compress A B).apply X = A * Φ.apply (B * X * Bᵀ) * Aᵀ := by
  simp only [compress, apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.transpose_mul,
    Matrix.mul_assoc]
  rfl

lemma compress_applyC {n m n' m' : ℕ} (A : Matrix (Fin m') (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n') ℝ) (Φ : RealCPMap n m) (X : Matrix (Fin n') (Fin n') ℂ) :
    (Φ.compress A B).applyC X =
      A.map Complex.ofReal * Φ.applyC (B.map Complex.ofReal * X * (B.map Complex.ofReal)ᴴ) *
        (A.map Complex.ofReal)ᴴ := by
  have hmul : ∀ r, (Φ.compress A B).krausC r =
      A.map Complex.ofReal * Φ.krausC r * B.map Complex.ofReal := by
    intro r
    simp only [compress, krausC]
    ext i j
    simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  simp only [applyC, hmul, Matrix.conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_assoc]
  rfl

/-- Permanence of real IPT under composition. -/
theorem IsRealIPT.comp {n m k : ℕ} {Ψ : RealCPMap m k} {Φ : RealCPMap n m}
    (_hΨ : Ψ.IsRealIPT) (hΦ : Φ.IsRealIPT) : (Ψ.comp Φ).IsRealIPT := by
  rw [isRealIPT_iff_apply_transpose] at hΦ ⊢
  intro X
  rw [comp_apply, comp_apply, hΦ X]

/-- Permanence of real IPT under addition. -/
theorem IsRealIPT.add {n m : ℕ} {Φ Ψ : RealCPMap n m}
    (hΦ : Φ.IsRealIPT) (hΨ : Ψ.IsRealIPT) : (Φ.add Ψ).IsRealIPT := by
  rw [isRealIPT_iff_apply_transpose] at hΦ hΨ ⊢
  intro X
  rw [add_apply, add_apply, hΦ X, hΨ X]

/-- Permanence of real IPT under nonnegative scalar multiplication. -/
theorem IsRealIPT.smul {n m : ℕ} {c : ℝ} (hc : 0 ≤ c) {Φ : RealCPMap n m}
    (hΦ : Φ.IsRealIPT) : (Φ.smul c).IsRealIPT := by
  rw [isRealIPT_iff_apply_transpose] at hΦ ⊢
  intro X
  rw [smul_apply hc, smul_apply hc, hΦ X]

/-- Permanence of real IPT under Hilbert-Schmidt adjoint. -/
theorem IsRealIPT.adjoint {n m : ℕ} {Φ : RealCPMap n m} (hΦ : Φ.IsRealIPT) :
    Φ.adjoint.IsRealIPT := by
  ext ⟨p, i⟩ ⟨q, j⟩
  have h1 := congrArg (fun M => M (i, p) (j, q)) hΦ
  simp only [partialTranspose_apply, choi_apply_eq_sum_kraus] at h1 ⊢
  calc
    ∑ r : Fin Φ.adjoint.numKraus, Φ.adjoint.kraus r i q * Φ.adjoint.kraus r j p
      = ∑ r : Fin Φ.numKraus, Φ.kraus r p j * Φ.kraus r q i :=
          Finset.sum_congr rfl fun r _ => mul_comm _ _
    _ = ∑ r : Fin Φ.numKraus, Φ.kraus r p i * Φ.kraus r q j := h1

/-- Permanence of real IPT under real compression `X ↦ A * Φ(B * X * Bᵀ) * Aᵀ`. -/
theorem IsRealIPT.compress {n m n' m' : ℕ} (A : Matrix (Fin m') (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n') ℝ) {Φ : RealCPMap n m} (hΦ : Φ.IsRealIPT) :
    (Φ.compress A B).IsRealIPT := by
  rw [isRealIPT_iff_apply_transpose] at hΦ ⊢
  intro X
  rw [compress_apply, compress_apply]
  have hBT : B * Xᵀ * Bᵀ = (B * X * Bᵀ)ᵀ := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hBT, hΦ]

/-- Input-first Choi quadratic form identity for product vectors `u ⊗ v` over `ℂ`
when `Φ` is real IPT:
`⟨u ⊗ v, J(Φ) (u ⊗ v)⟩ = v* Φ̃(u u*) v`. -/
lemma choiC_quad_prod_of_ipt {n m : ℕ} {Φ : RealCPMap n m} (hΦ : Φ.IsRealIPT)
    (u : Fin n → ℂ) (v : Fin m → ℂ) :
    star (fun a : Fin n × Fin m => u a.1 * v a.2) ⬝ᵥ
        (Φ.choiC *ᵥ (fun a : Fin n × Fin m => u a.1 * v a.2)) =
      star v ⬝ᵥ (Φ.applyC (Matrix.vecMulVec u (star u)) *ᵥ v) := by
  have hT : Φ.applyC (Matrix.vecMulVec u (star u)) =
      Φ.applyC (Matrix.vecMulVec (star u) u) := by
    have heq : (Matrix.vecMulVec u (star u))ᵀ = Matrix.vecMulVec (star u) u := by
      ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
    rw [← heq, hΦ.applyC_transpose]
  rw [hT, choiC_eq_sum_vecMulVec]
  -- Reduce both sides to `∑ r, L(r) * R(r)` using matrix-vector associativity!
  have hlhs :
      star (fun a : Fin n × Fin m => u a.1 * v a.2) ⬝ᵥ
          ((∑ r : Fin Φ.numKraus,
            Matrix.vecMulVec (fun a => (krausVec (Φ.kraus r) a : ℂ))
              (star (fun a => (krausVec (Φ.kraus r) a : ℂ)))) *ᵥ
            (fun a : Fin n × Fin m => u a.1 * v a.2)) =
      ∑ r : Fin Φ.numKraus,
        (star (fun a : Fin n × Fin m => u a.1 * v a.2) ⬝ᵥ
          (fun a => (krausVec (Φ.kraus r) a : ℂ))) *
        ((fun a => (krausVec (Φ.kraus r) a : ℂ)) ⬝ᵥ
          (fun a : Fin n × Fin m => u a.1 * v a.2)) := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hvec : ∀ (k x : Fin n × Fin m → ℂ),
        Matrix.vecMulVec k (star k) *ᵥ x = (star k ⬝ᵥ x) • k := by
      intro k x; ext a
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
        Pi.star_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hvec, dotProduct_smul, smul_eq_mul, mul_comm]
    have hstar : star (fun a : Fin n × Fin m => (krausVec (Φ.kraus r) a : ℂ)) =
        fun a => (krausVec (Φ.kraus r) a : ℂ) := by
      ext a; simp
    rw [hstar]
  have hrhs :
      star v ⬝ᵥ (Φ.applyC (Matrix.vecMulVec (star u) u) *ᵥ v) =
      ∑ r : Fin Φ.numKraus,
        (star (fun a : Fin n × Fin m => u a.1 * v a.2) ⬝ᵥ
          (fun a => (krausVec (Φ.kraus r) a : ℂ))) *
        ((fun a => (krausVec (Φ.kraus r) a : ℂ)) ⬝ᵥ
          (fun a : Fin n × Fin m => u a.1 * v a.2)) := by
    simp only [applyC, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h1 : (Φ.krausC r * Matrix.vecMulVec (star u) u * (Φ.krausC r)ᴴ) *ᵥ v =
        (u ⬝ᵥ ((Φ.krausC r)ᴴ *ᵥ v)) • (Φ.krausC r *ᵥ star u) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hvv : Matrix.vecMulVec (star u) u *ᵥ ((Φ.krausC r)ᴴ *ᵥ v) =
          (u ⬝ᵥ ((Φ.krausC r)ᴴ *ᵥ v)) • star u := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hvv, Matrix.mulVec_smul]
    rw [h1, dotProduct_smul, smul_eq_mul, mul_comm]
    congr 1
    · simp only [dotProduct, Matrix.mulVec, krausC, krausVec, Matrix.map_apply,
        Pi.star_apply, star_mul', Fintype.sum_prod_type, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => by ring
    · simp only [dotProduct, Matrix.mulVec, krausC_conjTranspose, krausVec,
        Matrix.map_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => by ring
  rw [hlhs, hrhs]

end RealCPMap

/-!
## Lemma 2.1: Symmetric Gram Criterion and Complexification
-/

section SymmetricGram

/-- Construct the Kraus operators `(Q_r)_{k, i} = (M_i)_{r, k}` from matrices
`M : Fin n → Matrix (Fin R) (Fin m) ℝ`. -/
def gramKraus {n m R : ℕ} (M : Fin n → Matrix (Fin R) (Fin m) ℝ) :
    Fin R → Matrix (Fin m) (Fin n) ℝ :=
  fun r k i => M i r k

/-- The real CP map `L(X) = ∑_r Q_r X Q_rᵀ` induced by `M_0, …, M_{n-1}`. -/
def gramCPMap {n m R : ℕ} (M : Fin n → Matrix (Fin R) (Fin m) ℝ) : RealCPMap n m where
  numKraus := R
  kraus := gramKraus M

/-- Linear pencil `M(x) = ∑_i x_i M_i` over `ℝ`. -/
def pencilR {n m R : ℕ} (M : Fin n → Matrix (Fin R) (Fin m) ℝ) (u : Fin n → ℝ) :
    Matrix (Fin R) (Fin m) ℝ :=
  ∑ i : Fin n, u i • M i

/-- Complexified linear pencil `M(x) = ∑_i x_i M_i` over `ℂ`. -/
def pencilC {n m R : ℕ} (M : Fin n → Matrix (Fin R) (Fin m) ℝ) (x : Fin n → ℂ) :
    Matrix (Fin R) (Fin m) ℂ :=
  ∑ i : Fin n, x i • (M i).map Complex.ofReal

/-- Lemma 2.1(1a): `L(E_{ij}) = M_iᵀ M_j`. -/
lemma gramCPMap_apply_single {n m R : ℕ} (M : Fin n → Matrix (Fin R) (Fin m) ℝ)
    (i j : Fin n) :
    (gramCPMap M).apply (Matrix.single i j 1) = (M i)ᵀ * M j := by
  ext a b
  have h := RealCPMap.choi_apply_eq_sum_kraus (gramCPMap M) (i, a) (j, b)
  change (gramCPMap M).choi (i, a) (j, b) = ((M i)ᵀ * M j) a b
  rw [h]
  rfl

/-- Lemma 2.1(1b): If `M_iᵀ M_j = M_jᵀ M_i` for all `i, j`, then `L` is real IPT. -/
theorem gramCPMap_isRealIPT {n m R : ℕ} (M : Fin n → Matrix (Fin R) (Fin m) ℝ)
    (hSym : ∀ i j : Fin n, (M i)ᵀ * M j = (M j)ᵀ * M i) :
    (gramCPMap M).IsRealIPT := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [RealCPMap.partialTranspose_apply, RealCPMap.choi]
  rw [gramCPMap_apply_single, gramCPMap_apply_single, hSym j i]

/-- Lemma 2.1(2): Under `M_iᵀ M_j = M_jᵀ M_i`, for every `x = u + i v ∈ ℂ^n`,
`L̃(x x*) = M(x)* M(x) = (M(u)ᵀ M(u) + M(v)ᵀ M(v))_ℂ` is real symmetric PSD. -/
theorem gramCPMap_applyC_rankOne {n m R : ℕ} (M : Fin n → Matrix (Fin R) (Fin m) ℝ)
    (hSym : ∀ i j : Fin n, (M i)ᵀ * M j = (M j)ᵀ * M i) (x : Fin n → ℂ) :
    let u : Fin n → ℝ := fun i => (x i).re
    let v : Fin n → ℝ := fun i => (x i).im
    (gramCPMap M).applyC (Matrix.vecMulVec x (star x)) = (pencilC M x)ᴴ * pencilC M x ∧
    (pencilC M x)ᴴ * pencilC M x =
      ((pencilR M u)ᵀ * pencilR M u + (pencilR M v)ᵀ * pencilR M v).map Complex.ofReal := by
  intro u v
  have hSymC : ∀ i j : Fin n,
      ∀ a b : Fin m,
        (∑ r : Fin R, (M i r a : ℂ) * (M j r b : ℂ)) =
          ∑ r : Fin R, (M j r a : ℂ) * (M i r b : ℂ) := by
    intro i j a b
    have hij := congrArg (fun A => (A a b : ℂ)) (hSym i j)
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Complex.ofReal_sum, Complex.ofReal_mul] using hij
  have h1 : (gramCPMap M).applyC (Matrix.vecMulVec x (star x)) =
      (pencilC M x)ᴴ * pencilC M x := by
    ext a b
    -- LHS: `∑ r, (∑ i, M_i r a * x i) * (∑ j, M_j r b * star (x j))`
    have hlhs : (gramCPMap M).applyC (Matrix.vecMulVec x (star x)) a b =
        ∑ i : Fin n, ∑ j : Fin n,
          x i * star (x j) * ∑ r : Fin R, (M i r a : ℂ) * (M j r b : ℂ) := by
      simp only [RealCPMap.applyC, gramCPMap, RealCPMap.krausC, gramKraus, Matrix.sum_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Matrix.map_apply,
        Complex.star_def, Complex.conj_ofReal]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      calc
        ∑ r : Fin R, ∑ j : Fin n, ∑ i : Fin n,
            (M i r a : ℂ) * (x i * (starRingEnd ℂ) (x j)) * (M j r b : ℂ)
          = ∑ r : Fin R, ∑ i : Fin n, ∑ j : Fin n,
              x i * (starRingEnd ℂ) (x j) * ((M i r a : ℂ) * (M j r b : ℂ)) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i : Fin n, ∑ r : Fin R, ∑ j : Fin n,
              x i * (starRingEnd ℂ) (x j) * ((M i r a : ℂ) * (M j r b : ℂ)) := Finset.sum_comm
        _ = ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin R,
              x i * (starRingEnd ℂ) (x j) * ((M i r a : ℂ) * (M j r b : ℂ)) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [← Finset.mul_sum]
    have hrhs : ((pencilC M x)ᴴ * pencilC M x) a b =
        ∑ i : Fin n, ∑ j : Fin n,
          star (x i) * x j * ∑ r : Fin R, (M i r a : ℂ) * (M j r b : ℂ) := by
      simp only [pencilC, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply,
        Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, star_sum, star_mul',
        Complex.star_def, Complex.conj_ofReal]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      calc
        ∑ r : Fin R, ∑ i : Fin n, ∑ j : Fin n,
            (starRingEnd ℂ) (x i) * (M i r a : ℂ) * (x j * (M j r b : ℂ))
          = ∑ i : Fin n, ∑ r : Fin R, ∑ j : Fin n,
              (starRingEnd ℂ) (x i) * x j * ((M i r a : ℂ) * (M j r b : ℂ)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ =>
                Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin R,
              (starRingEnd ℂ) (x i) * x j * ((M i r a : ℂ) * (M j r b : ℂ)) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [← Finset.mul_sum]
    rw [hlhs, hrhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hSymC j i a b, mul_comm (x j)]
  have h2 : (pencilC M x)ᴴ * pencilC M x =
      ((pencilR M u)ᵀ * pencilR M u + (pencilR M v)ᵀ * pencilR M v).map Complex.ofReal := by
    have hdec : pencilC M x =
        (pencilR M u).map Complex.ofReal + Complex.I • (pencilR M v).map Complex.ofReal := by
      ext r k
      simp only [pencilC, pencilR, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.sum_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hx : x i = (u i : ℂ) + (v i : ℂ) * Complex.I := (Complex.re_add_im (x i)).symm
      rw [hx]; ring
    have hUV : (pencilR M u)ᵀ * pencilR M v = (pencilR M v)ᵀ * pencilR M u := by
      simp only [pencilR, Matrix.transpose_sum, Matrix.transpose_smul, Matrix.sum_mul,
        Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hSym j i, smul_comm]
    have hMapMul : ∀ A B : Matrix (Fin R) (Fin m) ℝ,
        ((A.map Complex.ofReal)ᴴ) * B.map Complex.ofReal = (Aᵀ * B).map Complex.ofReal := by
      intro A B
      ext a b
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
        Complex.ofReal_sum, Complex.ofReal_mul]
    rw [hdec, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      hMapMul, hMapMul, hMapMul, hMapMul, hUV]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Complex.star_def, Complex.conj_I, Complex.ofReal_add]
    ring_nf
    simp [Complex.I_sq]
  exact ⟨h1, h2⟩

/-- Kernel inclusion in Lemma 2.1(2): `M(x) w = 0 → L̃(x x*) w = 0`. -/
lemma gramCPMap_applyC_rankOne_ker {n m R : ℕ} (M : Fin n → Matrix (Fin R) (Fin m) ℝ)
    (hSym : ∀ i j : Fin n, (M i)ᵀ * M j = (M j)ᵀ * M i) (x : Fin n → ℂ) (w : Fin m → ℂ)
    (hw : pencilC M x *ᵥ w = 0) :
    (gramCPMap M).applyC (Matrix.vecMulVec x (star x)) *ᵥ w = 0 := by
  rw [(gramCPMap_applyC_rankOne M hSym x).1, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]

end SymmetricGram

/-!
## Real and Complex Separability, Entanglement Breaking, and `CSEP ∩ IPT = RSEP`
-/

section Separability

/-- Rank-1 complex product projector `(a ⊗ b)(a ⊗ b)*` on `ℂ^n ⊗ ℂ^m`. -/
def prodProjC {n m : ℕ} (a : Fin n → ℂ) (b : Fin m → ℂ) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ :=
  Matrix.vecMulVec (fun p => a p.1 * b p.2) (star (fun p => a p.1 * b p.2))

/-- Rank-1 real product projector `(a ⊗ b)(a ⊗ b)ᵀ` on `ℝ^n ⊗ ℝ^m`. -/
def prodProjR {n m : ℕ} (a : Fin n → ℝ) (b : Fin m → ℝ) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ :=
  Matrix.vecMulVec (fun p => a p.1 * b p.2) (fun p => a p.1 * b p.2)

/-- A bipartite complex matrix is `ℂ`-separable if it is a finite sum of rank-1
complex product projectors `(a_r ⊗ b_r)(a_r ⊗ b_r)*`. -/
def IsComplexSeparable {n m : ℕ} (M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ) : Prop :=
  ∃ (k : ℕ) (a : Fin k → Fin n → ℂ) (b : Fin k → Fin m → ℂ),
    M = ∑ r : Fin k, prodProjC (a r) (b r)

/-- A bipartite real matrix is `ℝ`-separable if it is a finite sum of rank-1
real product projectors `(a_r ⊗ b_r)(a_r ⊗ b_r)ᵀ`. -/
def IsRealSeparable {n m : ℕ} (M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) : Prop :=
  ∃ (k : ℕ) (a : Fin k → Fin n → ℝ) (b : Fin k → Fin m → ℝ),
    M = ∑ r : Fin k, prodProjR (a r) (b r)

/-- A real CP map is `ℂ`-entanglement breaking if its complex Choi matrix is `ℂ`-separable. -/
def RealCPMap.IsComplexEB {n m : ℕ} (Φ : RealCPMap n m) : Prop :=
  IsComplexSeparable Φ.choiC

/-- A real CP map is `ℝ`-entanglement breaking if its real Choi matrix is `ℝ`-separable. -/
def RealCPMap.IsRealEB {n m : ℕ} (Φ : RealCPMap n m) : Prop :=
  IsRealSeparable Φ.choi

lemma IsRealSeparable.toComplex {n m : ℕ} {M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (h : IsRealSeparable M) : IsComplexSeparable (M.map Complex.ofReal) := by
  rcases h with ⟨k, a, b, rfl⟩
  refine ⟨k, fun r i => (a r i : ℂ), fun r p => (b r p : ℂ), ?_⟩
  ext ⟨i, p⟩ ⟨j, q⟩
  simp [prodProjR, prodProjC, Matrix.sum_apply, Matrix.vecMulVec_apply, Complex.ofReal_sum,
    Complex.ofReal_mul]

/-- Chiribella-Davidson-Paulsen-Rahaman (2023), Proposition 9.2:
`CSEP(ℝ^n ⊗ ℝ^m) ∩ IPT(ℝ^n ⊗ ℝ^m) = RSEP(ℝ^n ⊗ ℝ^m)`. -/
theorem isRealSeparable_iff_isComplexSeparable_of_ipt {n m : ℕ}
    {M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hIPT : RealCPMap.partialTranspose M = M) :
    IsRealSeparable M ↔ IsComplexSeparable (M.map Complex.ofReal) := by
  refine ⟨IsRealSeparable.toComplex, fun hC => ?_⟩
  rcases hC with ⟨k, a, b, hM⟩
  let idxEquiv : Fin 4 × Fin k ≃ Fin (4 * k) := finProdFinEquiv
  let aR : Fin (4 * k) → Fin n → ℝ := fun idx i =>
    match (idxEquiv.symm idx).1 with
    | ⟨0, _⟩ => (a (idxEquiv.symm idx).2 i).re
    | ⟨1, _⟩ => (a (idxEquiv.symm idx).2 i).re
    | ⟨2, _⟩ => (a (idxEquiv.symm idx).2 i).im
    | ⟨3, _⟩ => (a (idxEquiv.symm idx).2 i).im
  let bR : Fin (4 * k) → Fin m → ℝ := fun idx p =>
    match (idxEquiv.symm idx).1 with
    | ⟨0, _⟩ => (b (idxEquiv.symm idx).2 p).re
    | ⟨1, _⟩ => (b (idxEquiv.symm idx).2 p).im
    | ⟨2, _⟩ => (b (idxEquiv.symm idx).2 p).re
    | ⟨3, _⟩ => (b (idxEquiv.symm idx).2 p).im
  refine ⟨4 * k, aR, bR, ?_⟩
  ext ⟨i, p⟩ ⟨j, q⟩
  have h1 : M (i, p) (j, q) = (M.map Complex.ofReal (i, p) (j, q)).re := by simp
  have h2 : M (j, p) (i, q) = (M.map Complex.ofReal (j, p) (i, q)).re := by simp
  have hpt : M (j, p) (i, q) = M (i, p) (j, q) :=
    congrArg (fun A => A (i, p) (j, q)) hIPT
  have havg : M (i, p) (j, q) =
      ((M.map Complex.ofReal (i, p) (j, q)).re + (M.map Complex.ofReal (j, p) (i, q)).re) / 2 := by
    rw [← h1, ← h2, hpt]; ring
  rw [havg, hM]
  simp only [Matrix.sum_apply, Complex.re_sum]
  rw [← Equiv.sum_comp idxEquiv]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_four]
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [aR, bR, Equiv.symm_apply_apply, prodProjR, prodProjC, Matrix.vecMulVec_apply,
    Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- On real IPT maps, `ℝ`-entanglement breaking is equivalent to `ℂ`-entanglement breaking. -/
theorem RealCPMap.isRealEB_iff_isComplexEB_of_ipt {n m : ℕ} {Φ : RealCPMap n m}
    (hIPT : Φ.IsRealIPT) : Φ.IsRealEB ↔ Φ.IsComplexEB :=
  isRealSeparable_iff_isComplexSeparable_of_ipt hIPT

/-- Positive scalar multiplication preserves `ℂ`-separability. -/
lemma IsComplexSeparable.smul {n m : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ}
    (hM : IsComplexSeparable M) : IsComplexSeparable ((c : ℂ) • M) := by
  rcases hM with ⟨k, a, b, rfl⟩
  refine ⟨k, fun r i => (Real.sqrt c : ℂ) * a r i, b, ?_⟩
  ext ⟨i, p⟩ ⟨j, q⟩
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum,
    prodProjC, Matrix.vecMulVec_apply, Pi.star_apply, star_mul']
  refine Finset.sum_congr rfl fun r _ => ?_
  have hsq : (Real.sqrt c : ℂ) * star (Real.sqrt c : ℂ) = (c : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hc]
  calc
    (c : ℂ) * (a r i * b r p * (star (a r j) * star (b r q)))
      = ((Real.sqrt c : ℂ) * star (Real.sqrt c : ℂ)) *
          (a r i * b r p * (star (a r j) * star (b r q))) := by rw [hsq]
    _ = (Real.sqrt c : ℂ) * a r i * b r p *
          (star (Real.sqrt c : ℂ) * star (a r j) * star (b r q)) := by ring

/-- Local tensor product operator `L_{B,A} = Bᵀ ⊗ A` acting on `ℂ^n ⊗ ℂ^m → ℂ^{n'} ⊗ ℂ^{m'}`. -/
private def localKronC {n m n' m' : ℕ}
    (A : Matrix (Fin m') (Fin m) ℝ) (B : Matrix (Fin n) (Fin n') ℝ) :
    Matrix (Fin n' × Fin m') (Fin n × Fin m) ℂ :=
  fun x y => (B y.1 x.1 : ℂ) * (A x.2 y.2 : ℂ)

private lemma mul_vecMulVec_conjTranspose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix κ ι ℂ) (v : ι → ℂ) :
    M * Matrix.vecMulVec v (star v) * Mᴴ = Matrix.vecMulVec (M *ᵥ v) (star (M *ᵥ v)) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul']
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private lemma compress_choiC_eq_conj {n m n' m' : ℕ}
    (A : Matrix (Fin m') (Fin m) ℝ) (B : Matrix (Fin n) (Fin n') ℝ) (Φ : RealCPMap n m) :
    (Φ.compress A B).choiC = localKronC A B * Φ.choiC * (localKronC A B)ᴴ := by
  rw [RealCPMap.choiC_eq_sum_vecMulVec, RealCPMap.choiC_eq_sum_vecMulVec,
    Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_vecMulVec_conjTranspose]
  have hv : localKronC A B *ᵥ (fun a => (RealCPMap.krausVec (Φ.kraus r) a : ℂ)) =
      fun a => (RealCPMap.krausVec ((Φ.compress A B).kraus r) a : ℂ) := by
    ext ⟨i, p⟩
    change ∑ x : Fin n × Fin m,
        ((B x.1 i : ℂ) * (A p x.2 : ℂ)) * (Φ.kraus r x.2 x.1 : ℂ) =
      (((A * Φ.kraus r * B) p i : ℝ) : ℂ)
    simp only [Fintype.sum_prod_type, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun p' _ => by ring
  rw [hv]

/-- Local compression preserves `ℂ`-separability of Choi matrices:
if `Φ` is `ℂ`-EB, then `X ↦ A Φ(B X Bᵀ) Aᵀ` is `ℂ`-EB. -/
theorem RealCPMap.IsComplexEB.compress {n m n' m' : ℕ}
    (A : Matrix (Fin m') (Fin m) ℝ) (B : Matrix (Fin n) (Fin n') ℝ)
    {Φ : RealCPMap n m} (hEB : Φ.IsComplexEB) : (Φ.compress A B).IsComplexEB := by
  rcases hEB with ⟨k, a, b, hJ⟩
  refine ⟨k, fun r => (Bᵀ).map Complex.ofReal *ᵥ a r, fun r => A.map Complex.ofReal *ᵥ b r, ?_⟩
  rw [compress_choiC_eq_conj, hJ, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [prodProjC, prodProjC, mul_vecMulVec_conjTranspose]
  have hact : localKronC A B *ᵥ (fun p => a r p.1 * b r p.2) =
      fun p => ((Bᵀ).map Complex.ofReal *ᵥ a r) p.1 * (A.map Complex.ofReal *ᵥ b r) p.2 := by
    ext ⟨i, p⟩
    simp only [localKronC, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply,
      Fintype.sum_prod_type]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun p' _ => by ring
  rw [hact]

end Separability

end RealIPT2
