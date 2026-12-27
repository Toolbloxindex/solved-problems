module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

/-!
# Basic Definitions for Zhang-Tepedelenlioglu Conjecture 1

Exact formalization of Conjecture 1 of Zhang and Tepedelenlioglu (IEEE Trans. Inf. Theory,
60(1), 72-83, 2014; arXiv:1302.1484v1, Sec. V, p. 16), together with the core matrix,
stochastic-channel, cyclic-shift, and unconstrained Euclidean least-squares infrastructure.
-/

@[expose] public section

namespace NonnegProj

open scoped Matrix BigOperators

/-- Entrywise nonnegative real matrix. -/
def NonnegMatrix {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ i j, 0 ≤ G i j

/-- Entrywise strictly positive real matrix. -/
def PosMatrix {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ i j, 0 < G i j

/-- Linear independence of the columns of `G` in `ℝ^m`. -/
def HasIndepCols {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  LinearIndependent ℝ (fun j : Fin n => fun i : Fin m => G i j)

/-- Squared Euclidean 2-norm on `ℝ^m`: `‖v‖₂² = ∑ i, (v i)²`. -/
def sqNorm {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, (v i) ^ 2

/-- Submatrix `G_{-k}` obtained by deleting column `k` from `G`. -/
def colSubmatrix {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (k : Fin n) :
    Matrix (Fin m) {j : Fin n // j ≠ k} ℝ :=
  fun i j => G i j.1

/-- Submatrix `G_S` formed by restricting `G` to columns in `S`. -/
def submatrixCols {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (S : Finset (Fin n)) :
    Matrix (Fin m) {j : Fin n // j ∈ S} ℝ :=
  fun i j => G i j.1

/-- `xhat` is a global unconstrained Euclidean least-squares minimizer of `‖b - A x‖₂²`. -/
def IsLSMinimizer {m : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix (Fin m) ι ℝ) (b : Fin m → ℝ) (xhat : ι → ℝ) : Prop :=
  ∀ x : ι → ℝ, sqNorm (b - A *ᵥ xhat) ≤ sqNorm (b - A *ᵥ x)

/-- Exact formalization of Conjecture 1 (Zhang and Tepedelenlioglu, IEEE TIT 2014):
there exists at least one column `k` of `G` such that the unconstrained Euclidean
least-squares minimizer `xhat` of `‖g_k - G_{-k} x‖₂²` has all nonnegative entries. -/
def SatisfiesConj1 {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ k : Fin n, ∃ xhat : {j : Fin n // j ≠ k} → ℝ,
    IsLSMinimizer (colSubmatrix G k) (fun i => G i k) xhat ∧ ∀ j, 0 ≤ xhat j

/-- Gram matrix `Gᵀ * G`. -/
def gram {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Gᵀ * G

/-- Orthogonal projection matrix `G * (Gᵀ * G)⁻¹ * Gᵀ` onto the column space of `G`. -/
noncomputable def orthProj {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  G * (gram G)⁻¹ * Gᵀ

/-- Row-stochastic matrix (discrete memoryless channel transition matrix). -/
def RowStochastic {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  NonnegMatrix W ∧ ∀ i, ∑ j, W i j = 1

/-- Column-stochastic matrix. -/
def ColStochastic {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  NonnegMatrix W ∧ ∀ j, ∑ i, W i j = 1

/-- Doubly stochastic matrix: entrywise nonnegative with all row and column sums equal to 1. -/
def DoublyStochastic {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  NonnegMatrix W ∧ (∀ i, ∑ j, W i j = 1) ∧ (∀ j, ∑ i, W i j = 1)

/-- All-ones matrix `J_{m, n}`. -/
def allOnes (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  fun _ _ => 1

/-- Cyclic distance `(i - j) mod n` on `Fin n`, matching `circ(c_0, ..., c_{n-1})`. -/
def cyclicDist (n : ℕ) (i j : Fin n) : ℕ :=
  (i.val + n - j.val) % n

/-- Cyclic shift matrix `C_n` satisfying `C_n e_j = e_{(j+1) mod n}`, i.e.
`(C_n)_{i, j} = δ_{i, (j+1) mod n}` (Zhang-Tepedelenlioglu Definition 4). -/
def shiftMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i.val = (j.val + 1) % n then 1 else 0

/-- Circulant matrix `circ(c_0, ..., c_{n-1})` with `(i, j)`-entry `c_{(i - j) mod n}`. -/
def circulantMat {n : ℕ} (c : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if h : 0 < n then c ⟨cyclicDist n i j, Nat.mod_lt _ h⟩ else 0

/-- A square matrix is circulant if entry `(i, j)` depends only on `(i - j) mod n`. -/
def IsCirculant {n : ℕ} (hn : 0 < n) (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, W i j = W ⟨cyclicDist n i j, Nat.mod_lt _ hn⟩ ⟨0, hn⟩

/-- Integer unimodular matrix (`det = 1`). -/
def IsUnimodularInt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  M.det = 1

/-- Shannon channel-inclusion dictionary submatrix indexed by pure output permutations
`(R_j, T_j) = (I_n, C_n^j)`, with columns `vec(K * C_n^j)` in `ℝ^{n^2}`. -/
def dictMat {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n * n)) (Fin n) ℝ :=
  fun r j =>
    let p := finProdFinEquiv.symm r
    (K * (shiftMat n) ^ j.val) p.1 p.2

/-! ### Basic Euclidean Norm and Linear Independence Lemmas -/

lemma PosMatrix.toNonneg {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℝ} (h : PosMatrix G) :
    NonnegMatrix G :=
  fun i j => le_of_lt (h i j)

lemma sqNorm_eq_dotProduct {m : ℕ} (v : Fin m → ℝ) :
    sqNorm v = v ⬝ᵥ v := by
  unfold sqNorm dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma sqNorm_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ sqNorm v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sqNorm_eq_zero_iff {m : ℕ} {v : Fin m → ℝ} : sqNorm v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    have hi : (v i) ^ 2 = 0 := by
      have hle := Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ Finset.univ) => sq_nonneg (v j))
      exact hle.mp h i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  · rintro rfl
    simp [sqNorm]

lemma sqNorm_pos_of_ne_zero {m : ℕ} {v : Fin m → ℝ} (hv : v ≠ 0) : 0 < sqNorm v :=
  lt_of_le_of_ne (sqNorm_nonneg v) (fun h => hv (sqNorm_eq_zero_iff.mp h.symm))

lemma sqNorm_smul {m : ℕ} (c : ℝ) (v : Fin m → ℝ) :
    sqNorm (c • v) = c ^ 2 * sqNorm v := by
  simp only [sqNorm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

lemma sqNorm_sub_expand {m : ℕ} (u v : Fin m → ℝ) :
    sqNorm (u - v) = sqNorm u - 2 * (u ⬝ᵥ v) + sqNorm v := by
  simp only [sqNorm, dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma sqNorm_add_expand {m : ℕ} (u v : Fin m → ℝ) :
    sqNorm (u + v) = sqNorm u + 2 * (u ⬝ᵥ v) + sqNorm v := by
  simp only [sqNorm, dotProduct, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma mulVec_eq_sum_cols {m : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix (Fin m) ι ℝ) (x : ι → ℝ) :
    A *ᵥ x = ∑ j : ι, x j • (fun i => A i j) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma linearIndependent_cols_iff_mulVec_eq_zero {m : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix (Fin m) ι ℝ) :
    LinearIndependent ℝ (fun j : ι => fun i : Fin m => A i j) ↔
      ∀ x : ι → ℝ, A *ᵥ x = 0 → x = 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h x hx
    funext j
    apply h x
    rw [← mulVec_eq_sum_cols]
    exact hx
  · intro h x hx
    have h0 : x = 0 := h x (by rw [mulVec_eq_sum_cols]; exact hx)
    intro j
    simp [h0]

lemma hasIndepCols_iff_mulVec_eq_zero {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) :
    HasIndepCols G ↔ ∀ x : Fin n → ℝ, G *ᵥ x = 0 → x = 0 :=
  linearIndependent_cols_iff_mulVec_eq_zero G

lemma hasIndepCols_colSubmatrix {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℝ}
    (hG : HasIndepCols G) (k : Fin n) :
    LinearIndependent ℝ (fun j : {j : Fin n // j ≠ k} => fun i => colSubmatrix G k i j) :=
  hG.comp Subtype.val Subtype.val_injective

lemma hasIndepCols_submatrixCols {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℝ}
    (hG : HasIndepCols G) (S : Finset (Fin n)) :
    LinearIndependent ℝ (fun j : {j : Fin n // j ∈ S} => fun i => submatrixCols G S i j) :=
  hG.comp Subtype.val Subtype.val_injective

/-! ### Normal Equations and Least-Squares Uniqueness -/

lemma dotProduct_transpose_mulVec {m : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix (Fin m) ι ℝ) (r : Fin m → ℝ) (d : ι → ℝ) :
    (Aᵀ *ᵥ r) ⬝ᵥ d = r ⬝ᵥ (A *ᵥ d) := by
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

/-- Global unconstrained least-squares minimization is equivalent to the normal equations
`Aᵀ (b - A xhat) = 0`. -/
theorem lsMinimizer_iff_normalEq {m : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix (Fin m) ι ℝ) (b : Fin m → ℝ) (xhat : ι → ℝ) :
    IsLSMinimizer A b xhat ↔ Aᵀ *ᵥ (b - A *ᵥ xhat) = 0 := by
  constructor
  · intro hmin
    classical
    let r : Fin m → ℝ := b - A *ᵥ xhat
    funext j
    by_contra hne
    set c : ℝ := (Aᵀ *ᵥ r) j
    have hc : c ≠ 0 := hne
    let d : ι → ℝ := Pi.single j (1 : ℝ)
    have hdot : r ⬝ᵥ (A *ᵥ d) = c := by
      rw [← dotProduct_transpose_mulVec]
      simp [d, c]
    by_cases hAd : sqNorm (A *ᵥ d) = 0
    · have hAd0 : A *ᵥ d = 0 := sqNorm_eq_zero_iff.mp hAd
      have : c = 0 := by rw [← hdot, hAd0, dotProduct_zero]
      exact hc this
    · have hAdpos : 0 < sqNorm (A *ᵥ d) :=
        lt_of_le_of_ne (sqNorm_nonneg _) (Ne.symm hAd)
      set t : ℝ := c / sqNorm (A *ᵥ d)
      have hle : sqNorm r ≤ sqNorm (b - A *ᵥ (xhat + t • d)) := hmin (xhat + t • d)
      have hsub : b - A *ᵥ (xhat + t • d) = r - t • (A *ᵥ d) := by
        simp [r, Matrix.mulVec_add, Matrix.mulVec_smul, sub_sub]
      have hexp : sqNorm (b - A *ᵥ (xhat + t • d)) =
          sqNorm r - 2 * (r ⬝ᵥ (t • (A *ᵥ d))) + t ^ 2 * sqNorm (A *ᵥ d) := by
        rw [hsub, sqNorm_sub_expand, sqNorm_smul]
      rw [hexp] at hle
      have hsmuldot : r ⬝ᵥ (t • (A *ᵥ d)) = t * c := by
        rw [dotProduct_smul, smul_eq_mul, hdot]
      rw [hsmuldot] at hle
      have hcalc : -2 * (t * c) + t ^ 2 * sqNorm (A *ᵥ d) = -(c ^ 2 / sqNorm (A *ᵥ d)) := by
        dsimp [t]
        field_simp [ne_of_gt hAdpos]
        ring
      have hneg : -(c ^ 2 / sqNorm (A *ᵥ d)) < 0 := by
        have : 0 < c ^ 2 / sqNorm (A *ᵥ d) := div_pos (sq_pos_of_ne_zero hc) hAdpos
        linarith
      linarith
  · intro hnorm x
    let r : Fin m → ℝ := b - A *ᵥ xhat
    let d : ι → ℝ := x - xhat
    have hsub : b - A *ᵥ x = r - A *ᵥ d := by
      simp [r, d, Matrix.mulVec_sub]
    have hexp : sqNorm (b - A *ᵥ x) = sqNorm r - 2 * (r ⬝ᵥ (A *ᵥ d)) + sqNorm (A *ᵥ d) := by
      rw [hsub, sqNorm_sub_expand]
    have hdot : r ⬝ᵥ (A *ᵥ d) = 0 := by
      rw [← dotProduct_transpose_mulVec, hnorm, zero_dotProduct]
    have hnn := sqNorm_nonneg (A *ᵥ d)
    change sqNorm r ≤ sqNorm (b - A *ᵥ x)
    linarith

/-- Pythagorean decomposition around any least-squares minimizer. -/
theorem lsMinimizer_pythagoras {m : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix (Fin m) ι ℝ) (b : Fin m → ℝ) {xhat : ι → ℝ}
    (hhat : IsLSMinimizer A b xhat) (x : ι → ℝ) :
    sqNorm (b - A *ᵥ x) = sqNorm (b - A *ᵥ xhat) + sqNorm (A *ᵥ (xhat - x)) := by
  have hnorm := (lsMinimizer_iff_normalEq A b xhat).mp hhat
  have hsub : b - A *ᵥ x = (b - A *ᵥ xhat) + A *ᵥ (xhat - x) := by
    simp [Matrix.mulVec_sub]
  rw [hsub, sqNorm_add_expand]
  have hdot : (b - A *ᵥ xhat) ⬝ᵥ (A *ᵥ (xhat - x)) = 0 := by
    rw [← dotProduct_transpose_mulVec, hnorm, zero_dotProduct]
  rw [hdot]
  ring

/-- Uniqueness of the unconstrained least-squares minimizer under full column rank. -/
theorem lsMinimizer_unique {m : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix (Fin m) ι ℝ) (hA : LinearIndependent ℝ (fun j => fun i => A i j))
    (b : Fin m → ℝ) {x₁ x₂ : ι → ℝ}
    (h₁ : IsLSMinimizer A b x₁) (h₂ : IsLSMinimizer A b x₂) : x₁ = x₂ := by
  have heq : sqNorm (b - A *ᵥ x₁) = sqNorm (b - A *ᵥ x₂) :=
    le_antisymm (h₁ x₂) (h₂ x₁)
  have hpyth := lsMinimizer_pythagoras A b h₁ x₂
  have hzero : sqNorm (A *ᵥ (x₁ - x₂)) = 0 := by linarith
  have hmul : A *ᵥ (x₁ - x₂) = 0 := sqNorm_eq_zero_iff.mp hzero
  have hdiff : x₁ - x₂ = 0 := (linearIndependent_cols_iff_mulVec_eq_zero A).mp hA _ hmul
  exact sub_eq_zero.mp hdiff

lemma lsMinimizer_mulVec {m : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix (Fin m) ι ℝ) (y : ι → ℝ) :
    IsLSMinimizer A (A *ᵥ y) y := by
  rw [lsMinimizer_iff_normalEq]
  simp

lemma lsMinimizer_add_mulVec {m : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix (Fin m) ι ℝ) (b : Fin m → ℝ) (y xhat : ι → ℝ) :
    IsLSMinimizer A (b + A *ᵥ y) (xhat + y) ↔ IsLSMinimizer A b xhat := by
  rw [lsMinimizer_iff_normalEq, lsMinimizer_iff_normalEq]
  have h : b + A *ᵥ y - A *ᵥ (xhat + y) = b - A *ᵥ xhat := by
    rw [Matrix.mulVec_add]
    abel
  rw [h]

lemma lsMinimizer_smul {m : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix (Fin m) ι ℝ) (b : Fin m → ℝ) (c : ℝ) {xhat : ι → ℝ}
    (h : IsLSMinimizer A b xhat) :
    IsLSMinimizer A (c • b) (c • xhat) := by
  rw [lsMinimizer_iff_normalEq] at h ⊢
  have hsub : c • b - A *ᵥ (c • xhat) = c • (b - A *ᵥ xhat) := by
    rw [Matrix.mulVec_smul, smul_sub]
  rw [hsub, Matrix.mulVec_smul, h, smul_zero]

end NonnegProj
