module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Sharp Resolution of Zhang-Tepedelenlioglu Conjecture 1 and Unconditional Minimum-Residual Peeling Rescue

Challenge interface for Theorem 1, Lemma 2, Theorem 1(b), Theorem 11(a), and the
unconditional Theorem 7 peeling rescue from
[Zenodo DOI 10.5281/zenodo.25059924](https://doi.org/10.5281/zenodo.25059924),
resolving Conjecture 1 of Yuan Zhang and Cihan Tepedelenlioglu
(*IEEE Trans. Inf. Theory* 60(1), 72-83, 2014).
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

/-- Column-stochastic matrix. -/
def ColStochastic {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  NonnegMatrix W ∧ ∀ j, ∑ i, W i j = 1

/-- Doubly stochastic matrix: entrywise nonnegative with all row and column sums equal to 1. -/
def DoublyStochastic {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  NonnegMatrix W ∧ (∀ i, ∑ j, W i j = 1) ∧ (∀ j, ∑ i, W i j = 1)

/-- Cyclic distance `(i - j) mod n` on `Fin n`, matching `circ(c_0, ..., c_{n-1})`. -/
def cyclicDist (n : ℕ) (i j : Fin n) : ℕ :=
  (i.val + n - j.val) % n

/-- Cyclic shift matrix `C_n` satisfying `C_n e_j = e_{(j+1) mod n}`. -/
def shiftMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i.val = (j.val + 1) % n then 1 else 0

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

/-- Unified one-parameter doubly stochastic circulant matrix `W_n^{(α)} = α I_n + (1 - α) C_n`. -/
def unifiedCircMat (n : ℕ) (α : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  α • (1 : Matrix (Fin n) (Fin n) ℝ) + (1 - α) • shiftMat n

/-- Closed-form unconstrained least-squares projection `x^{(k)}(y)` of `G y` onto `G_{-k}`:
`(x^{(k)}(y))_j = y_j - y_k * (P_{jk} / P_{kk})`. -/
noncomputable def peelCoord {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin n → ℝ) (k : Fin n) : {j : Fin n // j ≠ k} → ℝ :=
  fun j => y j.1 - y k * ((gram G)⁻¹ j.1 k / (gram G)⁻¹ k k)

end NonnegProj

open scoped Matrix BigOperators
open NonnegProj

set_option warn.sorry false

/-- **Sharp Dimensional Dichotomy for Zhang-Tepedelenlioglu Conjecture 1:**
For every integer `n ≥ 1`, Conjecture 1 holds for all entrywise nonnegative full-column-rank
real matrices with `n` columns if and only if `n ≤ 3`. -/
theorem main_conj1_threshold (n : ℕ) (hn : 1 ≤ n) :
    (∀ (m : ℕ) (G : Matrix (Fin m) (Fin n) ℝ),
      NonnegMatrix G → HasIndepCols G → SatisfiesConj1 G) ↔ n ≤ 3 := by sorry

/-- **Lemma 2 (Inverse Gram Characterization of Conjecture 1):**
For any full-column-rank matrix `G`, `G` satisfies Conjecture 1 if and only if some column `k`
of `(Gᵀ G)⁻¹` has all off-diagonal entries `≤ 0`. -/
theorem lemma2_conj1_iff_invGram {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    (hG : HasIndepCols G) :
    SatisfiesConj1 G ↔ ∃ k : Fin n, ∀ j : Fin n, j ≠ k → (gram G)⁻¹ j k ≤ 0 := by sorry

/-- **Theorem 1(b) (Complete Disproof for Every `n ≥ 4` Across All Four Structured Classes):**
For every integer `n ≥ 4`, Conjecture 1 fails for `{0, 1}` unimodular matrices, the unified
doubly stochastic circulant family `W_n^{(α)}` for every `α ∈ (0, 1) \ {1/2}`, strictly
positive integer / column-stochastic / doubly stochastic circulant matrices, and genuine
`n² × n` Shannon channel-inclusion dictionaries `dictMat K`. -/
theorem theorem1b_complete_disproof (n : ℕ) (hn : 4 ≤ n) :
    (∃ M : Matrix (Fin n) (Fin n) ℤ,
      IsUnimodularInt M ∧ (∀ i j, M i j = 0 ∨ M i j = 1) ∧
      NonnegMatrix (M.map Int.cast) ∧ HasIndepCols (M.map Int.cast) ∧
      ¬ SatisfiesConj1 (M.map Int.cast)) ∧
    (∀ α : ℝ, 0 < α → α < 1 → α ≠ 1 / 2 →
      DoublyStochastic (unifiedCircMat n α) ∧
      IsCirculant (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) hn) (unifiedCircMat n α) ∧
      HasIndepCols (unifiedCircMat n α) ∧
      ¬ SatisfiesConj1 (unifiedCircMat n α)) ∧
    (∃ M : Matrix (Fin n) (Fin n) ℤ,
      (∀ i j, 0 < M i j) ∧ PosMatrix (M.map Int.cast) ∧
      HasIndepCols (M.map Int.cast) ∧ ¬ SatisfiesConj1 (M.map Int.cast)) ∧
    (∃ W : Matrix (Fin n) (Fin n) ℝ,
      PosMatrix W ∧ ColStochastic W ∧ HasIndepCols W ∧ ¬ SatisfiesConj1 W) ∧
    (∃ W : Matrix (Fin n) (Fin n) ℝ,
      PosMatrix W ∧ DoublyStochastic W ∧
      IsCirculant (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) hn) W ∧
      HasIndepCols W ∧ ¬ SatisfiesConj1 W) ∧
    (∃ K : Matrix (Fin n) (Fin n) ℝ,
      DoublyStochastic K ∧ IsCirculant (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) hn) K ∧
      NonnegMatrix (dictMat K) ∧ HasIndepCols (dictMat K) ∧
      gram (dictMat K) = (n : ℝ) • gram K ∧ ¬ SatisfiesConj1 (dictMat K)) := by sorry

/-- **Theorem 11(a) (Unconditional Minimum-Residual Peeling Rule):**
For ANY full-column-rank real matrix `G` (without Conjecture 1 or nonnegativity) and ANY
`y ≥ 0`, if `k*` minimizes `y_k² / P_{kk}`, then `peelCoord G y k*` is entrywise nonnegative
(and strictly positive whenever `y > 0`). -/
theorem theorem11a_min_residual_peeling_rule {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    (hG : HasIndepCols G) (y : Fin n → ℝ) (hy : ∀ j, 0 ≤ y j)
    {k_star : Fin n}
    (hmin : ∀ j : Fin n, (y k_star) ^ 2 / (gram G)⁻¹ k_star k_star ≤ (y j) ^ 2 / (gram G)⁻¹ j j) :
    (∀ j : {j : Fin n // j ≠ k_star}, 0 ≤ peelCoord G y k_star j) ∧
    ((∀ j, 0 < y j) → ∀ j : {j : Fin n // j ≠ k_star}, 0 < peelCoord G y k_star j) := by sorry

/-- **Unconditional Rescue of Zhang-Tepedelenlioglu Theorem 7 and Appendix H Lemmas 2-3:**
For ANY dictionary `A ∈ ℝ^{m × N}` (without nonnegativity or Conjecture 1) and ANY signal
`h = A_S y` supported on an `s`-element linearly independent subset `S` with `y > 0`, there
exists an ordering `e : Fin s ≃ S` with strictly positive prefix least-squares solutions,
strictly positive residual correlations at every depth `1 ≤ t ≤ s`, and exact zero residual
at depth `s`. -/
theorem theorem7_zt14_unconditional_rescue {m N s : ℕ} (hs : 1 ≤ s)
    (A : Matrix (Fin m) (Fin N) ℝ) (S : Finset (Fin N)) (hcard : S.card = s)
    (hS_indep : LinearIndependent ℝ (fun j : {j : Fin N // j ∈ S} => fun i => A i j.1))
    (y : {j : Fin N // j ∈ S} → ℝ) (hy : ∀ j, 0 < y j) :
    let h := submatrixCols A S *ᵥ y
    ∃ e : Fin s ≃ {j : Fin N // j ∈ S},
      (∀ t : ℕ, (ht1 : 1 ≤ t) → (ht2 : t ≤ s) →
        let P_t : Finset (Fin N) := (Finset.univ.filter (fun i : Fin s => i.val < t)).image (fun i => (e i).1)
        let P_prev : Finset (Fin N) := (Finset.univ.filter (fun i : Fin s => i.val < t - 1)).image (fun i => (e i).1)
        ∃ g : {j : Fin N // j ∈ P_t} → ℝ,
          IsLSMinimizer (submatrixCols A P_t) h g ∧
          (∀ j, 0 < g j) ∧
          ∀ g_prev : {j : Fin N // j ∈ P_prev} → ℝ,
            IsLSMinimizer (submatrixCols A P_prev) h g_prev →
            0 < (h - submatrixCols A P_prev *ᵥ g_prev) ⬝ᵥ
              (fun i => A i (e ⟨t - 1, Nat.lt_of_lt_of_le (Nat.sub_lt ht1 Nat.zero_lt_one) ht2⟩).1)) ∧
      (∀ g_s : {j : Fin N // j ∈ S} → ℝ,
        IsLSMinimizer (submatrixCols A S) h g_s → h - submatrixCols A S *ᵥ g_s = 0) := by sorry
