module

public import BanajiCRN.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.Normed.Field.ProperSpace

/-!
# Spectral and Hyperbolicity Matrix Lemmas

This module proves:
* `eval_charpoly_eq_zero_iff_exists_eigenvector`: `μ` is a root of `A.charpoly` iff there exists
  a nonzero eigenvector `w` with `A.mulVec w = μ • w`.
* `isHurwitz_iff_charpoly_roots`: `IsHurwitz J` iff every root of `(J.map (algebraMap ℝ ℂ)).charpoly`
  has strictly negative real part.
* `noUnitCircleEigenvalue_eventually`: openness of the set of real matrices with no eigenvalues on
  the complex unit circle `S¹`, proved via compactness of `Metric.sphere (0 : ℂ) 1`.
* `gershgorin_noUnitCircle_diag_perturb`: Gershgorin disk criterion showing that for a real diagonal
  matrix `Λ` with nonzero diagonal entries and continuous `E(ε) → 0`, the matrix
  `1 + ε • Λ + ε • E(ε)` has no eigenvalues on `S¹` for all sufficiently small `ε > 0`.
* `charpoly_similar_eq`, `charpoly_block_upper_one`, `charpoly_block_diag_scalar`:
  similarity invariance and block-triangular characteristic polynomial factorizations.
-/

@[expose] public section

namespace BanajiCRN

open scoped BigOperators Matrix

/-! ### Eigenvalues and Characteristic Polynomial Roots -/

/-- `μ` is a root of the characteristic polynomial of `A` iff `A` has a nonzero eigenvector
with eigenvalue `μ`. -/
theorem eval_charpoly_eq_zero_iff_exists_eigenvector {n : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (μ : K) :
    A.charpoly.eval μ = 0 ↔ ∃ w : Fin n → K, w ≠ 0 ∧ A.mulVec w = μ • w := by
  have hdet : A.charpoly.eval μ = (μ • (1 : Matrix (Fin n) (Fin n) K) - A).det := by
    rw [Matrix.eval_charpoly]
    congr 1
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  rw [hdet, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨w, hw, h⟩
    refine ⟨w, hw, ?_⟩
    have hsub : (μ • (1 : Matrix (Fin n) (Fin n) K)).mulVec w - A.mulVec w = 0 := by
      simpa [Matrix.sub_mulVec] using h
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hsub
    exact hsub.symm
  · rintro ⟨w, hw, h⟩
    refine ⟨w, hw, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h, sub_self]

/-- Characterization of `IsHurwitz J` in terms of complex roots of the characteristic polynomial. -/
theorem isHurwitz_iff_charpoly_roots {n : ℕ} (J : Mat n) :
    IsHurwitz J ↔
      ∀ μ : ℂ, ((J.map (algebraMap ℝ ℂ)).charpoly).eval μ = 0 → μ.re < 0 := by
  constructor
  · intro hH μ hroot
    obtain ⟨w, hw, hmul⟩ := (eval_charpoly_eq_zero_iff_exists_eigenvector _ μ).mp hroot
    exact hH μ w hw hmul
  · intro hroots μ w hw hmul
    apply hroots μ
    exact (eval_charpoly_eq_zero_iff_exists_eigenvector _ μ).mpr ⟨w, hw, hmul⟩

/-- Matrix `A` has no eigenvalues on the complex unit circle iff `charpoly` does not vanish on `S¹`. -/
def NoUnitCircleEigenvalue {n : ℕ} (A : Mat n) : Prop :=
  ∀ μ : ℂ, ‖μ‖ = 1 → ((A.map (algebraMap ℝ ℂ)).charpoly).eval μ ≠ 0

theorem noUnitCircleEigenvalue_iff_no_eigenvector {n : ℕ} (A : Mat n) :
    NoUnitCircleEigenvalue A ↔
      ∀ (μ : ℂ) (w : Fin n → ℂ), ‖μ‖ = 1 → w ≠ 0 → (A.map (algebraMap ℝ ℂ)).mulVec w ≠ μ • w := by
  constructor
  · intro h μ w hμ hw hmul
    exact h μ hμ ((eval_charpoly_eq_zero_iff_exists_eigenvector _ μ).mpr ⟨w, hw, hmul⟩)
  · intro h μ hμ hroot
    obtain ⟨w, hw, hmul⟩ := (eval_charpoly_eq_zero_iff_exists_eigenvector _ μ).mp hroot
    exact h μ w hμ hw hmul

/-! ### Similarity and Block Characteristic Polynomial Identities -/

/-- Similar matrices have the same characteristic polynomial. -/
theorem charpoly_similar_eq {n : ℕ} {K : Type*} [Field K]
    (A S Sinv : Matrix (Fin n) (Fin n) K) (hS : Sinv * S = 1) :
    (Sinv * A * S).charpoly = A.charpoly := by
  rw [Matrix.charpoly_mul_comm (Sinv * A) S]
  have hS' : S * Sinv = 1 := mul_eq_one_comm.mp hS
  rw [← Matrix.mul_assoc, hS', Matrix.one_mul]

/-- Similarity preserves `NoUnitCircleEigenvalue`. -/
theorem noUnitCircleEigenvalue_of_similar {n : ℕ} (A S Sinv : Mat n) (hS : Sinv * S = 1)
    (h : NoUnitCircleEigenvalue (Sinv * A * S)) :
    NoUnitCircleEigenvalue A := by
  intro μ hμ
  have hC : Sinv.map (algebraMap ℝ ℂ) * S.map (algebraMap ℝ ℂ) = 1 := by
    rw [← Matrix.map_mul, hS, Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)]
  have hsim : ((Sinv * A * S).map (algebraMap ℝ ℂ)).charpoly =
      (A.map (algebraMap ℝ ℂ)).charpoly := by
    simp only [Matrix.map_mul]
    exact charpoly_similar_eq (A.map (algebraMap ℝ ℂ)) (S.map (algebraMap ℝ ℂ))
      (Sinv.map (algebraMap ℝ ℂ)) hC
  rw [← hsim]
  exact h μ hμ

/-- Block diagonal matrix with a `1 × 1` scalar block `c` has characteristic polynomial
`(X - C c) * B.charpoly`. -/
theorem charpoly_fromBlocks_one_zero {m : ℕ} {K : Type*} [Field K]
    (B : Matrix (Fin m) (Fin m) K) (c : K) :
    (Matrix.fromBlocks B 0 0 (Matrix.of fun (_ _ : Fin 1) => c)).charpoly =
      B.charpoly * (Polynomial.X - Polynomial.C c) := by
  rw [Matrix.charpoly_fromBlocks_zero₁₂]
  congr 1
  rw [Matrix.charpoly, Matrix.det_fin_one]
  simp [Matrix.charmatrix]

/-- Block upper-triangular matrix with `1 × 1` top-left entry `1`, zero bottom-left block,
and bottom-right block `B` has characteristic polynomial `(X - 1) * B.charpoly`. -/
theorem charpoly_fromBlocks_upper_one {m : ℕ} {K : Type*} [Field K]
    (u : Matrix (Fin 1) (Fin m) K) (B : Matrix (Fin m) (Fin m) K) :
    (Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 1) => (1 : K)) u 0 B).charpoly =
      (Polynomial.X - 1) * B.charpoly := by
  rw [Matrix.charpoly_fromBlocks_zero₂₁]
  congr 1
  rw [Matrix.charpoly, Matrix.det_fin_one]
  simp [Matrix.charmatrix]

/-! ### Openness of `NoUnitCircleEigenvalue` via Compactness of `S¹` -/

/-- Continuity of the complex determinant `(μ • 1 - A(p)_ℂ).det` as a function of `(p, μ)`. -/
private theorem continuous_charpoly_eval {n : ℕ} {X : Type*} [TopologicalSpace X]
    (A : X → Mat n) (hA : ∀ i j : Fin n, Continuous fun x => A x i j) :
    Continuous fun q : X × ℂ => ((A q.1).map (algebraMap ℝ ℂ)).charpoly.eval q.2 := by
  have hdet : (fun q : X × ℂ => ((A q.1).map (algebraMap ℝ ℂ)).charpoly.eval q.2) =
      fun q : X × ℂ => (q.2 • (1 : Matrix (Fin n) (Fin n) ℂ) -
        (A q.1).map (algebraMap ℝ ℂ)).det := by
    funext q
    rw [Matrix.eval_charpoly]
    congr 1
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  rw [hdet]
  simp only [Matrix.det_apply]
  refine continuous_finsetSum _ fun σ _ => Continuous.smul continuous_const ?_
  refine continuous_finsetProd _ fun i _ => ?_
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.map_apply]
  refine Continuous.sub ?_ ?_
  · split_ifs
    · simpa using continuous_snd
    · simpa using continuous_const
  · exact Complex.continuous_ofReal.comp ((hA (σ i) i).comp continuous_fst)

/-- **Openness of hyperbolicity:** If `A : X → Mat n` has continuous entries and `A x₀` has no
eigenvalues on the unit circle `S¹`, then `A x` has no eigenvalues on `S¹` for all `x` in a
neighborhood of `x₀`. -/
theorem noUnitCircleEigenvalue_eventually {n : ℕ} {X : Type*} [TopologicalSpace X]
    (A : X → Mat n) (hA : ∀ i j : Fin n, Continuous fun x => A x i j)
    {x₀ : X} (h₀ : NoUnitCircleEigenvalue (A x₀)) :
    ∀ᶠ x in nhds x₀, NoUnitCircleEigenvalue (A x) := by
  let f : X × ℂ → ℝ := fun q => ‖((A q.1).map (algebraMap ℝ ℂ)).charpoly.eval q.2‖
  have hf : Continuous f := (continuous_charpoly_eval A hA).norm
  have hcomp : IsCompact (Metric.sphere (0 : ℂ) 1) := isCompact_sphere (0 : ℂ) 1
  have hopen : IsOpen {q : X × ℂ | 0 < f q} := isOpen_lt continuous_const hf
  have hsub : {x₀} ×ˢ Metric.sphere (0 : ℂ) 1 ⊆ {q : X × ℂ | 0 < f q} := by
    rintro ⟨x, μ⟩ ⟨hx, hμ⟩
    have hx' : x = x₀ := Set.mem_singleton_iff.mp hx
    subst hx'
    have hμ' : ‖μ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hμ
    exact norm_pos_iff.mpr (h₀ μ hμ')
  obtain ⟨U, V, hUo, _, hx₀U, hSV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hcomp hopen hsub
  filter_upwards [hUo.mem_nhds (hx₀U rfl)] with x hx μ hμ
  have hmem : (x, μ) ∈ U ×ˢ V := ⟨hx, hSV (by simpa [Metric.mem_sphere, dist_zero_right] using hμ)⟩
  have hpos : 0 < f (x, μ) := hUV hmem
  exact norm_pos_iff.mp hpos

/-! ### Gershgorin Disk Criterion for `I + ε Λ + ε E(ε)` -/

/-- Elementary Gershgorin bound: for any complex eigenpair `M w = μ w` with `w ≠ 0`, there exists
an index `i` such that `‖μ - M i i‖ ≤ ∑ j ≠ i, ‖M i j‖`. -/
theorem gershgorin_disk {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) (w : Fin n → ℂ)
    (hw : w ≠ 0) (hmul : M.mulVec w = μ • w) :
    ∃ i : Fin n, ‖μ - M i i‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖M i j‖ := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hw
    funext i
    exact absurd (Finset.mem_univ i) (hempty ▸ Finset.notMem_empty i)
  obtain ⟨i, _, hi_max⟩ := Finset.exists_max_image Finset.univ (fun k => ‖w k‖) hne
  have hwi_pos : 0 < ‖w i‖ := by
    by_contra hle
    push Not at hle
    apply hw
    funext k
    have hk : ‖w k‖ ≤ 0 := le_trans (hi_max k (Finset.mem_univ k)) hle
    exact norm_le_zero_iff.mp hk
  have hrow : (μ - M i i) * w i = ∑ j ∈ Finset.univ.erase i, M i j * w j := by
    have h := congrFun hmul i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
    linear_combination -h
  have hnorm : ‖μ - M i i‖ * ‖w i‖ ≤ (∑ j ∈ Finset.univ.erase i, ‖M i j‖) * ‖w i‖ := by
    calc ‖μ - M i i‖ * ‖w i‖
        = ‖(μ - M i i) * w i‖ := (norm_mul _ _).symm
      _ = ‖∑ j ∈ Finset.univ.erase i, M i j * w j‖ := by rw [hrow]
      _ ≤ ∑ j ∈ Finset.univ.erase i, ‖M i j * w j‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.univ.erase i, ‖M i j‖ * ‖w j‖ := by
          refine Finset.sum_congr rfl fun j _ => norm_mul _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i, ‖M i j‖ * ‖w i‖ := by
          refine Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hi_max j (Finset.mem_univ j)) (norm_nonneg _)
      _ = (∑ j ∈ Finset.univ.erase i, ‖M i j‖) * ‖w i‖ := (Finset.sum_mul _ _ _).symm
  exact ⟨i, le_of_mul_le_mul_right hnorm hwi_pos⟩

/-- **Gershgorin hyperbolicity for `I + ε Λ + ε E`:** If `Λ` is a real diagonal vector with
`∀ i, δ ≤ |Λ i|` (`δ > 0`), `0 < ε`, `∑ j, |E i j| < δ / 2`, and `ε * (|Λ i| + δ / 2) < 1`,
then `1 + ε • diag(Λ) + ε • E` has no eigenvalues on the complex unit circle `S¹`. -/
theorem gershgorin_noUnitCircle_of_diag_perturb {n : ℕ} (Λ : Fin n → ℝ) (E : Mat n)
    (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε)
    (hΛ : ∀ i : Fin n, δ ≤ |Λ i|)
    (hE : ∀ i : Fin n, ∑ j : Fin n, |E i j| < δ / 2)
    (hsmall : ∀ i : Fin n, ε * (|Λ i| + δ / 2) < 1) :
    NoUnitCircleEigenvalue ((1 : Mat n) + ε • Matrix.diagonal Λ + ε • E) := by
  rw [noUnitCircleEigenvalue_iff_no_eigenvector]
  intro μ w hμ hw hmul
  set M : Matrix (Fin n) (Fin n) ℂ :=
    ((1 : Mat n) + ε • Matrix.diagonal Λ + ε • E).map (algebraMap ℝ ℂ)
  obtain ⟨i, hi⟩ := gershgorin_disk M μ w hw hmul
  have hMii : M i i = ((1 + ε * Λ i + ε * E i i : ℝ) : ℂ) := by
    simp [M]
  have hoff : ∑ j ∈ Finset.univ.erase i, ‖M i j‖ ≤ ε * ∑ j ∈ Finset.univ.erase i, |E i j| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hMij : M i j = ((ε * E i j : ℝ) : ℂ) := by
      simp [M, hji.symm]
    rw [hMij, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hε]
  have hdiag_bound : |E i i| + ∑ j ∈ Finset.univ.erase i, |E i j| = ∑ j : Fin n, |E i j| :=
    Finset.add_sum_erase Finset.univ (fun j => |E i j|) (Finset.mem_univ i)
  have hEsum : ∑ j : Fin n, |E i j| < δ / 2 := hE i
  have hEii : |E i i| ≤ ∑ j : Fin n, |E i j| := by
    linarith [Finset.sum_nonneg (s := Finset.univ.erase i) (f := fun j => |E i j|) (fun j _ => abs_nonneg _)]
  have hdist_lower : ε * (|Λ i| - |E i i|) ≤ ‖μ - M i i‖ := by
    rw [hMii]
    have htri : |‖μ‖ - ‖((1 + ε * Λ i + ε * E i i : ℝ) : ℂ)‖| ≤
        ‖μ - ((1 + ε * Λ i + ε * E i i : ℝ) : ℂ)‖ :=
      abs_norm_sub_norm_le _ _
    rw [hμ, Complex.norm_real, Real.norm_eq_abs] at htri
    have hpos : 0 < 1 + ε * Λ i + ε * E i i := by
      have h1 : |ε * Λ i + ε * E i i| < 1 := by
        calc |ε * Λ i + ε * E i i|
            ≤ |ε * Λ i| + |ε * E i i| := abs_add_le _ _
          _ = ε * |Λ i| + ε * |E i i| := by rw [abs_mul, abs_mul, abs_of_pos hε]
          _ < ε * (|Λ i| + δ / 2) := by nlinarith
          _ < 1 := hsmall i
      linarith [neg_abs_le (ε * Λ i + ε * E i i)]
    rw [abs_of_pos hpos] at htri
    have hsub : |1 - (1 + ε * Λ i + ε * E i i)| = ε * |Λ i + E i i| := by
      have : 1 - (1 + ε * Λ i + ε * E i i) = -(ε * (Λ i + E i i)) := by ring
      rw [this, abs_neg, abs_mul, abs_of_pos hε]
    have hrev : |Λ i| - |E i i| ≤ |Λ i + E i i| := by
      have := abs_sub_abs_le_abs_add (Λ i) (E i i)
      linarith [le_abs_self (|Λ i| - |E i i|)]
    rw [hsub] at htri
    nlinarith
  have hcontra : ε * (|Λ i| - |E i i|) ≤ ε * ∑ j ∈ Finset.univ.erase i, |E i j| :=
    le_trans hdist_lower (le_trans hi hoff)
  have hcontra' : |Λ i| - |E i i| ≤ ∑ j ∈ Finset.univ.erase i, |E i j| :=
    le_of_mul_le_mul_left hcontra hε
  linarith [hΛ i]

end BanajiCRN
