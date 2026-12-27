module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace DeltaMatroidULC

open Matrix Finset

/-!
# Spectral Theory for Lorentzian Hessians

This module establishes the self-contained real symmetric linear algebra needed for
Lorentzian polynomials:
- `AtMostOnePosEig` and `ExactlyOnePosEig`, defined directly via Mathlib's
  `Matrix.IsHermitian.eigenvalues`.
- Three-way equivalence between eigenvalue count `≤ 1`, nonpositivity on a codimension-one
  hyperplane, and absence of a 2D strictly positive definite subspace.
- Congruence/pullback invariance, closedness under entrywise limits, rank-one upper bound,
  and the 2x2 determinant test.
- Lemma 2.2 (`common_isotropic_row_convex`): preservation under convex combinations sharing
  a nonzero isotropic row.
- Self-contained symmetric Perron-Frobenius lemma (`symm_perron_frobenius_atMostOnePosEig`)
  for Proposition 3.1.
- Schur complement test (`schur_complement_atMostOnePosEig`) and block-diagonal partition
  matrix positive semidefiniteness (`partition_matrix_psd`) for Section 3.1.
- Explicit 3x3 and 4x4 two-positive-eigenvalue witnesses for Theorem 2.
-/

section Core

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] in
/-- Real symmetric matrix predicate (identical to `Matrix.IsHermitian` over `ℝ`). -/
lemma isHermitian_iff_transpose_eq (H : Matrix ι ι ℝ) :
    H.IsHermitian ↔ Hᵀ = H := by
  simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- A real matrix has at most one positive eigenvalue iff it is symmetric (Hermitian) and
at most one of its spectral eigenvalues (`Matrix.IsHermitian.eigenvalues`) is strictly positive. -/
def AtMostOnePosEig (H : Matrix ι ι ℝ) : Prop :=
  ∃ hH : H.IsHermitian, (Finset.univ.filter (fun k => 0 < hH.eigenvalues k)).card ≤ 1

/-- A real matrix has exactly one positive eigenvalue. -/
def ExactlyOnePosEig (H : Matrix ι ι ℝ) : Prop :=
  ∃ hH : H.IsHermitian, (Finset.univ.filter (fun k => 0 < hH.eigenvalues k)).card = 1

omit [DecidableEq ι] in
lemma bilin_symm {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (u v : ι → ℝ) :
    dotProduct u (H.mulVec v) = dotProduct v (H.mulVec u) := by
  have hT : Hᵀ = H := (isHermitian_iff_transpose_eq H).mp hH
  rw [dotProduct_mulVec, ← hT, Matrix.vecMul_transpose, dotProduct_comm, hT]

omit [DecidableEq ι] in
lemma quad_add_smul {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (u v : ι → ℝ) (a b : ℝ) :
    dotProduct (a • u + b • v) (H.mulVec (a • u + b • v)) =
      a ^ 2 * dotProduct u (H.mulVec u) +
      2 * a * b * dotProduct u (H.mulVec v) +
      b ^ 2 * dotProduct v (H.mulVec v) := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    add_dotProduct, dotProduct_add, dotProduct_add,
    smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
    dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
    bilin_symm hH v u]
  simp only [smul_eq_mul]
  ring

lemma eigenvectorUnitary_transpose_mul_self {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ * (hH.eigenvectorUnitary : Matrix ι ι ℝ) = 1 := by
  have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

lemma eigenvectorUnitary_mul_transpose_self {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix ι ι ℝ) * (hH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ = 1 := by
  have h := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

lemma spectral_quad_eq {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (v : ι → ℝ) :
    dotProduct v (H.mulVec v) =
      ∑ k : ι, hH.eigenvalues k *
        (dotProduct (⇑(hH.eigenvectorBasis k)) v) ^ 2 := by
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
  have hspec : H = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    have hs := hH.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hs
  conv_lhs => rw [hspec]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_mulVec, ← Matrix.mulVec_transpose]
  -- Now LHS = `dotProduct (Uᵀ *ᵥ v) (diagonal eigenvalues *ᵥ (Uᵀ *ᵥ v))`
  have hU : (Uᵀ *ᵥ v) = fun k => dotProduct (⇑(hH.eigenvectorBasis k)) v := by
    ext k
    simp [U, Matrix.mulVec]
  have h1 : dotProduct (Uᵀ *ᵥ v) (Matrix.diagonal hH.eigenvalues *ᵥ (Uᵀ *ᵥ v)) =
      ∑ k : ι, hH.eigenvalues k * (Uᵀ *ᵥ v) k ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [h1, hU]

lemma eigenvectorBasis_dotProduct {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (j k : ι) :
    dotProduct (⇑(hH.eigenvectorBasis j)) (⇑(hH.eigenvectorBasis k)) = if j = k then 1 else 0 := by
  have h := congrFun (congrFun (eigenvectorUnitary_transpose_mul_self hH) j) k
  simp only [Matrix.mul_apply, Matrix.one_apply] at h
  simpa [dotProduct, hH.eigenvectorUnitary_transpose_apply] using h

/-- **Three-way spectral characterization (1):** `AtMostOnePosEig H` iff `H` is symmetric and
negative semidefinite on some codimension-≤1 hyperplane `r^\perp`. -/
theorem atMostOnePosEig_iff_hyperplane (H : Matrix ι ι ℝ) :
    AtMostOnePosEig H ↔
      H.IsHermitian ∧ ∃ r : ι → ℝ, ∀ v : ι → ℝ, dotProduct r v = 0 →
        dotProduct v (H.mulVec v) ≤ 0 := by
  constructor
  · rintro ⟨hH, hcard⟩
    refine ⟨hH, ?_⟩
    by_cases hne : (Finset.univ.filter (fun k => 0 < hH.eigenvalues k)).Nonempty
    · rcases Finset.card_le_one.mp hcard with huniq
      rcases hne with ⟨k₀, hk₀⟩
      refine ⟨⇑(hH.eigenvectorBasis k₀), fun v hv => ?_⟩
      rw [spectral_quad_eq hH v]
      refine Finset.sum_nonpos fun k _ => ?_
      by_cases hk : k = k₀
      · subst hk; rw [hv]; simp
      · have hle : hH.eigenvalues k ≤ 0 := by
          by_contra hgt
          push Not at hgt
          have hmem : k ∈ Finset.univ.filter (fun j => 0 < hH.eigenvalues j) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgt⟩
          exact hk (huniq k hmem k₀ hk₀)
        exact mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg _)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨0, fun v _ => ?_⟩
      rw [spectral_quad_eq hH v]
      refine Finset.sum_nonpos fun k _ => ?_
      have hle : hH.eigenvalues k ≤ 0 := by
        by_contra hgt
        push Not at hgt
        have hmem : k ∈ Finset.univ.filter (fun j => 0 < hH.eigenvalues j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgt⟩
        rw [hne] at hmem
        exact Finset.notMem_empty k hmem
      exact mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg _)
  · rintro ⟨hH, r, hr⟩
    refine ⟨hH, ?_⟩
    by_contra hgt
    push Not at hgt
    rcases Finset.one_lt_card.mp hgt with ⟨k₁, hk₁, k₂, hk₂, hne⟩
    have hlam1 : 0 < hH.eigenvalues k₁ := (Finset.mem_filter.mp hk₁).2
    have hlam2 : 0 < hH.eigenvalues k₂ := (Finset.mem_filter.mp hk₂).2
    let u : ι → ℝ := ⇑(hH.eigenvectorBasis k₁)
    let v : ι → ℝ := ⇑(hH.eigenvectorBasis k₂)
    have hqu : dotProduct u (H.mulVec u) = hH.eigenvalues k₁ := by
      rw [hH.mulVec_eigenvectorBasis k₁, dotProduct_smul, smul_eq_mul,
        eigenvectorBasis_dotProduct hH k₁ k₁]
      simp
    have hqv : dotProduct v (H.mulVec v) = hH.eigenvalues k₂ := by
      rw [hH.mulVec_eigenvectorBasis k₂, dotProduct_smul, smul_eq_mul,
        eigenvectorBasis_dotProduct hH k₂ k₂]
      simp
    have huv : dotProduct u (H.mulVec v) = 0 := by
      rw [hH.mulVec_eigenvectorBasis k₂, dotProduct_smul, smul_eq_mul,
        eigenvectorBasis_dotProduct hH k₁ k₂, ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero]
    by_cases hru : dotProduct r u = 0
    · have := hr u hru; linarith
    · let w : ι → ℝ := (dotProduct r v) • u + (-(dotProduct r u)) • v
      have hrw : dotProduct r w = 0 := by
        simp only [w, dotProduct_add, dotProduct_smul, smul_eq_mul]
        ring
      have hqw := hr w hrw
      rw [quad_add_smul hH u v (dotProduct r v) (-(dotProduct r u)), hqu, hqv, huv] at hqw
      have hpos : 0 < (-(dotProduct r u)) ^ 2 * hH.eigenvalues k₂ :=
        mul_pos (sq_pos_of_ne_zero (neg_ne_zero.mpr hru)) hlam2
      have hnn : 0 ≤ (dotProduct r v) ^ 2 * hH.eigenvalues k₁ :=
        mul_nonneg (sq_nonneg _) hlam1.le
      linarith

/-- **Three-way spectral characterization (2):** `AtMostOnePosEig H` iff `H` is symmetric and
there do not exist two `H`-orthogonal vectors with strictly positive quadratic form. -/
theorem atMostOnePosEig_iff_no_two_pos_orth (H : Matrix ι ι ℝ) :
    AtMostOnePosEig H ↔
      H.IsHermitian ∧ ¬ ∃ u v : ι → ℝ,
        0 < dotProduct u (H.mulVec u) ∧
        0 < dotProduct v (H.mulVec v) ∧
        dotProduct u (H.mulVec v) = 0 := by
  constructor
  · intro h
    rcases (atMostOnePosEig_iff_hyperplane H).mp h with ⟨hH, r, hr⟩
    refine ⟨hH, ?_⟩
    rintro ⟨u, v, hqu, hqv, huv⟩
    by_cases hru : dotProduct r u = 0
    · have := hr u hru; linarith
    · let w : ι → ℝ := (dotProduct r v) • u + (-(dotProduct r u)) • v
      have hrw : dotProduct r w = 0 := by
        simp only [w, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
      have hqw := hr w hrw
      rw [quad_add_smul hH u v (dotProduct r v) (-(dotProduct r u)), huv] at hqw
      have hpos : 0 < (-(dotProduct r u)) ^ 2 * dotProduct v (H.mulVec v) :=
        mul_pos (sq_pos_of_ne_zero (neg_ne_zero.mpr hru)) hqv
      have hnn : 0 ≤ (dotProduct r v) ^ 2 * dotProduct u (H.mulVec u) :=
        mul_nonneg (sq_nonneg _) hqu.le
      linarith
  · rintro ⟨hH, hno⟩
    refine ⟨hH, ?_⟩
    by_contra hgt
    push Not at hgt
    rcases Finset.one_lt_card.mp hgt with ⟨k₁, hk₁, k₂, hk₂, hne⟩
    have hlam1 : 0 < hH.eigenvalues k₁ := (Finset.mem_filter.mp hk₁).2
    have hlam2 : 0 < hH.eigenvalues k₂ := (Finset.mem_filter.mp hk₂).2
    refine hno ⟨⇑(hH.eigenvectorBasis k₁), ⇑(hH.eigenvectorBasis k₂), ?_, ?_, ?_⟩
    · rw [hH.mulVec_eigenvectorBasis k₁, dotProduct_smul, smul_eq_mul,
        eigenvectorBasis_dotProduct hH k₁ k₁]; simpa using hlam1
    · rw [hH.mulVec_eigenvectorBasis k₂, dotProduct_smul, smul_eq_mul,
        eigenvectorBasis_dotProduct hH k₂ k₂]; simpa using hlam2
    · rw [hH.mulVec_eigenvectorBasis k₂, dotProduct_smul, smul_eq_mul,
        eigenvectorBasis_dotProduct hH k₁ k₂, ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero]

/-- **Three-way spectral characterization (3):** `AtMostOnePosEig H` iff `H` is symmetric and
no pair `(u, v)` has `uᵀ H u > 0` and `(uᵀ H u)(vᵀ H v) - (uᵀ H v)² > 0`. This open-complement
formulation makes closedness under limits immediate. -/
theorem atMostOnePosEig_iff_no_pos_two_minor (H : Matrix ι ι ℝ) :
    AtMostOnePosEig H ↔
      H.IsHermitian ∧ ¬ ∃ u v : ι → ℝ,
        0 < dotProduct u (H.mulVec u) ∧
        0 < dotProduct u (H.mulVec u) * dotProduct v (H.mulVec v) -
            (dotProduct u (H.mulVec v)) ^ 2 := by
  rw [atMostOnePosEig_iff_no_two_pos_orth]
  constructor
  · rintro ⟨hH, hno⟩
    refine ⟨hH, ?_⟩
    rintro ⟨u, v, hqu, hdet⟩
    let c : ℝ := -(dotProduct u (H.mulVec v) / dotProduct u (H.mulVec u))
    let w : ι → ℝ := (1 : ℝ) • v + c • u
    have hne : dotProduct u (H.mulVec u) ≠ 0 := hqu.ne'
    have huw : dotProduct u (H.mulVec w) = 0 := by
      simp only [w, c, one_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
      field_simp [hne]
      ring
    have hqw : 0 < dotProduct w (H.mulVec w) := by
      rw [quad_add_smul hH v u 1 c, bilin_symm hH v u]
      have hcalc : 1 ^ 2 * dotProduct v (H.mulVec v) + 2 * 1 * c * dotProduct u (H.mulVec v) +
          c ^ 2 * dotProduct u (H.mulVec u) =
          (dotProduct u (H.mulVec u) * dotProduct v (H.mulVec v) -
            (dotProduct u (H.mulVec v)) ^ 2) / dotProduct u (H.mulVec u) := by
        dsimp only [c]
        field_simp [hne]
        ring
      rw [hcalc]
      exact div_pos hdet hqu
    exact hno ⟨u, w, hqu, hqw, huw⟩
  · rintro ⟨hH, hno⟩
    refine ⟨hH, ?_⟩
    rintro ⟨u, v, hqu, hqv, huv⟩
    refine hno ⟨u, v, hqu, ?_⟩
    rw [huv, sq, mul_zero, sub_zero]
    exact mul_pos hqu hqv

/-- Congruence / pullback `Tᵀ * H * T` preserves `AtMostOnePosEig`. -/
lemma atMostOnePosEig_congr {H : Matrix ι ι ℝ} (h : AtMostOnePosEig H) (T : Matrix ι κ ℝ) :
    AtMostOnePosEig (Tᵀ * H * T) := by
  rcases (atMostOnePosEig_iff_hyperplane H).mp h with ⟨hH, r, hr⟩
  rw [atMostOnePosEig_iff_hyperplane]
  have hHT : Hᵀ = H := (isHermitian_iff_transpose_eq H).mp hH
  refine ⟨(isHermitian_iff_transpose_eq _).mpr (by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hHT,
      Matrix.mul_assoc]), Tᵀ.mulVec r, fun v hv => ?_⟩
  have hrTv : dotProduct r (T.mulVec v) = 0 := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simpa [dotProduct_comm] using hv
  have hq := hr (T.mulVec v) hrTv
  have heq : dotProduct v ((Tᵀ * H * T).mulVec v) = dotProduct (T.mulVec v) (H.mulVec (T.mulVec v)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec, Matrix.vecMul_transpose]
  rwa [heq]

/-- Principal submatrix preservation (Cauchy interlacing for one positive eigenvalue). -/
lemma atMostOnePosEig_submatrix {H : Matrix ι ι ℝ} (h : AtMostOnePosEig H) (f : κ → ι) :
    AtMostOnePosEig (H.submatrix f f) := by
  let T : Matrix ι κ ℝ := Matrix.of fun i j => if f j = i then 1 else 0
  have hEq : Tᵀ * H * T = H.submatrix f f := by
    ext j k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, T, Matrix.of_apply]
    have h1 : ∀ a : ι, (∑ b : ι, (if f j = b then (1 : ℝ) else 0) * H b a) = H (f j) a := by
      intro a
      rw [Finset.sum_eq_single (f j)]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro hf; exact absurd (Finset.mem_univ _) hf
    simp_rw [h1]
    rw [Finset.sum_eq_single (f k)]
    · simp
    · intro a _ ha; simp [ha.symm]
    · intro hf; exact absurd (Finset.mem_univ _) hf
  rw [← hEq]
  exact atMostOnePosEig_congr h T

/-- Scaling by a nonnegative scalar preserves `AtMostOnePosEig`. -/
lemma atMostOnePosEig_smul {H : Matrix ι ι ℝ} (h : AtMostOnePosEig H) {c : ℝ} (hc : 0 ≤ c) :
    AtMostOnePosEig (c • H) := by
  rcases (atMostOnePosEig_iff_hyperplane H).mp h with ⟨hH, r, hr⟩
  rw [atMostOnePosEig_iff_hyperplane]
  refine ⟨(isHermitian_iff_transpose_eq _).mpr (by
    rw [Matrix.transpose_smul, (isHermitian_iff_transpose_eq H).mp hH]), r, fun v hv => ?_⟩
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos hc (hr v hv)

lemma atMostOnePosEig_zero : AtMostOnePosEig (0 : Matrix ι ι ℝ) := by
  rw [atMostOnePosEig_iff_hyperplane]
  exact ⟨(isHermitian_iff_transpose_eq _).mpr Matrix.transpose_zero, 0, fun _ _ => by simp⟩

lemma tendsto_finset_sum_real {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℕ → ℝ) (L : α → ℝ)
    (hf : ∀ a ∈ s, Filter.Tendsto (f a) Filter.atTop (nhds (L a))) :
    Filter.Tendsto (fun m => ∑ a ∈ s, f a m) Filter.atTop (nhds (∑ a ∈ s, L a)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

lemma tendsto_finset_prod_real {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℕ → ℝ) (L : α → ℝ)
    (hf : ∀ a ∈ s, Filter.Tendsto (f a) Filter.atTop (nhds (L a))) :
    Filter.Tendsto (fun m => ∏ a ∈ s, f a m) Filter.atTop (nhds (∏ a ∈ s, L a)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- Closedness of `AtMostOnePosEig` under entrywise convergence. -/
theorem atMostOnePosEig_of_tendsto {Hseq : ℕ → Matrix ι ι ℝ} {H : Matrix ι ι ℝ}
    (hseq : ∀ m, AtMostOnePosEig (Hseq m))
    (hlim : ∀ i j, Filter.Tendsto (fun m => Hseq m i j) Filter.atTop (nhds (H i j))) :
    AtMostOnePosEig H := by
  rw [atMostOnePosEig_iff_no_pos_two_minor]
  have hsymm : H.IsHermitian := by
    rw [isHermitian_iff_transpose_eq]
    ext i j
    have h1 := hlim j i
    have h2 : Filter.Tendsto (fun m => Hseq m j i) Filter.atTop (nhds (H i j)) := by
      have heq : (fun m => Hseq m j i) = (fun m => Hseq m i j) := by
        ext m
        have hHm : (Hseq m)ᵀ = Hseq m := (isHermitian_iff_transpose_eq _).mp (hseq m).1
        exact congrFun (congrFun hHm i) j
      rw [heq]; exact hlim i j
    exact tendsto_nhds_unique h1 h2
  refine ⟨hsymm, ?_⟩
  rintro ⟨u, v, hqu, hdet⟩
  have hbilin_lim : ∀ x y : ι → ℝ,
      Filter.Tendsto (fun m => dotProduct x ((Hseq m).mulVec y))
        Filter.atTop (nhds (dotProduct x (H.mulVec y))) := by
    intro x y
    simp only [dotProduct, Matrix.mulVec]
    refine tendsto_finset_sum_real (Finset.univ : Finset ι) _ _ fun i _ => ?_
    refine Filter.Tendsto.const_mul (x i) ?_
    refine tendsto_finset_sum_real (Finset.univ : Finset ι) _ _ fun j _ => ?_
    exact (hlim i j).mul_const (y j)
  have h1 := hbilin_lim u u
  have h2 := hbilin_lim v v
  have h3 := hbilin_lim u v
  have hdet_lim : Filter.Tendsto
      (fun m => dotProduct u ((Hseq m).mulVec u) * dotProduct v ((Hseq m).mulVec v) -
        (dotProduct u ((Hseq m).mulVec v)) ^ 2)
      Filter.atTop
      (nhds (dotProduct u (H.mulVec u) * dotProduct v (H.mulVec v) -
        (dotProduct u (H.mulVec v)) ^ 2)) :=
    (h1.mul h2).sub (h3.pow 2)
  have hev1 : ∀ᶠ m in Filter.atTop, 0 < dotProduct u ((Hseq m).mulVec u) :=
    h1.eventually (lt_mem_nhds hqu)
  have hev2 : ∀ᶠ m in Filter.atTop,
      0 < dotProduct u ((Hseq m).mulVec u) * dotProduct v ((Hseq m).mulVec v) -
        (dotProduct u ((Hseq m).mulVec v)) ^ 2 :=
    hdet_lim.eventually (lt_mem_nhds hdet)
  rcases (hev1.and hev2).exists with ⟨m, hm1, hm2⟩
  exact ((atMostOnePosEig_iff_no_pos_two_minor (Hseq m)).mp (hseq m)).2 ⟨u, v, hm1, hm2⟩

/-- If `AtMostOnePosEig H` and `vᵀ H v > 0` for some `v`, then `H` has **exactly one**
positive eigenvalue. -/
theorem exactlyOnePosEig_of_atMostOne_of_pos {H : Matrix ι ι ℝ}
    (h : AtMostOnePosEig H) {v : ι → ℝ} (hv : 0 < dotProduct v (H.mulVec v)) :
    ExactlyOnePosEig H := by
  rcases h with ⟨hH, hle⟩
  refine ⟨hH, ?_⟩
  have hpos : 0 < (Finset.univ.filter (fun k => 0 < hH.eigenvalues k)).card := by
    rw [Finset.card_pos]
    by_contra hnone
    rw [Finset.not_nonempty_iff_eq_empty] at hnone
    have hle0 : dotProduct v (H.mulVec v) ≤ 0 := by
      rw [spectral_quad_eq hH v]
      refine Finset.sum_nonpos fun k _ => ?_
      have hk : hH.eigenvalues k ≤ 0 := by
        by_contra hgt
        push Not at hgt
        have hmem : k ∈ Finset.univ.filter (fun j => 0 < hH.eigenvalues j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgt⟩
        rw [hnone] at hmem
        exact Finset.notMem_empty k hmem
      exact mul_nonpos_of_nonpos_of_nonneg hk (sq_nonneg _)
    linarith
  omega

/-- A `2 × 2` symmetric matrix with nonnegative diagonal and at most one positive eigenvalue has
nonpositive determinant: `H 0 0 * H 1 1 ≤ (H 0 1)^2`. -/
lemma atMostOnePosEig_two_by_two {H : Matrix (Fin 2) (Fin 2) ℝ}
    (h : AtMostOnePosEig H) (h00 : 0 ≤ H 0 0) (_h11 : 0 ≤ H 1 1) :
    H 0 0 * H 1 1 ≤ (H 0 1) ^ 2 := by
  rcases (atMostOnePosEig_iff_no_pos_two_minor H).mp h with ⟨_, hno⟩
  by_contra hgt
  push Not at hgt
  have h00_pos : 0 < H 0 0 := by
    rcases eq_or_lt_of_le h00 with h0 | hpos
    · rw [← h0, zero_mul] at hgt
      linarith [sq_nonneg (H 0 1)]
    · exact hpos
  let e0 : Fin 2 → ℝ := ![1, 0]
  let e1 : Fin 2 → ℝ := ![0, 1]
  have hq0 : dotProduct e0 (H.mulVec e0) = H 0 0 := by
    simp [e0, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hq1 : dotProduct e1 (H.mulVec e1) = H 1 1 := by
    simp [e1, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hq01 : dotProduct e0 (H.mulVec e1) = H 0 1 := by
    simp [e0, e1, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  exact hno ⟨e0, e1, by rwa [hq0], by rw [hq0, hq1, hq01]; linarith⟩

/-- Rank-one upper bound for a matrix with at most one positive eigenvalue: if `vᵀ H v > 0`,
then `xᵀ H x ≤ (xᵀ H v)² / (vᵀ H v)` for all `x`. -/
lemma rank_one_upper_bound {H : Matrix ι ι ℝ} (h : AtMostOnePosEig H)
    {v : ι → ℝ} (hv : 0 < dotProduct v (H.mulVec v)) (x : ι → ℝ) :
    dotProduct x (H.mulVec x) ≤
      (dotProduct x (H.mulVec v)) ^ 2 / dotProduct v (H.mulVec v) := by
  rcases (atMostOnePosEig_iff_no_pos_two_minor H).mp h with ⟨hH, hno⟩
  have hle : dotProduct v (H.mulVec v) * dotProduct x (H.mulVec x) -
      (dotProduct v (H.mulVec x)) ^ 2 ≤ 0 := by
    by_contra hgt
    push Not at hgt
    exact hno ⟨v, x, hv, hgt⟩
  rw [bilin_symm hH v x] at hle
  rw [le_div_iff₀ hv]
  linarith

/-! ## Lemma 2.2: Common isotropic row of Lorentzian Hessians -/

/-- A single symmetric matrix `H` with `AtMostOnePosEig H` and a nonzero isotropic row
`H e = r ≠ 0`, `e · r = 0` is negative semidefinite on `r^\perp`. -/
lemma nsd_on_perp_of_isotropic_row {H : Matrix ι ι ℝ} (h : AtMostOnePosEig H)
    {e r : ι → ℝ} (hr : r ≠ 0) (hHe : H.mulVec e = r) (her : dotProduct e r = 0) :
    ∀ v : ι → ℝ, dotProduct r v = 0 → dotProduct v (H.mulVec v) ≤ 0 := by
  rcases (atMostOnePosEig_iff_no_two_pos_orth H).mp h with ⟨hH, hno⟩
  intro v hrv
  by_contra hpos
  push Not at hpos
  -- Choose `w₀` with `w₀ · r ≠ 0` (take `w₀ = r` since `r ≠ 0`!).
  have hrr_pos : 0 < dotProduct r r := by
    have hne : ∃ i, r i ≠ 0 := Function.ne_iff.mp hr
    rcases hne with ⟨i, hi⟩
    refine Finset.sum_pos' (fun j _ => mul_self_nonneg (r j)) ⟨i, Finset.mem_univ i, ?_⟩
    exact mul_self_pos.mpr hi
  let c : ℝ := -(dotProduct r (H.mulVec v) / dotProduct v (H.mulVec v))
  let w : ι → ℝ := (1 : ℝ) • r + c • v
  have hne_v : dotProduct v (H.mulVec v) ≠ 0 := hpos.ne'
  have hwHv : dotProduct w (H.mulVec v) = 0 := by
    simp only [w, c, one_smul, add_dotProduct, smul_dotProduct, smul_eq_mul]
    field_simp [hne_v]
    ring
  have heHv : dotProduct e (H.mulVec v) = 0 := by
    rw [bilin_symm hH e v, hHe, dotProduct_comm, hrv]
  have hwHe : dotProduct w (H.mulVec e) = dotProduct r r := by
    rw [hHe]
    simp only [w, one_smul, add_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [dotProduct_comm v r, hrv, mul_zero, add_zero]
  have heHe : dotProduct e (H.mulVec e) = 0 := by rw [hHe, her]
  -- Pick `u = a • e + 1 • w` with `a` large enough so `uᵀ H u = 2 a (r · r) + wᵀ H w > 0`.
  let a : ℝ := (1 - dotProduct w (H.mulVec w)) / (2 * dotProduct r r)
  let u : ι → ℝ := a • e + (1 : ℝ) • w
  have huHv : dotProduct u (H.mulVec v) = 0 := by
    simp only [u, one_smul, add_dotProduct, smul_dotProduct, smul_eq_mul, heHv, hwHv, mul_zero, add_zero]
  have huHu : dotProduct u (H.mulVec u) = 1 := by
    rw [quad_add_smul hH e w a 1, heHe, bilin_symm hH e w, hwHe]
    have h2rr : 2 * dotProduct r r ≠ 0 := by linarith
    dsimp only [a]
    field_simp [h2rr]
    ring
  exact hno ⟨v, u, hpos, by linarith, by rw [bilin_symm hH v u, huHv]⟩

/-- **Lemma 2.2 (`lem:common-row`):** Any nonnegative linear combination (in particular any convex
combination) of symmetric matrices with at most one positive eigenvalue that share a common
nonzero isotropic row `H_t e = r ≠ 0`, `eᵀ r = 0` still has at most one positive eigenvalue. -/
theorem common_isotropic_row_convex {τ : Type*} (s : Finset τ)
    (H : τ → Matrix ι ι ℝ) (p : τ → ℝ) (e r : ι → ℝ)
    (hH : ∀ t ∈ s, AtMostOnePosEig (H t))
    (hp : ∀ t ∈ s, 0 ≤ p t)
    (hr : r ≠ 0)
    (hHe : ∀ t ∈ s, (H t).mulVec e = r)
    (her : dotProduct e r = 0) :
    AtMostOnePosEig (∑ t ∈ s, p t • H t) := by
  rw [atMostOnePosEig_iff_hyperplane]
  refine ⟨?_, r, fun v hv => ?_⟩
  · rw [isHermitian_iff_transpose_eq, Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Matrix.transpose_smul, (isHermitian_iff_transpose_eq _).mp (hH t ht).1]
  · have hmul : (∑ t ∈ s, p t • H t).mulVec v = ∑ t ∈ s, p t • (H t).mulVec v := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hmul, dotProduct_sum]
    refine Finset.sum_nonpos fun t ht => ?_
    rw [dotProduct_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (hp t ht)
      (nsd_on_perp_of_isotropic_row (hH t ht) hr (hHe t ht) her v hv)

/-! ## Self-contained Symmetric Perron-Frobenius Lemma (for Proposition 3.1) -/

/-- **Symmetric Perron-Frobenius Lemma:** Let `Q` be a real symmetric entrywise-nonnegative matrix
having a strictly positive row `z` (`∀ j, 0 < Q z j`), a strictly positive eigenvector `u > 0`
with `Q *ᵥ u = u`, and satisfying `Q ≼ Q²` (`xᵀ Q x ≤ xᵀ Q² x` for all `x`). Then `Q` has
exactly one positive eigenvalue (and hence `AtMostOnePosEig Q`). -/
theorem symm_perron_frobenius_atMostOnePosEig {Q : Matrix ι ι ℝ}
    (hQ : Q.IsHermitian)
    (hnn : ∀ i j, 0 ≤ Q i j)
    {z : ι} (hz : ∀ j, 0 < Q z j)
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) (hQu : Q.mulVec u = u)
    (hQleQ2 : ∀ x : ι → ℝ, dotProduct x (Q.mulVec x) ≤ dotProduct x ((Q * Q).mulVec x)) :
    AtMostOnePosEig Q := by
  -- Step 1: Every eigenvector `w ≠ 0` of `Q` with eigenvalue `θ` satisfies `|θ| ≤ 1`.
  have hle_one : ∀ (θ : ℝ) (w : ι → ℝ), w ≠ 0 → Q.mulVec w = θ • w → |θ| ≤ 1 := by
    intro θ w hw hQw
    have hne_univ : (Finset.univ : Finset ι).Nonempty := ⟨z, Finset.mem_univ z⟩
    have hm := Finset.max'_mem (Finset.univ.image (fun i => |w i| / u i)) (hne_univ.image _)
    rcases Finset.mem_image.mp hm with ⟨a₀, _, ha₀_eq⟩
    let M : ℝ := |w a₀| / u a₀
    have hM_ge : ∀ b : ι, |w b| / u b ≤ M := by
      intro b
      change |w b| / u b ≤ |w a₀| / u a₀
      rw [ha₀_eq]
      exact Finset.le_max' (Finset.univ.image (fun i => |w i| / u i)) (|w b| / u b)
        (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩)
    have hM_pos : 0 < M := by
      rcases Function.ne_iff.mp hw with ⟨b, hb⟩
      exact lt_of_lt_of_le (div_pos (abs_pos.mpr hb) (hu b)) (hM_ge b)
    have h1 : |θ| * (M * u a₀) = |θ * w a₀| := by
      rw [abs_mul]
      have : M * u a₀ = |w a₀| := div_mul_cancel₀ (|w a₀|) (hu a₀).ne'
      rw [this]
    have h2 : |θ * w a₀| = |∑ b : ι, Q a₀ b * w b| := by
      have hrow := congrFun hQw a₀
      simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrArg abs hrow.symm
    have h3 : |∑ b : ι, Q a₀ b * w b| ≤ ∑ b : ι, Q a₀ b * (M * u b) := by
      calc |∑ b : ι, Q a₀ b * w b|
          ≤ ∑ b : ι, |Q a₀ b * w b| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ b : ι, Q a₀ b * |w b| := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [abs_mul, abs_of_nonneg (hnn a₀ b)]
        _ ≤ ∑ b : ι, Q a₀ b * (M * u b) := by
            refine Finset.sum_le_sum fun b _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (hnn a₀ b)
            exact (div_le_iff₀ (hu b)).mp (hM_ge b)
    have h4 : ∑ b : ι, Q a₀ b * (M * u b) = M * u a₀ := by
      have hrow := congrFun hQu a₀
      simp only [Matrix.mulVec, dotProduct] at hrow
      calc ∑ b : ι, Q a₀ b * (M * u b)
          = M * ∑ b : ι, Q a₀ b * u b := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
        _ = M * u a₀ := by rw [hrow]
    have hMu_pos : 0 < M * u a₀ := mul_pos hM_pos (hu a₀)
    have hfinal : |θ| * (M * u a₀) ≤ 1 * (M * u a₀) := by linarith
    exact le_of_mul_le_mul_right hfinal hMu_pos
  -- Step 2: Any vector `w` with `Q *ᵥ w = w` is a scalar multiple of `u`.
  have heig_one_unique : ∀ (w : ι → ℝ), Q.mulVec w = w → ∃ c : ℝ, w = c • u := by
    intro w hQw
    have hne_univ : (Finset.univ : Finset ι).Nonempty := ⟨z, Finset.mem_univ z⟩
    have hm := Finset.max'_mem (Finset.univ.image (fun i => w i / u i)) (hne_univ.image _)
    rcases Finset.mem_image.mp hm with ⟨a₀, _, ha₀_eq⟩
    let c : ℝ := w a₀ / u a₀
    have hc_ge : ∀ b : ι, w b / u b ≤ c := by
      intro b
      change w b / u b ≤ w a₀ / u a₀
      rw [ha₀_eq]
      exact Finset.le_max' (Finset.univ.image (fun i => w i / u i)) (w b / u b)
        (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩)
    let y : ι → ℝ := c • u - w
    have hy_nn : ∀ b : ι, 0 ≤ y b := by
      intro b
      simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have := (div_le_iff₀ (hu b)).mp (hc_ge b)
      linarith
    have hy_a0 : y a₀ = 0 := by
      simp only [y, c, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ (hu a₀).ne', sub_self]
    have hQy : Q.mulVec y = y := by
      simp only [y, Matrix.mulVec_sub, Matrix.mulVec_smul, hQu, hQw]
    have hQa0z_pos : 0 < Q a₀ z := by
      have hT : Qᵀ = Q := (isHermitian_iff_transpose_eq Q).mp hQ
      have : Q a₀ z = Q z a₀ := congrFun (congrFun hT z) a₀
      rw [this]; exact hz a₀
    have hy_z : y z = 0 := by
      have hrow := congrFun hQy a₀
      rw [hy_a0] at hrow
      simp only [Matrix.mulVec, dotProduct] at hrow
      have hterm_le : Q a₀ z * y z ≤ ∑ b : ι, Q a₀ b * y b :=
        Finset.single_le_sum (fun b _ => mul_nonneg (hnn a₀ b) (hy_nn b)) (Finset.mem_univ z)
      rw [hrow] at hterm_le
      have hprod_nn : 0 ≤ Q a₀ z * y z := mul_nonneg hQa0z_pos.le (hy_nn z)
      have hprod_0 : Q a₀ z * y z = 0 := le_antisymm hterm_le hprod_nn
      exact (mul_eq_zero.mp hprod_0).resolve_left hQa0z_pos.ne'
    have hy_all : ∀ b : ι, y b = 0 := by
      intro b
      have hrow := congrFun hQy z
      rw [hy_z] at hrow
      simp only [Matrix.mulVec, dotProduct] at hrow
      have hterm_le : Q z b * y b ≤ ∑ j : ι, Q z j * y j :=
        Finset.single_le_sum (fun j _ => mul_nonneg (hnn z j) (hy_nn j)) (Finset.mem_univ b)
      rw [hrow] at hterm_le
      have hprod_nn : 0 ≤ Q z b * y b := mul_nonneg (hz b).le (hy_nn b)
      have hprod_0 : Q z b * y b = 0 := le_antisymm hterm_le hprod_nn
      exact (mul_eq_zero.mp hprod_0).resolve_left (hz b).ne'
    refine ⟨c, ?_⟩
    ext b
    have := hy_all b
    simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    linarith
  -- Step 3: Every positive eigenvalue of `Q` equals `1`, and its eigenvector is a multiple of `u`.
  refine ⟨hQ, ?_⟩
  refine Finset.card_le_one.mpr ?_
  intro k₁ hk₁ k₂ hk₂
  by_contra hne
  have h1_pos : 0 < hQ.eigenvalues k₁ := (Finset.mem_filter.mp hk₁).2
  have h2_pos : 0 < hQ.eigenvalues k₂ := (Finset.mem_filter.mp hk₂).2
  have heig_is_one : ∀ k : ι, 0 < hQ.eigenvalues k →
      ∃ c : ℝ, c ≠ 0 ∧ (⇑(hQ.eigenvectorBasis k) : ι → ℝ) = c • u := by
    intro k hk_pos
    let w : ι → ℝ := ⇑(hQ.eigenvectorBasis k)
    have hww : dotProduct w w = 1 := by
      simpa [w] using eigenvectorBasis_dotProduct hQ k k
    have hw_ne : w ≠ 0 := by
      intro h0; rw [h0, dotProduct_zero] at hww; linarith
    have hQw : Q.mulVec w = hQ.eigenvalues k • w := hQ.mulVec_eigenvectorBasis k
    have hle1 : hQ.eigenvalues k ≤ 1 := (abs_le.mp (hle_one _ w hw_ne hQw)).2
    have hge1 : 1 ≤ hQ.eigenvalues k := by
      have hsq := hQleQ2 w
      have hLHS : dotProduct w (Q.mulVec w) = hQ.eigenvalues k := by
        rw [hQw, dotProduct_smul, smul_eq_mul, hww, mul_one]
      have hRHS : dotProduct w ((Q * Q).mulVec w) = (hQ.eigenvalues k) ^ 2 := by
        rw [← Matrix.mulVec_mulVec, hQw, Matrix.mulVec_smul, hQw,
          dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hww]
        ring
      rw [hLHS, hRHS] at hsq
      nlinarith
    have heq1 : hQ.eigenvalues k = 1 := le_antisymm hle1 hge1
    rw [heq1, one_smul] at hQw
    rcases heig_one_unique w hQw with ⟨c, hc⟩
    have hc_ne : c ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hc; exact hw_ne hc
    exact ⟨c, hc_ne, hc⟩
  rcases heig_is_one k₁ h1_pos with ⟨c₁, hc₁, hw₁⟩
  rcases heig_is_one k₂ h2_pos with ⟨c₂, hc₂, hw₂⟩
  have horth : dotProduct (⇑(hQ.eigenvectorBasis k₁)) (⇑(hQ.eigenvectorBasis k₂)) = 0 := by
    rw [eigenvectorBasis_dotProduct hQ k₁ k₂, ite_eq_right_iff.mpr (fun h => absurd h hne)]
  rw [hw₁, hw₂, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at horth
  have huu : 0 < dotProduct u u := by
    refine Finset.sum_pos' (fun j _ => mul_self_nonneg (u j)) ⟨z, Finset.mem_univ z, ?_⟩
    exact mul_self_pos.mpr (hu z).ne'
  have hprod_ne : c₁ * (c₂ * dotProduct u u) ≠ 0 :=
    mul_ne_zero hc₁ (mul_ne_zero hc₂ huu.ne')
  exact hprod_ne horth

/-! ## Schur complement test and partition-matrix PSD lemma (Section 3.1) -/

/-- If a real symmetric matrix `H` on `Option ι` has `H none none > 0` and its scaled negative
Schur complement `K_{ij} = H none i * H none j - H none none * H (some i) (some j)` is
positive semidefinite, then `AtMostOnePosEig H`. -/
theorem schur_complement_atMostOnePosEig {H : Matrix (Option ι) (Option ι) ℝ}
    (hH : H.IsHermitian)
    (hzz : 0 < H none none)
    (hK : ∀ x : ι → ℝ, 0 ≤ ∑ i : ι, ∑ j : ι,
      x i * x j * (H none i * H none j - H none none * H (some i) (some j))) :
    AtMostOnePosEig H := by
  rw [atMostOnePosEig_iff_hyperplane]
  let r : Option ι → ℝ := fun a => H none a
  refine ⟨hH, r, fun v hv => ?_⟩
  have hHT : Hᵀ = H := (isHermitian_iff_transpose_eq H).mp hH
  have hsym : ∀ a b, H a b = H b a := fun a b => congrFun (congrFun hHT b) a
  -- `hv` says `H none none * v none + ∑ i, H none (some i) * v (some i) = 0`.
  have hlin : H none none * v none = - ∑ i : ι, H none (some i) * v (some i) := by
    have hv' : H none none * v none + ∑ i : ι, H none (some i) * v (some i) = 0 := by
      simpa [r, dotProduct, Fintype.sum_option] using hv
    linarith
  -- Compute `H none none * (vᵀ H v) = - (xᵀ K x) ≤ 0`.
  let x : ι → ℝ := fun i => v (some i)
  have hquad_exp : dotProduct v (H.mulVec v) =
      H none none * (v none) ^ 2 +
      2 * v none * (∑ i : ι, H none (some i) * x i) +
      ∑ i : ι, ∑ j : ι, x i * x j * H (some i) (some j) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_option, x]
    have h1 : ∑ i : ι, v (some i) * (H (some i) none * v none +
        ∑ j : ι, H (some i) (some j) * v (some j)) =
        v none * (∑ i : ι, H none (some i) * v (some i)) +
        ∑ i : ι, ∑ j : ι, v (some i) * v (some j) * H (some i) (some j) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsym (some i) none]; ring
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    ring
  have hscaled : H none none * dotProduct v (H.mulVec v) =
      - (∑ i : ι, ∑ j : ι, x i * x j *
        (H none (some i) * H none (some j) - H none none * H (some i) (some j))) := by
    rw [hquad_exp]
    have hS : (∑ i : ι, H none (some i) * x i) ^ 2 =
        ∑ i : ι, ∑ j : ι, x i * x j * (H none (some i) * H none (some j)) := by
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hKsplit : ∑ i : ι, ∑ j : ι, x i * x j *
        (H none (some i) * H none (some j) - H none none * H (some i) (some j)) =
        (∑ i : ι, H none (some i) * x i) ^ 2 -
        H none none * ∑ i : ι, ∑ j : ι, x i * x j * H (some i) (some j) := by
      rw [hS, Finset.mul_sum]
      simp_rw [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hKsplit]
    have hlin' : H none none * v none = - ∑ i : ι, H none (some i) * x i := hlin
    nlinarith [hlin']
  have hKnn : 0 ≤ ∑ i : ι, ∑ j : ι, x i * x j *
      (H none (some i) * H none (some j) - H none none * H (some i) (some j)) := hK x
  nlinarith

lemma sq_sum_le_card_mul_sum_sq_real {γ : Type*} (s : Finset γ) (f : γ → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  have hnn : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have hexp : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      2 * ((s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 - (∑ x ∈ s, f x) ^ 2) := by
    have h1 : ∀ x y : γ, (f x - f y) ^ 2 = f x ^ 2 - 2 * (f x * f y) + f y ^ 2 :=
      fun x y => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ x ∈ s, ∑ y ∈ s, 2 * (f x * f y) = 2 * (∑ x ∈ s, f x) ^ 2 := by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
    have h3 : ∑ x ∈ s, (s.card : ℝ) * f x ^ 2 = (s.card : ℝ) * ∑ x ∈ s, f x ^ 2 := by
      rw [Finset.mul_sum]
    rw [h2, h3]
    ring
  linarith

/-- **Equation (3.3) (`eq:partition-mat`):** For any equivalence relation on a finite type `β` of
cardinality `m` and any `q ∈ [0, 1]`, the matrix `m (q I + (1 - q) B) - J_m` is positive
semidefinite. -/
theorem partition_matrix_psd {β : Type*} [Fintype β] [DecidableEq β]
    (rel : β → β → Prop) [DecidableRel rel] (hrel : Equivalence rel)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (v : β → ℝ) :
    0 ≤ ∑ i : β, ∑ j : β, v i * v j *
      ((Fintype.card β : ℝ) *
        (q * (if i = j then (1 : ℝ) else 0) + (1 - q) * (if rel i j then (1 : ℝ) else 0)) - 1) := by
  let m : ℝ := Fintype.card β
  -- Part 1: `m I - J_m ⪰ 0` by Cauchy-Schwarz: `(∑ v_i)² ≤ m ∑ v_i²`.
  have hI : (∑ i : β, v i) ^ 2 ≤ m * ∑ i : β, (v i) ^ 2 := by
    simpa [m] using sq_sum_le_card_mul_sum_sq_real (Finset.univ : Finset β) v
  -- Part 2: `m B - J_m ⪰ 0`: group `β` into equivalence classes `C_i = {j | rel i j}`.
  let cls : β → Finset β := fun i => Finset.univ.filter (fun j => rel i j)
  let parts : Finset (Finset β) := Finset.univ.image cls
  have hparts_card : (parts.card : ℝ) ≤ m := by
    dsimp only [m]
    have hnat : parts.card ≤ Fintype.card β :=
      (Finset.card_image_le (s := (Finset.univ : Finset β)) (f := cls)).trans (by simp)
    exact_mod_cast hnat
  have hcls_eq : ∀ i j : β, rel i j → cls i = cls j := by
    intro i j hij
    ext k
    simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hik => hrel.trans (hrel.symm hij) hik, fun hjk => hrel.trans hij hjk⟩
  have hcls_disj : ∀ C₁ ∈ parts, ∀ C₂ ∈ parts, C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro C₁ hC₁ C₂ hC₂ hne
    rcases Finset.mem_image.mp hC₁ with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨i₂, _, rfl⟩
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have h1 : rel i₁ k := (Finset.mem_filter.mp hk1).2
    have h2 : rel i₂ k := (Finset.mem_filter.mp hk2).2
    exact hne (hcls_eq i₁ i₂ (hrel.trans h1 (hrel.symm h2)))
  have hbiUnion : parts.biUnion id = Finset.univ := by
    ext i
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ⟨cls i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hrel.refl i⟩⟩
  have hsum_v : ∑ i : β, v i = ∑ C ∈ parts, ∑ i ∈ C, v i := by
    have h := Finset.sum_biUnion (s := parts) (t := id) (f := v)
      (fun C₁ h1 C₂ h2 hne => hcls_disj C₁ h1 C₂ h2 hne)
    rw [hbiUnion] at h
    exact h
  have hB_quad : ∑ i : β, ∑ j : β, v i * v j * (if rel i j then (1 : ℝ) else 0) =
      ∑ C ∈ parts, (∑ i ∈ C, v i) ^ 2 := by
    have h := Finset.sum_biUnion (s := parts) (t := id)
      (f := fun i => ∑ j : β, v i * v j * (if rel i j then (1 : ℝ) else 0))
      (fun C₁ h1 C₂ h2 hne => hcls_disj C₁ h1 C₂ h2 hne)
    rw [hbiUnion] at h
    rw [h]
    refine Finset.sum_congr rfl fun C hC => ?_
    rcases Finset.mem_image.mp hC with ⟨a, _, rfl⟩
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hai : rel a i := (Finset.mem_filter.mp hi).2
    have hci : cls a = cls i := hcls_eq a i hai
    have hfilter : ∑ j : β, v i * v j * (if rel i j then (1 : ℝ) else 0) =
        ∑ j ∈ cls i, v i * v j := by
      simp only [cls, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    rw [hfilter, ← hci]
  have hB : (∑ i : β, v i) ^ 2 ≤
      m * ∑ i : β, ∑ j : β, v i * v j * (if rel i j then (1 : ℝ) else 0) := by
    rw [hsum_v, hB_quad]
    have hcs := sq_sum_le_card_mul_sum_sq_real parts (fun C => ∑ i ∈ C, v i)
    have hnn : 0 ≤ ∑ C ∈ parts, (∑ i ∈ C, v i) ^ 2 :=
      Finset.sum_nonneg fun C _ => sq_nonneg _
    exact hcs.trans (mul_le_mul_of_nonneg_right hparts_card hnn)
  -- Combine with convex weights `q` and `1 - q`.
  have hI_quad : ∑ i : β, ∑ j : β, v i * v j * (if i = j then (1 : ℝ) else 0) =
      ∑ i : β, (v i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [sq]
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hJ_quad : ∑ i : β, ∑ j : β, v i * v j = (∑ i : β, v i) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
  have hdecomp :
      ∑ i : β, ∑ j : β, v i * v j *
        (m * (q * (if i = j then (1 : ℝ) else 0) + (1 - q) * (if rel i j then (1 : ℝ) else 0)) - 1) =
      q * (m * ∑ i : β, (v i) ^ 2 - (∑ i : β, v i) ^ 2) +
      (1 - q) * (m * (∑ i : β, ∑ j : β, v i * v j * (if rel i j then (1 : ℝ) else 0)) -
        (∑ i : β, v i) ^ 2) := by
    rw [← hI_quad, ← hJ_quad]
    have hpt : ∀ i j : β,
        v i * v j * (m * (q * (if i = j then (1 : ℝ) else 0) +
          (1 - q) * (if rel i j then (1 : ℝ) else 0)) - 1) =
        q * m * (v i * v j * (if i = j then (1 : ℝ) else 0)) +
        (1 - q) * m * (v i * v j * (if rel i j then (1 : ℝ) else 0)) -
        (q + (1 - q)) * (v i * v j) := fun i j => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  change 0 ≤ ∑ i : β, ∑ j : β, v i * v j *
    (m * (q * (if i = j then (1 : ℝ) else 0) + (1 - q) * (if rel i j then (1 : ℝ) else 0)) - 1)
  rw [hdecomp]
  nlinarith

/-! ## Explicit 3x3 and 4x4 obstruction witnesses (for Theorem 2) -/

/-- A symmetric `3 × 3` matrix of the form `[[p, h, r], [h, 0, d], [r, d, 0]]` with `d > 0`
and `2 h r < p d` has two positive eigenvalues (fails `AtMostOnePosEig`). -/
theorem not_atMostOnePosEig_three_by_three_zero_diag {H : Matrix (Fin 3) (Fin 3) ℝ}
    {p h r d : ℝ}
    (h00 : H 0 0 = p) (h01 : H 0 1 = h) (h02 : H 0 2 = r)
    (h10 : H 1 0 = h) (h11 : H 1 1 = 0) (h12 : H 1 2 = d)
    (h20 : H 2 0 = r) (h21 : H 2 1 = d) (h22 : H 2 2 = 0)
    (hd : 0 < d) (hdet : 2 * h * r < p * d) :
    ¬ AtMostOnePosEig H := by
  intro hat
  rcases (atMostOnePosEig_iff_no_two_pos_orth H).mp hat with ⟨_, hno⟩
  let u : Fin 3 → ℝ := ![0, 1, 1]
  let v : Fin 3 → ℝ := ![d, -r, -h]
  refine hno ⟨u, v, ?_, ?_, ?_⟩
  · have hq : dotProduct u (H.mulVec u) = 2 * d := by
      simp only [u, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h11, h12, h21, h22]
      ring
    linarith
  · have hq : dotProduct v (H.mulVec v) = d * (p * d - 2 * h * r) := by
      simp only [v, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        h00, h01, h02, h10, h11, h12, h20, h21, h22]
      ring
    rw [hq]
    exact mul_pos hd (by linarith)
  · simp only [u, v, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h10, h11, h12, h20, h21, h22]
    ring

/-- A symmetric `4 × 4` block off-diagonal matrix `((0, C), (Cᵀ, 0))` with `C = ((ε, a), (b, c))`,
`a > 0`, and `ε * c < a * b` has two positive eigenvalues (fails `AtMostOnePosEig`). -/
theorem not_atMostOnePosEig_four_by_four_block {H : Matrix (Fin 4) (Fin 4) ℝ}
    {ε a b c : ℝ}
    (h00 : H 0 0 = 0) (h01 : H 0 1 = 0) (h02 : H 0 2 = ε) (h03 : H 0 3 = a)
    (h10 : H 1 0 = 0) (h11 : H 1 1 = 0) (h12 : H 1 2 = b) (h13 : H 1 3 = c)
    (h20 : H 2 0 = ε) (h21 : H 2 1 = b) (h22 : H 2 2 = 0) (h23 : H 2 3 = 0)
    (h30 : H 3 0 = a) (h31 : H 3 1 = c) (h32 : H 3 2 = 0) (h33 : H 3 3 = 0)
    (ha : 0 < a) (hdet : ε * c < a * b) :
    ¬ AtMostOnePosEig H := by
  intro hat
  rcases (atMostOnePosEig_iff_no_two_pos_orth H).mp hat with ⟨_, hno⟩
  let u : Fin 4 → ℝ := ![1, 0, 0, 1]
  let v : Fin 4 → ℝ := ![-c, a, a, -ε]
  refine hno ⟨u, v, ?_, ?_, ?_⟩
  · have hq : dotProduct u (H.mulVec u) = 2 * a := by
      simp only [u, dotProduct, Matrix.mulVec, Fin.sum_univ_four, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h00, h03, h30, h33]
      ring
    linarith
  · have hq : dotProduct v (H.mulVec v) = 2 * a * (a * b - ε * c) := by
      simp only [v, dotProduct, Matrix.mulVec, Fin.sum_univ_four, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33]
      ring
    rw [hq]
    exact mul_pos (by linarith) (by linarith)
  · simp only [u, v, dotProduct, Matrix.mulVec, Fin.sum_univ_four, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      h00, h01, h02, h03, h30, h31, h32, h33]
    ring

end Core

end DeltaMatroidULC

end
