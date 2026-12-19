module

public import WoodallStrictQuarter.DualityUncrossing
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

open scoped Matrix

namespace WoodallStrictQuarter

open Digraph

/-!
# Integral Divergence Approximation and Signed-Cycle Rounding (Section 4.3: Lemma 4.3)

This module gives a completely self-contained, calculus-free proof of Lemma 4.3:
1. Rank-1 matrix determinant lemma `det (1 + w uᵀ) = 1 + uᵀ w` via block determinants.
2. Elementary weighted Cauchy-Binet formula `det (A diag(d) Aᵀ) = ∑_{|S|=|m|} (∏_{e ∈ S} d_e) det(A_S)^2`.
3. Tree minors of the reduced signed incidence matrix (`det(A_S)^2 = 1` on spanning trees, `0` otherwise).
4. Calculus-free `log det` optimality using `Real.log_le_sub_one_of_pos` and `Real.add_one_le_exp`.
5. `D⁻¹`-orthogonal quadratic rounding and compactness limit `ε ↓ 0`.
6. Signed-cycle rounding to `R : Finset E` preserving vertex divergences.
-/

section MatrixPrelims

/-- Rank-1 matrix determinant lemma: `det (1 + w uᵀ) = 1 + u ⬝ᵥ w`. -/
lemma det_one_add_vecMulVec {m : Type*} [Fintype m] [DecidableEq m]
    (w u : m → ℝ) :
    (1 + Matrix.vecMulVec w u).det = 1 + dotProduct u w := by
  let W : Matrix m Unit ℝ := Matrix.of fun i _ => w i
  let U : Matrix Unit m ℝ := Matrix.of fun _ j => u j
  have hWU : W * U = Matrix.vecMulVec w u := by
    ext i j; simp [Matrix.mul_apply, Matrix.vecMulVec_apply, W, U]
  have hUW : U * W = Matrix.of fun _ _ => dotProduct u w := by
    ext _ _; simp [Matrix.mul_apply, dotProduct, W, U]
  let M : Matrix (m ⊕ Unit) (m ⊕ Unit) ℝ := Matrix.fromBlocks 1 (-W) U 1
  have h1 : Matrix.fromBlocks (1 : Matrix m m ℝ) W 0 1 * M =
      Matrix.fromBlocks (1 + W * U) 0 U 1 := by
    dsimp only [M]
    rw [Matrix.fromBlocks_multiply]
    simp
  have h2 : Matrix.fromBlocks (1 : Matrix m m ℝ) 0 (-U) 1 * M =
      Matrix.fromBlocks 1 (-W) 0 (1 + U * W) := by
    dsimp only [M]
    rw [Matrix.fromBlocks_multiply]
    simp [add_comm]
  have hd1 := congrArg Matrix.det h1
  have hd2 := congrArg Matrix.det h2
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one,
      one_mul, one_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one] at hd1
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one,
      one_mul, one_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul] at hd2
  have hunit : (1 + U * W).det = 1 + dotProduct u w := by
    rw [Matrix.det_unique]
    simp [hUW]
  rw [← hWU, ← hd1, hd2, hunit]

/-- Rank-1 update of an invertible matrix:
`det (L + c • u uᵀ) = det L * (1 + c * u ⬝ᵥ (L⁻¹ *ᵥ u))`. -/
lemma det_add_rank_one {m : Type*} [Fintype m] [DecidableEq m]
    (L : Matrix m m ℝ) (hL : IsUnit L.det) (c : ℝ) (u : m → ℝ) :
    (L + c • Matrix.vecMulVec u u).det = L.det * (1 + c * dotProduct u (L⁻¹ *ᵥ u)) := by
  let w : m → ℝ := c • (L⁻¹ *ᵥ u)
  have hmul : L * (1 + Matrix.vecMulVec w u) = L + c • Matrix.vecMulVec u u := by
    rw [mul_add, mul_one]
    congr 1
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, w,
      Pi.smul_apply]
    have hLmul : ∑ k : m, L i k * (L⁻¹ *ᵥ u) k = u i := by
      have := congrFun (Matrix.mulVec_mulVec u L L⁻¹) i
      rw [Matrix.mul_nonsing_inv L hL, Matrix.one_mulVec] at this
      simpa [Matrix.mulVec, dotProduct] using this
    calc ∑ k : m, L i k * (c * (L⁻¹ *ᵥ u) k * u j)
        = c * (∑ k : m, L i k * (L⁻¹ *ᵥ u) k) * u j := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = c * (u i * u j) := by rw [hLmul]; ring
  rw [← hmul, Matrix.det_mul, det_one_add_vecMulVec]
  congr 1
  simp [w, dotProduct_smul]

/-- Squared minor of `A : Matrix m n ℝ` on column subset `S ⊆ n` (0 if `S.card ≠ Fintype.card m`). -/
noncomputable def minorSq {m n : Type*} [Fintype m] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (S : Finset n) : ℝ :=
  if h : S.card = Fintype.card m then
    let φ : m ≃ ↥S := (Fintype.equivOfCardEq (by rw [Fintype.card_coe, h])).symm
    (A.submatrix id (fun j : m => (φ j).1)).det ^ 2
  else 0

lemma det_sq_eq_minorSq {m n : Type*} [Fintype m] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (S : Finset n) (φ : m ≃ ↥S) :
    (A.submatrix id (fun j : m => (φ j).1)).det ^ 2 = minorSq A S := by
  have hcard : S.card = Fintype.card m := by
    rw [← Fintype.card_coe]; exact (Fintype.card_congr φ).symm
  unfold minorSq
  simp only [hcard, ↓reduceDIte]
  let φ₀ : m ≃ ↥S := (Fintype.equivOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let τ : Equiv.Perm m := φ.trans φ₀.symm
  have hsub : A.submatrix id (fun j : m => (φ j).1) =
      (A.submatrix id (fun j : m => (φ₀ j).1)).submatrix id τ := by
    ext i j
    simp [Matrix.submatrix_apply, τ]
  rw [hsub, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
      Matrix.det_transpose]
  have hsign : ((Equiv.Perm.sign τ : ℤ) : ℝ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  rw [mul_pow, hsign, one_mul]

/-- Entry formula for `A * diag d * Aᵀ`. -/
lemma mul_diagonal_mul_transpose_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (d : n → ℝ) (i j : m) :
    (A * Matrix.diagonal d * Aᵀ) i j = ∑ e : n, d e * A i e * A j e := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  ring

/-- Weighted Cauchy-Binet formula:
`det (A * diag d * Aᵀ) = ∑_{S : |S| = |m|} (∏_{e ∈ S} d e) * minorSq A S`. -/
theorem cauchy_binet_weighted {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (d : n → ℝ) :
    (A * Matrix.diagonal d * Aᵀ).det =
      ∑ S ∈ (Finset.univ : Finset n).powersetCard (Fintype.card m),
        (∏ e ∈ S, d e) * minorSq A S := by
  classical
  -- Expand determinant via `Matrix.det_apply` and distribute `∏ i, ∑ e` into `∑ f : m → n`.
  have hexp : (A * Matrix.diagonal d * Aᵀ).det =
      ∑ f : m → n, (∏ i : m, d (f i)) * (∏ i : m, A i (f i)) *
        (Matrix.of fun i j : m => A i (f j)).det := by
    rw [Matrix.det_apply]
    have h1 : ∀ σ : Equiv.Perm m,
        (Equiv.Perm.sign σ : ℤ) • ∏ i : m, (A * Matrix.diagonal d * Aᵀ) (σ i) i =
        ∑ f : m → n, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : m, (d (f i) * A (σ i) (f i) * A i (f i)) := by
      intro σ
      have hprod : ∏ i : m, (A * Matrix.diagonal d * Aᵀ) (σ i) i =
          ∏ i : m, ∑ e : n, (d e * A (σ i) e * A i e) :=
        Finset.prod_congr rfl fun i _ => mul_diagonal_mul_transpose_apply A d (σ i) i
      rw [hprod, Fintype.prod_sum, zsmul_eq_mul, Finset.mul_sum]
    have hsum1 : ∑ σ : Equiv.Perm m,
          Equiv.Perm.sign σ • ∏ i : m, (A * Matrix.diagonal d * Aᵀ) (σ i) i =
        ∑ σ : Equiv.Perm m, ∑ f : m → n, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : m, (d (f i) * A (σ i) (f i) * A i (f i)) :=
      Finset.sum_congr rfl fun σ _ => by rw [Units.smul_def, h1 σ]
    rw [hsum1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    have hprod : ∏ i : m, (d (f i) * A (σ i) (f i) * A i (f i)) =
        (∏ i : m, d (f i)) * (∏ i : m, A (σ i) (f i)) * (∏ i : m, A i (f i)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have hof : ∏ i : m, (Matrix.of fun i j : m => A i (f j)) (σ i) i = ∏ i : m, A (σ i) (f i) :=
      Finset.prod_congr rfl fun i _ => rfl
    rw [hprod, hof]
    ring
  rw [hexp]
  -- Non-injective `f` have duplicate columns, hence zero determinant.
  let injMaps : Finset (m → n) := Finset.univ.filter (fun f => Function.Injective f)
  have hrestrict : ∑ f : m → n, (∏ i : m, d (f i)) * (∏ i : m, A i (f i)) *
        (Matrix.of fun i j : m => A i (f j)).det =
      ∑ f ∈ injMaps, (∏ i : m, d (f i)) * (∏ i : m, A i (f i)) *
        (Matrix.of fun i j : m => A i (f j)).det := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun f _ hnot => ?_
    have hninj : ¬ Function.Injective f := fun hinj =>
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj⟩)
    unfold Function.Injective at hninj
    push Not at hninj
    rcases hninj with ⟨j₁, j₂, hEq, hne⟩
    have hdet0 : (Matrix.of fun i j : m => A i (f j)).det = 0 :=
      Matrix.det_zero_of_column_eq hne (fun i => by simp [hEq])
    rw [hdet0, mul_zero]
  rw [hrestrict]
  -- Group injective maps by their image `S = Finset.univ.image f`.
  have hmaps : ∀ f ∈ injMaps, Finset.univ.image f ∈
      (Finset.univ : Finset n).powersetCard (Fintype.card m) := by
    intro f hf
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hf).2, Finset.card_univ]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hScard : S.card = Fintype.card m := (Finset.mem_powersetCard.mp hS).2
  let φ : m ≃ ↥S := (Fintype.equivOfCardEq (by rw [Fintype.card_coe, hScard])).symm
  let M_S : Matrix m m ℝ := A.submatrix id (fun j : m => (φ j).1)
  have hminor : M_S.det ^ 2 = minorSq A S := det_sq_eq_minorSq A S φ
  rw [← hminor]
  -- Biject the fiber `{f ∈ injMaps | image f = S}` with `Equiv.Perm m` via `τ ↦ (i ↦ (φ (τ i)).1)`.
  have hfiber : ∑ f ∈ injMaps.filter (fun f => Finset.univ.image f = S),
        (∏ i : m, d (f i)) * (∏ i : m, A i (f i)) * (Matrix.of fun i j : m => A i (f j)).det =
      ∑ τ : Equiv.Perm m,
        (∏ e ∈ S, d e) * (∏ i : m, M_S i (τ i)) * (((Equiv.Perm.sign τ : ℤ) : ℝ) * M_S.det) := by
    refine Finset.sum_bij (fun f hf =>
      Equiv.ofBijective (fun i => φ.symm ⟨f i, by
        have hEq := (Finset.mem_filter.mp hf).2
        rw [← hEq]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)⟩) ?_) ?_ ?_ ?_ ?_
    · -- Bijectivity (follows from injectivity on same finite cardinality).
      have hinj_f : Function.Injective f := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
      have hinj : Function.Injective (fun i : m => φ.symm ⟨f i, by
          have hEq := (Finset.mem_filter.mp hf).2
          rw [← hEq]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)⟩) := by
        intro i₁ i₂ h
        have h' := congrArg (fun x => (φ x).1) h
        simp only [Equiv.apply_symm_apply] at h'
        exact hinj_f h'
      exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
    · intro _ _; exact Finset.mem_univ _
    · intro f₁ hf₁ f₂ hf₂ hEq
      funext i
      have h := congrArg (fun τ : Equiv.Perm m => (φ (τ i)).1) hEq
      change (φ (φ.symm ⟨f₁ i, _⟩)).1 = (φ (φ.symm ⟨f₂ i, _⟩)).1 at h
      simpa using h
    · intro τ _
      let f : m → n := fun i => (φ (τ i)).1
      have hf_inj : Function.Injective f := fun i₁ i₂ h =>
        τ.injective (φ.injective (Subtype.ext h))
      have hf_img : Finset.univ.image f = S := by
        ext e
        simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
        constructor
        · rintro ⟨i, rfl⟩; exact (φ (τ i)).2
        · intro he; exact ⟨τ.symm (φ.symm ⟨e, he⟩), by simp⟩
      refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_inj⟩, hf_img⟩, ?_⟩
      ext i; simp [f]
    · intro f hf
      have hf_inj : Function.Injective f := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
      have hf_img : Finset.univ.image f = S := (Finset.mem_filter.mp hf).2
      let τ : Equiv.Perm m := Equiv.ofBijective (fun i => φ.symm ⟨f i, by
        rw [← hf_img]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
        (by
          have hinj : Function.Injective (fun i : m => φ.symm ⟨f i, by
              rw [← hf_img]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)⟩) := by
            intro i₁ i₂ h
            have h' := congrArg (fun x => (φ x).1) h
            simp only [Equiv.apply_symm_apply] at h'
            exact hf_inj h'
          exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩)
      have hf_eq : ∀ i, f i = (φ (τ i)).1 := fun i => by
        change f i = (φ (φ.symm ⟨f i, _⟩)).1
        simp
      have hprod_d : ∏ i : m, d (f i) = ∏ e ∈ S, d e := by
        rw [← hf_img, Finset.prod_image (fun i₁ _ i₂ _ h => hf_inj h)]
      have hprod_A : ∏ i : m, A i (f i) = ∏ i : m, M_S i (τ i) :=
        Finset.prod_congr rfl fun i _ => by simp [M_S, hf_eq]
      have hdet_A : (Matrix.of fun i j : m => A i (f j)).det =
          ((Equiv.Perm.sign τ : ℤ) : ℝ) * M_S.det := by
        have hmat : (Matrix.of fun i j : m => A i (f j)) = M_S.submatrix id τ := by
          ext i j; simp [M_S, hf_eq]
        rw [hmat, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
            Matrix.det_transpose]
      rw [hprod_d, hprod_A, hdet_A]
  rw [hfiber]
  have hdet_tr : M_S.det = ∑ τ : Equiv.Perm m, ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ i : m, M_S i (τ i) := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun τ _ => by simp [Units.smul_def, zsmul_eq_mul]
  calc ∑ τ : Equiv.Perm m,
        (∏ e ∈ S, d e) * (∏ i : m, M_S i (τ i)) * (((Equiv.Perm.sign τ : ℤ) : ℝ) * M_S.det)
      = (∏ e ∈ S, d e) * M_S.det *
          ∑ τ : Equiv.Perm m, ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ i : m, M_S i (τ i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => by ring
    _ = (∏ e ∈ S, d e) * M_S.det ^ 2 := by rw [← hdet_tr]; ring

end MatrixPrelims

/-! ### Signed incidence matrix and tree minors -/

section IncidenceMinors

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Signed vertex-arc incidence matrix `N ∈ {-1, 0, +1}^{V × E}` with `+1` at `tail` and `-1` at `head`. -/
def incMat (D : Digraph V E) : Matrix V E ℝ :=
  Matrix.of fun v e => (if D.tail e = v then 1 else 0) - (if D.head e = v then 1 else 0)

/-- Reduced signed incidence matrix `A` obtained by deleting row `r`. -/
def redIncMat (D : Digraph V E) (r : V) : Matrix {v : V // v ≠ r} E ℝ :=
  Matrix.of fun v e => incMat D v.1 e

omit [Fintype V] [DecidableEq E] in
lemma incMat_mulVec_eq_divergence (D : Digraph V E) (X : E → ℝ) (v : V) :
    (incMat D *ᵥ X) v = D.divergence X v := by
  simp only [Matrix.mulVec, dotProduct, incMat, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_filter, Digraph.divergence]

lemma sum_incMat_mulVec (D : Digraph V E) (X : E → ℝ) :
    ∑ v : V, (incMat D *ᵥ X) v = 0 := by
  simp_rw [incMat_mulVec_eq_divergence]
  exact D.sum_divergence_univ X

lemma incMat_mulVec_r_eq_neg_sum (D : Digraph V E) (r : V) (X : E → ℝ) :
    (incMat D *ᵥ X) r = - ∑ v : {v : V // v ≠ r}, (redIncMat D r *ᵥ X) v := by
  have h0 := sum_incMat_mulVec D X
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)] at h0
  have hrest : ∑ v ∈ Finset.univ.erase r, (incMat D *ᵥ X) v =
      ∑ v : {v : V // v ≠ r}, (redIncMat D r *ᵥ X) v := by
    refine Finset.sum_bij (fun v hv => ⟨v, Finset.ne_of_mem_erase hv⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro v _; exact ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩, rfl⟩
    · intro v _; rfl
  linarith

/-- On any spanning tree `T`, the squared minor `minorSq (redIncMat D r) T = 1`. -/
lemma minorSq_redIncMat_of_tree :
    ∀ n : ℕ, ∀ {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (D : Digraph V E) (r : V) (T : Finset E),
      Fintype.card V = n → D.IsSpanningTree T → minorSq (redIncMat D r) T = 1 := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ _ _ _ r _ hV _
    have := Fintype.card_pos_iff.mpr ⟨r⟩
    omega
  | succ m ih =>
    intro V E _ _ _ _ D r T hV hT
    cases m with
    | zero =>
      -- `|V| = 1`, `{v // v ≠ r}` is empty, `T = ∅`.
      have hcardV' : Fintype.card {v : V // v ≠ r} = 0 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
      have hTcard : T.card = Fintype.card {v : V // v ≠ r} := by
        have := hT.2; omega
      let φ : {v : V // v ≠ r} ≃ ↥T := (Fintype.equivOfCardEq (by rw [Fintype.card_coe, hTcard])).symm
      rw [← det_sq_eq_minorSq (redIncMat D r) T φ]
      have : IsEmpty {v : V // v ≠ r} := Fintype.card_eq_zero_iff.mp hcardV'
      simp [Matrix.det_isEmpty]
    | succ k =>
      have hV2 : 2 ≤ Fintype.card V := by omega
      rcases hT.exists_leaf_ne hV2 r with ⟨u, hur, hcard1⟩
      rcases Finset.card_eq_one.mp hcard1 with ⟨e₀, hleaf⟩
      have he₀_mem : e₀ ∈ D.incArcsIn T u := by rw [hleaf]; exact Finset.mem_singleton_self e₀
      have he₀T : e₀ ∈ T := (Finset.mem_filter.mp he₀_mem).1
      have he₀_inc : D.tail e₀ = u ∨ D.head e₀ = u := (Finset.mem_filter.mp he₀_mem).2
      have : Nonempty V := ⟨r⟩
      have he₀_loop : D.tail e₀ ≠ D.head e₀ := hT.loopless he₀T
      -- Build the reduced leaf-erased graph `D'` on `V₁ = {v : V // v ≠ u}` with arcs `T' = T.erase e₀`.
      let V₁ := {v : V // v ≠ u}
      let E₁ := {a : E // a ∈ T.erase e₀}
      have hsub : ∀ a : E₁, D.tail a.1 ≠ u ∧ D.head a.1 ≠ u := by
        intro a
        have haT : a.1 ∈ T := Finset.mem_of_mem_erase a.2
        have hane : a.1 ≠ e₀ := Finset.ne_of_mem_erase a.2
        constructor <;> intro h
        · have : a.1 ∈ D.incArcsIn T u := Finset.mem_filter.mpr ⟨haT, Or.inl h⟩
          rw [hleaf, Finset.mem_singleton] at this; exact hane this
        · have : a.1 ∈ D.incArcsIn T u := Finset.mem_filter.mpr ⟨haT, Or.inr h⟩
          rw [hleaf, Finset.mem_singleton] at this; exact hane this
      let D' : Digraph V₁ E₁ :=
        ⟨fun a => ⟨D.tail a.1, (hsub a).1⟩, fun a => ⟨D.head a.1, (hsub a).2⟩⟩
      let r' : V₁ := ⟨r, hur.symm⟩
      have hT' : D'.IsSpanningTree Finset.univ := hT.erase_leaf hleaf
      have hcardV₁ : Fintype.card V₁ = k + 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
      have hIH : minorSq (redIncMat D' r') Finset.univ = 1 :=
        ih D' r' Finset.univ hcardV₁ hT'
      -- Choose a bijection `ψ : {v : V₁ // v ≠ r'} ≃ E₁` and extend it by `u ↦ e₀` to `φ : {v : V // v ≠ r} ≃ ↥T`.
      have hcard_V' : Fintype.card {v : V₁ // v ≠ r'} = Fintype.card E₁ := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcardV₁]
        have h1 := hT'.2
        rw [Finset.card_univ, hcardV₁] at h1
        omega
      let ψ : {v : V₁ // v ≠ r'} ≃ E₁ := Fintype.equivOfCardEq hcard_V'
      let eRow : Unit ⊕ {v : V₁ // v ≠ r'} ≃ {v : V // v ≠ r} :=
        { toFun := fun x => match x with
            | Sum.inl () => ⟨u, hur⟩
            | Sum.inr v => ⟨v.1.1, fun h => v.2 (Subtype.ext h)⟩
          invFun := fun v =>
            if h : v.1 = u then Sum.inl ()
            else Sum.inr ⟨⟨v.1, h⟩, fun h' => v.2 (congrArg Subtype.val h')⟩
          left_inv := fun x => by
            cases x with
            | inl u' => cases u'; simp
            | inr v => simp [v.1.2]
          right_inv := fun v => by
            dsimp only
            split_ifs with h
            · exact Subtype.ext h.symm
            · rfl }
      let eCol : Unit ⊕ {v : V₁ // v ≠ r'} ≃ ↥T :=
        { toFun := fun x => match x with
            | Sum.inl () => ⟨e₀, he₀T⟩
            | Sum.inr v => ⟨(ψ v).1, Finset.mem_of_mem_erase (ψ v).2⟩
          invFun := fun e =>
            if h : e.1 = e₀ then Sum.inl ()
            else Sum.inr (ψ.symm ⟨e.1, Finset.mem_erase.mpr ⟨h, e.2⟩⟩)
          left_inv := fun x => by
            cases x with
            | inl u' => cases u'; simp
            | inr v =>
              have hne : (ψ v).1 ≠ e₀ := Finset.ne_of_mem_erase (ψ v).2
              simp [hne]
          right_inv := fun e => by
            dsimp only
            split_ifs with h
            · exact Subtype.ext h.symm
            · simp }
      let φ : {v : V // v ≠ r} ≃ ↥T := eRow.symm.trans eCol
      rw [← det_sq_eq_minorSq (redIncMat D r) T φ]
      let M := (redIncMat D r).submatrix id (fun j => (φ j).1)
      have hdet_eq : M.det = (M.submatrix eRow eRow).det :=
        (Matrix.det_submatrix_equiv_self eRow M).symm
      rw [hdet_eq]
      -- Show `M.submatrix eRow eRow` is lower block triangular with `(1,1)` block `±1` and `(2,2)` block `M'`.
      let M₁₁ : Matrix Unit Unit ℝ := Matrix.of fun _ _ => incMat D u e₀
      let M₂₁ : Matrix {v : V₁ // v ≠ r'} Unit ℝ := Matrix.of fun v _ => incMat D v.1.1 e₀
      let M₂₂ : Matrix {v : V₁ // v ≠ r'} {v : V₁ // v ≠ r'} ℝ :=
        (redIncMat D' r').submatrix id (fun v => ψ v)
      have hblock : M.submatrix eRow eRow = Matrix.fromBlocks M₁₁ 0 M₂₁ M₂₂ := by
        ext x y
        cases x with
        | inl ux =>
          cases y with
          | inl uy =>
            simp [M, M₁₁, φ, eRow, eCol, redIncMat]
          | inr vy =>
            have hne := hsub (ψ vy)
            simp only [M, φ, Matrix.submatrix_apply, Equiv.trans_apply, Equiv.symm_apply_apply,
              id_eq, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
            simp [eRow, eCol, redIncMat, incMat, hne.1, hne.2]
        | inr vx =>
          cases y with
          | inl uy =>
            simp [M, M₂₁, φ, eRow, eCol, redIncMat]
          | inr vy =>
            simp only [M, M₂₂, φ, Matrix.submatrix_apply, Equiv.trans_apply, Equiv.symm_apply_apply,
              id_eq, Matrix.fromBlocks_apply₂₂]
            rcases vx with ⟨⟨vx, hvx_u⟩, hvx_r⟩
            simp [eRow, eCol, redIncMat, incMat, D', V₁]
      rw [hblock, Matrix.det_fromBlocks_zero₁₂, mul_pow]
      have hM₁₁_sq : M₁₁.det ^ 2 = 1 := by
        rw [Matrix.det_unique]
        dsimp only [M₁₁, Matrix.of_apply, incMat]
        rcases he₀_inc with ht | hh
        · have hnh : D.head e₀ ≠ u := fun h => he₀_loop (ht.trans h.symm)
          simp [ht, hnh]
        · have hnt : D.tail e₀ ≠ u := fun h => he₀_loop (h.trans hh.symm)
          simp [hh, hnt]
      have hM₂₂_sq : M₂₂.det ^ 2 = 1 := by
        let eUniv : E₁ ≃ ↥(Finset.univ : Finset E₁) :=
          { toFun := fun a => ⟨a, Finset.mem_univ a⟩
            invFun := Subtype.val
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        let ψ' : {v : V₁ // v ≠ r'} ≃ ↥(Finset.univ : Finset E₁) := ψ.trans eUniv
        have hEqM : M₂₂ = (redIncMat D' r').submatrix id (fun v => (ψ' v).1) := by
          ext i j; rfl
        rw [hEqM, det_sq_eq_minorSq (redIncMat D' r') Finset.univ ψ', hIH]
      rw [hM₁₁_sq, hM₂₂_sq, one_mul]

/-- On any non-tree subset `S` of size `|V| - 1`, `minorSq (redIncMat D r) S = 0`. -/
lemma minorSq_redIncMat_of_not_tree (D : Digraph V E) (r : V) (S : Finset E)
    (hnot : ¬ D.IsSpanningTree S) : minorSq (redIncMat D r) S = 0 := by
  unfold minorSq
  split_ifs with hcard
  · have hVcard : S.card + 1 = Fintype.card V := by
      have h1 : Fintype.card {v : V // v ≠ r} = Fintype.card V - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
      omega
    have hnotconn : ¬ D.IsWeaklyConnected S := fun hconn => hnot ⟨hconn, hVcard⟩
    unfold Digraph.IsWeaklyConnected at hnotconn
    push Not at hnotconn
    rcases hnotconn with ⟨u, v, hnuv⟩
    -- At least one of `u, v` is NOT reachable from `r` in `S`.
    have hex_nr : ∃ w : V, ¬ D.WeakReach S r w := by
      by_contra hall
      push Not at hall
      exact hnuv (weakReach_trans (weakReach_symm (hall u)) (hall v))
    rcases hex_nr with ⟨w, hnrw⟩
    let C : Finset V := D.compOf S w
    have hwC : w ∈ C := D.self_mem_compOf S w
    have hrC : r ∉ C := fun hr => hnrw (weakReach_symm (D.mem_compOf_iff.mp hr))
    have hno_cross : D.cut C ∩ S = ∅ :=
      D.cut_inter_empty_of_mem_comps (Finset.mem_image_of_mem _ (Finset.mem_univ w))
    let φ : {v : V // v ≠ r} ≃ ↥S := (Fintype.equivOfCardEq (by rw [Fintype.card_coe, hcard])).symm
    let M : Matrix {v : V // v ≠ r} {v : V // v ≠ r} ℝ :=
      (redIncMat D r).submatrix id (fun j => (φ j).1)
    let x : {v : V // v ≠ r} → ℝ := fun v => if v.1 ∈ C then 1 else 0
    have hx_ne : x ≠ 0 := by
      intro h0
      have hwr : w ≠ r := fun h => hrC (h ▸ hwC)
      have := congrFun h0 ⟨w, hwr⟩
      simp [x, hwC] at this
    have hxM : Mᵀ *ᵥ x = 0 := by
      funext j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.submatrix_apply,
        id_eq, redIncMat, Matrix.of_apply, incMat, Pi.zero_apply, x]
      let e : E := (φ j).1
      have heS : e ∈ S := (φ j).2
      have hsame : D.tail e ∈ C ↔ D.head e ∈ C := by
        constructor <;> intro h
        · by_contra hnh
          have : e ∈ D.cut C ∩ S := Finset.mem_inter.mpr ⟨Digraph.mem_cut.mpr (Or.inl ⟨h, hnh⟩), heS⟩
          rw [hno_cross] at this; exact Finset.notMem_empty e this
        · by_contra hnt
          have : e ∈ D.cut C ∩ S := Finset.mem_inter.mpr ⟨Digraph.mem_cut.mpr (Or.inr ⟨hnt, h⟩), heS⟩
          rw [hno_cross] at this; exact Finset.notMem_empty e this
      have hsplit : ∑ v : {v : V // v ≠ r},
          ((if D.tail e = v.1 then (1 : ℝ) else 0) - (if D.head e = v.1 then 1 else 0)) *
            (if v.1 ∈ C then 1 else 0) =
          (if D.tail e ∈ C then (1 : ℝ) else 0) - (if D.head e ∈ C then 1 else 0) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        congr 1
        · by_cases ht : D.tail e ∈ C
          · have htr : D.tail e ≠ r := fun h => hrC (h ▸ ht)
            have hterm : ∀ v : {v : V // v ≠ r},
                (if D.tail e = v.1 then (1 : ℝ) else 0) * (if v.1 ∈ C then 1 else 0) =
                if v = ⟨D.tail e, htr⟩ then 1 else 0 := by
              intro v
              by_cases hv : v = ⟨D.tail e, htr⟩
              · subst hv; simp [ht]
              · have hv' : D.tail e ≠ v.1 := fun h => hv (Subtype.ext h.symm)
                simp [hv, hv']
            simp [hterm, ht]
          · simp only [ht, ↓reduceIte]
            refine Finset.sum_eq_zero fun v _ => ?_
            by_cases hv : D.tail e = v.1
            · rw [← hv]; simp [ht]
            · simp [hv]
        · by_cases hh : D.head e ∈ C
          · have hhr : D.head e ≠ r := fun h => hrC (h ▸ hh)
            have hterm : ∀ v : {v : V // v ≠ r},
                (if D.head e = v.1 then (1 : ℝ) else 0) * (if v.1 ∈ C then 1 else 0) =
                if v = ⟨D.head e, hhr⟩ then 1 else 0 := by
              intro v
              by_cases hv : v = ⟨D.head e, hhr⟩
              · subst hv; simp [hh]
              · have hv' : D.head e ≠ v.1 := fun h => hv (Subtype.ext h.symm)
                simp [hv, hv']
            simp [hterm, hh]
          · simp only [hh, ↓reduceIte]
            refine Finset.sum_eq_zero fun v _ => ?_
            by_cases hv : D.head e = v.1
            · rw [← hv]; simp [hh]
            · simp [hv]
      change ∑ v : {v : V // v ≠ r},
          ((if D.tail e = v.1 then (1 : ℝ) else 0) - (if D.head e = v.1 then 1 else 0)) *
            (if v.1 ∈ C then 1 else 0) = 0
      rw [hsplit]
      by_cases ht : D.tail e ∈ C
      · simp [ht, hsame.mp ht]
      · simp [ht, mt hsame.mpr ht]
    have hdet0 : M.det = 0 := by
      rw [← Matrix.det_transpose]
      exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, hx_ne, hxM⟩
    change M.det ^ 2 = 0
    rw [hdet0, zero_pow (by norm_num)]
  · rfl

open Classical in
/-- Weighted Kirchhoff matrix-tree theorem:
`det (A * diag d * Aᵀ) = ∑_{T spanning tree} ∏_{e ∈ T} d e`. -/
theorem det_laplacian_eq_sum_trees (D : Digraph V E) (r : V) (d : E → ℝ) :
    (redIncMat D r * Matrix.diagonal d * (redIncMat D r)ᵀ).det =
      ∑ T ∈ Finset.univ.filter (fun T : Finset E => D.IsSpanningTree T), ∏ e ∈ T, d e := by
  rw [cauchy_binet_weighted]
  have hsub : Finset.univ.filter (fun T : Finset E => D.IsSpanningTree T) ⊆
      (Finset.univ : Finset E).powersetCard (Fintype.card {v : V // v ≠ r}) := by
    intro T hT
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    have h1 := (Finset.mem_filter.mp hT).2.2
    have h2 : Fintype.card {v : V // v ≠ r} = Fintype.card V - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
    omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun T hT => ?_
    rw [minorSq_redIncMat_of_tree (Fintype.card V) D r T rfl (Finset.mem_filter.mp hT).2, mul_one]
  · intro S _ hnot
    have hnt : ¬ D.IsSpanningTree S := fun hT => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)
    rw [minorSq_redIncMat_of_not_tree D r S hnt, mul_zero]

end IncidenceMinors

/-! ### Calculus-free `log det` minimization and `D⁻¹`-orthogonal rounding -/

section DivApprox

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Calculus-free effective-resistance bound: for any `p ∈ spanningTreePolytope D` and `ε > 0`,
there exist positive edge weights `d > 0` whose reduced Laplacian `L = A diag(d) Aᵀ` is
invertible and satisfies `d_e u_eᵀ L⁻¹ u_e ≤ p_e + ε` for every arc `e`. -/
theorem exists_effective_resistance_weights {D : Digraph V E} (r : V)
    (hconn : D.IsWeaklyConnectedGraph)
    {p : E → ℝ} (hp : p ∈ spanningTreePolytope D) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : E → ℝ, (∀ e, 0 < d e) ∧
      let A := redIncMat D r
      let L := A * Matrix.diagonal d * Aᵀ
      IsUnit L.det ∧
      ∀ e : E, d e * dotProduct (fun v => A v e) (L⁻¹ *ᵥ (fun v => A v e)) ≤ p e + ε := by
  classical
  let A := redIncMat D r
  let trees : Finset (Finset E) := Finset.univ.filter (fun T : Finset E => D.IsSpanningTree T)
  have htrees_ne : trees.Nonempty := by
    have : Nonempty V := ⟨r⟩
    rcases exists_spanningTree_of_weaklyConnected hconn with ⟨T, _, hT⟩
    exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩⟩
  let Lz : (E → ℝ) → Matrix {v : V // v ≠ r} {v : V // v ≠ r} ℝ :=
    fun z => A * Matrix.diagonal (fun e => Real.exp (-z e)) * Aᵀ
  have hdet_formula : ∀ z : E → ℝ, (Lz z).det = ∑ T ∈ trees, Real.exp (- ∑ e ∈ T, z e) := by
    intro z
    rw [det_laplacian_eq_sum_trees]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← Real.exp_sum, Finset.sum_neg_distrib]
  have hdet_pos : ∀ z : E → ℝ, 0 < (Lz z).det := by
    intro z
    rw [hdet_formula]
    exact Finset.sum_pos (fun T _ => Real.exp_pos _) htrees_ne
  -- Key convexity bound: `exp(- p · z) ≤ det L_z`, hence `log det L_z + p · z ≥ 0`.
  have hexp_le_det : ∀ z : E → ℝ, Real.exp (- ∑ e : E, p e * z e) ≤ (Lz z).det := by
    intro z
    let R : ℝ := (Lz z).det
    let C : Set (E → ℝ) := {q : E → ℝ | Real.exp (- ∑ e : E, q e * z e) ≤ R}
    have hC_sub : treeInd '' {T : Finset E | D.IsSpanningTree T} ⊆ C := by
      rintro _ ⟨T, hT, rfl⟩
      change Real.exp (- ∑ e : E, treeInd T e * z e) ≤ (Lz z).det
      have hsum : ∑ e : E, treeInd T e * z e = ∑ e ∈ T, z e := by
        simp [treeInd, ite_mul, Finset.sum_ite_mem]
      rw [hsum, hdet_formula]
      exact Finset.single_le_sum (f := fun T' => Real.exp (- ∑ e ∈ T', z e))
        (fun T' _ => le_of_lt (Real.exp_pos _))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)
    have hC_conv : Convex ℝ C := by
      intro q₁ h₁ q₂ h₂ t s ht hs hts
      change Real.exp (- ∑ e : E, (t • q₁ + s • q₂) e * z e) ≤ R
      have hlin : - ∑ e : E, (t • q₁ + s • q₂) e * z e =
          t * (- ∑ e : E, q₁ e * z e) + s * (- ∑ e : E, q₂ e * z e) := by
        have hpt : ∀ e : E, (t • q₁ + s • q₂) e * z e = t * (q₁ e * z e) + s * (q₂ e * z e) :=
          fun e => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
      rw [hlin]
      have hcv := convexOn_exp.2 (Set.mem_univ (- ∑ e : E, q₁ e * z e))
        (Set.mem_univ (- ∑ e : E, q₂ e * z e)) ht hs hts
      simp only [smul_eq_mul] at hcv
      have h1' : Real.exp (- ∑ e : E, q₁ e * z e) ≤ R := h₁
      have h2' : Real.exp (- ∑ e : E, q₂ e * z e) ≤ R := h₂
      have hm1 := mul_le_mul_of_nonneg_left h1' ht
      have hm2 := mul_le_mul_of_nonneg_left h2' hs
      have hm3 : t * R + s * R = R := by rw [← add_mul, hts, one_mul]
      linarith
    exact convexHull_min hC_sub hC_conv hp
  let Φ : (E → ℝ) → ℝ := fun z => Real.log (Lz z).det + ∑ e : E, (p e + ε) * z e
  have hΦ_lower : ∀ z : E → ℝ, ε * ∑ e : E, z e ≤ Φ z := by
    intro z
    have hlog : - ∑ e : E, p e * z e ≤ Real.log (Lz z).det := by
      rw [← Real.log_exp (- ∑ e : E, p e * z e)]
      exact Real.log_le_log (Real.exp_pos _) (hexp_le_det z)
    have hsplit : ∑ e : E, (p e + ε) * z e = ∑ e : E, p e * z e + ε * ∑ e : E, z e := by
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    dsimp only [Φ]
    linarith
  -- Minimize `Φ` on the compact box `[0, M]^E` with `M = (Φ 0 + 1) / ε`.
  have hΦ0_nn : 0 ≤ Φ 0 := by
    have h := hΦ_lower 0
    simp only [Pi.zero_apply, Finset.sum_const_zero, mul_zero] at h
    exact h
  let M : ℝ := (Φ 0 + 1) / ε
  have hM_pos : 0 < M := div_pos (by linarith) hε
  let Box : Set (E → ℝ) := Set.pi Set.univ fun _ : E => Set.Icc (0 : ℝ) M
  have hBox_comp : IsCompact Box := isCompact_univ_pi fun _ => isCompact_Icc
  have h0_mem : (0 : E → ℝ) ∈ Box := fun _ _ => ⟨le_refl 0, le_of_lt hM_pos⟩
  have hΦ_cont : Continuous Φ := by
    have hdet_cont : Continuous (fun z : E → ℝ => (Lz z).det) := by
      have hEq : (fun z : E → ℝ => (Lz z).det) =
          (fun z : E → ℝ => ∑ T ∈ trees, Real.exp (- ∑ e ∈ T, z e)) := funext hdet_formula
      rw [hEq]
      refine continuous_finset_sum_real _ _ fun T _ => Real.continuous_exp.comp ?_
      exact Continuous.neg (continuous_finset_sum_real _ _ fun e _ => continuous_apply e)
    exact (hdet_cont.log fun z => ne_of_gt (hdet_pos z)).add
      (continuous_finset_sum_real _ _ fun e _ => continuous_const.mul (continuous_apply e))
  rcases hBox_comp.exists_isMinOn ⟨0, h0_mem⟩ hΦ_cont.continuousOn with ⟨zstar, hzstar_box, hmin_box⟩
  have hzstar_nn : ∀ e, 0 ≤ zstar e := fun e => (hzstar_box e (Set.mem_univ e)).1
  -- Show `zstar` is actually a global minimizer on ALL `z ≥ 0`.
  have hmin_all : ∀ z : E → ℝ, (∀ e, 0 ≤ z e) → Φ zstar ≤ Φ z := by
    intro z hz
    by_cases hbox : z ∈ Box
    · exact hmin_box hbox
    · have hex : ∃ e : E, M < z e := by
        by_contra hnot
        push Not at hnot
        exact hbox fun e _ => ⟨hz e, hnot e⟩
      rcases hex with ⟨e₀, he₀⟩
      have hsum_ge : M ≤ ∑ e : E, z e := le_trans (le_of_lt he₀)
        (Finset.single_le_sum (fun e _ => hz e) (Finset.mem_univ e₀))
      have hεM : ε * M = Φ 0 + 1 := mul_div_cancel₀ _ (ne_of_gt hε)
      have hΦz : Φ 0 + 1 ≤ Φ z := by
        calc Φ 0 + 1 = ε * M := hεM.symm
          _ ≤ ε * ∑ e : E, z e := mul_le_mul_of_nonneg_left hsum_ge (le_of_lt hε)
          _ ≤ Φ z := hΦ_lower z
      have hmin0 : Φ zstar ≤ Φ 0 := hmin_box h0_mem
      linarith
  -- Extract `d_e = exp(-zstar e)` and prove `d_e u_eᵀ L⁻¹ u_e ≤ p_e + ε` without derivatives!
  let d : E → ℝ := fun e => Real.exp (-zstar e)
  have hd_pos : ∀ e, 0 < d e := fun e => Real.exp_pos _
  let L := A * Matrix.diagonal d * Aᵀ
  have hL_eq : L = Lz zstar := rfl
  have hL_pos : 0 < L.det := hdet_pos zstar
  have hL_unit : IsUnit L.det := isUnit_iff_ne_zero.mpr (ne_of_gt hL_pos)
  refine ⟨d, hd_pos, hL_unit, ?_⟩
  intro e
  let u : {v : V // v ≠ r} → ℝ := fun v => A v e
  let Rval : ℝ := d e * dotProduct u (L⁻¹ *ᵥ u)
  -- For every `t > 0`, compare `Φ (zstar + t • single e 1) ≥ Φ zstar`.
  have hstep : ∀ t : ℝ, 0 < t → Rval ≤ (1 + t) * (p e + ε) := by
    intro t ht
    let z' : E → ℝ := fun a => zstar a + if a = e then t else 0
    have hz'_nn : ∀ a, 0 ≤ z' a := fun a => by
      dsimp only [z']; split_ifs <;> linarith [hzstar_nn a]
    have hΦ_ge : Φ zstar ≤ Φ z' := hmin_all z' hz'_nn
    -- Rank-1 identity: `Lz z' = L + (d e * (exp (-t) - 1)) • (u uᵀ)`.
    have hLz'_eq : Lz z' = L + (d e * (Real.exp (-t) - 1)) • Matrix.vecMulVec u u := by
      ext i j
      simp only [Lz, L, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, u]
      rw [mul_diagonal_mul_transpose_apply, mul_diagonal_mul_transpose_apply]
      have hterm : ∀ a : E, Real.exp (-z' a) * A i a * A j a =
          d a * A i a * A j a +
          if a = e then d e * (Real.exp (-t) - 1) * (A i e * A j e) else 0 := by
        intro a
        by_cases ha : a = e
        · subst ha
          have hexp : Real.exp (-z' a) = d a * Real.exp (-t) := by
            dsimp only [z', d]
            simp only [↓reduceIte, neg_add, Real.exp_add]
          rw [hexp]
          simp only [↓reduceIte]
          ring
        · have hz'a : z' a = zstar a := by dsimp only [z']; simp [ha]
          rw [hz'a]
          simp only [ha, ↓reduceIte]
          dsimp only [d]
          ring
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hdet'_pos : 0 < (Lz z').det := hdet_pos z'
    have hdet'_eq : (Lz z').det = L.det * (1 + (Real.exp (-t) - 1) * Rval) := by
      rw [hLz'_eq, det_add_rank_one L hL_unit]
      dsimp only [Rval]; ring
    have hfac_pos : 0 < 1 + (Real.exp (-t) - 1) * Rval := by
      nlinarith [hdet'_pos, hL_pos, hdet'_eq]
    have hlog_diff : Real.log (Lz z').det - Real.log L.det ≤ (Real.exp (-t) - 1) * Rval := by
      rw [hdet'_eq, Real.log_mul (ne_of_gt hL_pos) (ne_of_gt hfac_pos)]
      have hle := Real.log_le_sub_one_of_pos hfac_pos
      linarith
    have hlin_diff : (∑ a : E, (p a + ε) * z' a) - (∑ a : E, (p a + ε) * zstar a) = (p e + ε) * t := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ a : E, (p a + ε) * z' a - (p a + ε) * zstar a =
          if a = e then (p e + ε) * t else 0 := by
        intro a; dsimp only [z']; split_ifs with ha
        · subst ha; ring
        · ring
      simp [hterm]
    have hineq1 : (1 - Real.exp (-t)) * Rval ≤ (p e + ε) * t := by
      dsimp only [Φ] at hΦ_ge
      rw [show (Lz zstar).det = L.det from rfl] at hΦ_ge
      linarith
    -- Use `exp t ≥ 1 + t` ⇒ `exp (-t) ≤ 1 / (1 + t)` ⇒ `1 - exp (-t) ≥ t / (1 + t)`.
    have h1t_pos : 0 < 1 + t := by linarith
    have hexpt : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have hexpmt : Real.exp (-t) * (1 + t) ≤ 1 := by
      rw [Real.exp_neg]
      have hmul := mul_le_mul_of_nonneg_left hexpt (le_of_lt (inv_pos.mpr (Real.exp_pos t)))
      rwa [inv_mul_cancel₀ (ne_of_gt (Real.exp_pos t))] at hmul
    have hfrac : t ≤ (1 - Real.exp (-t)) * (1 + t) := by linarith
    have hR_nn : 0 ≤ Rval := by
      -- Since `L` is positive definite, `uᵀ L⁻¹ u = (L⁻¹ u)ᵀ L (L⁻¹ u) ≥ 0`.
      let y : {v : V // v ≠ r} → ℝ := L⁻¹ *ᵥ u
      have hLsym : Lᵀ = L := by
        dsimp only [L]
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.diagonal_transpose, Matrix.mul_assoc]
      have hLy : L *ᵥ y = u := by
        dsimp only [y]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv L hL_unit, Matrix.one_mulVec]
      have hquad : dotProduct u y = ∑ a : E, d a * (Aᵀ *ᵥ y) a ^ 2 := by
        rw [← hLy]
        simp only [L, dotProduct, Matrix.mulVec, Matrix.transpose_apply]
        have h1 : ∀ i, (∑ k, (A * Matrix.diagonal d * Aᵀ) i k * y k) * y i =
            ∑ a, d a * (A i a * y i) * (∑ k, A k a * y k) := by
          intro i
          have hrow : ∀ k, (A * Matrix.diagonal d * Aᵀ) i k * y k =
              (∑ a, d a * A i a * A k a) * y k :=
            fun k => congrArg (· * y k) (mul_diagonal_mul_transpose_apply A d i k)
          simp_rw [hrow]
          rw [Finset.sum_mul]
          have : ∑ k, (∑ a, d a * A i a * A k a) * y k * y i =
              ∑ k, ∑ a, d a * (A i a * y i) * (A k a * y k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => by ring
          rw [this, Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_mul]
        have h2 : ∑ i, d a * (A i a * y i) = d a * ∑ i, A i a * y i := by
          rw [Finset.mul_sum]
        rw [h2]; ring
      dsimp only [Rval]
      refine mul_nonneg (le_of_lt (hd_pos e)) ?_
      rw [hquad]
      exact Finset.sum_nonneg fun a _ => mul_nonneg (le_of_lt (hd_pos a)) (sq_nonneg _)
    have hmul1 : t * Rval ≤ (1 - Real.exp (-t)) * (1 + t) * Rval :=
      mul_le_mul_of_nonneg_right hfrac hR_nn
    have hmul2 : (1 - Real.exp (-t)) * Rval * (1 + t) ≤ (p e + ε) * t * (1 + t) :=
      mul_le_mul_of_nonneg_right hineq1 (le_of_lt h1t_pos)
    have hmul3 : t * Rval ≤ t * ((1 + t) * (p e + ε)) := by linarith
    exact le_of_mul_le_mul_left hmul3 ht
  -- Let `t → 0+` algebraically!
  by_contra hgt
  push Not at hgt
  have hpε_pos : 0 < p e + ε := by linarith [(mem_spanningTreePolytope_bounds hp e).1]
  let t : ℝ := (Rval - (p e + ε)) / (2 * (p e + ε))
  have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
  have hle := hstep t ht_pos
  have ht_mul : t * (p e + ε) = (Rval - (p e + ε)) / 2 := by
    dsimp only [t]
    have hne : p e + ε ≠ 0 := ne_of_gt hpε_pos
    field_simp [hne]
  linarith

/-- Elementary closedness of `ℤ ⊆ ℝ` (for compactness limits of integral-divergence vectors). -/
lemma isClosed_range_intCast_real : IsClosed (Set.range (Int.cast : ℤ → ℝ)) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  have hfl_lt : (⌊x⌋ : ℝ) < x :=
    lt_of_le_of_ne (Int.floor_le x) fun h => hx ⟨⌊x⌋, h⟩
  have hlt_fl1 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  let δ : ℝ := min (x - (⌊x⌋ : ℝ)) ((⌊x⌋ : ℝ) + 1 - x)
  refine ⟨δ, lt_min (by linarith) (by linarith), ?_⟩
  rintro y hy ⟨m, rfl⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
  have hδ1 : δ ≤ x - (⌊x⌋ : ℝ) := min_le_left _ _
  have hδ2 : δ ≤ (⌊x⌋ : ℝ) + 1 - x := min_le_right _ _
  have hm1 : (⌊x⌋ : ℝ) < (m : ℝ) := by linarith
  have hm2 : (m : ℝ) < (⌊x⌋ : ℝ) + 1 := by linarith
  have hm1' : ⌊x⌋ < m := by exact_mod_cast hm1
  have hm2' : m < ⌊x⌋ + 1 := by exact_mod_cast hm2
  omega

/-- `D⁻¹`-orthogonal quadratic rounding at accuracy `ε > 0`:
produces `X : E → ℝ` with integral divergence `N X ∈ ℤ^V` and `2 |X e - c e| ≤ p e + ε`. -/
theorem exists_integral_div_approx_eps {D : Digraph V E} (r : V)
    (hconn : D.IsWeaklyConnectedGraph)
    {p : E → ℝ} (hp : p ∈ spanningTreePolytope D) (c : E → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ X : E → ℝ, (∀ v : V, ∃ k : ℤ, D.divergence X v = k) ∧
      ∀ e : E, 2 * |X e - c e| ≤ p e + ε := by
  classical
  rcases exists_effective_resistance_weights r hconn hp hε with ⟨d, hd_pos, hL_unit, hReff⟩
  let A := redIncMat D r
  let L := A * Matrix.diagonal d * Aᵀ
  -- Quadratic objective `Q(X) = ∑ e, (X e - c e)^2 / d e` on `S = {X | A *ᵥ X ∈ ℤ^{V'}}`.
  let Q : (E → ℝ) → ℝ := fun X => ∑ e : E, (X e - c e) ^ 2 / d e
  let S : Set (E → ℝ) := {X : E → ℝ | ∀ v : {v : V // v ≠ r}, (A *ᵥ X) v ∈ Set.range (Int.cast : ℤ → ℝ)}
  have h0_mem : (0 : E → ℝ) ∈ S := fun v => ⟨0, by simp⟩
  have hQ_cont : Continuous Q :=
    continuous_finset_sum_real _ _ fun e _ =>
      (show Continuous (fun y : ℝ => (y - c e) ^ 2 / d e) by fun_prop).comp (continuous_apply e)
  have hS_closed : IsClosed S := by
    have hS_eq : S = ⋂ v : {v : V // v ≠ r},
        (fun x : E → ℝ => ∑ e : E, A v e * x e) ⁻¹' Set.range (Int.cast : ℤ → ℝ) := by
      ext X; simp [S, Matrix.mulVec, dotProduct]
    rw [hS_eq]
    exact isClosed_iInter fun v => isClosed_range_intCast_real.preimage
      (continuous_finset_sum_real _ _ fun e _ => continuous_const.mul (continuous_apply e))
  let Q0 : ℝ := Q 0
  have hQ0_nn : 0 ≤ Q0 := Finset.sum_nonneg fun e _ => div_nonneg (sq_nonneg _) (le_of_lt (hd_pos e))
  let R : E → ℝ := fun e => Real.sqrt (d e * Q0)
  let S_bdd : Set (E → ℝ) := S ∩ {X : E → ℝ | Q X ≤ Q0}
  have hSbdd_comp : IsCompact S_bdd := by
    let Box : Set (E → ℝ) := Set.pi Set.univ fun e : E => Set.Icc (c e - R e) (c e + R e)
    have hBox_comp : IsCompact Box := isCompact_univ_pi fun _ => isCompact_Icc
    have hsub : S_bdd ⊆ Box := by
      intro X ⟨_, hQX⟩ e _
      have hterm : (X e - c e) ^ 2 / d e ≤ Q0 := le_trans
        (Finset.single_le_sum (f := fun a => (X a - c a) ^ 2 / d a)
          (fun a _ => div_nonneg (sq_nonneg _) (le_of_lt (hd_pos a))) (Finset.mem_univ e)) hQX
      have hsq : (X e - c e) ^ 2 ≤ d e * Q0 := by
        have h := (div_le_iff₀ (hd_pos e)).mp hterm
        linarith
      have habs : |X e - c e| ≤ R e := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hsq
      rw [abs_le] at habs
      exact ⟨by linarith, by linarith⟩
    exact hBox_comp.of_isClosed_subset (hS_closed.inter (isClosed_le hQ_cont continuous_const)) hsub
  rcases hSbdd_comp.exists_isMinOn ⟨0, h0_mem, le_refl Q0⟩ hQ_cont.continuousOn with
    ⟨X, ⟨hXS, _⟩, hXmin_bdd⟩
  have hXmin : ∀ Y : E → ℝ, Y ∈ S → Q X ≤ Q Y := by
    intro Y hYS
    by_cases hle : Q Y ≤ Q0
    · exact hXmin_bdd ⟨hYS, hle⟩
    · exact le_trans (hXmin_bdd ⟨h0_mem, le_refl Q0⟩) (le_of_not_ge hle)
  -- `D⁻¹`-inner product and quadratic expansion identity.
  let ip : (E → ℝ) → (E → ℝ) → ℝ := fun x y => ∑ a : E, x a * y a / d a
  have hQ_shift : ∀ w : E → ℝ, Q (X + w) = Q X + 2 * ip (X - c) w + ip w w := by
    intro w
    dsimp only [Q, ip]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hda : d a ≠ 0 := ne_of_gt (hd_pos a)
    simp only [Pi.add_apply, Pi.sub_apply]
    field_simp [hda]
    ring
  -- First-order optimality: `ip (X - c) w = 0` for all `w ∈ ker A`.
  have hker_orth : ∀ w : E → ℝ, A *ᵥ w = 0 → ip (X - c) w = 0 := by
    intro w hw
    have hmem : ∀ t : ℝ, X + t • w ∈ S := by
      intro t v
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hw, smul_zero, add_zero]
      exact hXS v
    have hquad : ∀ t : ℝ, 0 ≤ 2 * t * ip (X - c) w + t ^ 2 * ip w w := by
      intro t
      have hge := hXmin (X + t • w) (hmem t)
      rw [hQ_shift (t • w)] at hge
      have hip1 : ip (X - c) (t • w) = t * ip (X - c) w := by
        dsimp only [ip]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
      have hip2 : ip (t • w) (t • w) = t ^ 2 * ip w w := by
        dsimp only [ip]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
      linarith
    by_contra hne0
    have hip_nn : 0 ≤ ip w w := Finset.sum_nonneg fun a _ =>
      div_nonneg (mul_self_nonneg _) (le_of_lt (hd_pos a))
    let t : ℝ := - ip (X - c) w / (ip w w + 1)
    have hden : 0 < ip w w + 1 := by linarith
    have hq := hquad t
    have hcalc : 2 * t * ip (X - c) w + t ^ 2 * ip w w =
        -(ip (X - c) w) ^ 2 * (ip w w + 2) / (ip w w + 1) ^ 2 := by
      dsimp only [t]
      have hne : ip w w + 1 ≠ 0 := ne_of_gt hden
      field_simp [hne]
      ring
    rw [hcalc] at hq
    have hnum_pos : 0 < (ip (X - c) w) ^ 2 * (ip w w + 2) :=
      mul_pos (sq_pos_of_ne_zero hne0) (by linarith)
    have hneg : -(ip (X - c) w) ^ 2 * (ip w w + 2) / (ip w w + 1) ^ 2 < 0 := by
      rw [neg_mul, neg_div]
      exact neg_lt_zero.mpr (div_pos hnum_pos (sq_pos_of_ne_zero (ne_of_gt hden)))
    linarith
  -- Bound `2 |X e - c e| ≤ p e + ε` for every arc `e`.
  refine ⟨X, ?_, ?_⟩
  · intro v
    rw [← incMat_mulVec_eq_divergence]
    by_cases hvr : v = r
    · subst hvr
      rw [incMat_mulVec_r_eq_neg_sum]
      have hk : ∀ w : {w : V // w ≠ v}, ∃ k : ℤ, (A *ᵥ X) w = (k : ℝ) := fun w =>
        let ⟨k, hk⟩ := hXS w; ⟨k, hk.symm⟩
      refine ⟨- ∑ w : {w : V // w ≠ v}, (hk w).choose, ?_⟩
      push_cast
      rw [neg_inj]
      exact Finset.sum_congr rfl fun w _ => (hk w).choose_spec
    · rcases hXS ⟨v, hvr⟩ with ⟨k, hk⟩
      exact ⟨k, hk.symm⟩
  · intro e
    let u : {v : V // v ≠ r} → ℝ := fun v => A v e
    let y : {v : V // v ≠ r} → ℝ := L⁻¹ *ᵥ u
    let v : E → ℝ := fun a => d a * (Aᵀ *ᵥ y) a
    have hAv : A *ᵥ v = u := by
      have h1 : A *ᵥ v = (A * Matrix.diagonal d * Aᵀ) *ᵥ y := by
        funext i
        simp only [Matrix.mulVec, dotProduct, v, Matrix.transpose_apply]
        have hrow : ∀ k, (A * Matrix.diagonal d * Aᵀ) i k * y k =
            (∑ a, d a * A i a * A k a) * y k :=
          fun k => congrArg (· * y k) (mul_diagonal_mul_transpose_apply A d i k)
        simp_rw [hrow]
        have : ∀ a : E, A i a * (d a * ∑ k, A k a * y k) =
            ∑ k, d a * A i a * A k a * y k := by
          intro a; rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        simp_rw [this]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
      rw [h1]
      change L *ᵥ (L⁻¹ *ᵥ u) = u
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv L hL_unit, Matrix.one_mulVec]
    have hAe : A *ᵥ (Pi.single e (1 : ℝ)) = u := by
      funext i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, u]
    have hker : A *ᵥ (v - Pi.single e (1 : ℝ)) = 0 := by
      rw [Matrix.mulVec_sub, hAv, hAe, sub_self]
    have horth := hker_orth (v - Pi.single e (1 : ℝ)) hker
    have hip_eq : ip (X - c) v = (X e - c e) / d e := by
      have hlin : ip (X - c) (v - Pi.single e (1 : ℝ)) =
          ip (X - c) v - ip (X - c) (Pi.single e (1 : ℝ)) := by
        dsimp only [ip]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => by simp only [Pi.sub_apply]; ring
      have hsingle : ip (X - c) (Pi.single e (1 : ℝ)) = (X e - c e) / d e := by
        dsimp only [ip, Pi.sub_apply]
        have : ∀ a : E, (X a - c a) * (Pi.single e (1 : ℝ) : E → ℝ) a / d a =
            if a = e then (X e - c e) / d e else 0 := by
          intro a
          by_cases ha : a = e
          · subst ha; simp
          · simp [ha]
        simp [this]
      linarith
    have hu_int : ∀ w : {w : V // w ≠ r}, ∃ k : ℤ, u w = (k : ℝ) := by
      intro w
      refine ⟨(if D.tail e = w.1 then 1 else 0) - (if D.head e = w.1 then 1 else 0), ?_⟩
      dsimp only [u, A, redIncMat, incMat, Matrix.of_apply]
      split_ifs <;> norm_num
    have hplus : X + v ∈ S := by
      intro w
      rw [Matrix.mulVec_add, hAv]
      rcases hXS w with ⟨k₁, hk₁⟩
      rcases hu_int w with ⟨k₂, hk₂⟩
      exact ⟨k₁ + k₂, by push_cast; simp only [Pi.add_apply, hk₁, hk₂]⟩
    have hminus : X + (-v) ∈ S := by
      intro w
      rw [Matrix.mulVec_add, Matrix.mulVec_neg, hAv]
      rcases hXS w with ⟨k₁, hk₁⟩
      rcases hu_int w with ⟨k₂, hk₂⟩
      exact ⟨k₁ - k₂, by push_cast; simp only [Pi.add_apply, Pi.neg_apply, hk₁, hk₂]; ring⟩
    have hge_plus := hXmin (X + v) hplus
    have hge_minus := hXmin (X + (-v)) hminus
    rw [hQ_shift v] at hge_plus
    rw [hQ_shift (-v)] at hge_minus
    have hip_neg1 : ip (X - c) (-v) = - ip (X - c) v := by
      dsimp only [ip]; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => by simp only [Pi.neg_apply]; ring
    have hip_neg2 : ip (-v) (-v) = ip v v := by
      dsimp only [ip]; refine Finset.sum_congr rfl fun a _ => by simp only [Pi.neg_apply]; ring
    rw [hip_neg1, hip_neg2] at hge_minus
    -- Compute `ip v v = dotProduct u (L⁻¹ *ᵥ u)`.
    have hnorm_v : ip v v = dotProduct u (L⁻¹ *ᵥ u) := by
      dsimp only [ip, v]
      have h1 : ∀ a : E, d a * (Aᵀ *ᵥ y) a * (d a * (Aᵀ *ᵥ y) a) / d a =
          (Aᵀ *ᵥ y) a * (d a * (Aᵀ *ᵥ y) a) := by
        intro a; have hda : d a ≠ 0 := ne_of_gt (hd_pos a); field_simp [hda]
      simp_rw [h1]
      have h2 : ∑ a : E, (Aᵀ *ᵥ y) a * v a = dotProduct y (A *ᵥ v) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
        have : ∀ a : E, (∑ k, A k a * y k) * v a = ∑ k, y k * (A k a * v a) := by
          intro a; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
        simp_rw [this]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
      change ∑ a : E, (Aᵀ *ᵥ y) a * v a = dotProduct u y
      rw [h2, hAv, dotProduct_comm]
    have habs_le : 2 * |X e - c e| / d e ≤ dotProduct u (L⁻¹ *ᵥ u) := by
      have h1 : |ip (X - c) v| ≤ ip v v / 2 := by
        rw [abs_le]; constructor <;> linarith
      rw [hip_eq, hnorm_v, abs_div, abs_of_pos (hd_pos e)] at h1
      rw [mul_div_assoc]
      linarith
    have hmul := mul_le_mul_of_nonneg_left habs_le (le_of_lt (hd_pos e))
    rw [mul_div_cancel₀ _ (ne_of_gt (hd_pos e))] at hmul
    exact le_trans hmul (hReff e)

/-- Taking `ε = 1 / (n + 1) → 0` along a convergent subsequence produces `X : E → ℝ` with
integral divergence `D.divergence X v ∈ ℤ` and exact bound `2 |X e - c e| ≤ p e`. -/
theorem exists_integral_div_approx {D : Digraph V E} [Nonempty V]
    (hconn : D.IsWeaklyConnectedGraph)
    {p : E → ℝ} (hp : p ∈ spanningTreePolytope D) (c : E → ℝ) :
    ∃ X : E → ℝ, (∀ v : V, ∃ k : ℤ, D.divergence X v = k) ∧
      ∀ e : E, 2 * |X e - c e| ≤ p e := by
  classical
  obtain ⟨r⟩ := ‹Nonempty V›
  have hex : ∀ n : ℕ, ∃ X : E → ℝ, (∀ v : V, ∃ k : ℤ, D.divergence X v = k) ∧
      ∀ e : E, 2 * |X e - c e| ≤ p e + 1 / ((n + 1 : ℕ) : ℝ) :=
    fun n => exists_integral_div_approx_eps r hconn hp c (by positivity)
  let Xseq : ℕ → (E → ℝ) := fun n => (hex n).choose
  have hXint : ∀ n v, D.divergence (Xseq n) v ∈ Set.range (Int.cast : ℤ → ℝ) := by
    intro n v
    rcases (hex n).choose_spec.1 v with ⟨k, hk⟩
    exact ⟨k, hk.symm⟩
  have hXbnd : ∀ n e, 2 * |Xseq n e - c e| ≤ p e + 1 / ((n + 1 : ℕ) : ℝ) :=
    fun n e => (hex n).choose_spec.2 e
  let Box : Set (E → ℝ) := Set.pi Set.univ fun e : E => Set.Icc (c e - 1) (c e + 1)
  have hBox_comp : IsCompact Box := isCompact_univ_pi fun _ => isCompact_Icc
  have hXmem : ∀ n, Xseq n ∈ Box := by
    intro n e _
    have h1 := hXbnd n e
    have hp1 : p e ≤ 1 := (mem_spanningTreePolytope_bounds hp e).2
    have hinv1 : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast Nat.succ_pos n
    have habs : |Xseq n e - c e| ≤ 1 := by linarith
    rw [abs_le] at habs
    exact ⟨by linarith, by linarith⟩
  rcases hBox_comp.tendsto_subseq hXmem with ⟨X, _, φ, hφ_mono, hX_tendsto⟩
  refine ⟨X, ?_, ?_⟩
  · intro v
    have hdiv_cont : Continuous (fun Y : E → ℝ => D.divergence Y v) := by
      unfold Digraph.divergence
      exact (continuous_finset_sum_real _ _ fun e _ => continuous_apply e).sub
        (continuous_finset_sum_real _ _ fun e _ => continuous_apply e)
    have hlim : Filter.Tendsto (fun n => D.divergence (Xseq (φ n)) v) Filter.atTop
        (nhds (D.divergence X v)) :=
      (hdiv_cont.tendsto X).comp hX_tendsto
    have hmem : D.divergence X v ∈ Set.range (Int.cast : ℤ → ℝ) :=
      isClosed_range_intCast_real.mem_of_tendsto hlim (Filter.Eventually.of_forall fun n => hXint (φ n) v)
    rcases hmem with ⟨k, hk⟩
    exact ⟨k, hk.symm⟩
  · intro e
    have hcoord : Filter.Tendsto (fun n => Xseq (φ n) e) Filter.atTop (nhds (X e)) :=
      (continuous_apply e).tendsto X |>.comp hX_tendsto
    have hlhs : Filter.Tendsto (fun n => 2 * |Xseq (φ n) e - c e|) Filter.atTop
        (nhds (2 * |X e - c e|)) := by
      have hc : Continuous (fun y : ℝ => 2 * |y - c e|) :=
        continuous_const.mul ((continuous_id.sub continuous_const).abs)
      exact (hc.tendsto (X e)).comp hcoord
    have hinv0 : Filter.Tendsto (fun n : ℕ => 1 / ((φ n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      have hEq : (fun n : ℕ => 1 / ((φ n + 1 : ℕ) : ℝ)) =
          (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) ∘ φ := by
        funext n; simp [Nat.cast_add, Nat.cast_one]
      rw [hEq]
      exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
    have hrhs : Filter.Tendsto (fun n : ℕ => p e + 1 / ((φ n + 1 : ℕ) : ℝ)) Filter.atTop
        (nhds (p e)) := by
      simpa using tendsto_const_nhds.add hinv0
    exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall fun n => hXbnd (φ n) e)

end DivApprox

/-! ### Signed-cycle rounding and Lemma 4.3 -/

section CycleRounding

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Signed-cycle rounding: any `X ∈ [0, 1]^E` with integral vertex divergences can be rounded to
an arc subset `R : Finset E` with the exact same vertex divergences. -/
theorem lem_cycle_rounding (D : Digraph V E) :
    ∀ k : ℕ, ∀ X : E → ℝ,
      (∀ e, 0 ≤ X e ∧ X e ≤ 1) →
      (∀ v : V, ∃ m : ℤ, D.divergence X v = m) →
      (Finset.univ.filter fun e => X e ≠ 0 ∧ X e ≠ 1).card ≤ k →
      ∃ R : Finset E, ∀ v : V, D.divergence (fun e => if e ∈ R then (1 : ℝ) else 0) v = D.divergence X v := by
  intro k
  induction k with
  | zero =>
    intro X _ _ hcard
    have hemp : Finset.univ.filter (fun e => X e ≠ 0 ∧ X e ≠ 1) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    let R : Finset E := Finset.univ.filter (fun e => X e = 1)
    refine ⟨R, fun v => ?_⟩
    have hEq : (fun e => if e ∈ R then (1 : ℝ) else 0) = X := by
      funext e
      by_cases h1 : X e = 1
      · simp [R, h1]
      · have h0 : X e = 0 := by
          by_contra hne0
          have : e ∈ Finset.univ.filter (fun e => X e ≠ 0 ∧ X e ≠ 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne0, h1⟩
          rw [hemp] at this; exact Finset.notMem_empty e this
        simp [R, h0]
    rw [hEq]
  | succ m ih =>
    intro X h01 hint hcard
    let F : Finset E := Finset.univ.filter (fun e => X e ≠ 0 ∧ X e ≠ 1)
    by_cases hFempty : F = ∅
    · exact ih X h01 hint (by rw [show Finset.univ.filter (fun e => X e ≠ 0 ∧ X e ≠ 1) = F from rfl, hFempty]; simp)
    have hFne : F.Nonempty := Finset.ne_empty_iff_nonempty.mp hFempty
    -- Case A: some fractional arc `e₀ ∈ F` is a loop; zeroing it leaves divergence unchanged!
    by_cases hloop : ∃ e₀ ∈ F, D.tail e₀ = D.head e₀
    · rcases hloop with ⟨e₀, he₀F, hth⟩
      let X' : E → ℝ := fun e => if e = e₀ then 0 else X e
      have hdiv_eq : ∀ v, D.divergence X' v = D.divergence X v := by
        intro v
        unfold Digraph.divergence
        have h1 : ∀ S : Finset E, (∀ e ∈ S, e ≠ e₀) → ∑ e ∈ S, X' e = ∑ e ∈ S, X e :=
          fun S hS => Finset.sum_congr rfl fun e he => by dsimp only [X']; split_ifs with h; exact (hS e he h).elim; rfl
        have hsum_out : ∑ e ∈ Finset.univ.filter (fun e => D.tail e = v), X' e -
            ∑ e ∈ Finset.univ.filter (fun e => D.head e = v), X' e =
            ∑ e ∈ Finset.univ.filter (fun e => D.tail e = v), X e -
            ∑ e ∈ Finset.univ.filter (fun e => D.head e = v), X e := by
          by_cases hv : D.tail e₀ = v
          · have hhv : D.head e₀ = v := hth.symm.trans hv
            have he1 : e₀ ∈ Finset.univ.filter (fun e => D.tail e = v) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
            have he2 : e₀ ∈ Finset.univ.filter (fun e => D.head e = v) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhv⟩
            rw [← Finset.add_sum_erase _ X' he1, ← Finset.add_sum_erase _ X' he2,
                ← Finset.add_sum_erase _ X he1, ← Finset.add_sum_erase _ X he2,
                h1 _ (fun _ h => Finset.ne_of_mem_erase h),
                h1 _ (fun _ h => Finset.ne_of_mem_erase h)]
            dsimp only [X']; simp
          · have hhv : D.head e₀ ≠ v := fun h => hv (hth.trans h)
            rw [h1 _ (fun e he h => hv (h ▸ (Finset.mem_filter.mp he).2)),
                h1 _ (fun e he h => hhv (h ▸ (Finset.mem_filter.mp he).2))]
        exact hsum_out
      have hcard' : (Finset.univ.filter fun e => X' e ≠ 0 ∧ X' e ≠ 1).card ≤ m := by
        have hsub : Finset.univ.filter (fun e => X' e ≠ 0 ∧ X' e ≠ 1) ⊆ F.erase e₀ := by
          intro e he
          rcases Finset.mem_filter.mp he with ⟨_, hne0, hne1⟩
          have hne : e ≠ e₀ := fun h => hne0 (by simp [X', h])
          refine Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
          · simpa [X', hne] using hne0
          · simpa [X', hne] using hne1
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem he₀F] at hle
        have hpos : 1 ≤ F.card := Finset.card_pos.mpr ⟨e₀, he₀F⟩
        have hFcard : F.card ≤ m + 1 := hcard
        omega
      rcases ih X' (fun e => by dsimp only [X']; split_ifs; norm_num; exact h01 e)
          (fun v => by rw [hdiv_eq v]; exact hint v) hcard' with ⟨R, hR⟩
      exact ⟨R, fun v => (hR v).trans (hdiv_eq v)⟩
    -- Case B: every arc in `F` is a non-loop. Pick `e₀ ∈ F`; then `F.erase e₀` connects `tail e₀` to `head e₀`!
    push Not at hloop
    rcases hFne with ⟨e₀, he₀F⟩
    have hF_01 : ∀ e ∈ F, 0 < X e ∧ X e < 1 := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨_, h0, h1⟩
      exact ⟨lt_of_le_of_ne (h01 e).1 (Ne.symm h0), lt_of_le_of_ne (h01 e).2 h1⟩
    have hnotF_int : ∀ e, e ∉ F → ∃ z : ℤ, X e = (z : ℝ) := by
      intro e he
      by_cases h0 : X e = 0
      · exact ⟨0, by simp [h0]⟩
      · have h1 : X e = 1 := by
          by_contra hne1; exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hne1⟩)
        exact ⟨1, by simp [h1]⟩
    let H : Finset E := F.erase e₀
    have hreach : D.WeakReach H (D.head e₀) (D.tail e₀) := by
      by_contra hnr
      let C : Finset V := D.compOf H (D.tail e₀)
      have htC : D.tail e₀ ∈ C := D.self_mem_compOf H (D.tail e₀)
      have hhC : D.head e₀ ∉ C := fun hh => hnr (weakReach_symm (D.mem_compOf_iff.mp hh))
      have hno_H : D.cut C ∩ H = ∅ :=
        D.cut_inter_empty_of_mem_comps (Finset.mem_image_of_mem _ (Finset.mem_univ (D.tail e₀)))
      have he₀_out : e₀ ∈ D.outArcs C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, htC, hhC⟩
      have hsum_C := D.sum_divergence_eq_cut X C
      -- `∑ v ∈ C, D.divergence X v` is an integer, yet equals `X e₀ + integer`, contradiction!
      have hsum_int : ∃ z : ℤ, ∑ v ∈ C, D.divergence X v = (z : ℝ) := by
        refine ⟨∑ v ∈ C, (hint v).choose, ?_⟩
        push_cast
        exact Finset.sum_congr rfl fun v _ => (hint v).choose_spec
      have hout_other_int : ∀ e ∈ (D.outArcs C).erase e₀, ∃ z : ℤ, X e = (z : ℝ) := by
        intro e he
        refine hnotF_int e fun heF => ?_
        have heH : e ∈ H := Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase he, heF⟩
        have hecut : e ∈ D.cut C := Finset.mem_union_left _ (Finset.mem_of_mem_erase he)
        have : e ∈ D.cut C ∩ H := Finset.mem_inter.mpr ⟨hecut, heH⟩
        rw [hno_H] at this; exact Finset.notMem_empty e this
      have hin_int : ∀ e ∈ D.inArcs C, ∃ z : ℤ, X e = (z : ℝ) := by
        intro e he
        refine hnotF_int e fun heF => ?_
        have hne : e ≠ e₀ := fun h =>
          Finset.disjoint_left.mp (D.disjoint_outArcs_inArcs C) he₀_out (h ▸ he)
        have heH : e ∈ H := Finset.mem_erase.mpr ⟨hne, heF⟩
        have hecut : e ∈ D.cut C := Finset.mem_union_right _ he
        have : e ∈ D.cut C ∩ H := Finset.mem_inter.mpr ⟨hecut, heH⟩
        rw [hno_H] at this; exact Finset.notMem_empty e this
      rw [← Finset.add_sum_erase _ X he₀_out] at hsum_C
      rcases hsum_int with ⟨z_tot, hz_tot⟩
      have hz_out : ∃ z : ℤ, ∑ e ∈ (D.outArcs C).erase e₀, X e = (z : ℝ) := by
        refine ⟨∑ e ∈ ((D.outArcs C).erase e₀).attach, (hout_other_int e.1 e.2).choose, ?_⟩
        push_cast
        rw [← Finset.sum_attach ((D.outArcs C).erase e₀)]
        exact Finset.sum_congr rfl fun e _ => (hout_other_int e.1 e.2).choose_spec
      have hz_in : ∃ z : ℤ, ∑ e ∈ D.inArcs C, X e = (z : ℝ) := by
        refine ⟨∑ e ∈ (D.inArcs C).attach, (hin_int e.1 e.2).choose, ?_⟩
        push_cast
        rw [← Finset.sum_attach (D.inArcs C)]
        exact Finset.sum_congr rfl fun e _ => (hin_int e.1 e.2).choose_spec
      rcases hz_out with ⟨z1, hz1⟩
      rcases hz_in with ⟨z2, hz2⟩
      have hXe0_eq : X e₀ = ((z_tot - z1 + z2 : ℤ) : ℝ) := by
        push_cast; linarith
      have hbounds := hF_01 e₀ he₀F
      rw [hXe0_eq] at hbounds
      have h1 : (0 : ℤ) < z_tot - z1 + z2 := by exact_mod_cast hbounds.1
      have h2 : z_tot - z1 + z2 < 1 := by exact_mod_cast hbounds.2
      omega
    -- Extract a simple path from `head e₀` to `tail e₀` in `H = F.erase e₀`, closing a simple cycle with `e₀`!
    rcases D.exists_simple_path_of_weakReach hreach with
      ⟨vs, es, _, hes_nodup, hhead, hlast, hlen, hes_H, hadj⟩
    -- Build the signed cycle vector `γ : E → ℝ` with `γ e₀ = 1`, `γ e = ±1` along `es`, `0` elsewhere.
    let edgeSign (i : Fin es.length) : ℝ :=
      if D.tail es[i.1] = vs[i.1]'(by omega) ∧ D.head es[i.1] = vs[i.1 + 1]'(by omega)
      then 1 else -1
    let γ : E → ℝ := fun e =>
      (if e = e₀ then 1 else 0) +
      ∑ i : Fin es.length, if es[i.1] = e then edgeSign i else 0
    have he₀_not_es : e₀ ∉ es := fun h => (Finset.mem_erase.mp (hes_H e₀ h)).1 rfl
    have hγ_e0 : γ e₀ = 1 := by
      dsimp only [γ]
      have h0 : ∀ i : Fin es.length, (if es[i.1] = e₀ then edgeSign i else 0) = 0 := by
        intro i; split_ifs with h
        · exfalso; exact he₀_not_es (h ▸ List.getElem_mem i.2)
        · rfl
      simp [h0]
    have hγ_es : ∀ i : Fin es.length, γ es[i.1] = edgeSign i := by
      intro i
      dsimp only [γ]
      have hne0 : es[i.1] ≠ e₀ := fun h => he₀_not_es (h ▸ List.getElem_mem i.2)
      have huniq : ∀ j : Fin es.length,
          (if es[j.1] = es[i.1] then edgeSign j else 0) = if j = i then edgeSign i else 0 := by
        intro j
        by_cases hji : j = i
        · subst hji; simp
        · have hne : es[j.1] ≠ es[i.1] := fun h =>
            hji ((List.nodup_iff_injective_getElem.mp hes_nodup) h)
          simp [hji, hne]
      simp [hne0, huniq]
    have hγ_out : ∀ e, e ≠ e₀ → e ∉ es → γ e = 0 := by
      intro e hne0 hnes
      dsimp only [γ]
      have h0 : ∀ i : Fin es.length, (if es[i.1] = e then edgeSign i else 0) = 0 := by
        intro i; split_ifs with h
        · exfalso; exact hnes (h ▸ List.getElem_mem i.2)
        · rfl
      simp [hne0, h0]
    -- Divergence of `γ` is identically `0`!
    have hdiv_single : ∀ (e : E) (c : ℝ) (v : V),
        D.divergence (fun a => if a = e then c else 0) v =
        (if D.tail e = v then c else 0) - (if D.head e = v then c else 0) := by
      intro e c v
      unfold Digraph.divergence
      congr 1
      · by_cases ht : D.tail e = v
        · have he : e ∈ Finset.univ.filter (fun a => D.tail a = v) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
          simp [ht, Finset.sum_ite_eq', he]
        · have he : e ∉ Finset.univ.filter (fun a => D.tail a = v) := by simp [ht]
          simp [ht, Finset.sum_ite_eq', he]
      · by_cases hh : D.head e = v
        · have he : e ∈ Finset.univ.filter (fun a => D.head a = v) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩
          simp [hh, Finset.sum_ite_eq', he]
        · have he : e ∉ Finset.univ.filter (fun a => D.head a = v) := by simp [hh]
          simp [hh, Finset.sum_ite_eq', he]
    have hdiv_add : ∀ (f g : E → ℝ) (v : V),
        D.divergence (fun a => f a + g a) v = D.divergence f v + D.divergence g v := by
      intro f g v; unfold Digraph.divergence
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
    have hdiv_sum : ∀ (s : Finset (Fin es.length)) (f : Fin es.length → E → ℝ) (v : V),
        D.divergence (fun a => ∑ i ∈ s, f i a) v = ∑ i ∈ s, D.divergence (f i) v := by
      intro s f v
      unfold Digraph.divergence
      rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ.filter (fun a => D.head a = v)),
          ← Finset.sum_sub_distrib]
    have hdiv_γ : ∀ v : V, D.divergence γ v = 0 := by
      intro v
      dsimp only [γ]
      rw [hdiv_add, hdiv_single, hdiv_sum Finset.univ (fun i a => if es[i.1] = a then edgeSign i else 0) v]
      have hterm : ∀ i : Fin es.length,
          D.divergence (fun a => if es[i.1] = a then edgeSign i else 0) v =
          (if vs[i.1]'(by omega) = v then (1 : ℝ) else 0) -
          (if vs[i.1 + 1]'(by omega) = v then 1 else 0) := by
        intro i
        have hEq : (fun a : E => if es[i.1] = a then edgeSign i else 0) =
            (fun a : E => if a = es[i.1] then edgeSign i else 0) := by
          funext a; by_cases h : a = es[i.1] <;> simp [h, eq_comm]
        rw [hEq, hdiv_single]
        have hstep := hadj i.1 i.2 (by omega) (by omega)
        by_cases hfwd : D.tail es[i.1] = vs[i.1]'(by omega) ∧ D.head es[i.1] = vs[i.1 + 1]'(by omega)
        · rw [show edgeSign i = 1 from by simp [edgeSign, hfwd], hfwd.1, hfwd.2]
        · rcases hstep with h1 | h2
          · exact (hfwd h1).elim
          · rw [show edgeSign i = -1 from by simp [edgeSign, hfwd], h2.1, h2.2]
            split_ifs <;> ring
      simp_rw [hterm]
      -- Telescoping sum from `vs[0] = head e₀` to `vs[es.length] = tail e₀`!
      have htelescope : ∀ (n : ℕ) (hn : n < vs.length),
          ∑ i : Fin n, ((if vs[i.1]'(by omega) = v then (1 : ℝ) else 0) -
            (if vs[i.1 + 1]'(by omega) = v then 1 else 0)) =
          (if vs[0]'(by omega) = v then (1 : ℝ) else 0) - (if vs[n]'hn = v then 1 else 0) := by
        intro n
        induction n with
        | zero => intro _; simp
        | succ p ihp =>
          intro hp
          rw [Fin.sum_univ_castSucc]
          dsimp only [Fin.val_castSucc, Fin.val_last]
          rw [ihp (by omega)]
          ring
      rw [htelescope es.length (by omega)]
      have hv0 : vs[0]'(by omega) = D.head e₀ := by
        have h := List.head?_eq_some_iff.mp hhead
        rcases h with ⟨tl, hvs⟩
        simp [hvs]
      have hvn : vs[es.length]'(by omega) = D.tail e₀ := by
        have hne : vs ≠ [] := by intro h; rw [h] at hlen; simp at hlen
        have hidx : es.length = vs.length - 1 := by omega
        have hget : vs.getLast hne = D.tail e₀ := by
          rw [List.getLast?_eq_some_getLast hne] at hlast
          exact Option.some.inj hlast
        rw [List.getLast_eq_getElem hne] at hget
        simpa [hidx] using hget
      rw [hv0, hvn]
      ring
    -- Support set `C_arcs` of the cycle (`e₀` plus `es`), all inside `F` with `γ e ∈ {1, -1}`.
    let C_arcs : Finset E := insert e₀ es.toFinset
    have hC_ne : C_arcs.Nonempty := ⟨e₀, Finset.mem_insert_self _ _⟩
    have hC_sub_F : C_arcs ⊆ F := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | hes
      · exact he₀F
      · exact Finset.mem_of_mem_erase (hes_H e (List.mem_toFinset.mp hes))
    have hγ_pm : ∀ e ∈ C_arcs, γ e = 1 ∨ γ e = -1 := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | hes
      · exact Or.inl hγ_e0
      · rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp hes) with ⟨i, hi, rfl⟩
        rw [hγ_es ⟨i, hi⟩]
        dsimp only [edgeSign]; split_ifs <;> simp
    have hγ_zero_outside : ∀ e, e ∉ C_arcs → γ e = 0 := by
      intro e he
      refine hγ_out e (fun h => he (h ▸ Finset.mem_insert_self _ _))
        (fun h => he (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h)))
    -- Step size `t = min_{e ∈ C_arcs} slack(e) > 0`.
    let slack : E → ℝ := fun e => if γ e = 1 then 1 - X e else X e
    have hslack_pos : ∀ e ∈ C_arcs, 0 < slack e := by
      intro e he
      have h01' := hF_01 e (hC_sub_F he)
      dsimp only [slack]; split_ifs <;> linarith
    let t : ℝ := C_arcs.inf' hC_ne slack
    rcases Finset.exists_mem_eq_inf' hC_ne slack with ⟨e_hit, he_hit_C, ht_eq⟩
    have ht_eq' : t = slack e_hit := ht_eq
    have ht_pos : 0 < t := by rw [ht_eq']; exact hslack_pos e_hit he_hit_C
    have ht_le : ∀ e ∈ C_arcs, t ≤ slack e := fun e he => Finset.inf'_le slack he
    let X' : E → ℝ := fun e => X e + t * γ e
    have hX'_01 : ∀ e, 0 ≤ X' e ∧ X' e ≤ 1 := by
      intro e
      by_cases he : e ∈ C_arcs
      · have hle := ht_le e he
        rcases hγ_pm e he with h1 | hm1
        · dsimp only [X', slack] at hle ⊢
          rw [h1] at hle ⊢
          simp only [↓reduceIte] at hle
          exact ⟨by linarith [(h01 e).1], by linarith⟩
        · dsimp only [X', slack] at hle ⊢
          rw [hm1] at hle ⊢
          have hne : (-1 : ℝ) ≠ 1 := by norm_num
          simp only [hne, ↓reduceIte] at hle
          exact ⟨by linarith, by linarith [(h01 e).2]⟩
      · dsimp only [X']
        rw [hγ_zero_outside e he, mul_zero, add_zero]
        exact h01 e
    have hdiv_X' : ∀ v, D.divergence X' v = D.divergence X v := by
      intro v
      have h1 : D.divergence X' v = D.divergence X v + t * D.divergence γ v := by
        dsimp only [X']
        rw [hdiv_add]
        congr 1
        unfold Digraph.divergence
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub]
      rw [h1, hdiv_γ v, mul_zero, add_zero]
    have he_hit_01 : X' e_hit = 0 ∨ X' e_hit = 1 := by
      rcases hγ_pm e_hit he_hit_C with h1 | hm1
      · right
        dsimp only [X']
        rw [ht_eq', h1]
        simp [slack, h1]
      · left
        dsimp only [X']
        rw [ht_eq', hm1]
        have hne : (-1 : ℝ) ≠ 1 := by norm_num
        simp [slack, hm1, hne]
    have hcard' : (Finset.univ.filter fun e => X' e ≠ 0 ∧ X' e ≠ 1).card ≤ m := by
      have hsub : Finset.univ.filter (fun e => X' e ≠ 0 ∧ X' e ≠ 1) ⊆ F.erase e_hit := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨_, hne0, hne1⟩
        have hne_hit : e ≠ e_hit := by
          intro h; subst h; rcases he_hit_01 with h0 | h1
          · exact hne0 h0
          · exact hne1 h1
        refine Finset.mem_erase.mpr ⟨hne_hit, ?_⟩
        by_cases heC : e ∈ C_arcs
        · exact hC_sub_F heC
        · have hEq : X' e = X e := by dsimp only [X']; rw [hγ_zero_outside e heC, mul_zero, add_zero]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq ▸ hne0, hEq ▸ hne1⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (hC_sub_F he_hit_C)] at hle
      have hpos : 1 ≤ F.card := Finset.card_pos.mpr ⟨e_hit, hC_sub_F he_hit_C⟩
      have hFcard : F.card ≤ m + 1 := hcard
      omega
    rcases ih X' hX'_01 (fun v => by rw [hdiv_X' v]; exact hint v) hcard' with ⟨R, hR⟩
    exact ⟨R, fun v => (hR v).trans (hdiv_X' v)⟩

/-- Lemma 4.3 (Non-strict form, used in Theorem 3(a)):
from `p ∈ spanningTreePolytope D` and `a, b ≥ 0` with `a + b = 1 - p`, produces a bipartition
`(R, E \ R)` with `|(outArcs I) ∩ R| ≥ a(outArcs I)` on every ideal `I` and
`|(inArcs F) ∩ (E \ R)| ≥ b(inArcs F)` on every filter `F`. -/
theorem lem_rounding_real [Nonempty V] {D : Digraph V E}
    (hconn : D.IsWeaklyConnectedGraph)
    {p a b : E → ℝ} (hp : p ∈ spanningTreePolytope D)
    (hab : ∀ e, 0 ≤ a e ∧ 0 ≤ b e ∧ a e + b e = 1 - p e) :
    ∃ R : Finset E,
      (∀ I : Finset V, D.inDeg I = 0 → ∑ e ∈ D.outArcs I, a e ≤ ((D.outArcs I ∩ R).card : ℝ)) ∧
      (∀ F : Finset V, D.outDeg F = 0 →
        ∑ e ∈ D.inArcs F, b e ≤ ((D.inArcs F ∩ (Finset.univ \ R)).card : ℝ)) := by
  let c : E → ℝ := fun e => a e + p e / 2
  rcases exists_integral_div_approx hconn hp c with ⟨X, hXint, hXapprox⟩
  have hX_bounds : ∀ e, a e ≤ X e ∧ X e ≤ 1 - b e := by
    intro e
    have h1' : |X e - c e| ≤ p e / 2 := by linarith [hXapprox e]
    rw [abs_le] at h1'
    have h2 := (hab e).2.2
    dsimp only [c] at h1'
    constructor <;> linarith
  have hX_01 : ∀ e, 0 ≤ X e ∧ X e ≤ 1 := fun e =>
    ⟨le_trans (hab e).1 (hX_bounds e).1, le_trans (hX_bounds e).2 (by linarith [(hab e).2.1])⟩
  rcases lem_cycle_rounding D (Fintype.card E) X hX_01 hXint (Finset.card_le_univ _) with ⟨R, hR⟩
  refine ⟨R, ?_, ?_⟩
  · intro I hI
    have hsum_R : ∑ v ∈ I, D.divergence (fun e => if e ∈ R then (1 : ℝ) else 0) v =
        ((D.outArcs I ∩ R).card : ℝ) := by
      rw [D.sum_divergence_eq_cut]
      have hin : D.inArcs I = ∅ := Finset.card_eq_zero.mp hI
      rw [hin, Finset.sum_empty, sub_zero, Finset.sum_boole, Finset.filter_mem_eq_inter]
    have hsum_X : ∑ v ∈ I, D.divergence X v = ∑ e ∈ D.outArcs I, X e := by
      rw [D.sum_divergence_eq_cut]
      have hin : D.inArcs I = ∅ := Finset.card_eq_zero.mp hI
      rw [hin, Finset.sum_empty, sub_zero]
    have hEq : ((D.outArcs I ∩ R).card : ℝ) = ∑ e ∈ D.outArcs I, X e := by
      rw [← hsum_R, ← hsum_X]
      exact Finset.sum_congr rfl fun v _ => hR v
    rw [hEq]
    exact Finset.sum_le_sum fun e _ => (hX_bounds e).1
  · intro F hF
    have hsum_R : ∑ v ∈ F, D.divergence (fun e => if e ∈ R then (1 : ℝ) else 0) v =
        - ((D.inArcs F ∩ R).card : ℝ) := by
      rw [D.sum_divergence_eq_cut]
      have hout : D.outArcs F = ∅ := Finset.card_eq_zero.mp hF
      rw [hout, Finset.sum_empty, zero_sub, Finset.sum_boole, Finset.filter_mem_eq_inter]
    have hsum_X : ∑ v ∈ F, D.divergence X v = - ∑ e ∈ D.inArcs F, X e := by
      rw [D.sum_divergence_eq_cut]
      have hout : D.outArcs F = ∅ := Finset.card_eq_zero.mp hF
      rw [hout, Finset.sum_empty, zero_sub]
    have hEq : ((D.inArcs F ∩ R).card : ℝ) = ∑ e ∈ D.inArcs F, X e := by
      have h := Finset.sum_congr (s₁ := F) (s₂ := F) rfl (fun v _ => hR v)
      rw [hsum_R, hsum_X] at h
      linarith
    have hsplit : D.inArcs F = (D.inArcs F ∩ R) ∪ (D.inArcs F ∩ (Finset.univ \ R)) := by
      ext e
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases he : e ∈ R <;> simp [he]
    have hdisj : Disjoint (D.inArcs F ∩ R) (D.inArcs F ∩ (Finset.univ \ R)) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
    have hcard_eq : ((D.inArcs F ∩ (Finset.univ \ R)).card : ℝ) =
        ∑ e ∈ D.inArcs F, (1 - X e) := by
      have hc : (D.inArcs F).card = (D.inArcs F ∩ R).card + (D.inArcs F ∩ (Finset.univ \ R)).card := by
        conv_lhs => rw [hsplit]
        exact Finset.card_union_of_disjoint hdisj
      have hcr : ((D.inArcs F).card : ℝ) =
          ((D.inArcs F ∩ R).card : ℝ) + ((D.inArcs F ∩ (Finset.univ \ R)).card : ℝ) := by
        exact_mod_cast hc
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← hEq]
      linarith
    rw [hcard_eq]
    exact Finset.sum_le_sum fun e _ => by linarith [(hX_bounds e).2]

/-- Lemma 4.3 (Strict integer form): given `p ∈ spanningTreePolytope D` and `a, b ≥ 0` with
`a + b = 1 - p` satisfying strict reserve inequalities `a(outArcs I) > jR I - 1` (`I ∈ Rrows`)
and `b(inArcs F) > jB F - 1` (`F ∈ Brows`), there exists a red-blue bipartition `(R, E \ R)`
satisfying `|(outArcs I) ∩ R| ≥ jR I` and `|(inArcs F) ∩ (E \ R)| ≥ jB F`. -/
theorem lem_rounding [Nonempty V] {D : Digraph V E}
    (hconn : D.IsWeaklyConnectedGraph)
    (Rrows Brows : Finset (Finset V)) (jR jB : Finset V → ℕ)
    (hR_ideal : ∀ I ∈ Rrows, D.inDeg I = 0) (hB_filter : ∀ F ∈ Brows, D.outDeg F = 0)
    {p a b : E → ℝ} (hp : p ∈ spanningTreePolytope D)
    (hab : ∀ e, 0 ≤ a e ∧ 0 ≤ b e ∧ a e + b e = 1 - p e)
    (hR : ∀ I ∈ Rrows, ((jR I - 1 : ℕ) : ℝ) < ∑ e ∈ D.outArcs I, a e)
    (hB : ∀ F ∈ Brows, ((jB F - 1 : ℕ) : ℝ) < ∑ e ∈ D.inArcs F, b e) :
    ∃ R : Finset E,
      (∀ I ∈ Rrows, jR I ≤ (D.outArcs I ∩ R).card) ∧
      (∀ F ∈ Brows, jB F ≤ (D.inArcs F ∩ (Finset.univ \ R)).card) := by
  rcases lem_rounding_real hconn hp hab with ⟨R, hR_real, hB_real⟩
  refine ⟨R, ?_, ?_⟩
  · intro I hI
    have hlt : ((jR I - 1 : ℕ) : ℝ) < ((D.outArcs I ∩ R).card : ℝ) :=
      lt_of_lt_of_le (hR I hI) (hR_real I (hR_ideal I hI))
    have hnat : jR I - 1 < (D.outArcs I ∩ R).card := by exact_mod_cast hlt
    omega
  · intro F hF
    have hlt : ((jB F - 1 : ℕ) : ℝ) < ((D.inArcs F ∩ (Finset.univ \ R)).card : ℝ) :=
      lt_of_lt_of_le (hB F hF) (hB_real F (hB_filter F hF))
    have hnat : jB F - 1 < (D.inArcs F ∩ (Finset.univ \ R)).card := by exact_mod_cast hlt
    omega

end CycleRounding

end WoodallStrictQuarter
