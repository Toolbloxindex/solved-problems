module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Tactic

/-!
# Single-Site Spin-`(n/2)` Hilbert Space, `su(2)` Algebra, and Diagonalization Utilities

This module establishes:
* The finite-dimensional Hilbert spaces `SpinSpace n`, `TwoSpinSpace m n`, `ThreeSpinSpace a b c`
* General Hilbert-space helpers (`isAdjointPair_of_basis`, `isSymmetric_of_basis`,
  `orthogonal_of_isSymmetric_eigenvectors`, `mkOrthonormalBasisOfCard`, and exact spectral
  multiplicity / rank / trace formulas for any orthonormal eigenbasis)
* An abstract `Su2Rep` package proving the universal `su(2)` ladder identities, Casimir
  commutation and symmetry, and lowered-state inner-product formulas once for all spaces
* The concrete single-site spin-`(n/2)` operators `spinSz, spinSp, spinSm, spinSx, spinSy,
  spinCasimir` in the normalized Dicke basis, verifying the `su(2)` commutation relations,
  Hermiticity, and Casimir eigenvalue `(n/2)(n/2 + 1)`.
-/

@[expose] public section

namespace AKLT

open scoped InnerProductSpace

/-- Spin-`(n/2)` Hilbert space `H_{n/2}` of dimension `n + 1` in the normalized Dicke basis. -/
abbrev SpinSpace (n : ℕ) := EuclideanSpace ℂ (Fin (n + 1))

/-- Two-spin tensor-product Hilbert space `H_{m/2} ⊗ H_{n/2}`. -/
abbrev TwoSpinSpace (m n : ℕ) := EuclideanSpace ℂ (Fin (m + 1) × Fin (n + 1))

/-- Three-spin tensor-product Hilbert space `H_{a/2} ⊗ H_{b/2} ⊗ H_{c/2}`. -/
abbrev ThreeSpinSpace (a b c : ℕ) :=
  EuclideanSpace ℂ (Fin (a + 1) × Fin (b + 1) × Fin (c + 1))

/-- Real eigenvalue set of a linear endomorphism `T` on a complex vector space. -/
def realEigenvalues {E : Type*} [AddCommGroup E] [Module ℂ E] (T : Module.End ℂ E) : Set ℝ :=
  {μ : ℝ | T.HasEigenvalue (μ : ℂ)}

/-! ### General Hilbert-Space & Eigenbasis Utilities -/

lemma isAdjointPair_of_basis {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (b : OrthonormalBasis ι ℂ E)
    (T S : Module.End ℂ E)
    (h : ∀ i j : ι, ⟪T (b i), b j⟫_ℂ = ⟪b i, S (b j)⟫_ℂ) :
    ∀ x y : E, ⟪T x, y⟫_ℂ = ⟪x, S y⟫_ℂ := by
  intro x y
  conv_lhs => rw [← b.sum_repr' x, ← b.sum_repr' y]
  conv_rhs => rw [← b.sum_repr' x, ← b.sum_repr' y]
  simp only [map_sum, map_smul, inner_sum, sum_inner, inner_smul_right, inner_smul_left]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h i j]

lemma isSymmetric_of_basis {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (b : OrthonormalBasis ι ℂ E)
    (T : Module.End ℂ E)
    (h : ∀ i j : ι, ⟪T (b i), b j⟫_ℂ = ⟪b i, T (b j)⟫_ℂ) :
    T.IsSymmetric :=
  isAdjointPair_of_basis b T T h

lemma isSymmetric_mul_of_comm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T S : Module.End ℂ E} (hT : T.IsSymmetric) (hS : S.IsSymmetric) (hcomm : T * S = S * T) :
    (T * S).IsSymmetric := by
  intro x y
  calc
    ⟪(T * S) x, y⟫_ℂ = ⟪T (S x), y⟫_ℂ := rfl
    _ = ⟪S x, T y⟫_ℂ := hT (S x) y
    _ = ⟪x, S (T y)⟫_ℂ := hS x (T y)
    _ = ⟪x, (S * T) y⟫_ℂ := rfl
    _ = ⟪x, (T * S) y⟫_ℂ := by rw [← hcomm]

lemma orthogonal_of_isSymmetric_eigenvectors {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {T : Module.End ℂ E} (hT : T.IsSymmetric)
    {x y : E} {μ ν : ℂ} (hx : T x = μ • x) (hy : T y = ν • y) (hne : μ ≠ ν) :
    ⟪x, y⟫_ℂ = 0 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hreal : starRingEnd ℂ μ = μ := by
      have h1 : ⟪T x, x⟫_ℂ = ⟪x, T x⟫_ℂ := hT x x
      rw [hx, inner_smul_left, inner_smul_right] at h1
      have hxx : ⟪x, x⟫_ℂ ≠ 0 := by
        rw [inner_self_ne_zero]
        exact hx0
      exact mul_right_cancel₀ hxx h1
    have h2 : ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ := hT x y
    rw [hx, hy, inner_smul_left, inner_smul_right, hreal] at h2
    have h3 : (μ - ν) * ⟪x, y⟫_ℂ = 0 := by linear_combination h2
    exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hne)

/-- Promote an orthonormal family of cardinality `finrank ℂ E` to an `OrthonormalBasis`. -/
noncomputable def mkOrthonormalBasisOfCard {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (v : ι → E) (hv : Orthonormal ℂ v) (hcard : Fintype.card ι = Module.finrank ℂ E) :
    OrthonormalBasis ι ℂ E :=
  OrthonormalBasis.mk hv (Submodule.eq_top_of_finrank_eq
    (by rw [finrank_span_eq_card hv.linearIndependent, hcard])).ge

@[simp]
lemma mkOrthonormalBasisOfCard_apply {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (v : ι → E) (hv : Orthonormal ℂ v) (hcard : Fintype.card ι = Module.finrank ℂ E) (i : ι) :
    mkOrthonormalBasisOfCard v hv hcard i = v i := by
  simp [mkOrthonormalBasisOfCard]

/-! ### Exact Spectral Multiplicity, Rank, and Trace From an Orthonormal Eigenbasis -/

section EigenbasisSpectral

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma eigenspace_eq_span_of_eigenbasis [DecidableEq ι] (b : OrthonormalBasis ι ℂ E)
    (T : Module.End ℂ E) (f : ι → ℂ) (hT : ∀ i, T (b i) = f i • b i) (μ : ℂ) :
    T.eigenspace μ = Submodule.span ℂ (Set.range (fun i : {i : ι // f i = μ} => b i.1)) := by
  apply le_antisymm
  · intro x hx
    rw [Module.End.mem_eigenspace_iff] at hx
    have hcoeff : ∀ i : ι, f i ≠ μ → ⟪b i, x⟫_ℂ = 0 := by
      intro i hi
      have h1 : ⟪b i, T x⟫_ℂ = μ * ⟪b i, x⟫_ℂ := by
        rw [hx, inner_smul_right]
      have h2 : ⟪b i, T x⟫_ℂ = f i * ⟪b i, x⟫_ℂ := by
        conv_lhs => rw [← b.sum_repr' x]
        simp only [map_sum, map_smul, hT, inner_sum, inner_smul_right,
          b.inner_eq_ite]
        rw [Finset.sum_eq_single i]
        · simp [mul_comm]
        · intro j _ hji
          rw [ite_eq_right (Ne.symm hji), mul_zero, mul_zero]
        · intro hi'; exact absurd (Finset.mem_univ i) hi'
      have h3 : (f i - μ) * ⟪b i, x⟫_ℂ = 0 := by linear_combination h2.symm.trans h1
      exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hi)
    rw [← b.sum_repr' x]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : f i = μ
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · rw [hcoeff i hi, zero_smul]
      exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, hT i, hi]

lemma finrank_eigenspace_of_eigenbasis [DecidableEq ι] (b : OrthonormalBasis ι ℂ E)
    (T : Module.End ℂ E) (f : ι → ℂ) (hT : ∀ i, T (b i) = f i • b i) (μ : ℂ)
    [DecidablePred fun i : ι => f i = μ] :
    Module.finrank ℂ (T.eigenspace μ) = Fintype.card {i : ι // f i = μ} := by
  rw [eigenspace_eq_span_of_eigenbasis b T f hT μ]
  have hli : LinearIndependent ℂ (fun i : {i : ι // f i = μ} => b i.1) :=
    b.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
  exact finrank_span_eq_card hli

lemma hasEigenvalue_iff_of_eigenbasis [DecidableEq ι] [FiniteDimensional ℂ E]
    (b : OrthonormalBasis ι ℂ E)
    (T : Module.End ℂ E) (f : ι → ℂ) (hT : ∀ i, T (b i) = f i • b i) (μ : ℂ) :
    T.HasEigenvalue μ ↔ ∃ i : ι, f i = μ := by
  classical
  have hcard := finrank_eigenspace_of_eigenbasis b T f hT μ
  have heq : T.HasEigenvalue μ ↔ T.eigenspace μ ≠ ⊥ := Iff.rfl
  rw [heq, ne_eq, ← Submodule.finrank_eq_zero (R := ℂ), hcard]
  constructor
  · intro hne
    have hpos : 0 < Fintype.card {i : ι // f i = μ} := Nat.pos_of_ne_zero hne
    obtain ⟨⟨i, hi⟩⟩ := Fintype.card_pos_iff.mp hpos
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    have hpos : 0 < Fintype.card {j : ι // f j = μ} := Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
    exact Nat.ne_of_gt hpos

lemma range_eq_span_of_eigenbasis (b : OrthonormalBasis ι ℂ E)
    (T : Module.End ℂ E) (f : ι → ℂ) (hT : ∀ i, T (b i) = f i • b i) :
    LinearMap.range T = Submodule.span ℂ (Set.range (fun i : {i : ι // f i ≠ 0} => b i.1)) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [← b.sum_repr' x, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, hT i]
    by_cases hi : f i = 0
    · simp [hi]
    · rw [smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    refine ⟨(f i)⁻¹ • b i, ?_⟩
    rw [map_smul, hT i, smul_smul, inv_mul_cancel₀ hi, one_smul]

lemma finrank_range_of_eigenbasis (b : OrthonormalBasis ι ℂ E)
    (T : Module.End ℂ E) (f : ι → ℂ) (hT : ∀ i, T (b i) = f i • b i)
    [DecidablePred fun i : ι => f i ≠ 0] :
    Module.finrank ℂ (LinearMap.range T) = Fintype.card {i : ι // f i ≠ 0} := by
  rw [range_eq_span_of_eigenbasis b T f hT]
  have hli : LinearIndependent ℂ (fun i : {i : ι // f i ≠ 0} => b i.1) :=
    b.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
  exact finrank_span_eq_card hli

lemma trace_eq_sum_inner_of_basis [DecidableEq ι] (b : OrthonormalBasis ι ℂ E)
    (T : Module.End ℂ E) :
    LinearMap.trace ℂ E T = ∑ i : ι, ⟪b i, T (b i)⟫_ℂ := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis T, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]

lemma trace_eq_sum_of_eigenbasis [DecidableEq ι] (b : OrthonormalBasis ι ℂ E)
    (T : Module.End ℂ E) (f : ι → ℂ) (hT : ∀ i, T (b i) = f i • b i) :
    LinearMap.trace ℂ E T = ∑ i : ι, f i := by
  rw [trace_eq_sum_inner_of_basis b T]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hT i, inner_smul_right, b.inner_eq_ite, ite_eq_left rfl, mul_one]

end EigenbasisSpectral

/-! ### Abstract `su(2)` Representation and Universal Ladder Algebra -/

/-- A unitary finite-dimensional `su(2)` representation on a complex Hilbert space `E`. -/
structure Su2Rep (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  Sz : Module.End ℂ E
  Sp : Module.End ℂ E
  Sm : Module.End ℂ E
  comm_Sp_Sm : Sp * Sm - Sm * Sp = (2 : ℂ) • Sz
  comm_Sz_Sp : Sz * Sp - Sp * Sz = Sp
  comm_Sz_Sm : Sz * Sm - Sm * Sz = -Sm
  Sp_adj_Sm : ∀ x y : E, ⟪Sp x, y⟫_ℂ = ⟪x, Sm y⟫_ℂ
  Sz_symm : Sz.IsSymmetric

namespace Su2Rep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

noncomputable def Sx (R : Su2Rep E) : Module.End ℂ E := (((2 : ℕ) : ℂ))⁻¹ • (R.Sp + R.Sm)
noncomputable def Sy (R : Su2Rep E) : Module.End ℂ E := (((2 : ℕ) : ℂ) * Complex.I)⁻¹ • (R.Sp - R.Sm)
noncomputable def casimir (R : Su2Rep E) : Module.End ℂ E :=
  R.Sx * R.Sx + R.Sy * R.Sy + R.Sz * R.Sz

lemma Sm_adj_Sp (R : Su2Rep E) (x y : E) : ⟪R.Sm x, y⟫_ℂ = ⟪x, R.Sp y⟫_ℂ := by
  have h := R.Sp_adj_Sm y x
  rw [← inner_conj_symm (R.Sm x) y, ← inner_conj_symm x (R.Sp y), h]

lemma casimir_eq_sm_sp (R : Su2Rep E) :
    R.casimir = R.Sm * R.Sp + R.Sz * R.Sz + R.Sz := by
  have hSpSm : R.Sp * R.Sm = R.Sm * R.Sp + (2 : ℂ) • R.Sz := by
    rw [← R.comm_Sp_Sm]
    abel
  have h1 : R.Sx * R.Sx + R.Sy * R.Sy = (2 : ℂ)⁻¹ • (R.Sp * R.Sm + R.Sm * R.Sp) := by
    unfold Sx Sy
    ext x
    simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, map_add, map_sub, map_smul, smul_add, smul_sub, smul_smul]
    have hI : (2 * Complex.I)⁻¹ * (2 * Complex.I)⁻¹ = -(4 : ℂ)⁻¹ := by
      field_simp
      rw [Complex.I_sq]
      ring
    have h2 : (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ = (4 : ℂ)⁻¹ := by norm_num
    simp only [Nat.cast_ofNat]
    rw [hI, h2]
    module
  unfold casimir
  rw [h1, hSpSm]
  ext x
  simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp]
  module

lemma Sx_symm (R : Su2Rep E) : R.Sx.IsSymmetric := by
  intro x y
  unfold Sx
  simp only [LinearMap.smul_apply, LinearMap.add_apply, inner_smul_left, inner_smul_right,
    inner_add_left, inner_add_right]
  have h2 : starRingEnd ℂ (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [map_inv₀, map_ofNat]
  simp only [Nat.cast_ofNat]
  rw [h2, R.Sp_adj_Sm, R.Sm_adj_Sp, add_comm]

lemma Sy_symm (R : Su2Rep E) : R.Sy.IsSymmetric := by
  intro x y
  unfold Sy
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, inner_smul_left, inner_smul_right,
    inner_sub_left, inner_sub_right]
  have h2I : starRingEnd ℂ (2 * Complex.I)⁻¹ = -(2 * Complex.I)⁻¹ := by
    rw [map_inv₀, map_mul, map_ofNat, Complex.conj_I, mul_neg, inv_neg]
  simp only [Nat.cast_ofNat]
  rw [h2I, R.Sp_adj_Sm, R.Sm_adj_Sp]
  ring

lemma casimir_symm (R : Su2Rep E) : R.casimir.IsSymmetric := by
  unfold casimir
  refine ((isSymmetric_mul_of_comm R.Sx_symm R.Sx_symm rfl).add
    (isSymmetric_mul_of_comm R.Sy_symm R.Sy_symm rfl)).add
    (isSymmetric_mul_of_comm R.Sz_symm R.Sz_symm rfl)

lemma comm_Sx_Sy (R : Su2Rep E) : R.Sx * R.Sy - R.Sy * R.Sx = Complex.I • R.Sz := by
  unfold Sx Sy
  have hcomm := R.comm_Sp_Sm
  ext x
  have hcx : R.Sp (R.Sm x) = (2 : ℂ) • R.Sz x + R.Sm (R.Sp x) := by
    have h := LinearMap.congr_fun hcomm x
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply] at h
    exact eq_add_of_sub_eq h
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.add_apply,
    LinearMap.smul_apply, map_add, map_sub, map_smul, smul_add, smul_sub, smul_smul, hcx]
  have h2I : (2 * Complex.I)⁻¹ = -(Complex.I / 2) := by
    field_simp
    rw [Complex.I_sq]
    ring
  simp only [Nat.cast_ofNat]
  rw [h2I]
  module

lemma comm_Sy_Sz (R : Su2Rep E) : R.Sy * R.Sz - R.Sz * R.Sy = Complex.I • R.Sx := by
  unfold Sx Sy
  have h1 := R.comm_Sz_Sp
  have h2 := R.comm_Sz_Sm
  ext x
  have h1x : R.Sz (R.Sp x) = R.Sp x + R.Sp (R.Sz x) := by
    have h := LinearMap.congr_fun h1 x
    simp only [LinearMap.sub_apply, mul_apply_eq_comp] at h
    exact eq_add_of_sub_eq h
  have h2x : R.Sz (R.Sm x) = -R.Sm x + R.Sm (R.Sz x) := by
    have h := LinearMap.congr_fun h2 x
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.neg_apply] at h
    exact eq_add_of_sub_eq h
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.add_apply,
    LinearMap.smul_apply, map_sub, map_smul, smul_sub, smul_add, smul_smul, h1x, h2x]
  have hcoef : (2 * Complex.I)⁻¹ = -(Complex.I / 2) := by
    field_simp
    rw [Complex.I_sq]
    ring
  simp only [Nat.cast_ofNat]
  rw [hcoef]
  module

lemma comm_Sz_Sx (R : Su2Rep E) : R.Sz * R.Sx - R.Sx * R.Sz = Complex.I • R.Sy := by
  unfold Sx Sy
  have h1 := R.comm_Sz_Sp
  have h2 := R.comm_Sz_Sm
  ext x
  have h1x : R.Sz (R.Sp x) = R.Sp x + R.Sp (R.Sz x) := by
    have h := LinearMap.congr_fun h1 x
    simp only [LinearMap.sub_apply, mul_apply_eq_comp] at h
    exact eq_add_of_sub_eq h
  have h2x : R.Sz (R.Sm x) = -R.Sm x + R.Sm (R.Sz x) := by
    have h := LinearMap.congr_fun h2 x
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.neg_apply] at h
    exact eq_add_of_sub_eq h
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.add_apply,
    LinearMap.smul_apply, map_add, map_smul, smul_sub, smul_add, smul_smul, h1x, h2x]
  have hcoef : Complex.I * (2 * Complex.I)⁻¹ = (2 : ℂ)⁻¹ := by
    have hi : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp
  simp only [Nat.cast_ofNat]
  rw [hcoef]
  module

/-- Ladder norm factor `∏_{j=0}^{t-1} (j + 1)(M - j)` for lowering `t` steps from weight `M/2`. -/
def ladderFactor (M t : ℕ) : ℝ :=
  ∏ j ∈ Finset.range t, (((j + 1) * (M - j) : ℕ) : ℝ)

@[simp]
lemma ladderFactor_zero (M : ℕ) : ladderFactor M 0 = 1 := by
  simp [ladderFactor]

lemma ladderFactor_succ (M t : ℕ) :
    ladderFactor M (t + 1) = ladderFactor M t * (((t + 1) * (M - t) : ℕ) : ℝ) := by
  simp [ladderFactor, Finset.prod_range_succ]

lemma ladderFactor_pos {M t : ℕ} (ht : t ≤ M) : 0 < ladderFactor M t := by
  unfold ladderFactor
  refine Finset.prod_pos fun j hj => ?_
  have hjt : j < t := Finset.mem_range.mp hj
  have h1 : 0 < j + 1 := Nat.succ_pos j
  have h2 : 0 < M - j := by omega
  positivity

lemma Sz_pow_Sm (R : Su2Rep E) {v : E} {M : ℕ} (hv_sz : R.Sz v = ((M : ℂ) / 2) • v) (t : ℕ) :
    R.Sz ((R.Sm ^ t) v) = ((M : ℂ) / 2 - (t : ℂ)) • ((R.Sm ^ t) v) := by
  induction t with
  | zero => simpa using hv_sz
  | succ t ih =>
    have hpow : (R.Sm ^ (t + 1)) v = R.Sm ((R.Sm ^ t) v) := by
      rw [pow_succ', mul_apply_eq_comp]
    rw [hpow]
    have hcomm := LinearMap.congr_fun R.comm_Sz_Sm ((R.Sm ^ t) v)
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.neg_apply] at hcomm
    have hstep : R.Sz (R.Sm ((R.Sm ^ t) v)) = -R.Sm ((R.Sm ^ t) v) + R.Sm (R.Sz ((R.Sm ^ t) v)) :=
      eq_add_of_sub_eq hcomm
    rw [hstep, ih, map_smul]
    push_cast
    module

lemma Sp_pow_Sm_succ (R : Su2Rep E) {v : E} {M : ℕ}
    (hv_sp : R.Sp v = 0) (hv_sz : R.Sz v = ((M : ℂ) / 2) • v) (t : ℕ) :
    R.Sp ((R.Sm ^ (t + 1)) v) =
      (((t + 1 : ℂ) * ((M : ℂ) - (t : ℂ))) • ((R.Sm ^ t) v)) := by
  induction t with
  | zero =>
    have hcomm := LinearMap.congr_fun R.comm_Sp_Sm v
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply] at hcomm
    rw [pow_one, pow_zero, one_apply_eq_self]
    have hstep : R.Sp (R.Sm v) = R.Sm (R.Sp v) + (2 : ℂ) • R.Sz v := by
      rw [← hcomm]
      abel
    rw [hstep, hv_sp, map_zero, zero_add, hv_sz, smul_smul]
    congr 1
    ring
  | succ t ih =>
    have hpow : (R.Sm ^ (t + 2)) v = R.Sm ((R.Sm ^ (t + 1)) v) := by
      rw [pow_succ', mul_apply_eq_comp]
    rw [hpow]
    have hcomm := LinearMap.congr_fun R.comm_Sp_Sm ((R.Sm ^ (t + 1)) v)
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply] at hcomm
    have hstep : R.Sp (R.Sm ((R.Sm ^ (t + 1)) v)) =
        R.Sm (R.Sp ((R.Sm ^ (t + 1)) v)) + (2 : ℂ) • R.Sz ((R.Sm ^ (t + 1)) v) := by
      rw [← hcomm]
      abel
    rw [hstep, ih, R.Sz_pow_Sm hv_sz (t + 1), map_smul]
    have hpow1 : R.Sm ((R.Sm ^ t) v) = (R.Sm ^ (t + 1)) v := by
      rw [pow_succ', mul_apply_eq_comp]
    rw [hpow1, smul_smul, ← add_smul]
    congr 1
    push_cast
    ring

lemma casimir_pow_Sm (R : Su2Rep E) {v : E} {M : ℕ}
    (hv_sp : R.Sp v = 0) (hv_sz : R.Sz v = ((M : ℂ) / 2) • v) (t : ℕ) :
    R.casimir ((R.Sm ^ t) v) = (((M : ℂ) / 2) * ((M : ℂ) / 2 + 1)) • ((R.Sm ^ t) v) := by
  rw [R.casimir_eq_sm_sp]
  simp only [LinearMap.add_apply, mul_apply_eq_comp]
  rw [R.Sz_pow_Sm hv_sz t, map_smul, R.Sz_pow_Sm hv_sz t, smul_smul]
  cases t with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, hv_sp, map_zero, zero_add, Nat.cast_zero, sub_zero]
    rw [← add_smul]
    congr 1
    ring
  | succ t =>
    rw [R.Sp_pow_Sm_succ hv_sp hv_sz t, map_smul]
    have hpow1 : R.Sm ((R.Sm ^ t) v) = (R.Sm ^ (t + 1)) v := by
      rw [pow_succ', mul_apply_eq_comp]
    rw [hpow1, ← add_smul, ← add_smul]
    congr 1
    push_cast
    ring

lemma inner_pow_Sm (R : Su2Rep E) {v w : E} {M : ℕ}
    (hw_sp : R.Sp w = 0) (hw_sz : R.Sz w = ((M : ℂ) / 2) • w)
    {t : ℕ} (ht : t ≤ M) :
    ⟪(R.Sm ^ t) v, (R.Sm ^ t) w⟫_ℂ = (ladderFactor M t : ℂ) * ⟪v, w⟫_ℂ := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hpow_v : (R.Sm ^ (t + 1)) v = R.Sm ((R.Sm ^ t) v) := by
      rw [pow_succ', mul_apply_eq_comp]
    have hpow_w : (R.Sm ^ (t + 1)) w = R.Sm ((R.Sm ^ t) w) := by
      rw [pow_succ', mul_apply_eq_comp]
    rw [hpow_v, R.Sm_adj_Sp, R.Sp_pow_Sm_succ hw_sp hw_sz t, inner_smul_right,
      ih (Nat.le_of_succ_le ht), ladderFactor_succ]
    have hsub : ((M - t : ℕ) : ℂ) = (M : ℂ) - (t : ℂ) :=
      Nat.cast_sub (Nat.le_of_succ_le ht)
    push_cast
    rw [hsub]
    ring

lemma norm_sq_pow_Sm (R : Su2Rep E) {v : E} {M : ℕ}
    (hv_sp : R.Sp v = 0) (hv_sz : R.Sz v = ((M : ℂ) / 2) • v)
    {t : ℕ} (ht : t ≤ M) :
    ‖(R.Sm ^ t) v‖ ^ 2 = ladderFactor M t * ‖v‖ ^ 2 := by
  have h := R.inner_pow_Sm (v := v) hv_sp hv_sz ht
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  push_cast
  exact h

lemma casimir_eigval_inj {M₁ M₂ : ℕ}
    (h : (((M₁ : ℂ) / 2) * ((M₁ : ℂ) / 2 + 1)) = (((M₂ : ℂ) / 2) * ((M₂ : ℂ) / 2 + 1))) :
    M₁ = M₂ := by
  have hC : ((((M₁ : ℝ) / 2) * ((M₁ : ℝ) / 2 + 1) : ℝ) : ℂ) =
      ((((M₂ : ℝ) / 2) * ((M₂ : ℝ) / 2 + 1) : ℝ) : ℂ) := by
    push_cast
    exact h
  have hR : ((M₁ : ℝ) / 2) * ((M₁ : ℝ) / 2 + 1) = ((M₂ : ℝ) / 2) * ((M₂ : ℝ) / 2 + 1) :=
    Complex.ofReal_injective hC
  have hmul : ((M₁ : ℝ) - (M₂ : ℝ)) * ((M₁ : ℝ) + (M₂ : ℝ) + 2) = 0 := by nlinarith
  have hpos : (0 : ℝ) < (M₁ : ℝ) + (M₂ : ℝ) + 2 := by positivity
  have heq : (M₁ : ℝ) = (M₂ : ℝ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (ne_of_gt hpos))
  exact_mod_cast heq

end Su2Rep

/-! ### Concrete Single-Site Spin-`(n/2)` Operators on `SpinSpace n` -/

/-- Single-site `S_z` in the normalized Dicke basis: `S_z e_r = (n/2 - r) e_r`. -/
noncomputable def spinSz (n : ℕ) : Module.End ℂ (SpinSpace n) :=
  (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toBasis.constr ℂ fun r =>
    (((n : ℂ) / ((2 : ℕ) : ℂ) - (r : ℂ)) • EuclideanSpace.single r (1 : ℂ))

/-- Single-site raising operator `S_+` in the normalized Dicke basis. -/
noncomputable def spinSp (n : ℕ) : Module.End ℂ (SpinSpace n) :=
  (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toBasis.constr ℂ fun r =>
    if _h : 0 < (r : ℕ) then
      ((Real.sqrt ((r : ℝ) * (n - r + 1 : ℝ)) : ℂ) •
        EuclideanSpace.single (⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le r.1 1) r.2⟩ : Fin (n + 1)) (1 : ℂ))
    else 0

/-- Single-site lowering operator `S_-` in the normalized Dicke basis. -/
noncomputable def spinSm (n : ℕ) : Module.End ℂ (SpinSpace n) :=
  (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toBasis.constr ℂ fun r =>
    if h : (r : ℕ) < n then
      ((Real.sqrt (((r : ℝ) + 1) * (n - r : ℝ)) : ℂ) •
        EuclideanSpace.single (⟨r.1 + 1, Nat.succ_lt_succ h⟩ : Fin (n + 1)) (1 : ℂ))
    else 0

noncomputable def spinSx (n : ℕ) : Module.End ℂ (SpinSpace n) := (((2 : ℕ) : ℂ))⁻¹ • (spinSp n + spinSm n)
noncomputable def spinSy (n : ℕ) : Module.End ℂ (SpinSpace n) :=
  (((2 : ℕ) : ℂ) * Complex.I)⁻¹ • (spinSp n - spinSm n)

noncomputable def spinCasimir (n : ℕ) : Module.End ℂ (SpinSpace n) :=
  spinSx n * spinSx n + spinSy n * spinSy n + spinSz n * spinSz n

@[simp]
lemma spinSz_apply_single (n : ℕ) (r : Fin (n + 1)) :
    spinSz n (EuclideanSpace.single r (1 : ℂ)) =
      (((n : ℂ) / 2 - (r : ℂ)) • EuclideanSpace.single r (1 : ℂ)) := by
  have h := (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toBasis.constr_basis ℂ
    (fun r : Fin (n + 1) => (((n : ℂ) / ((2 : ℕ) : ℂ) - (r : ℂ)) • EuclideanSpace.single r (1 : ℂ))) r
  simpa only [spinSz, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, Nat.cast_ofNat] using h

@[simp]
lemma spinSp_apply_single (n : ℕ) (r : Fin (n + 1)) :
    spinSp n (EuclideanSpace.single r (1 : ℂ)) =
      if h : 0 < (r : ℕ) then
        ((Real.sqrt ((r : ℝ) * (n - r + 1 : ℝ)) : ℂ) •
          EuclideanSpace.single (⟨r - 1, by omega⟩ : Fin (n + 1)) (1 : ℂ))
      else 0 := by
  have h := (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toBasis.constr_basis ℂ
    (fun r : Fin (n + 1) =>
      if h : 0 < (r : ℕ) then
        ((Real.sqrt ((r : ℝ) * (n - r + 1 : ℝ)) : ℂ) •
          EuclideanSpace.single (⟨r - 1, by omega⟩ : Fin (n + 1)) (1 : ℂ))
      else 0) r
  simpa only [spinSp, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] using h

@[simp]
lemma spinSm_apply_single (n : ℕ) (r : Fin (n + 1)) :
    spinSm n (EuclideanSpace.single r (1 : ℂ)) =
      if h : (r : ℕ) < n then
        ((Real.sqrt (((r : ℝ) + 1) * (n - r : ℝ)) : ℂ) •
          EuclideanSpace.single (⟨r + 1, by omega⟩ : Fin (n + 1)) (1 : ℂ))
      else 0 := by
  have h := (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toBasis.constr_basis ℂ
    (fun r : Fin (n + 1) =>
      if h : (r : ℕ) < n then
        ((Real.sqrt (((r : ℝ) + 1) * (n - r : ℝ)) : ℂ) •
          EuclideanSpace.single (⟨r + 1, by omega⟩ : Fin (n + 1)) (1 : ℂ))
      else 0) r
  simpa only [spinSm, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] using h

lemma spinSp_mul_spinSm_apply_single (n : ℕ) (r : Fin (n + 1)) :
    (spinSp n * spinSm n) (EuclideanSpace.single r (1 : ℂ)) =
      (((r : ℂ) + 1) * ((n : ℂ) - (r : ℂ))) • EuclideanSpace.single r (1 : ℂ) := by
  rw [mul_apply_eq_comp, spinSm_apply_single]
  split_ifs with hr
  · rw [map_smul, spinSp_apply_single]
    have hpos : 0 < (⟨r.1 + 1, by omega⟩ : Fin (n + 1)).1 := Nat.succ_pos r.1
    rw [dite_eq_left hpos, smul_smul]
    have hfin : (⟨r.1 + 1 - 1, by omega⟩ : Fin (n + 1)) = r := by ext; simp
    rw [hfin]
    congr 1
    have hnonneg : 0 ≤ ((r : ℝ) + 1) * ((n : ℝ) - (r : ℝ)) := by
      have : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt hr
      positivity
    have hsimp : ((r.1 + 1 : ℕ) : ℝ) * ((n : ℝ) - ((r.1 + 1 : ℕ) : ℝ) + 1) =
        ((r : ℝ) + 1) * ((n : ℝ) - (r : ℝ)) := by push_cast; ring
    have hsq : Real.sqrt (((r : ℝ) + 1) * ((n : ℝ) - (r : ℝ))) *
        Real.sqrt (((r : ℝ) + 1) * ((n : ℝ) - (r : ℝ))) =
        ((r : ℝ) + 1) * ((n : ℝ) - (r : ℝ)) := Real.mul_self_sqrt hnonneg
    calc
      ((Real.sqrt (((r : ℝ) + 1) * ((n : ℝ) - (r : ℝ))) : ℂ) *
          (Real.sqrt (((r.1 + 1 : ℕ) : ℝ) * ((n : ℝ) - ((r.1 + 1 : ℕ) : ℝ) + 1)) : ℂ))
        = ((Real.sqrt (((r : ℝ) + 1) * ((n : ℝ) - (r : ℝ))) *
            Real.sqrt (((r : ℝ) + 1) * ((n : ℝ) - (r : ℝ))) : ℝ) : ℂ) := by
          rw [hsimp]; push_cast; rfl
      _ = ((((r : ℝ) + 1) * ((n : ℝ) - (r : ℝ)) : ℝ) : ℂ) := by rw [hsq]
      _ = ((r : ℂ) + 1) * ((n : ℂ) - (r : ℂ)) := by push_cast; rfl
  · have hrn : r.1 = n := by omega
    rw [map_zero, hrn, sub_self, mul_zero, zero_smul]

lemma spinSm_mul_spinSp_apply_single (n : ℕ) (r : Fin (n + 1)) :
    (spinSm n * spinSp n) (EuclideanSpace.single r (1 : ℂ)) =
      ((r : ℂ) * ((n : ℂ) - (r : ℂ) + 1)) • EuclideanSpace.single r (1 : ℂ) := by
  rw [mul_apply_eq_comp, spinSp_apply_single]
  split_ifs with hr
  · rw [map_smul, spinSm_apply_single]
    have hlt : (⟨r.1 - 1, by omega⟩ : Fin (n + 1)).1 < n := by dsimp; omega
    rw [dite_eq_left hlt, smul_smul]
    have hfin : (⟨r.1 - 1 + 1, by omega⟩ : Fin (n + 1)) = r := by ext; simp; omega
    rw [hfin]
    congr 1
    have hnonneg : 0 ≤ (r : ℝ) * ((n : ℝ) - (r : ℝ) + 1) := by
      have : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp r.2
      have h1 : (0 : ℝ) ≤ (n : ℝ) - (r : ℝ) + 1 := by linarith
      positivity
    have hr1 : ((r.1 - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      simpa using (Nat.cast_sub (by omega : 1 ≤ r.1) : ((r.1 - 1 : ℕ) : ℝ) = (r : ℝ) - (1 : ℕ))
    have hsimp : (((r.1 - 1 : ℕ) : ℝ) + 1) * ((n : ℝ) - ((r.1 - 1 : ℕ) : ℝ)) =
        (r : ℝ) * ((n : ℝ) - (r : ℝ) + 1) := by rw [hr1]; ring
    have hsq : Real.sqrt ((r : ℝ) * ((n : ℝ) - (r : ℝ) + 1)) *
        Real.sqrt ((r : ℝ) * ((n : ℝ) - (r : ℝ) + 1)) =
        (r : ℝ) * ((n : ℝ) - (r : ℝ) + 1) := Real.mul_self_sqrt hnonneg
    calc
      ((Real.sqrt ((r : ℝ) * ((n : ℝ) - (r : ℝ) + 1)) : ℂ) *
          (Real.sqrt ((((r.1 - 1 : ℕ) : ℝ) + 1) * ((n : ℝ) - ((r.1 - 1 : ℕ) : ℝ))) : ℂ))
        = ((Real.sqrt ((r : ℝ) * ((n : ℝ) - (r : ℝ) + 1)) *
            Real.sqrt ((r : ℝ) * ((n : ℝ) - (r : ℝ) + 1)) : ℝ) : ℂ) := by
          rw [hsimp]; push_cast; rfl
      _ = (((r : ℝ) * ((n : ℝ) - (r : ℝ) + 1) : ℝ) : ℂ) := by rw [hsq]
      _ = (r : ℂ) * ((n : ℂ) - (r : ℂ) + 1) := by push_cast; rfl
  · have hr0 : r.1 = 0 := by omega
    rw [map_zero, hr0, Nat.cast_zero, zero_mul, zero_smul]

lemma spinSp_comm_spinSm (n : ℕ) :
    spinSp n * spinSm n - spinSm n * spinSp n = (2 : ℂ) • spinSz n := by
  apply (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toBasis.ext
  intro r
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, spinSp_mul_spinSm_apply_single, spinSm_mul_spinSp_apply_single,
    spinSz_apply_single, ← sub_smul, smul_smul]
  congr 1
  ring

lemma spinSz_comm_spinSp (n : ℕ) :
    spinSz n * spinSp n - spinSp n * spinSz n = spinSp n := by
  apply (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toBasis.ext
  intro r
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, LinearMap.sub_apply,
    mul_apply_eq_comp, spinSz_apply_single, map_smul, spinSp_apply_single]
  split_ifs with hr
  · rw [map_smul, spinSz_apply_single, smul_smul, smul_smul, ← sub_smul]
    congr 1
    have hr1 : ((r.1 - 1 : ℕ) : ℂ) = (r : ℂ) - 1 := by
      simpa using (Nat.cast_sub (by omega : 1 ≤ r.1) : ((r.1 - 1 : ℕ) : ℂ) = (r : ℂ) - (1 : ℕ))
    dsimp only
    rw [hr1]
    ring
  · simp

lemma spinSz_comm_spinSm (n : ℕ) :
    spinSz n * spinSm n - spinSm n * spinSz n = -spinSm n := by
  apply (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toBasis.ext
  intro r
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, LinearMap.sub_apply,
    LinearMap.neg_apply, mul_apply_eq_comp, spinSz_apply_single, map_smul, spinSm_apply_single]
  split_ifs with hr
  · rw [map_smul, spinSz_apply_single, smul_smul, smul_smul, ← sub_smul, ← neg_smul]
    congr 1
    dsimp only
    push_cast
    ring
  · simp

lemma spinSp_adj_spinSm (n : ℕ) :
    ∀ x y : SpinSpace n, ⟪spinSp n x, y⟫_ℂ = ⟪x, spinSm n y⟫_ℂ := by
  refine isAdjointPair_of_basis (EuclideanSpace.basisFun (Fin (n + 1)) ℂ) (spinSp n) (spinSm n) ?_
  intro i j
  simp only [EuclideanSpace.basisFun_apply, spinSp_apply_single, spinSm_apply_single]
  split_ifs with hi hj hj
  · rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    rw [← EuclideanSpace.basisFun_apply, ← EuclideanSpace.basisFun_apply,
      ← EuclideanSpace.basisFun_apply, ← EuclideanSpace.basisFun_apply]
    rw [(EuclideanSpace.basisFun (Fin (n + 1)) ℂ).inner_eq_ite,
      (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).inner_eq_ite]
    by_cases hij : i.1 = j.1 + 1
    · have h1 : (⟨i.1 - 1, by omega⟩ : Fin (n + 1)) = j := by ext; dsimp; omega
      have h2 : i = (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) := by ext; dsimp; omega
      rw [ite_eq_left h1, ite_eq_left h2, mul_one, mul_one, hij]
      push_cast
      congr 2
      ring
    · have h1 : (⟨i.1 - 1, by omega⟩ : Fin (n + 1)) ≠ j := by
        intro h; apply hij; have := congrArg Fin.val h; dsimp at this; omega
      have h2 : i ≠ (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) := by
        intro h; apply hij; have := congrArg Fin.val h; dsimp at this; omega
      rw [ite_eq_right h1, ite_eq_right h2, mul_zero, mul_zero]
  · rw [inner_smul_left, inner_zero_right]
    rw [← EuclideanSpace.basisFun_apply, ← EuclideanSpace.basisFun_apply,
      (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).inner_eq_ite]
    have hne : (⟨i.1 - 1, by omega⟩ : Fin (n + 1)) ≠ j := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [ite_eq_right hne, mul_zero]
  · rw [inner_zero_left, inner_smul_right]
    rw [← EuclideanSpace.basisFun_apply, ← EuclideanSpace.basisFun_apply,
      (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).inner_eq_ite]
    have hne : i ≠ (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [ite_eq_right hne, mul_zero]
  · simp

lemma spinSz_isSymmetric (n : ℕ) : (spinSz n).IsSymmetric := by
  refine isSymmetric_of_basis (EuclideanSpace.basisFun (Fin (n + 1)) ℂ) (spinSz n) ?_
  intro i j
  simp only [EuclideanSpace.basisFun_apply, spinSz_apply_single,
    inner_smul_left, inner_smul_right]
  rw [← EuclideanSpace.basisFun_apply, ← EuclideanSpace.basisFun_apply,
    (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).inner_eq_ite]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, mul_one, mul_one, map_sub, map_div₀, map_natCast, map_natCast, map_ofNat]
  · rw [ite_eq_right hij, mul_zero, mul_zero]

/-- Single-site spin-`(n/2)` `su(2)` representation on `SpinSpace n`. -/
noncomputable def spinSu2Rep (n : ℕ) : Su2Rep (SpinSpace n) where
  Sz := spinSz n
  Sp := spinSp n
  Sm := spinSm n
  comm_Sp_Sm := spinSp_comm_spinSm n
  comm_Sz_Sp := spinSz_comm_spinSp n
  comm_Sz_Sm := spinSz_comm_spinSm n
  Sp_adj_Sm := spinSp_adj_spinSm n
  Sz_symm := spinSz_isSymmetric n

lemma spinSx_isSymmetric (n : ℕ) : (spinSx n).IsSymmetric := (spinSu2Rep n).Sx_symm
lemma spinSy_isSymmetric (n : ℕ) : (spinSy n).IsSymmetric := (spinSu2Rep n).Sy_symm
lemma spinCasimir_isSymmetric (n : ℕ) : (spinCasimir n).IsSymmetric := (spinSu2Rep n).casimir_symm

lemma spinSx_comm_spinSy (n : ℕ) :
    spinSx n * spinSy n - spinSy n * spinSx n = Complex.I • spinSz n :=
  (spinSu2Rep n).comm_Sx_Sy

lemma spinSy_comm_spinSz (n : ℕ) :
    spinSy n * spinSz n - spinSz n * spinSy n = Complex.I • spinSx n :=
  (spinSu2Rep n).comm_Sy_Sz

lemma spinSz_comm_spinSx (n : ℕ) :
    spinSz n * spinSx n - spinSx n * spinSz n = Complex.I • spinSy n :=
  (spinSu2Rep n).comm_Sz_Sx

/-- The single-site Casimir operator acts on `SpinSpace n` as the scalar `(n/2)(n/2 + 1)`. -/
theorem spinCasimir_eq_scalar (n : ℕ) :
    spinCasimir n = (((n : ℂ) / 2) * ((n : ℂ) / 2 + 1)) • (1 : Module.End ℂ (SpinSpace n)) := by
  have hcas : spinCasimir n = (spinSu2Rep n).casimir := rfl
  rw [hcas, (spinSu2Rep n).casimir_eq_sm_sp]
  apply (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toBasis.ext
  intro r
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, LinearMap.add_apply,
    LinearMap.smul_apply, one_apply_eq_self, spinSu2Rep]
  rw [spinSm_mul_spinSp_apply_single, mul_apply_eq_comp, spinSz_apply_single, map_smul,
    spinSz_apply_single, smul_smul, ← add_smul, ← add_smul]
  congr 1
  ring

/-- Lowering `t` steps from the highest-weight Dicke vector `e_0` reaches `√(ladderFactor n t) • e_t`. -/
lemma spinSm_pow_zero (n t : ℕ) (ht : t ≤ n) :
    (spinSm n ^ t) (EuclideanSpace.single ⟨0, Nat.succ_pos n⟩ (1 : ℂ)) =
      (Real.sqrt (Su2Rep.ladderFactor n t) : ℂ) •
        EuclideanSpace.single ⟨t, Nat.lt_succ_of_le ht⟩ (1 : ℂ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht' : t ≤ n := Nat.le_of_succ_le ht
    have hlt : t < n := by omega
    rw [pow_succ', mul_apply_eq_comp, ih ht', map_smul, spinSm_apply_single, dite_eq_left hlt,
      smul_smul, Su2Rep.ladderFactor_succ]
    congr 1
    have h1 : 0 ≤ Su2Rep.ladderFactor n t := le_of_lt (Su2Rep.ladderFactor_pos ht')
    have h2 : (((t + 1) * (n - t) : ℕ) : ℝ) = ((t : ℝ) + 1) * ((n : ℝ) - (t : ℝ)) := by
      have hsub : ((n - t : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) := Nat.cast_sub ht'
      push_cast
      rw [hsub]
    rw [h2, Real.sqrt_mul h1]
    push_cast
    rfl

end AKLT
