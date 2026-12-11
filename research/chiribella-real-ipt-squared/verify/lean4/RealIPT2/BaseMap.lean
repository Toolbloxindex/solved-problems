import RealIPT2.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Explicit Dimension-4 Base Map `L`, Integer Lifts `F` and `G`, and Kernel of `Z = J(G ∘ F)`

This file defines the four small-integer `6 × 4` matrices `M_0, M_1, M_2, M_3` from Equation (3.1)
of the manuscript, proves the exact symmetric Gram identity `M_iᵀ M_j = M_jᵀ M_i` inside the
Lean 4 kernel, constructs the integer symmetric and exterior lifts `Utilde`, `Vtilde`,
the Hodge-star involution `K_hodge`, the 15 integer Kraus matrices `K_F` and `K_G` of the
real IPT maps `F : M_10(ℝ) → M_6(ℝ)` and `G : M_6(ℝ) → M_10(ℝ)`, and proves Lemma 3.1:
1. Exact `3 × 3` zero-overlap block `P_{C_mid} K_{r,s} P_{C_in} = 0` (`zero_overlap_block`).
2. `C_in ⊗ C_in ⊆ ker(Z)` (`kerZ_contains_Cin_tensor`).
3. For every `x ∈ ℂ^4` with `ker M(x) ≠ 0`, `x̃ ⊗ x̃ ∈ ker(Z)` (`kerZ_contains_singular`),
   proved via the exact Laplace-Hodge trace identity `Tr(K Wᵀ K W) = 24 det(B)`.
-/

namespace RealIPT2

open scoped Matrix BigOperators Kronecker ComplexOrder

/-!
## Positive Semidefinite Kernel Helper and Trace Form
-/

/-- If `M : Matrix ι ι ℂ` is positive semidefinite and `x* M x = 0`, then `M x = 0`. -/
lemma posSemidef_mulVec_eq_zero_of_quad_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) {x : ι → ℂ}
    (hx : star x ⬝ᵥ (M *ᵥ x) = 0) : M *ᵥ x = 0 := by
  by_contra hne
  set y : ι → ℂ := M *ᵥ x
  have hy_norm : 0 < (star y ⬝ᵥ y).re := by
    have hre : (star y ⬝ᵥ y).re = ∑ i : ι, Complex.normSq (y i) := by
      simp [dotProduct, Complex.re_sum, Complex.mul_re, Complex.normSq_apply]
    rw [hre]
    have hex : ∃ i, y i ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    exact Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩
  have hMy_nonneg : 0 ≤ (star y ⬝ᵥ (M *ᵥ y)).re := by
    simpa [RCLike.re_to_complex] using hM.re_dotProduct_nonneg y
  set a : ℝ := (star y ⬝ᵥ y).re
  set b : ℝ := (star y ⬝ᵥ (M *ᵥ y)).re
  set t : ℝ := - a / (b + 1)
  have hden : 0 < b + 1 := by linarith
  have hquad_ge : 0 ≤ (star (x + (t : ℂ) • y) ⬝ᵥ (M *ᵥ (x + (t : ℂ) • y))).re := by
    simpa [RCLike.re_to_complex] using hM.re_dotProduct_nonneg (x + (t : ℂ) • y)
  have hsym : star y ⬝ᵥ (M *ᵥ x) = star y ⬝ᵥ y := rfl
  have hsym2 : star x ⬝ᵥ (M *ᵥ y) = star y ⬝ᵥ y := by
    change star x ⬝ᵥ (M *ᵥ y) = star (M *ᵥ x) ⬝ᵥ y
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hH : star (M j i) = M i j := by
      simpa [Matrix.conjTranspose_apply] using congrArg (fun A => A i j) hM.isHermitian.eq
    rw [hH]; ring
  have hexpand :
      star (x + (t : ℂ) • y) ⬝ᵥ (M *ᵥ (x + (t : ℂ) • y)) =
        (2 * (t : ℂ)) * (star y ⬝ᵥ y) + ((t : ℂ) ^ 2) * (star y ⬝ᵥ (M *ᵥ y)) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, star_add, star_smul,
      dotProduct_add, add_dotProduct, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, hx, hsym, hsym2]
    simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  rw [hexpand] at hquad_ge
  have hre_exp :
      ((2 * (t : ℂ)) * (star y ⬝ᵥ y) + ((t : ℂ) ^ 2) * (star y ⬝ᵥ (M *ᵥ y))).re =
        2 * t * a + t ^ 2 * b := by
    simp [a, b, Complex.add_re, Complex.mul_re, sq]
  rw [hre_exp] at hquad_ge
  have hneg : 2 * t * a + t ^ 2 * b < 0 := by
    have ht_eq : 2 * t * a + t ^ 2 * b = - ((a ^ 2 * (b + 2)) / (b + 1) ^ 2) := by
      dsimp [t]; field_simp [hden.ne']; ring
    rw [ht_eq]
    have hnum : 0 < a ^ 2 * (b + 2) := by positivity
    have hden2 : 0 < (b + 1) ^ 2 := by positivity
    linarith [div_pos hnum hden2]
  linarith

/-!
## Explicit Small-Integer Matrices `M_0, M_1, M_2, M_3` (Equation (3.1))
-/

/-- The four explicit `6 × 4` integer matrices `M_0, M_1, M_2, M_3` with entries in
`{-2, -1, 0, 1, 2}` from Equation (3.1). -/
def M_int : Fin 4 → Matrix (Fin 6) (Fin 4) ℤ
  | ⟨0, _⟩ => !![1, 0, 0, 0;
                 0, 1, 0, 0;
                 0, 0, 1, 0;
                 0, 0, 0, 0;
                 0, 0, 0, 0;
                 0, 0, 0, 0]
  | ⟨1, _⟩ => !![-1, 0, 0, 0;
                  0, 0, 0, 0;
                  0, 0, 1, 0;
                  1, 1, 1, 0;
                  0, 0, 0, 0;
                  0, 0, 0, 0]
  | ⟨2, _⟩ => !![ 0, -1, -1, 0;
                 -1,  1, -1, 0;
                 -1, -1, -1, 0;
                  1,  0, -1, 0;
                  1,  1,  0, 1;
                 -1,  0,  1, 0]
  | ⟨3, _⟩ => !![ 1, -2,  0, 0;
                 -2,  0,  2, 0;
                  0,  2,  1, 0;
                  1, -1,  1, 0;
                 -1,  0,  1, 0;
                  0,  1, -1, 1]

/-- Real cast of `M_int`. -/
def M_real (i : Fin 4) : Matrix (Fin 6) (Fin 4) ℝ :=
  (M_int i).map Int.cast

/-- Exact kernel-checked symmetric Gram identity `M_iᵀ M_j = M_jᵀ M_i` over `ℤ`. -/
theorem sym_gram_exact : ∀ i j : Fin 4, (M_int i)ᵀ * M_int j = (M_int j)ᵀ * M_int i := by
  decide

lemma sym_gram_real : ∀ i j : Fin 4, (M_real i)ᵀ * M_real j = (M_real j)ᵀ * M_real i := by
  intro i j
  ext a b
  have h := congrArg (fun A => (A a b : ℝ)) (sym_gram_exact i j)
  simpa [M_real, Matrix.mul_apply, Matrix.transpose_apply] using h

/-- Integer Kraus operators `(Q_r)_{k, i} = (M_i)_{r, k}` of `L : M_4(ℝ) → M_4(ℝ)`. -/
def Q_int (r : Fin 6) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun k i => M_int i r k

/-- The base real IPT map `L : M_4(ℝ) → M_4(ℝ)`. -/
def L_map : RealCPMap 4 4 := gramCPMap M_real

theorem L_map_isRealIPT : L_map.IsRealIPT :=
  gramCPMap_isRealIPT M_real sym_gram_real

/-- Column 3 of `M_0` and `M_1` vanishes identically, so row 3 of `Q_r` vanishes on columns `0, 1`. -/
lemma Q_int_row3_col01 : ∀ (r : Fin 6) (i : Fin 4), i.val ≤ 1 → Q_int r 3 i = 0 := by
  decide

/-!
## Integer Symmetric and Exterior Lifts `Utilde`, `Vtilde`, and Hodge Involution `K_hodge`
-/

/-- Lexicographic enumeration of the 10 symmetric index pairs `0 ≤ i ≤ j ≤ 3`. -/
def symPairs : Fin 10 → Fin 4 × Fin 4 :=
  ![(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)]

/-- Lexicographic enumeration of the 6 exterior index pairs `0 ≤ i < j ≤ 3`. -/
def asymPairs : Fin 6 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- The 15 strictly ordered Kraus index pairs `0 ≤ r < s ≤ 5`. -/
def krausPairs : Fin 15 → Fin 6 × Fin 6 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 5),
    (1, 2), (1, 3), (1, 4), (1, 5),
    (2, 3), (2, 4), (2, 5),
    (3, 4), (3, 5),
    (4, 5)]

/-- Integer symmetric lift `Utilde : M_{(4×4) × 10}(ℤ)`:
`Utilde e_{ii} = e_i ⊗ e_i`, `Utilde e_{ij} = e_i ⊗ e_j + e_j ⊗ e_i` (`i < j`). -/
def Utilde : Matrix (Fin 4 × Fin 4) (Fin 10) ℤ :=
  fun p idx => if p = symPairs idx ∨ (p.2, p.1) = symPairs idx then 1 else 0

/-- Integer exterior lift `Vtilde : M_{(4×4) × 6}(ℤ)`:
`Vtilde e_{ij} = e_i ⊗ e_j - e_j ⊗ e_i` (`i < j`). -/
def Vtilde : Matrix (Fin 4 × Fin 4) (Fin 6) ℤ :=
  fun p idx =>
    if p = asymPairs idx then 1
    else if (p.2, p.1) = asymPairs idx then -1
    else 0

/-- Quadratic Veronese vector `x̃ ∈ ℂ^{10}` with coordinates `x̃_{ij} = x_i x_j` for `(i, j) ∈ S`. -/
def veronese (x : Fin 4 → ℂ) : Fin 10 → ℂ :=
  fun idx => x (symPairs idx).1 * x (symPairs idx).2

/-- Equation (3.2): `Utilde x̃ = x ⊗ x` for every `x ∈ ℂ^4`. -/
lemma Utilde_mulVec_veronese (x : Fin 4 → ℂ) :
    (Utilde.map Int.cast : Matrix (Fin 4 × Fin 4) (Fin 10) ℂ) *ᵥ veronese x =
      fun p => x p.1 * x p.2 := by
  ext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Utilde, symPairs, veronese] <;> ring

/-- Exact closed-form entry of `Vtildeᵀ * (A ⊗ B) * Utilde` over any commutative ring `R`. -/
lemma Vtilde_kron_Utilde_apply {R : Type*} [CommRing R] (A B : Matrix (Fin 4) (Fin 4) R)
    (α : Fin 6) (β : Fin 10) :
    ((Vtilde.map Int.cast : Matrix _ _ R)ᵀ * Matrix.kroneckerMap (· * ·) A B *
      (Utilde.map Int.cast : Matrix _ _ R)) α β =
      let p := (asymPairs α).1
      let q := (asymPairs α).2
      let i := (symPairs β).1
      let j := (symPairs β).2
      if i = j then A p i * B q i - A q i * B p i
      else A p i * B q j - A q i * B p j + A p j * B q i - A q j * B p i := by
  fin_cases α <;> fin_cases β <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.kroneckerMap_apply,
      Vtilde, Utilde, asymPairs, symPairs, Fintype.sum_prod_type, Fin.sum_univ_four] <;> ring

lemma Vtilde_kron_Utilde_int_apply (A B : Matrix (Fin 4) (Fin 4) ℤ)
    (α : Fin 6) (β : Fin 10) :
    (Vtildeᵀ * Matrix.kroneckerMap (· * ·) A B * Utilde) α β =
      let p := (asymPairs α).1
      let q := (asymPairs α).2
      let i := (symPairs β).1
      let j := (symPairs β).2
      if i = j then A p i * B q i - A q i * B p i
      else A p i * B q j - A q i * B p j + A p j * B q i - A q j * B p i := by
  have hV : Vtilde.map (Int.cast : ℤ → ℤ) = Vtilde := by ext i j; rfl
  have hU : Utilde.map (Int.cast : ℤ → ℤ) = Utilde := by ext i j; rfl
  simpa only [hV, hU] using Vtilde_kron_Utilde_apply (R := ℤ) A B α β

/-- Unordered Kraus operator `K_{r,s} = Vtildeᵀ (Q_r ⊗ Q_s) Utilde ∈ M_{6 × 10}(ℤ)`. -/
def K_rs_int (r s : Fin 6) : Matrix (Fin 6) (Fin 10) ℤ :=
  Vtildeᵀ * Matrix.kroneckerMap (· * ·) (Q_int r) (Q_int s) * Utilde

lemma K_rs_int_diag (r : Fin 6) : K_rs_int r r = 0 := by
  ext α β
  change (Vtildeᵀ * Matrix.kroneckerMap (· * ·) (Q_int r) (Q_int r) * Utilde) α β = 0
  rw [Vtilde_kron_Utilde_int_apply]
  dsimp only
  split_ifs <;> ring

lemma K_rs_int_swap (r s : Fin 6) : K_rs_int s r = - K_rs_int r s := by
  ext α β
  change (Vtildeᵀ * Matrix.kroneckerMap (· * ·) (Q_int s) (Q_int r) * Utilde) α β =
    -((Vtildeᵀ * Matrix.kroneckerMap (· * ·) (Q_int r) (Q_int s) * Utilde) α β)
  rw [Vtilde_kron_Utilde_int_apply, Vtilde_kron_Utilde_int_apply]
  dsimp only
  split_ifs <;> ring

/-- The 15 integer `6 × 10` Kraus matrices `K_F(idx) = K_{r,s}` (`r < s`) of `F`. -/
def K_F_int (idx : Fin 15) : Matrix (Fin 6) (Fin 10) ℤ :=
  K_rs_int (krausPairs idx).1 (krausPairs idx).2

/-- Real symmetric orthogonal Hodge-star involution `K ∈ O(6)` on the exterior basis `A`. -/
def K_hodge_int : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0,  0, 0, 0,  0, 1;
     0,  0, 0, 0, -1, 0;
     0,  0, 0, 1,  0, 0;
     0,  0, 1, 0,  0, 0;
     0, -1, 0, 0,  0, 0;
     1,  0, 0, 0,  0, 0]

lemma K_hodge_symm : K_hodge_intᵀ = K_hodge_int := by decide
lemma K_hodge_sq : K_hodge_int * K_hodge_int = 1 := by decide

/-- The 15 integer `10 × 6` Kraus matrices `K_G(idx) = K_F(idx)ᵀ * K_hodge` of `G`. -/
def K_G_int (idx : Fin 15) : Matrix (Fin 10) (Fin 6) ℤ :=
  (K_F_int idx)ᵀ * K_hodge_int

/-- The lifted real CP map `F : M_10(ℝ) → M_6(ℝ)`. -/
def F_map : RealCPMap 10 6 where
  numKraus := 15
  kraus := fun idx => (K_F_int idx).map Int.cast

/-- `R(A) = K F(A) Kᵀ : M_10(ℝ) → M_6(ℝ)`. -/
def R_map : RealCPMap 10 6 :=
  F_map.compress (K_hodge_int.map Int.cast) 1

/-- `G = R* : M_6(ℝ) → M_10(ℝ)` with Kraus matrices `K_{r,s}ᵀ K`. -/
def G_map : RealCPMap 6 10 :=
  R_map.adjoint

/-- The composed map `G ∘ F : M_10(ℝ) → M_10(ℝ)`. -/
def GF_map : RealCPMap 10 10 :=
  G_map.comp F_map

/-- The real `100 × 100` Choi matrix `Z = J(G ∘ F)`. -/
def Z_mat : Matrix (Fin 10 × Fin 10) (Fin 10 × Fin 10) ℝ := GF_map.choi

/-- The complexified Choi matrix `Z_ℂ = J(G̃ ∘ F̃)`. -/
def Z_matC : Matrix (Fin 10 × Fin 10) (Fin 10 × Fin 10) ℂ := GF_map.choiC

lemma G_map_kraus (idx : Fin 15) :
    G_map.kraus idx = (K_G_int idx).map Int.cast := by
  ext i j
  simp only [G_map, R_map, F_map, RealCPMap.adjoint, RealCPMap.compress, K_G_int,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.mul_one,
    Int.cast_sum, Int.cast_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hK : K_hodge_int j k = K_hodge_int k j :=
    (congrArg (fun A => A k j) K_hodge_symm)
  rw [hK, mul_comm]

/-- Helper identity splitting a sum over all `(r, s) : Fin 6 × Fin 6` of a symmetric
function vanishing on the diagonal into `2` times the sum over `krausPairs`. -/
lemma sum_fin6_pair_eq_two_mul_krausPairs {α : Type*} [AddCommMonoid α]
    (f : Fin 6 → Fin 6 → α) (hdiag : ∀ r, f r r = 0) (hsym : ∀ r s, f s r = f r s) :
    ∑ r : Fin 6, ∑ s : Fin 6, f r s =
      (∑ idx : Fin 15, f (krausPairs idx).1 (krausPairs idx).2) +
      (∑ idx : Fin 15, f (krausPairs idx).1 (krausPairs idx).2) := by
  simp only [Fin.sum_univ_six, hdiag, add_zero, zero_add]
  conv_rhs =>
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, krausPairs,
      Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
  have h10 : f 1 0 = f 0 1 := hsym 0 1
  have h20 : f 2 0 = f 0 2 := hsym 0 2
  have h21 : f 2 1 = f 1 2 := hsym 1 2
  have h30 : f 3 0 = f 0 3 := hsym 0 3
  have h31 : f 3 1 = f 1 3 := hsym 1 3
  have h32 : f 3 2 = f 2 3 := hsym 2 3
  have h40 : f 4 0 = f 0 4 := hsym 0 4
  have h41 : f 4 1 = f 1 4 := hsym 1 4
  have h42 : f 4 2 = f 2 4 := hsym 2 4
  have h43 : f 4 3 = f 3 4 := hsym 3 4
  have h50 : f 5 0 = f 0 5 := hsym 0 5
  have h51 : f 5 1 = f 1 5 := hsym 1 5
  have h52 : f 5 2 = f 2 5 := hsym 2 5
  have h53 : f 5 3 = f 3 5 := hsym 3 5
  have h54 : f 5 4 = f 4 5 := hsym 4 5
  rw [h10, h20, h21, h30, h31, h32, h40, h41, h42, h43, h50, h51, h52, h53, h54]
  abel

/-- Equation (3.3) over `ℝ`:
`2 • F(X) = ∑_{r,s} K_{r,s} X K_{r,s}ᵀ`. -/
lemma two_smul_F_apply (X : Matrix (Fin 10) (Fin 10) ℝ) :
    (2 : ℝ) • F_map.apply X =
      ∑ r : Fin 6, ∑ s : Fin 6,
        (K_rs_int r s).map Int.cast * X * ((K_rs_int r s).map Int.cast)ᵀ := by
  rw [two_smul]
  symm
  refine sum_fin6_pair_eq_two_mul_krausPairs
    (fun r s => (K_rs_int r s).map Int.cast * X * ((K_rs_int r s).map Int.cast)ᵀ) ?_ ?_
  · intro r; simp [K_rs_int_diag]
  · intro r s
    have hmap : (K_rs_int s r).map (Int.cast : ℤ → ℝ) = -((K_rs_int r s).map Int.cast) := by
      rw [K_rs_int_swap]; ext i j; simp
    simp [hmap]

/-- `F` is real IPT. -/
theorem F_map_isRealIPT : F_map.IsRealIPT := by
  rw [RealCPMap.isRealIPT_iff_apply_transpose]
  intro X
  have h2 : (2 : ℝ) • F_map.apply Xᵀ = (2 : ℝ) • F_map.apply X := by
    rw [two_smul_F_apply, two_smul_F_apply]
    -- Expand `K_{r,s} = Vtildeᵀ (Q_r ⊗ Q_s) Utilde` and use `M_aᵀ M_c = M_cᵀ M_a`
    let U : Matrix (Fin 4 × Fin 4) (Fin 10) ℝ := Utilde.map Int.cast
    let V : Matrix (Fin 4 × Fin 4) (Fin 6) ℝ := Vtilde.map Int.cast
    let Q : Fin 6 → Matrix (Fin 4) (Fin 4) ℝ := fun r => (Q_int r).map Int.cast
    have hK : ∀ r s, (K_rs_int r s).map (Int.cast : ℤ → ℝ) =
        Vᵀ * Matrix.kroneckerMap (· * ·) (Q r) (Q s) * U := by
      intro r s
      ext α β
      simp only [K_rs_int, U, V, Q, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.kroneckerMap_apply, Int.cast_sum, Int.cast_mul]
    have hLL : ∀ Y : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ,
        ∑ r : Fin 6, ∑ s : Fin 6,
            Matrix.kroneckerMap (· * ·) (Q r) (Q s) * Yᵀ *
              (Matrix.kroneckerMap (· * ·) (Q r) (Q s))ᵀ =
          ∑ r : Fin 6, ∑ s : Fin 6,
            Matrix.kroneckerMap (· * ·) (Q r) (Q s) * Y *
              (Matrix.kroneckerMap (· * ·) (Q r) (Q s))ᵀ := by
      intro Y
      ext ⟨p, q⟩ ⟨u, v⟩
      -- Show both sides equal `∑ a b c d, Y (a,b) (c,d) * (M_aᵀ M_c)_{p,u} * (M_bᵀ M_d)_{q,v}`
      have hfactor : ∀ Z : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ,
          (∑ r : Fin 6, ∑ s : Fin 6,
            Matrix.kroneckerMap (· * ·) (Q r) (Q s) * Z *
              (Matrix.kroneckerMap (· * ·) (Q r) (Q s))ᵀ) (p, q) (u, v) =
          ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            Z (a, b) (c, d) * ((M_real a)ᵀ * M_real c) p u * ((M_real b)ᵀ * M_real d) q v := by
        intro Z
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.kroneckerMap_apply, Fintype.sum_prod_type, M_real, Q, Q_int, Matrix.map_apply]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        calc
          ∑ r : Fin 6, ∑ s : Fin 6, ∑ c : Fin 4, ∑ d : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
              (M_int a r p : ℝ) * (M_int b s q : ℝ) * Z (a, b) (c, d) *
                ((M_int c r u : ℝ) * (M_int d s v : ℝ))
            = ∑ c : Fin 4, ∑ d : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ r : Fin 6, ∑ s : Fin 6,
                Z (a, b) (c, d) * ((M_int a r p : ℝ) * (M_int c r u : ℝ)) *
                  ((M_int b s q : ℝ) * (M_int d s v : ℝ)) := by
                rw [Finset.sum_comm]
                conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
                rw [Finset.sum_comm]
                conv_lhs =>
                  arg 2; ext c
                  rw [Finset.sum_comm]
                  arg 2; ext s; rw [Finset.sum_comm]
                conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
                conv_lhs =>
                  arg 2; ext c; arg 2; ext d
                  rw [Finset.sum_comm]
                  arg 2; ext s; rw [Finset.sum_comm]
                conv_lhs => arg 2; ext c; arg 2; ext d; rw [Finset.sum_comm]
                conv_lhs =>
                  arg 2; ext c; arg 2; ext d; arg 2; ext a
                  rw [Finset.sum_comm]
                  arg 2; ext s; rw [Finset.sum_comm]
                conv_lhs => arg 2; ext c; arg 2; ext d; arg 2; ext a; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
                  Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
          _ = ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, ∑ r : Fin 6, ∑ s : Fin 6,
                Z (a, b) (c, d) * ((M_int a r p : ℝ) * (M_int c r u : ℝ)) *
                  ((M_int b s q : ℝ) * (M_int d s v : ℝ)) := by
                conv_lhs =>
                  arg 2; ext c
                  rw [Finset.sum_comm]
                rw [Finset.sum_comm]
                conv_lhs =>
                  arg 2; ext a; arg 2; ext c
                  rw [Finset.sum_comm]
                conv_lhs =>
                  arg 2; ext a
                  rw [Finset.sum_comm]
          _ = _ := by
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                  Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
                simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hfactor Yᵀ, hfactor Y]
      -- Swap (a, b) with (c, d) and apply sym_gram_real
      conv_lhs =>
        arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext c; arg 2; ext a; rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext c; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      rw [Matrix.transpose_apply, sym_gram_real c a, sym_gram_real d b]
    have hfactorUV : ∀ Y : Matrix (Fin 10) (Fin 10) ℝ,
        ∑ r : Fin 6, ∑ s : Fin 6,
          (K_rs_int r s).map Int.cast * Y * ((K_rs_int r s).map Int.cast)ᵀ =
        Vᵀ * (∑ r : Fin 6, ∑ s : Fin 6,
          Matrix.kroneckerMap (· * ·) (Q r) (Q s) * (U * Y * Uᵀ) *
            (Matrix.kroneckerMap (· * ·) (Q r) (Q s))ᵀ) * V := by
      intro Y
      simp only [hK, Matrix.mul_sum, Matrix.sum_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [hfactorUV Xᵀ, hfactorUV X]
    have hUT : U * Xᵀ * Uᵀ = (U * X * Uᵀ)ᵀ := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hUT, hLL]
  exact smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) h2

theorem R_map_isRealIPT : R_map.IsRealIPT :=
  F_map_isRealIPT.compress _ _

theorem G_map_isRealIPT : G_map.IsRealIPT :=
  R_map_isRealIPT.adjoint

theorem GF_map_isRealIPT : GF_map.IsRealIPT :=
  G_map_isRealIPT.comp F_map_isRealIPT

/-!
## Complexified Formula for `F(x̃ x̃*)` and Exact Laplace-Hodge Trace Identity
-/

/-- Complexified Equation (3.3) on Veronese rank-1 matrices:
`2 • F̃(x̃ x̃*) = Vtildeᵀ (B ⊗ B) Vtilde` where `B = L̃(x x*)`. -/
lemma two_smul_F_applyC_veronese (x : Fin 4 → ℂ) :
    let B := L_map.applyC (Matrix.vecMulVec x (star x))
    let V : Matrix (Fin 4 × Fin 4) (Fin 6) ℂ := Vtilde.map Int.cast
    (2 : ℂ) • F_map.applyC (Matrix.vecMulVec (veronese x) (star (veronese x))) =
      Vᵀ * Matrix.kroneckerMap (· * ·) B B * V := by
  intro B V
  let U : Matrix (Fin 4 × Fin 4) (Fin 10) ℂ := Utilde.map Int.cast
  let Q : Fin 6 → Matrix (Fin 4) (Fin 4) ℂ := fun r => (Q_int r).map Int.cast
  have h2 : (2 : ℂ) • F_map.applyC (Matrix.vecMulVec (veronese x) (star (veronese x))) =
      ∑ r : Fin 6, ∑ s : Fin 6,
        (K_rs_int r s).map Int.cast * Matrix.vecMulVec (veronese x) (star (veronese x)) *
          ((K_rs_int r s).map Int.cast)ᴴ := by
    rw [two_smul]
    symm
    refine sum_fin6_pair_eq_two_mul_krausPairs
      (fun r s => (K_rs_int r s).map Int.cast *
        Matrix.vecMulVec (veronese x) (star (veronese x)) *
        ((K_rs_int r s).map Int.cast)ᴴ) ?_ ?_
    · intro r; simp [K_rs_int_diag]
    · intro r s
      have hmap : (K_rs_int s r).map (Int.cast : ℤ → ℂ) = -((K_rs_int r s).map Int.cast) := by
        rw [K_rs_int_swap]; ext i j; simp
      simp [hmap]
  have hkrausC : ∀ idx : Fin 15, F_map.krausC idx = (K_F_int idx).map Int.cast := by
    intro idx; ext i j; simp [F_map, RealCPMap.krausC]
  have h2' : (2 : ℂ) • F_map.applyC (Matrix.vecMulVec (veronese x) (star (veronese x))) =
      ∑ r : Fin 6, ∑ s : Fin 6,
        (K_rs_int r s).map Int.cast * Matrix.vecMulVec (veronese x) (star (veronese x)) *
          ((K_rs_int r s).map Int.cast)ᴴ := by
    simpa only [RealCPMap.applyC, hkrausC, K_F_int] using h2
  rw [h2']
  have hK : ∀ r s, (K_rs_int r s).map (Int.cast : ℤ → ℂ) =
      Vᵀ * Matrix.kroneckerMap (· * ·) (Q r) (Q s) * U := by
    intro r s; ext α β
    simp [K_rs_int, U, V, Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.kroneckerMap_apply]
  have hKH : ∀ r s, ((K_rs_int r s).map (Int.cast : ℤ → ℂ))ᴴ =
      Uᴴ * (Matrix.kroneckerMap (· * ·) (Q r) (Q s))ᴴ * V := by
    intro r s
    have hVTH : Vᵀᴴ = V := by ext i j; simp [V, Matrix.conjTranspose_apply]
    rw [hK, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hVTH, Matrix.mul_assoc]
  have hUxx : U * Matrix.vecMulVec (veronese x) (star (veronese x)) * Uᴴ =
      Matrix.kroneckerMap (· * ·) (Matrix.vecMulVec x (star x)) (Matrix.vecMulVec x (star x)) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    have h1 := congrFun (Utilde_mulVec_veronese x) (a, b)
    have h2 := congrFun (Utilde_mulVec_veronese x) (c, d)
    have hUconj : ∀ p idx, Uᴴ idx p = U p idx := by
      intro p idx; simp [U, Matrix.conjTranspose_apply]
    calc
      (U * Matrix.vecMulVec (veronese x) (star (veronese x)) * Uᴴ) (a, b) (c, d)
        = (U *ᵥ veronese x) (a, b) * star ((U *ᵥ veronese x) (c, d)) := by
            simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, hUconj, Matrix.mulVec,
              dotProduct, Pi.star_apply, star_sum, star_mul']
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            have hstarU : star (U (c, d) i) = U (c, d) i := by simp [U]
            rw [hstarU]; ring
      _ = x a * x b * (star (x c) * star (x d)) := by
            rw [h1, h2, star_mul']
      _ = _ := by
            simp [Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply]; ring
  have hinner :
      ∑ r : Fin 6, ∑ s : Fin 6,
        Matrix.kroneckerMap (· * ·) (Q r) (Q s) *
          Matrix.kroneckerMap (· * ·) (Matrix.vecMulVec x (star x))
            (Matrix.vecMulVec x (star x)) *
          (Matrix.kroneckerMap (· * ·) (Q r) (Q s))ᴴ =
      Matrix.kroneckerMap (· * ·) B B := by
    ext ⟨p, q⟩ ⟨u, v⟩
    have hB : ∀ a b, B a b =
        ∑ r : Fin 6, (Q r * Matrix.vecMulVec x (star x) * (Q r)ᴴ) a b := by
      intro a b
      simp only [B, L_map, gramCPMap, RealCPMap.applyC, RealCPMap.krausC, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hQr : (gramKraus M_real r).map Complex.ofReal = Q r := by
        ext k i; simp [Q, Q_int, M_real, gramKraus]
      rw [hQr]
    rw [Matrix.kroneckerMap_apply, hB p u, hB q v]
    simp only [Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    have h1 : ∀ a b : Fin 6, Matrix.kroneckerMap (· * ·) (Q a) (Q b) *
          Matrix.kroneckerMap (· * ·) (Matrix.vecMulVec x (star x))
            (Matrix.vecMulVec x (star x)) *
          (Matrix.kroneckerMap (· * ·) (Q a) (Q b))ᴴ =
        Matrix.kroneckerMap (· * ·)
          (Q a * Matrix.vecMulVec x (star x) * (Q a)ᴴ)
          (Q b * Matrix.vecMulVec x (star x) * (Q b)ᴴ) := by
      intro a b
      have hQH : (Matrix.kroneckerMap (· * ·) (Q a) (Q b))ᴴ =
          Matrix.kroneckerMap (· * ·) (Q a)ᴴ (Q b)ᴴ := by
        ext ⟨i, j⟩ ⟨k, l⟩; simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
      rw [hQH, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    rw [h1 s r, Matrix.kroneckerMap_apply]
  calc
    ∑ r : Fin 6, ∑ s : Fin 6,
        (K_rs_int r s).map Int.cast * Matrix.vecMulVec (veronese x) (star (veronese x)) *
          ((K_rs_int r s).map Int.cast)ᴴ
      = Vᵀ * (∑ r : Fin 6, ∑ s : Fin 6,
          Matrix.kroneckerMap (· * ·) (Q r) (Q s) *
            (U * Matrix.vecMulVec (veronese x) (star (veronese x)) * Uᴴ) *
            (Matrix.kroneckerMap (· * ·) (Q r) (Q s))ᴴ) * V := by
          simp only [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
          rw [hKH r s, hK r s]
          simp only [Matrix.mul_assoc]
    _ = Vᵀ * Matrix.kroneckerMap (· * ·) B B * V := by rw [hUxx, hinner]

/-- Explicit expansion of a `4 × 4` determinant. -/
private lemma det_fin_four_expand {R : Type*} [CommRing R] (B : Matrix (Fin 4) (Fin 4) R) :
    B.det =
      B 0 0 * (B 1 1 * (B 2 2 * B 3 3 - B 2 3 * B 3 2) - B 1 2 * (B 2 1 * B 3 3 - B 2 3 * B 3 1) +
        B 1 3 * (B 2 1 * B 3 2 - B 2 2 * B 3 1)) -
      B 0 1 * (B 1 0 * (B 2 2 * B 3 3 - B 2 3 * B 3 2) - B 1 2 * (B 2 0 * B 3 3 - B 2 3 * B 3 0) +
        B 1 3 * (B 2 0 * B 3 2 - B 2 2 * B 3 0)) +
      B 0 2 * (B 1 0 * (B 2 1 * B 3 3 - B 2 3 * B 3 1) - B 1 1 * (B 2 0 * B 3 3 - B 2 3 * B 3 0) +
        B 1 3 * (B 2 0 * B 3 1 - B 2 1 * B 3 0)) -
      B 0 3 * (B 1 0 * (B 2 1 * B 3 2 - B 2 2 * B 3 1) - B 1 1 * (B 2 0 * B 3 2 - B 2 2 * B 3 0) +
        B 1 2 * (B 2 0 * B 3 1 - B 2 1 * B 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  have h1 : (Fin.succ (0 : Fin 3)) = 1 := rfl
  have h2 : (Fin.succ (1 : Fin 3)) = 2 := rfl
  have h3 : (Fin.succ (2 : Fin 3)) = 3 := rfl
  have c0 : (Fin.castSucc (0 : Fin 3)) = 0 := rfl
  have c1 : (Fin.castSucc (1 : Fin 3)) = 1 := rfl
  have c2 : (Fin.castSucc (2 : Fin 3)) = 2 := rfl
  simp only [h1, h2, h3, c0, c1, c2, Fin.val_zero, Fin.val_one, Fin.val_two]
  have h3v : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [h3v]
  have lt01 : ¬((0 : Fin 3).castSucc < (0 : Fin 4)) := by decide
  have lt02 : ¬((1 : Fin 3).castSucc < (0 : Fin 4)) := by decide
  have lt03 : ¬((2 : Fin 3).castSucc < (0 : Fin 4)) := by decide
  have lt10 : ((0 : Fin 3).castSucc < (1 : Fin 4)) := by decide
  have lt11 : ¬((1 : Fin 3).castSucc < (1 : Fin 4)) := by decide
  have lt12 : ¬((2 : Fin 3).castSucc < (1 : Fin 4)) := by decide
  have lt20 : ((0 : Fin 3).castSucc < (2 : Fin 4)) := by decide
  have lt21 : ((1 : Fin 3).castSucc < (2 : Fin 4)) := by decide
  have lt22 : ¬((2 : Fin 3).castSucc < (2 : Fin 4)) := by decide
  have lt30 : ((0 : Fin 3).castSucc < (3 : Fin 4)) := by decide
  have lt31 : ((1 : Fin 3).castSucc < (3 : Fin 4)) := by decide
  have lt32 : ((2 : Fin 3).castSucc < (3 : Fin 4)) := by decide
  simp only [c0, c1, c2] at lt01 lt02 lt03 lt10 lt11 lt12 lt20 lt21 lt22 lt30 lt31 lt32
  simp only [lt01, lt02, lt03, lt10, lt11, lt12, lt20, lt21, lt22, lt30, lt31, lt32,
    ite_true, ite_false]
  ring

/-- Exact Laplace-Hodge trace identity for any `4 × 4` matrix `B` over a commutative ring:
with `W = Vtildeᵀ (B ⊗ B) Vtilde`, `Tr(K Wᵀ K W) = 24 det(B)`. -/
lemma hodge_trace_eq_24_det {R : Type*} [CommRing R] (B : Matrix (Fin 4) (Fin 4) R) :
    let V : Matrix (Fin 4 × Fin 4) (Fin 6) R := Vtilde.map Int.cast
    let K : Matrix (Fin 6) (Fin 6) R := K_hodge_int.map Int.cast
    let W : Matrix (Fin 6) (Fin 6) R := Vᵀ * Matrix.kroneckerMap (· * ·) B B * V
    (K * Wᵀ * K * W).trace = 24 * B.det := by
  intro V K W
  have hW : ∀ α β : Fin 6,
      W α β = 2 * (B (asymPairs α).1 (asymPairs β).1 * B (asymPairs α).2 (asymPairs β).2 -
        B (asymPairs α).1 (asymPairs β).2 * B (asymPairs α).2 (asymPairs β).1) := by
    intro α β
    fin_cases α <;> fin_cases β <;>
      simp [W, V, Vtilde, asymPairs, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_four] <;> ring
  have hdiag : ∀ α : Fin 6, (K * Wᵀ * K * W) α α = 4 * B.det := by
    intro α
    fin_cases α <;>
      simp [K, K_hodge_int, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six,
        hW, asymPairs, det_fin_four_expand] <;> ring
  change ∑ α : Fin 6, (K * Wᵀ * K * W) α α = 24 * B.det
  simp only [Fin.sum_univ_six, hdiag]
  ring

/-- Complexified transpose invariance of `R_map`. -/
lemma R_map_transpose_applyC (X : Matrix (Fin 10) (Fin 10) ℂ) :
    (R_map.applyC X)ᵀ = R_map.applyC X := by
  have hT : (R_map.applyC X)ᵀ = R_map.applyC Xᵀ := by
    simp only [RealCPMap.applyC, RealCPMap.krausC_conjTranspose,
      Matrix.transpose_sum, Matrix.transpose_mul]
    refine Finset.sum_congr rfl fun r _ => by
      have hm : (((R_map.kraus r)ᵀ).map Complex.ofReal)ᵀ = R_map.krausC r := by
        ext i j; simp [RealCPMap.krausC]
      have hm2 : (R_map.krausC r)ᵀ = ((R_map.kraus r)ᵀ).map Complex.ofReal := by
        ext i j; simp [RealCPMap.krausC]
      rw [hm, hm2, Matrix.mul_assoc]
  rw [hT, R_map_isRealIPT.applyC_transpose]

/-- Equation (3.4): For any `u, v ∈ ℂ^{10}`,
`⟨u ⊗ v, Z (u ⊗ v)⟩ = Tr(R̃(v v*) F̃(u u*))`. -/
lemma Z_quad_prod (u v : Fin 10 → ℂ) :
    star (fun a : Fin 10 × Fin 10 => u a.1 * v a.2) ⬝ᵥ
        (Z_matC *ᵥ (fun a : Fin 10 × Fin 10 => u a.1 * v a.2)) =
      (R_map.applyC (Matrix.vecMulVec v (star v)) *
        F_map.applyC (Matrix.vecMulVec u (star u))).trace := by
  rw [Z_matC, RealCPMap.choiC_quad_prod_of_ipt GF_map_isRealIPT, GF_map, RealCPMap.comp_applyC]
  set Y : Matrix (Fin 6) (Fin 6) ℂ := F_map.applyC (Matrix.vecMulVec u (star u))
  -- Prove `star v ⬝ᵥ (G_map.applyC Y *ᵥ v) = (R_map.applyC (vecMulVec v (star v)) * Y).trace`
  have h1 : star v ⬝ᵥ (G_map.applyC Y *ᵥ v) =
      (Matrix.vecMulVec v (star v) * G_map.applyC Y).trace := by
    simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : (Matrix.vecMulVec v (star v) * G_map.applyC Y).trace =
      (R_map.applyC (Matrix.vecMulVec v (star v)) * Y).trace := by
    simp only [G_map, RealCPMap.adjoint, RealCPMap.applyC, RealCPMap.krausC,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hH1 : (((R_map.kraus r)ᵀ).map Complex.ofReal)ᴴ = (R_map.kraus r).map Complex.ofReal := by
      ext i j; simp [Matrix.conjTranspose_apply]
    have hH2 : ((R_map.kraus r).map Complex.ofReal)ᴴ = ((R_map.kraus r)ᵀ).map Complex.ofReal := by
      ext i j; simp [Matrix.conjTranspose_apply]
    rw [hH1, hH2]
    calc
      (Matrix.vecMulVec v (star v) *
          (((R_map.kraus r)ᵀ).map Complex.ofReal * Y * (R_map.kraus r).map Complex.ofReal)).trace
        = ((Matrix.vecMulVec v (star v) * ((R_map.kraus r)ᵀ).map Complex.ofReal * Y) *
            (R_map.kraus r).map Complex.ofReal).trace := by simp only [Matrix.mul_assoc]
      _ = ((R_map.kraus r).map Complex.ofReal *
            (Matrix.vecMulVec v (star v) * ((R_map.kraus r)ᵀ).map Complex.ofReal * Y)).trace :=
            Matrix.trace_mul_comm _ _
      _ = ((R_map.kraus r).map Complex.ofReal * Matrix.vecMulVec v (star v) *
            ((R_map.kraus r)ᵀ).map Complex.ofReal * Y).trace := by simp only [Matrix.mul_assoc]
  rw [h1, h2]

/-!
## Lemma 3.1: `3 × 3` Zero-Overlap Block and Kernel Structure of `Z`
-/

/-- Indices `{0, 1, 4}` spanning `C_in = span{e_{00}, e_{01}, e_{11}} ⊂ ℝ^{10}`. -/
def C_in_idx : Finset (Fin 10) := {0, 1, 4}

/-- Indices `{0, 1}` spanning `S = span{e_{00}, e_{01}} ⊂ C_in`. -/
def S_in_idx : Finset (Fin 10) := {0, 1}

/-- Indices `{2, 4, 5}` spanning `C_mid = span{e_{03}, e_{13}, e_{23}} ⊂ ℝ^6`. -/
def C_mid_idx : Finset (Fin 6) := {2, 4, 5}

/-- Indices `{2, 4}` spanning `S_mid = span{e_{03}, e_{13}} ⊂ C_mid`. -/
def S_mid_idx : Finset (Fin 6) := {2, 4}

/-- Lemma 3.1(1): Exact `3 × 3` zero-overlap block `P_{C_mid} K_{r,s} P_{C_in} = 0`
for all 15 Kraus operators of `F`. -/
theorem zero_overlap_block :
    ∀ (idx : Fin 15) (i : Fin 6), i ∈ C_mid_idx → ∀ (j : Fin 10), j ∈ C_in_idx →
      K_F_int idx i j = 0 := by
  intro idx i hi j hj
  change (Vtildeᵀ * Matrix.kroneckerMap (· * ·)
    (Q_int (krausPairs idx).1) (Q_int (krausPairs idx).2) * Utilde) i j = 0
  rw [Vtilde_kron_Utilde_int_apply]
  dsimp only
  have hq : (asymPairs i).2 = 3 := by
    simp only [C_mid_idx, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> decide
  have hij : (symPairs j).1.val ≤ 1 ∧ (symPairs j).2.val ≤ 1 := by
    simp only [C_in_idx, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> decide
  simp only [hq, Q_int_row3_col01 _ _ hij.1, Q_int_row3_col01 _ _ hij.2]
  split_ifs <;> ring

/-- Lemma 3.1(2): The entire 9-dimensional subspace `C_in ⊗ C_in` lies in `ker(Z)`. -/
theorem kerZ_contains_Cin_tensor (u v : Fin 10 → ℂ)
    (hu : ∀ j : Fin 10, j ∉ C_in_idx → u j = 0)
    (hv : ∀ j : Fin 10, j ∉ C_in_idx → v j = 0) :
    Z_matC *ᵥ (fun a : Fin 10 × Fin 10 => u a.1 * v a.2) = 0 := by
  apply posSemidef_mulVec_eq_zero_of_quad_eq_zero (M := Z_matC) GF_map.choiC_posSemidef
  rw [Z_quad_prod]
  have hF_zero : ∀ (w : Fin 10 → ℂ), (∀ j, j ∉ C_in_idx → w j = 0) →
      ∀ i : Fin 6, i ∈ C_mid_idx → ∀ k : Fin 6,
        F_map.applyC (Matrix.vecMulVec w (star w)) i k = 0 := by
    intro w hw i hi k
    simp only [RealCPMap.applyC, RealCPMap.krausC, F_map,
      Matrix.sum_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.vecMulVec_apply]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun b _ => ?_
    have hrow : ∑ a : Fin 10, ((K_F_int r i a : ℝ) : ℂ) * (w a * star w b) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases ha : a ∈ C_in_idx
      · rw [zero_overlap_block r i hi a ha]; simp
      · rw [hw a ha]; simp
    rw [hrow, zero_mul]
  have hK_swap : ∀ a b : Fin 6, a ∉ C_mid_idx → b ∉ C_mid_idx → K_hodge_int a b = 0 := by
    intro a b ha hb
    fin_cases a <;> fin_cases b <;> simp [C_mid_idx, K_hodge_int] at ha hb ⊢
  have hR_zero : ∀ i : Fin 6, i ∉ C_mid_idx → ∀ j : Fin 6,
      R_map.applyC (Matrix.vecMulVec v (star v)) i j = 0 := by
    intro i hi j
    have hcomp := RealCPMap.compress_applyC (K_hodge_int.map Int.cast) 1 F_map
      (Matrix.vecMulVec v (star v))
    change (F_map.compress (K_hodge_int.map Int.cast) 1).applyC
      (Matrix.vecMulVec v (star v)) i j = 0
    rw [hcomp]
    have h1C : ((1 : Matrix (Fin 10) (Fin 10) ℝ).map Complex.ofReal) = 1 := by
      ext a b; by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
    rw [h1C, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    simp only [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hrow : ∑ a : Fin 6,
        ((K_hodge_int.map (Int.cast : ℤ → ℝ)).map Complex.ofReal) i a *
          F_map.applyC (Matrix.vecMulVec v (star v)) a b = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases ha : a ∈ C_mid_idx
      · rw [hF_zero v hv a ha b, mul_zero]
      · simp [hK_swap i a hi ha]
    rw [hrow, zero_mul]
  change ∑ i : Fin 6, (R_map.applyC (Matrix.vecMulVec v (star v)) *
    F_map.applyC (Matrix.vecMulVec u (star u))) i i = 0
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hi : i ∈ C_mid_idx
  · by_cases hj : j ∈ C_mid_idx
    · rw [hF_zero u hu j hj i, mul_zero]
    · have hR_sym : R_map.applyC (Matrix.vecMulVec v (star v)) i j =
          R_map.applyC (Matrix.vecMulVec v (star v)) j i :=
        (congrArg (fun A => A i j) (R_map_transpose_applyC _)).symm
      rw [hR_sym, hR_zero j hj i, zero_mul]
  · rw [hR_zero i hi j, zero_mul]

/-- Lemma 3.1(3): For every `x ∈ ℂ^4` with `ker M(x) ≠ 0` (i.e. `rank M(x) ≤ 3`),
the Veronese tensor square `x̃ ⊗ x̃` lies in `ker(Z)`. -/
theorem kerZ_contains_singular (x : Fin 4 → ℂ)
    (hsing : ∃ w : Fin 4 → ℂ, w ≠ 0 ∧ pencilC M_real x *ᵥ w = 0) :
    Z_matC *ᵥ (fun a : Fin 10 × Fin 10 => veronese x a.1 * veronese x a.2) = 0 := by
  apply posSemidef_mulVec_eq_zero_of_quad_eq_zero (M := Z_matC) GF_map.choiC_posSemidef
  rw [Z_quad_prod]
  set B : Matrix (Fin 4) (Fin 4) ℂ := L_map.applyC (Matrix.vecMulVec x (star x))
  set V : Matrix (Fin 4 × Fin 4) (Fin 6) ℂ := Vtilde.map Int.cast
  set K : Matrix (Fin 6) (Fin 6) ℂ := K_hodge_int.map Int.cast
  set W : Matrix (Fin 6) (Fin 6) ℂ := Vᵀ * Matrix.kroneckerMap (· * ·) B B * V
  -- By Lemma 2.1(2), `B` is symmetric (`Bᵀ = B`) and `B.det = 0`!
  have hB_eq := gramCPMap_applyC_rankOne M_real sym_gram_real x
  have hB_symm : Bᵀ = B := by
    have h1 : B = ((pencilR M_real (fun i => (x i).re))ᵀ * pencilR M_real (fun i => (x i).re) +
        (pencilR M_real (fun i => (x i).im))ᵀ * pencilR M_real (fun i => (x i).im)).map
        Complex.ofReal := hB_eq.1.trans hB_eq.2
    rw [h1]
    ext a b
    simp [Matrix.transpose_apply, Matrix.mul_apply, mul_comm]
  have hW_symm : Wᵀ = W := by
    have hBB : (Matrix.kroneckerMap (· * ·) B B)ᵀ = Matrix.kroneckerMap (· * ·) B B := by
      ext ⟨a, b⟩ ⟨c, d⟩
      have h1 : B c a = B a c := congrArg (fun A => A a c) hB_symm
      have h2 : B d b = B b d := congrArg (fun A => A b d) hB_symm
      simp only [Matrix.transpose_apply, Matrix.kroneckerMap_apply, h1, h2]
    simp [W, Matrix.transpose_mul, hBB, Matrix.mul_assoc]
  have hB_det : B.det = 0 := by
    rcases hsing with ⟨w, hw_ne, hw_ker⟩
    have hBw : B *ᵥ w = 0 := gramCPMap_applyC_rankOne_ker M_real sym_gram_real x w hw_ker
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, hBw⟩
  have hF2 : (2 : ℂ) • F_map.applyC (Matrix.vecMulVec (veronese x) (star (veronese x))) = W :=
    two_smul_F_applyC_veronese x
  have hR2 : (2 : ℂ) • R_map.applyC (Matrix.vecMulVec (veronese x) (star (veronese x))) =
      K * W * K := by
    have hcomp := RealCPMap.compress_applyC (K_hodge_int.map Int.cast) 1 F_map
      (Matrix.vecMulVec (veronese x) (star (veronese x)))
    change (2 : ℂ) • (F_map.compress (K_hodge_int.map Int.cast) 1).applyC
      (Matrix.vecMulVec (veronese x) (star (veronese x))) = K * W * K
    rw [hcomp]
    have h1C : ((1 : Matrix (Fin 10) (Fin 10) ℝ).map Complex.ofReal) = 1 := by
      ext a b; by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
    have hKC : ((K_hodge_int.map (Int.cast : ℤ → ℝ)).map Complex.ofReal) = K := by
      ext a b; simp [K]
    have hKH : Kᴴ = K := by
      ext a b
      have hs := congrArg (fun A => (A a b : ℂ)) K_hodge_symm
      simpa [K, Matrix.conjTranspose_apply] using hs
    rw [h1C, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, hKC, hKH,
      ← Matrix.smul_mul, ← Matrix.mul_smul, hF2]
  have h4 : (4 : ℂ) * (R_map.applyC (Matrix.vecMulVec (veronese x) (star (veronese x))) *
        F_map.applyC (Matrix.vecMulVec (veronese x) (star (veronese x)))).trace = 0 := by
    calc
      (4 : ℂ) * (R_map.applyC (Matrix.vecMulVec (veronese x) (star (veronese x))) *
          F_map.applyC (Matrix.vecMulVec (veronese x) (star (veronese x)))).trace
        = (((2 : ℂ) • R_map.applyC (Matrix.vecMulVec (veronese x) (star (veronese x)))) *
            ((2 : ℂ) • F_map.applyC (Matrix.vecMulVec (veronese x) (star (veronese x))))).trace := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul]
            norm_num
      _ = (K * W * K * W).trace := by rw [hR2, hF2]
      _ = (K * Wᵀ * K * W).trace := by rw [hW_symm]
      _ = 24 * B.det := hodge_trace_eq_24_det B
      _ = 0 := by rw [hB_det, mul_zero]
  exact (mul_eq_zero.mp h4).resolve_left (by norm_num)

end RealIPT2
