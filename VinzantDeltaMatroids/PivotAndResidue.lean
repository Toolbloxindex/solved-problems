module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import VinzantDeltaMatroids.Defs

/-!
# Principal Pivots, Integrality, and Residue Exchange (Lemmas 4, 5, and 6)

This file formalizes the three core algebraic lemmas of the paper:
- **Lemma 4** (`lemma4_principalMinor`, `lemma4_defect_congruence`, `lemma4_rank_le_one`):
  Principal pivot at a nonsingular principal minor `M_T ≠ 0` satisfies
  `N_U = M_{T △ U} / M_T` and `N + N* = (X⁻¹)* (M + M*) X⁻¹`, preserving `rank(· + ·*) ≤ 1`.
- **Lemma 5** (`lemma5_entries_integral`, `lemma5_residue_rank_le_one`,
  `lemma5_residue_minor_ne_zero_iff`):
  If `rank(N + N*) ≤ 1` and all `1 × 1` and `2 × 2` principal minors of `N` lie in the
  valuation ring `𝒪`, then every entry of `N` lies in `𝒪`, and the residue reduction `R`
  satisfies `rank(R + R*) ≤ 1` and `R_U ≠ 0 ↔ ν(N_U) = 0`.
- **Lemma 6** (`lemma6_residue_exchange`):
  Over any field `k` with automorphic involution, if `rank(R + R*) ≤ 1`, `R_U ≠ 0`, and
  `i ∈ U`, then there exists `j ∈ U` with `R_{i,j} ≠ 0` (where `{i, i} = {i}`).
-/

@[expose] public section

namespace VinzantDeltaMatroids

open Matrix Finset

section ProjectionAndLemma4

variable {K : Type*} [Field K] {n : ℕ}

/-- The diagonal coordinate projection `P_T` onto `T ⊆ Fin n`. -/
def projMatrix (T : Finset (Fin n)) : Matrix (Fin n) (Fin n) K :=
  diagonal (fun i => if i ∈ T then (1 : K) else 0)

lemma projMatrix_apply (T : Finset (Fin n)) (i j : Fin n) :
    (projMatrix (K := K) T) i j = if i = j then (if i ∈ T then 1 else 0) else 0 := by
  simp [projMatrix, Matrix.diagonal]

lemma conjTransposeσ_projMatrix (σ : K ≃+* K) (T : Finset (Fin n)) :
    conjTransposeσ σ (projMatrix T) = projMatrix T := by
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ T <;> simp [projMatrix, Matrix.diagonal, hi]
  · simp [projMatrix, Matrix.diagonal, hij, eq_comm]

lemma projMatrix_mul_self (T : Finset (Fin n)) :
    (projMatrix (K := K) T) * projMatrix T = projMatrix T := by
  ext i j
  simp only [projMatrix, Matrix.diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ T <;> simp [Matrix.diagonal, hi]
  · simp [Matrix.diagonal, hij]

lemma projMatrix_mul_one_sub (T : Finset (Fin n)) :
    (projMatrix (K := K) T) * (1 - projMatrix T) = 0 := by
  rw [mul_sub, mul_one, projMatrix_mul_self, sub_self]

lemma one_sub_projMatrix_mul (T : Finset (Fin n)) :
    (1 - projMatrix (K := K) T) * projMatrix T = 0 := by
  rw [sub_mul, one_mul, projMatrix_mul_self, sub_self]

lemma projMatrix_mul_apply (T : Finset (Fin n)) (M : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    ((projMatrix (K := K) T) * M) i j = if i ∈ T then M i j else 0 := by
  simp [projMatrix, Matrix.diagonal_mul]

lemma one_sub_projMatrix_mul_apply (T : Finset (Fin n)) (M : Matrix (Fin n) (Fin n) K)
    (i j : Fin n) :
    ((1 - projMatrix (K := K) T) * M) i j = if i ∈ T then 0 else M i j := by
  rw [sub_mul, one_mul]
  simp only [Matrix.sub_apply, projMatrix_mul_apply]
  by_cases hi : i ∈ T <;> simp [hi]

lemma one_sub_proj_add_proj_mul_apply (M : Matrix (Fin n) (Fin n) K) (T : Finset (Fin n))
    (i j : Fin n) :
    (1 - projMatrix (K := K) T + projMatrix (K := K) T * M) i j =
      if i ∈ T then M i j else if i = j then 1 else 0 := by
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, projMatrix_apply,
    projMatrix_mul_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ T <;> simp [hi]
  · by_cases hi : i ∈ T <;> simp [hi, hij]

lemma proj_add_one_sub_proj_mul_apply (M : Matrix (Fin n) (Fin n) K) (T : Finset (Fin n))
    (i j : Fin n) :
    (projMatrix (K := K) T + (1 - projMatrix (K := K) T) * M) i j =
      if i ∈ T then (if i = j then 1 else 0) else M i j := by
  simp only [Matrix.add_apply, projMatrix_apply, one_sub_projMatrix_mul_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ T <;> simp [hi]
  · by_cases hi : i ∈ T <;> simp [hi, hij]

/-- `det(I - P_T + P_T M) = M_T`, proved via block-upper-triangular decomposition. -/
theorem det_one_sub_proj_add_proj_mul (M : Matrix (Fin n) (Fin n) K) (T : Finset (Fin n)) :
    (1 - projMatrix T + projMatrix T * M).det = principalMinor M T := by
  let A : Matrix (Fin n) (Fin n) K := 1 - projMatrix T + projMatrix T * M
  have hzero : ∀ i : Fin n, i ∉ T → ∀ j : Fin n, j ∈ T → A i j = 0 := by
    intro i hi j hj
    have hij : i ≠ j := fun h => hi (h ▸ hj)
    dsimp only [A]
    rw [one_sub_proj_add_proj_mul_apply]
    simp [hi, hij]
  have hdet := Matrix.twoBlockTriangular_det A (fun i : Fin n => i ∈ T) hzero
  have h11 : Matrix.toSquareBlockProp A (fun i : Fin n => i ∈ T) =
      M.submatrix ((↑) : T → Fin n) ((↑) : T → Fin n) := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    change A i j = M i j
    dsimp only [A]
    rw [one_sub_proj_add_proj_mul_apply]
    simp [hi]
  have h22 : Matrix.toSquareBlockProp A (fun i : Fin n => i ∉ T) = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    change A i j = (1 : Matrix {x : Fin n // x ∉ T} {x : Fin n // x ∉ T} K) ⟨i, hi⟩ ⟨j, hj⟩
    dsimp only [A]
    rw [one_sub_proj_add_proj_mul_apply]
    by_cases hij : i = j
    · subst hij
      simp [hi]
    · have hsub : (⟨i, hi⟩ : {x : Fin n // x ∉ T}) ≠ ⟨j, hj⟩ :=
        fun h => hij (congrArg Subtype.val h)
      simp [hi, hij, Matrix.one_apply_ne hsub]
  rw [hdet, h11, h22, Matrix.det_one, mul_one]
  unfold principalMinor
  convert rfl

/-- Pivot matrix `X = I - P_T + P_T M` in Lemma 4. -/
def pivotX (M : Matrix (Fin n) (Fin n) K) (T : Finset (Fin n)) : Matrix (Fin n) (Fin n) K :=
  1 - projMatrix T + projMatrix T * M

/-- Pivot matrix `Y = P_T + (I - P_T) M` in Lemma 4. -/
def pivotY (M : Matrix (Fin n) (Fin n) K) (T : Finset (Fin n)) : Matrix (Fin n) (Fin n) K :=
  projMatrix T + (1 - projMatrix T) * M

/-- Principal pivot `N = Y X⁻¹` at `T` in Lemma 4. -/
noncomputable def principalPivot (M : Matrix (Fin n) (Fin n) K) (T : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) K :=
  pivotY M T * (pivotX M T)⁻¹

lemma pivotX_det (M : Matrix (Fin n) (Fin n) K) (T : Finset (Fin n)) :
    (pivotX M T).det = principalMinor M T :=
  det_one_sub_proj_add_proj_mul M T

/-- **Lemma 4 (first identity):** For `M_T ≠ 0` and `N = Y X⁻¹`, every principal minor satisfies
`N_U = M_{T △ U} / M_T`. -/
theorem lemma4_principalMinor (M : Matrix (Fin n) (Fin n) K) (T : Finset (Fin n))
    (hT : principalMinor M T ≠ 0) (U : Finset (Fin n)) :
    principalMinor (principalPivot M T) U =
      principalMinor M (symmDiff T U) / principalMinor M T := by
  let X := pivotX M T
  let Y := pivotY M T
  let N := principalPivot M T
  have hXunit : IsUnit X.det := by
    rw [pivotX_det]
    exact isUnit_iff_ne_zero.mpr hT
  have hNX : N * X = Y := by
    dsimp only [N, principalPivot]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul X hXunit, Matrix.mul_one]
  have hmat : (1 - projMatrix U + projMatrix U * N) * X =
      1 - projMatrix (symmDiff T U) + projMatrix (symmDiff T U) * M := by
    have hlhs : (1 - projMatrix U + projMatrix U * N) * X =
        (1 - projMatrix U) * X + projMatrix U * Y := by
      rw [add_mul, Matrix.mul_assoc, hNX]
    rw [hlhs]
    ext i j
    rw [one_sub_proj_add_proj_mul_apply M (symmDiff T U) i j]
    simp only [Matrix.add_apply, one_sub_projMatrix_mul_apply, projMatrix_mul_apply]
    by_cases hiU : i ∈ U
    · simp only [hiU, ↓reduceIte, zero_add]
      dsimp only [Y, pivotY]
      rw [proj_add_one_sub_proj_mul_apply M T i j]
      by_cases hiT : i ∈ T <;> simp [Finset.mem_symmDiff, hiT, hiU]
    · simp only [hiU, ↓reduceIte, add_zero]
      dsimp only [X, pivotX]
      rw [one_sub_proj_add_proj_mul_apply M T i j]
      by_cases hiT : i ∈ T <;> simp [Finset.mem_symmDiff, hiT, hiU]
  have hdet_eq : principalMinor N U * principalMinor M T = principalMinor M (symmDiff T U) := by
    calc
      principalMinor N U * principalMinor M T
          = (1 - projMatrix U + projMatrix U * N).det * X.det := by
            rw [det_one_sub_proj_add_proj_mul, pivotX_det]
      _ = ((1 - projMatrix U + projMatrix U * N) * X).det := by rw [Matrix.det_mul]
      _ = (1 - projMatrix (symmDiff T U) + projMatrix (symmDiff T U) * M).det := by rw [hmat]
      _ = principalMinor M (symmDiff T U) := det_one_sub_proj_add_proj_mul M (symmDiff T U)
  exact eq_div_of_mul_eq hT hdet_eq

/-- **Lemma 4 (second identity):** For `M_T ≠ 0` and `N = Y X⁻¹`,
`N + N* = (X⁻¹)* (M + M*) X⁻¹`. -/
theorem lemma4_defect_congruence (σ : K ≃+* K) (hσ : Function.Involutive σ)
    (M : Matrix (Fin n) (Fin n) K) (T : Finset (Fin n)) (hT : principalMinor M T ≠ 0) :
    principalPivot M T + conjTransposeσ σ (principalPivot M T) =
      conjTransposeσ σ (pivotX M T)⁻¹ * (M + conjTransposeσ σ M) * (pivotX M T)⁻¹ := by
  let P : Matrix (Fin n) (Fin n) K := projMatrix T
  let Q : Matrix (Fin n) (Fin n) K := 1 - P
  let X := pivotX M T
  let Y := pivotY M T
  let N := principalPivot M T
  have hPstar : conjTransposeσ σ P = P := conjTransposeσ_projMatrix σ T
  have hQstar : conjTransposeσ σ Q = Q := by
    simp [Q, hPstar]
  have hPQ : P * Q = 0 := projMatrix_mul_one_sub T
  have hQP : Q * P = 0 := one_sub_projMatrix_mul T
  have hPP : P * P = P := projMatrix_mul_self T
  have hQQ : Q * Q = Q := by
    dsimp only [Q]
    rw [sub_mul, one_mul, mul_sub, mul_one, hPP, sub_self, sub_zero]
  have hXY : conjTransposeσ σ X * Y = Q * M + conjTransposeσ σ M * P := by
    have hXstar : conjTransposeσ σ X = Q + conjTransposeσ σ M * P := by
      simp [X, pivotX, P, Q, conjTransposeσ_mul, hPstar, hQstar]
    have hYdef : Y = P + Q * M := rfl
    rw [hXstar, hYdef]
    calc
      (Q + conjTransposeσ σ M * P) * (P + Q * M)
          = Q * P + Q * (Q * M) + (conjTransposeσ σ M * P * P +
              conjTransposeσ σ M * P * (Q * M)) := by
            rw [add_mul, mul_add, mul_add]
      _ = Q * M + conjTransposeσ σ M * P := by
          rw [hQP, zero_add, ← Matrix.mul_assoc Q Q M, hQQ, Matrix.mul_assoc (conjTransposeσ σ M) P P,
            hPP, Matrix.mul_assoc (conjTransposeσ σ M) P (Q * M), ← Matrix.mul_assoc P Q M, hPQ,
            Matrix.zero_mul, Matrix.mul_zero, add_zero]
  have hYX : conjTransposeσ σ Y * X = conjTransposeσ σ M * Q + P * M := by
    have h1 : conjTransposeσ σ (conjTransposeσ σ X * Y) = conjTransposeσ σ Y * X := by
      rw [conjTransposeσ_mul, conjTransposeσ_conjTransposeσ σ hσ]
    rw [← h1, hXY, conjTransposeσ_add, conjTransposeσ_mul, conjTransposeσ_mul,
      conjTransposeσ_conjTransposeσ σ hσ, hPstar, hQstar]
  have hsum : conjTransposeσ σ X * Y + conjTransposeσ σ Y * X = M + conjTransposeσ σ M := by
    rw [hXY, hYX]
    calc
      Q * M + conjTransposeσ σ M * P + (conjTransposeσ σ M * Q + P * M)
          = (Q * M + P * M) + (conjTransposeσ σ M * P + conjTransposeσ σ M * Q) := by abel
      _ = (Q + P) * M + conjTransposeσ σ M * (P + Q) := by rw [← add_mul, ← mul_add]
      _ = M + conjTransposeσ σ M := by
          have hQP1 : Q + P = 1 := sub_add_cancel 1 P
          have hPQ1 : P + Q = 1 := add_sub_cancel P 1
          rw [hQP1, hPQ1, Matrix.one_mul, Matrix.mul_one]
  have hXunit : IsUnit X.det := by
    rw [pivotX_det]
    exact isUnit_iff_ne_zero.mpr hT
  have hNX : N * X = Y := by
    dsimp only [N, principalPivot]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul X hXunit, Matrix.mul_one]
  have hXXinv : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv X hXunit
  have hXstarinv : conjTransposeσ σ X⁻¹ * conjTransposeσ σ X = 1 := by
    rw [← conjTransposeσ_mul, hXXinv, conjTransposeσ_one]
  have hYstar : conjTransposeσ σ Y = conjTransposeσ σ X * conjTransposeσ σ N := by
    rw [← hNX, conjTransposeσ_mul]
  have hmiddle : conjTransposeσ σ X * (N + conjTransposeσ σ N) * X = M + conjTransposeσ σ M := by
    calc
      conjTransposeσ σ X * (N + conjTransposeσ σ N) * X
          = conjTransposeσ σ X * (N * X) + conjTransposeσ σ X * conjTransposeσ σ N * X := by
            rw [mul_add, add_mul, Matrix.mul_assoc]
      _ = conjTransposeσ σ X * Y + conjTransposeσ σ Y * X := by rw [hNX, ← hYstar]
      _ = M + conjTransposeσ σ M := hsum
  calc
    N + conjTransposeσ σ N
        = 1 * (N + conjTransposeσ σ N) * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
    _ = (conjTransposeσ σ X⁻¹ * conjTransposeσ σ X) * (N + conjTransposeσ σ N) * (X * X⁻¹) := by
          rw [hXstarinv, hXXinv]
    _ = conjTransposeσ σ X⁻¹ * (conjTransposeσ σ X * (N + conjTransposeσ σ N) * X) * X⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = conjTransposeσ σ X⁻¹ * (M + conjTransposeσ σ M) * X⁻¹ := by rw [hmiddle]

theorem lemma4_rank_le_one (σ : K ≃+* K) (hσ : Function.Involutive σ)
    (M : Matrix (Fin n) (Fin n) K) (T : Finset (Fin n)) (hT : principalMinor M T ≠ 0)
    (hrank : (M + conjTransposeσ σ M).rank ≤ 1) :
    (principalPivot M T + conjTransposeσ σ (principalPivot M T)).rank ≤ 1 := by
  rw [lemma4_defect_congruence σ hσ M T hT]
  exact rank_mul_congruence_le_one (pivotX M T)⁻¹ (M + conjTransposeσ σ M) σ hrank

end ProjectionAndLemma4

section ValuationRingAndResidue

variable {K : Type*} [Field K]

/-- The valuation subring `𝒪 = {x : K | 0 ≤ ν(x)}` associated to `ν : AddValuation K (WithTop ℝ)`. -/
noncomputable abbrev valSubring (ν : AddValuation K (WithTop ℝ)) : ValuationSubring K :=
  ν.toValuation.valuationSubring

lemma mem_valSubring_iff (ν : AddValuation K (WithTop ℝ)) (x : K) :
    x ∈ valSubring ν ↔ (0 : WithTop ℝ) ≤ ν x :=
  Iff.rfl

lemma withTop_nonneg_of_add_self {x : WithTop ℝ} (h : (0 : WithTop ℝ) ≤ x + x) :
    (0 : WithTop ℝ) ≤ x := by
  cases x with
  | top => exact le_top
  | coe r =>
    have hr : (0 : ℝ) ≤ r + r := by
      have h' : ((0 : ℝ) : WithTop ℝ) ≤ ((r + r : ℝ) : WithTop ℝ) := by
        simpa [WithTop.coe_add] using h
      exact WithTop.coe_le_coe.mp h'
    exact WithTop.coe_le_coe.mpr (by linarith)

lemma withTop_add_self_lt_zero {x : WithTop ℝ} (h : x < (0 : WithTop ℝ)) :
    x + x < (0 : WithTop ℝ) := by
  cases x with
  | top => exact (not_lt_of_ge le_top h).elim
  | coe r =>
    have hr : r < 0 := WithTop.coe_lt_coe.mp h
    have hrr : r + r < 0 := by linarith
    simpa [WithTop.coe_add] using WithTop.coe_lt_coe.mpr hrr

lemma isUnit_valSubring_iff (ν : AddValuation K (WithTop ℝ)) (a : valSubring ν) :
    IsUnit a ↔ ν (a : K) = 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    have ha : (0 : WithTop ℝ) ≤ ν ((u.val : valSubring ν) : K) := u.val.2
    have hb : (0 : WithTop ℝ) ≤ ν ((u.inv : valSubring ν) : K) := u.inv.2
    have hmul : ν ((u.val : valSubring ν) : K) + ν ((u.inv : valSubring ν) : K) = 0 := by
      rw [← ν.map_mul]
      have h1 : (((u.val : valSubring ν) : K) * ((u.inv : valSubring ν) : K)) = 1 := by
        exact_mod_cast u.val_inv
      rw [h1, ν.map_one]
    have hle : ν ((u.val : valSubring ν) : K) ≤ 0 := by
      calc
        ν ((u.val : valSubring ν) : K) = ν ((u.val : valSubring ν) : K) + 0 := (add_zero _).symm
        _ ≤ ν ((u.val : valSubring ν) : K) + ν ((u.inv : valSubring ν) : K) :=
            add_le_add_right hb _
        _ = 0 := hmul
    exact le_antisymm hle ha
  · intro h0
    have hne : (a : K) ≠ 0 := by
      intro hz
      rw [hz, ν.map_zero] at h0
      exact WithTop.top_ne_zero h0
    have hinv_mem : (a : K)⁻¹ ∈ valSubring ν := by
      rw [mem_valSubring_iff, ν.map_inv, h0]
      simp
    refine isUnit_iff_exists_inv.mpr ⟨⟨(a : K)⁻¹, hinv_mem⟩, ?_⟩
    ext
    exact mul_inv_cancel₀ hne

lemma mem_maximalIdeal_valSubring_iff (ν : AddValuation K (WithTop ℝ)) (a : valSubring ν) :
    a ∈ IsLocalRing.maximalIdeal (valSubring ν) ↔ (0 : WithTop ℝ) < ν (a : K) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_valSubring_iff]
  have ha : (0 : WithTop ℝ) ≤ ν (a : K) := a.2
  constructor
  · intro hne
    exact lt_of_le_of_ne ha (Ne.symm hne)
  · intro hlt
    exact (ne_of_lt hlt).symm

lemma residue_eq_zero_iff (ν : AddValuation K (WithTop ℝ)) (a : valSubring ν) :
    IsLocalRing.residue (valSubring ν) a = 0 ↔ (0 : WithTop ℝ) < ν (a : K) := by
  rw [← RingHom.mem_ker, IsLocalRing.ker_residue, mem_maximalIdeal_valSubring_iff]

lemma residue_ne_zero_iff (ν : AddValuation K (WithTop ℝ)) (a : valSubring ν) :
    IsLocalRing.residue (valSubring ν) a ≠ 0 ↔ ν (a : K) = 0 := by
  rw [ne_eq, residue_eq_zero_iff]
  have ha : (0 : WithTop ℝ) ≤ ν (a : K) := a.2
  constructor
  · intro hnotlt
    exact le_antisymm (not_lt.mp hnotlt) ha
  · intro h0
    rw [h0]
    exact lt_irrefl 0

/-- Restriction of a valuation-preserving automorphic involution `σ` to the valuation ring `𝒪`. -/
noncomputable def valSubringInvolution (ν : AddValuation K (WithTop ℝ)) (σ : K ≃+* K)
    (hσ : Function.Involutive σ) (hνσ : ∀ x, ν (σ x) = ν x) :
    valSubring ν ≃+* valSubring ν where
  toFun a := ⟨σ a.1, by rw [mem_valSubring_iff, hνσ]; exact a.2⟩
  invFun a := ⟨σ a.1, by rw [mem_valSubring_iff, hνσ]; exact a.2⟩
  left_inv a := Subtype.ext (hσ a.1)
  right_inv a := Subtype.ext (hσ a.1)
  map_mul' a b := Subtype.ext (map_mul σ a.1 b.1)
  map_add' a b := Subtype.ext (map_add σ a.1 b.1)

/-- Induced automorphic involution on the residue field `k = 𝒪 / 𝔪`. -/
noncomputable def resInvolution (ν : AddValuation K (WithTop ℝ)) (σ : K ≃+* K)
    (hσ : Function.Involutive σ) (hνσ : ∀ x, ν (σ x) = ν x) :
    IsLocalRing.ResidueField (valSubring ν) ≃+* IsLocalRing.ResidueField (valSubring ν) :=
  IsLocalRing.ResidueField.mapEquiv (valSubringInvolution ν σ hσ hνσ)

lemma resInvolution_residue (ν : AddValuation K (WithTop ℝ)) (σ : K ≃+* K)
    (hσ : Function.Involutive σ) (hνσ : ∀ x, ν (σ x) = ν x) (a : valSubring ν) :
    resInvolution ν σ hσ hνσ (IsLocalRing.residue (valSubring ν) a) =
      IsLocalRing.residue (valSubring ν) (valSubringInvolution ν σ hσ hνσ a) :=
  rfl

lemma resInvolution_involutive (ν : AddValuation K (WithTop ℝ)) (σ : K ≃+* K)
    (hσ : Function.Involutive σ) (hνσ : ∀ x, ν (σ x) = ν x) :
    Function.Involutive (resInvolution ν σ hσ hνσ) := by
  intro x
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
  rw [resInvolution_residue, resInvolution_residue]
  congr 1
  exact Subtype.ext (hσ a.1)

end ValuationRingAndResidue

section Lemma5AndLemma6

variable {K : Type*} [Field K] {n : ℕ}

/-- **Lemma 5 (integrality):** If `rank(N + N*) ≤ 1` and all `1 × 1` and `2 × 2` principal minors
of `N` have nonnegative valuation, then every entry of `N` lies in the valuation ring `𝒪`. -/
theorem lemma5_entries_integral (ν : AddValuation K (WithTop ℝ)) (σ : K ≃+* K)
    (hσ : Function.Involutive σ) (hνσ : ∀ x, ν (σ x) = ν x)
    (N : Matrix (Fin n) (Fin n) K)
    (hrank : (N + conjTransposeσ σ N).rank ≤ 1)
    (h1 : ∀ i : Fin n, (0 : WithTop ℝ) ≤ ν (principalMinor N {i}))
    (h2 : ∀ i j : Fin n, i ≠ j → (0 : WithTop ℝ) ≤ ν (principalMinor N ({i, j} : Finset (Fin n)))) :
    ∀ i j : Fin n, (0 : WithTop ℝ) ≤ ν (N i j) := by
  let H : Matrix (Fin n) (Fin n) K := N + conjTransposeσ σ N
  have hdiagN : ∀ i : Fin n, (0 : WithTop ℝ) ≤ ν (N i i) := fun i => by
    simpa [principalMinor_singleton] using h1 i
  have hHherm : ∀ i j : Fin n, H j i = σ (H i j) := by
    intro i j
    simp [H, map_add, hσ (N j i), add_comm]
  have hdiagH : ∀ i : Fin n, (0 : WithTop ℝ) ≤ ν (H i i) := by
    intro i
    have hsi : (0 : WithTop ℝ) ≤ ν (σ (N i i)) := by rw [hνσ]; exact hdiagN i
    exact ν.map_le_add (hdiagN i) hsi
  have hminorsH := (rank_le_one_iff_two_by_two_minors_eq_zero H).mp hrank
  have hH_int : ∀ i j : Fin n, (0 : WithTop ℝ) ≤ ν (H i j) := by
    intro i j
    have hm : H i i * H j j = H i j * H j i := sub_eq_zero.mp (hminorsH i j i j)
    have hval : ν (H i j) + ν (H i j) = ν (H i i) + ν (H j j) := by
      calc
        ν (H i j) + ν (H i j) = ν (H i j) + ν (σ (H i j)) := by rw [hνσ]
        _ = ν (H i j) + ν (H j i) := by rw [← hHherm i j]
        _ = ν (H i j * H j i) := (ν.map_mul _ _).symm
        _ = ν (H i i * H j j) := by rw [hm]
        _ = ν (H i i) + ν (H j j) := ν.map_mul _ _
    have hnn : (0 : WithTop ℝ) ≤ ν (H i j) + ν (H i j) := by
      rw [hval]
      exact add_nonneg (hdiagH i) (hdiagH j)
    exact withTop_nonneg_of_add_self hnn
  intro i j
  by_contra hneg
  have hlt0 : ν (N i j) < 0 := lt_of_not_ge hneg
  have hij : i ≠ j := by
    intro heq
    subst heq
    exact hneg (hdiagN i)
  have hHij_gt : ν (N i j) < ν (H i j) := lt_of_lt_of_le hlt0 (hH_int i j)
  have hσji_eq : σ (N j i) = H i j - N i j := by
    dsimp only [H]
    simp only [Matrix.add_apply, conjTransposeσ_apply]
    ring
  have hνji : ν (N j i) = ν (N i j) := by
    calc
      ν (N j i) = ν (σ (N j i)) := (hνσ _).symm
      _ = ν (H i j - N i j) := by rw [hσji_eq]
      _ = ν (N i j) := ν.map_sub_eq_of_lt_right hHij_gt
  have hprod_lt : ν (N i j * N j i) < 0 := by
    rw [ν.map_mul, hνji]
    exact withTop_add_self_lt_zero hlt0
  have hdiag_nn : (0 : WithTop ℝ) ≤ ν (N i i * N j j) := by
    rw [ν.map_mul]
    exact add_nonneg (hdiagN i) (hdiagN j)
  have hminor_lt : ν (principalMinor N ({i, j} : Finset (Fin n))) < 0 := by
    rw [principalMinor_pair N hij, ν.map_sub_eq_of_lt_right (lt_of_lt_of_le hprod_lt hdiag_nn)]
    exact hprod_lt
  exact not_lt_of_ge (h2 i j hij) hminor_lt

/-- Lift an integral matrix `N` over `K` to a matrix over `valSubring ν`. -/
noncomputable def liftIntegralMatrix (ν : AddValuation K (WithTop ℝ)) (N : Matrix (Fin n) (Fin n) K)
    (hInt : ∀ i j : Fin n, (0 : WithTop ℝ) ≤ ν (N i j)) :
    Matrix (Fin n) (Fin n) (valSubring ν) :=
  Matrix.of fun i j => ⟨N i j, hInt i j⟩

/-- Residue reduction `R` of an integral matrix `N` modulo the maximal ideal `𝔪`. -/
noncomputable def residueMatrix (ν : AddValuation K (WithTop ℝ)) (N : Matrix (Fin n) (Fin n) K)
    (hInt : ∀ i j : Fin n, (0 : WithTop ℝ) ≤ ν (N i j)) :
    Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField (valSubring ν)) :=
  (liftIntegralMatrix ν N hInt).map (IsLocalRing.residue (valSubring ν))

/-- **Lemma 5 (reduction preserves rank ≤ 1):** The residue reduction `R` of an integral matrix `N`
with `rank(N + N*) ≤ 1` satisfies `rank(R + R*) ≤ 1`. -/
theorem lemma5_residue_rank_le_one (ν : AddValuation K (WithTop ℝ)) (σ : K ≃+* K)
    (hσ : Function.Involutive σ) (hνσ : ∀ x, ν (σ x) = ν x)
    (N : Matrix (Fin n) (Fin n) K)
    (hrank : (N + conjTransposeσ σ N).rank ≤ 1)
    (hInt : ∀ i j : Fin n, (0 : WithTop ℝ) ≤ ν (N i j)) :
    let R := residueMatrix ν N hInt
    let σk := resInvolution ν σ hσ hνσ
    (R + conjTransposeσ σk R).rank ≤ 1 := by
  intro R σk
  rw [rank_le_one_iff_two_by_two_minors_eq_zero]
  intro i₁ i₂ j₁ j₂
  let N_O := liftIntegralMatrix ν N hInt
  let σ_O := valSubringInvolution ν σ hσ hνσ
  let H_O : Matrix (Fin n) (Fin n) (valSubring ν) := N_O + conjTransposeσ σ_O N_O
  have hH_coe : ∀ i j : Fin n, (H_O i j : K) = (N + conjTransposeσ σ N) i j := by
    intro i j
    rfl
  have hres_entry : ∀ i j : Fin n,
      (R + conjTransposeσ σk R) i j = IsLocalRing.residue (valSubring ν) (H_O i j) := by
    intro i j
    simp only [R, σk, residueMatrix, H_O, Matrix.add_apply, Matrix.map_apply, conjTransposeσ_apply,
      map_add]
    rfl
  have hminK := (rank_le_one_iff_two_by_two_minors_eq_zero (N + conjTransposeσ σ N)).mp hrank
  have hminO : H_O i₁ j₁ * H_O i₂ j₂ - H_O i₁ j₂ * H_O i₂ j₁ = 0 := by
    apply Subtype.ext
    simpa [hH_coe] using hminK i₁ i₂ j₁ j₂
  rw [hres_entry, hres_entry, hres_entry, hres_entry]
  rw [← map_mul, ← map_mul, ← map_sub, hminO, map_zero]

/-- **Lemma 5 (residue minor criterion):** For an integral matrix `N` and its reduction `R`,
`R_U ≠ 0 ↔ ν(N_U) = 0`. -/
theorem lemma5_residue_minor_ne_zero_iff (ν : AddValuation K (WithTop ℝ))
    (N : Matrix (Fin n) (Fin n) K) (hInt : ∀ i j : Fin n, (0 : WithTop ℝ) ≤ ν (N i j))
    (U : Finset (Fin n)) :
    principalMinor (residueMatrix ν N hInt) U ≠ 0 ↔ ν (principalMinor N U) = 0 := by
  let N_O := liftIntegralMatrix ν N hInt
  have hres : principalMinor (residueMatrix ν N hInt) U =
      IsLocalRing.residue (valSubring ν) (principalMinor N_O U) :=
    principalMinor_map (IsLocalRing.residue (valSubring ν)) N_O U
  have hsub : ((principalMinor N_O U : valSubring ν) : K) = principalMinor N U := by
    have hmap : N_O.map (valSubring ν).subtype = N := by
      ext i j; rfl
    have h := principalMinor_map (valSubring ν).subtype N_O U
    rw [hmap] at h
    exact h.symm
  rw [hres, residue_ne_zero_iff, hsub]

/-- **Lemma 6 (residue symmetric exchange):** Over any field `k` with automorphic involution `σk`,
if `rank(R + R*) ≤ 1`, `R_U ≠ 0`, and `i ∈ U`, then there exists `j ∈ U` such that
`R_{i,j} ≠ 0` (where `j = i` gives the singleton minor `R_{i}`). -/
theorem lemma6_residue_exchange {k : Type*} [Field k] (σk : k ≃+* k) (hσk : Function.Involutive σk)
    (R : Matrix (Fin n) (Fin n) k) (hrank : (R + conjTransposeσ σk R).rank ≤ 1)
    (U : Finset (Fin n)) (hU : principalMinor R U ≠ 0) {i : Fin n} (hi : i ∈ U) :
    ∃ j ∈ U, principalMinor R ({i, j} : Finset (Fin n)) ≠ 0 := by
  by_cases hdiag : R i i ≠ 0
  · refine ⟨i, hi, ?_⟩
    simpa [principalMinor_singleton] using hdiag
  · push Not at hdiag
    let H : Matrix (Fin n) (Fin n) k := R + conjTransposeσ σk R
    have hHii : H i i = 0 := by
      simp [H, hdiag]
    have hminors := (rank_le_one_iff_two_by_two_minors_eq_zero H).mp hrank
    have hH_row : ∀ j : Fin n, H i j = 0 := by
      intro j
      have hm : H i j * H j i = H i i * H j j := (sub_eq_zero.mp (hminors i j i j)).symm
      rw [hHii, zero_mul] at hm
      have hHji : H j i = σk (H i j) := by
        simp [H, map_add, hσk (R j i), add_comm]
      rw [hHji] at hm
      rcases mul_eq_zero.mp hm with h0 | h0
      · exact h0
      · exact (map_eq_zero σk).mp h0
    have hR_skew : ∀ j : Fin n, R j i = -σk (R i j) := by
      intro j
      have hj : R i j + σk (R j i) = 0 := hH_row j
      have h1 : σk (R j i) = -R i j := eq_neg_of_add_eq_zero_right hj
      have h2 := congrArg σk h1
      simpa [hσk (R j i), map_neg] using h2
    have hex_col : ∃ j ∈ U, R i j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hU
      unfold principalMinor
      exact Matrix.det_eq_zero_of_row_eq_zero (⟨i, hi⟩ : U) fun ⟨j, hj⟩ => hall j hj
    rcases hex_col with ⟨j, hjU, hRij⟩
    have hij : i ≠ j := by
      intro heq
      subst heq
      exact hRij hdiag
    refine ⟨j, hjU, ?_⟩
    rw [principalMinor_pair R hij, hdiag, zero_mul, zero_sub, hR_skew j, mul_neg, neg_neg]
    exact mul_ne_zero hRij ((map_ne_zero σk).mpr hRij)

end Lemma5AndLemma6

end VinzantDeltaMatroids
