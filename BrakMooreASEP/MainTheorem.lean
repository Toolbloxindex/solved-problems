module

public import BrakMooreASEP.Functional
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Main Theorems: Resolution of Brak-Moore Conjecture 1, LDU Uniqueness,
Askey-Wilson Determinant, Explicit Inverses, and Eq. (3.26) Correction

This file establishes:
1. Theorem 1 (`brak_moore_conjecture_one`): parts (i) existence/uniqueness and
   operator realization of `L`, (ii) unconditional LDU decomposition `B = L D U`
   entrywise and on every leading principal submatrix, and (iii) the Askey-Wilson
   `q`-Pochhammer determinant formula.
2. Uniqueness of unit-triangular LDU decomposition when `∀ k, g k ≠ 0` (`ldu_unique`).
3. Explicit unit-triangular inverses `LInv`, `UInv` (`LSub_mul_LInvSub`,
   `LInvSub_mul_LSub`, `USub_mul_UInvSub`, `UInvSub_mul_USub`) and Corollary 1(a)
   (`unlocked_cor1_a`).
4. Exact verification of Remark 4.2: the corrected `(L⁻¹ B)_{n,m}` recursion
   (`eq326_corrected_recursion`) and the exact printed Eq. (3.26) discrepancy
   `-bd * q^m * (1 - g_m) * D_{m+1}` (`eq326_printed_discrepancy`).
-/

@[expose] public section

namespace BrakMooreASEP

variable {K : Type*} [Field K]

section Submatrices

/-- Leading `(n + 1) × (n + 1)` principal submatrix `B^{(n)}` of the bimoment matrix. -/
noncomputable def BSub (L : Alg K →ₗ[K] K) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j => L (genD K ^ i.val * genE K ^ j.val)

/-- Leading `(n + 1) × (n + 1)` principal submatrix `L^{(n)}` of the lower factor `L`. -/
def LSub (q a b c d : K) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j => LMat q a b c d i.val j.val

/-- Leading `(n + 1) × (n + 1)` principal submatrix `D^{(n)}` of the diagonal factor `D`. -/
def DSub (q a b c d : K) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.diagonal fun k => DSeq q a b c d k.val

/-- Leading `(n + 1) × (n + 1)` principal submatrix `U^{(n)}` of the upper factor `U`. -/
def USub (q a b c d : K) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j => UMat q a b c d i.val j.val

/-- Leading `(n + 1) × (n + 1)` principal submatrix `(L⁻¹)^{(n)}`. -/
def LInvSub (q a b c d : K) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j => LInv q a b c d i.val j.val

/-- Leading `(n + 1) × (n + 1)` principal submatrix `(U⁻¹)^{(n)}`. -/
def UInvSub (q a b c d : K) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j => UInv q a b c d i.val j.val

lemma LSub_isLowerTriangular (q a b c d : K) (n : ℕ) :
    (LSub q a b c d n).IsLowerTriangular := by
  intro i j hij
  exact LMat_eq_zero_of_lt q a b c d hij

lemma USub_isUpperTriangular (q a b c d : K) (n : ℕ) :
    (USub q a b c d n).IsUpperTriangular := by
  intro i j hij
  exact UMat_eq_zero_of_lt q a b c d hij

lemma LSub_det (q a b c d : K) (n : ℕ) : (LSub q a b c d n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (LSub_isLowerTriangular q a b c d n)]
  simp [LSub, LMat_diag]

lemma USub_det (q a b c d : K) (n : ℕ) : (USub q a b c d n).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (USub_isUpperTriangular q a b c d n)]
  simp [USub, UMat_diag]

lemma DSub_det (q a b c d : K) (n : ℕ) :
    (DSub q a b c d n).det = ∏ k ∈ Finset.range (n + 1), DSeq q a b c d k := by
  rw [DSub, Matrix.det_diagonal, Fin.prod_univ_eq_prod_range]

end Submatrices

section ExplicitInverses

private lemma LInv_shift_zero (q a b c d : K) (r : ℕ) :
    LInv q a b c d (r + 1) 0 + d' q a b c d r * LInv q a b c d r 0
      - (if r = 0 then 0 else b * d * q ^ (r - 1) * g q a b c d (r - 1) *
          LInv q a b c d (r - 1) 0) = 0 := by
  cases r with
  | zero => simp [LInv]
  | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, LInv]
      ring

private lemma LInv_shift_succ (q a b c d : K) (r j : ℕ) :
    LInv q a b c d (r + 1) (j + 1) + d' q a b c d r * LInv q a b c d r (j + 1)
      - (if r = 0 then 0 else b * d * q ^ (r - 1) * g q a b c d (r - 1) *
          LInv q a b c d (r - 1) (j + 1)) = LInv q a b c d r j := by
  cases r with
  | zero => simp [LInv]
  | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, LInv]
      ring

/-- Entrywise finite-sum inversion identity `∑_{k=0}^i L_{i,k} (L⁻¹)_{k,j} = δ_{i,j}`. -/
theorem LMat_mul_LInv (q a b c d : K) :
    ∀ i j : ℕ, ∑ k ∈ Finset.range (i + 1), LMat q a b c d i k * LInv q a b c d k j =
      if i = j then 1 else 0
  | 0, 0 => by simp [LMat, LInv]
  | 0, j + 1 => by simp [LMat, LInv]
  | i + 1, j => by
      have hsplit :
          ∑ k ∈ Finset.range (i + 2), LMat q a b c d (i + 1) k * LInv q a b c d k j =
          ∑ r ∈ Finset.range (i + 1), LMat q a b c d i r *
            (LInv q a b c d (r + 1) j + d' q a b c d r * LInv q a b c d r j
              - (if r = 0 then 0 else
                  b * d * q ^ (r - 1) * g q a b c d (r - 1) * LInv q a b c d (r - 1) j)) := by
        rw [Finset.sum_range_succ']
        have hstep :
            ∑ k ∈ Finset.range (i + 1),
              LMat q a b c d (i + 1) (k + 1) * LInv q a b c d (k + 1) j =
            (∑ r ∈ Finset.range (i + 1), LMat q a b c d i r * LInv q a b c d (r + 1) j)
              + (∑ r ∈ Finset.range (i + 1),
                  d' q a b c d (r + 1) * LMat q a b c d i (r + 1) * LInv q a b c d (r + 1) j)
              - (∑ r ∈ Finset.range (i + 1),
                  b * d * q ^ (r + 1) * g q a b c d (r + 1) *
                    LMat q a b c d i (r + 2) * LInv q a b c d (r + 1) j) := by
          simp only [LMat, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        rw [hstep]
        have hzero1 : LMat q a b c d i (i + 1) = 0 := LMat_eq_zero_of_lt q a b c d (by omega)
        have hzero2 : LMat q a b c d i (i + 2) = 0 := LMat_eq_zero_of_lt q a b c d (by omega)
        have hd_shift :
            (∑ r ∈ Finset.range (i + 1),
              d' q a b c d (r + 1) * LMat q a b c d i (r + 1) * LInv q a b c d (r + 1) j)
              + d' q a b c d 0 * LMat q a b c d i 0 * LInv q a b c d 0 j =
            ∑ r ∈ Finset.range (i + 1),
              LMat q a b c d i r * (d' q a b c d r * LInv q a b c d r j) := by
          have h1 :
              ∑ r ∈ Finset.range (i + 1),
                d' q a b c d (r + 1) * LMat q a b c d i (r + 1) * LInv q a b c d (r + 1) j =
              ∑ r ∈ Finset.range i,
                d' q a b c d (r + 1) * LMat q a b c d i (r + 1) * LInv q a b c d (r + 1) j := by
            rw [Finset.sum_range_succ, hzero1, mul_zero, zero_mul, add_zero]
          rw [h1, Finset.sum_range_succ']
          congr 1
          · refine Finset.sum_congr rfl fun r _ => by ring
          · ring
        have hg_shift :
            (∑ r ∈ Finset.range (i + 1),
              b * d * q ^ (r + 1) * g q a b c d (r + 1) *
                LMat q a b c d i (r + 2) * LInv q a b c d (r + 1) j)
              + b * d * q ^ (0 : ℕ) * g q a b c d 0 * LMat q a b c d i 1 * LInv q a b c d 0 j =
            ∑ r ∈ Finset.range (i + 1), LMat q a b c d i r *
              (if r = 0 then 0 else
                b * d * q ^ (r - 1) * g q a b c d (r - 1) * LInv q a b c d (r - 1) j) := by
          cases i with
          | zero =>
              have hz1 : LMat q a b c d 0 1 = 0 := LMat_eq_zero_of_lt q a b c d (by omega)
              have hz2 : LMat q a b c d 0 2 = 0 := LMat_eq_zero_of_lt q a b c d (by omega)
              simp [hz1, hz2]
          | succ i' =>
              have h1 :
                  ∑ r ∈ Finset.range (i' + 2),
                    b * d * q ^ (r + 1) * g q a b c d (r + 1) *
                      LMat q a b c d (i' + 1) (r + 2) * LInv q a b c d (r + 1) j =
                  ∑ r ∈ Finset.range i',
                    b * d * q ^ (r + 1) * g q a b c d (r + 1) *
                      LMat q a b c d (i' + 1) (r + 2) * LInv q a b c d (r + 1) j := by
                rw [Finset.sum_range_succ, Finset.sum_range_succ,
                  LMat_eq_zero_of_lt q a b c d (by omega : i' + 1 < i' + 3),
                  LMat_eq_zero_of_lt q a b c d (by omega : i' + 1 < i' + 2)]
                simp
              rw [h1, Finset.sum_range_succ', Finset.sum_range_succ']
              simp only [↓reduceIte, mul_zero, add_zero, Nat.add_eq_zero_iff, one_ne_zero,
                and_false, Nat.add_sub_cancel]
              congr 1
              · refine Finset.sum_congr rfl fun r _ => by ring
              · ring
        have h0_exp : LMat q a b c d (i + 1) 0 * LInv q a b c d 0 j =
            d' q a b c d 0 * LMat q a b c d i 0 * LInv q a b c d 0 j
              - b * d * q ^ (0 : ℕ) * g q a b c d 0 * LMat q a b c d i 1 *
                LInv q a b c d 0 j := by
          simp only [LMat]
          ring
        rw [h0_exp]
        simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        linear_combination hd_shift - hg_shift
      rw [hsplit]
      cases j with
      | zero =>
          simp [LInv_shift_zero]
      | succ j' =>
          simp only [LInv_shift_succ]
          rw [LMat_mul_LInv q a b c d i j']
          simp

/-- Matrix identity `L^{(n)} (L⁻¹)^{(n)} = I` on every leading principal submatrix. -/
theorem LSub_mul_LInvSub (q a b c d : K) (n : ℕ) :
    LSub q a b c d n * LInvSub q a b c d n = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum :
      ∑ k : Fin (n + 1), LSub q a b c d n i k * LInvSub q a b c d n k j =
      ∑ k ∈ Finset.range (i.val + 1), LMat q a b c d i.val k * LInv q a b c d k j.val := by
    simp only [LSub, LInvSub, Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun k => LMat q a b c d i.val k * LInv q a b c d k j.val)]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hnot => ?_
    have hlt : i.val < k := by
      have : ¬ k < i.val + 1 := fun h => hnot (Finset.mem_range.mpr h)
      omega
    rw [LMat_eq_zero_of_lt q a b c d hlt, zero_mul]
  rw [hsum, LMat_mul_LInv]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp [hij, hne]

/-- Matrix identity `(L⁻¹)^{(n)} L^{(n)} = I` on every leading principal submatrix. -/
theorem LInvSub_mul_LSub (q a b c d : K) (n : ℕ) :
    LInvSub q a b c d n * LSub q a b c d n = 1 :=
  mul_eq_one_comm.mp (LSub_mul_LInvSub q a b c d n)

/-- Entrywise finite-sum identity `∑_{k=0}^i (L⁻¹)_{i,k} L_{k,j} = δ_{i,j}`. -/
theorem LInv_mul_LMat (q a b c d : K) (i j : ℕ) :
    ∑ k ∈ Finset.range (i + 1), LInv q a b c d i k * LMat q a b c d k j =
      if i = j then 1 else 0 := by
  let n := max i j
  have h := congr_fun (congr_fun (LInvSub_mul_LSub q a b c d n) ⟨i, by omega⟩) ⟨j, by omega⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  have hsum :
      ∑ k : Fin (n + 1),
        LInvSub q a b c d n ⟨i, by omega⟩ k * LSub q a b c d n k ⟨j, by omega⟩ =
      ∑ k ∈ Finset.range (i + 1), LInv q a b c d i k * LMat q a b c d k j := by
    simp only [LInvSub, LSub, Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun k => LInv q a b c d i k * LMat q a b c d k j)]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hnot => ?_
    have hlt : i < k := by
      have : ¬ k < i + 1 := fun h => hnot (Finset.mem_range.mpr h)
      omega
    rw [LInv_eq_zero_of_lt q a b c d hlt, zero_mul]
  rw [hsum] at h
  by_cases hij : i = j
  · subst hij
    simpa using h
  · have hne : (⟨i, by omega⟩ : Fin (n + 1)) ≠ ⟨j, by omega⟩ := fun heq =>
      hij (congr_arg Fin.val heq)
    simpa [hij, hne] using h

/-- Matrix identity `U^{(n)} (U⁻¹)^{(n)} = I` on every leading principal submatrix. -/
theorem USub_mul_UInvSub (q a b c d : K) (n : ℕ) :
    USub q a b c d n * UInvSub q a b c d n = 1 := by
  have hU : USub q a b c d n = (LSub q b a d c n).transpose := by
    ext i j; exact UMat_eq_LMat_swap q a b c d j.val i.val
  have hUI : UInvSub q a b c d n = (LInvSub q b a d c n).transpose := by
    ext i j; exact UInv_eq_LInv_swap q a b c d j.val i.val
  rw [hU, hUI, ← Matrix.transpose_mul, LInvSub_mul_LSub, Matrix.transpose_one]

/-- Matrix identity `(U⁻¹)^{(n)} U^{(n)} = I` on every leading principal submatrix. -/
theorem UInvSub_mul_USub (q a b c d : K) (n : ℕ) :
    UInvSub q a b c d n * USub q a b c d n = 1 :=
  mul_eq_one_comm.mp (USub_mul_UInvSub q a b c d n)

end ExplicitInverses

section MainTheoremProof

/-- Entrywise LDU factorization for any `L` obeying `IsASEPFunctional`. -/
theorem bimoment_ldu_entrywise {q a b c d : K} (hnd : NonDeg q a b c d)
    {L : Alg K →ₗ[K] K} (hL : IsASEPFunctional q a b c d L) (i j : ℕ) :
    L (genD K ^ i * genE K ^ j) =
      ∑ k ∈ Finset.range (min i j + 1),
        LMat q a b c d i k * DSeq q a b c d k * UMat q a b c d k j := by
  have heq : L = L_tilde q a b c d := isASEPFunctional_unique hnd hL (isASEPFunctional_L_tilde hnd)
  rw [heq]
  change (evalOp q a b c d (genD K ^ i * genE K ^ j) (Finsupp.single 0 1)) 0 = _
  simp only [map_mul, map_pow, evalOp_genD, evalOp_genE]
  exact ldu_bilinear_pairing q a b c d i j

/-- Leading principal submatrix LDU factorization `B^{(n)} = L^{(n)} D^{(n)} U^{(n)}`. -/
theorem bimoment_ldu_submatrix {q a b c d : K} (hnd : NonDeg q a b c d)
    {L : Alg K →ₗ[K] K} (hL : IsASEPFunctional q a b c d L) (n : ℕ) :
    BSub L n = LSub q a b c d n * DSub q a b c d n * USub q a b c d n := by
  ext i j
  rw [BSub, Matrix.of_apply, bimoment_ldu_entrywise hnd hL i.val j.val]
  rw [Matrix.mul_apply]
  have hLD : ∀ k : Fin (n + 1),
      (LSub q a b c d n * DSub q a b c d n) i k =
        LMat q a b c d i.val k.val * DSeq q a b c d k.val := by
    intro k
    rw [DSub, Matrix.mul_diagonal]
    rfl
  simp_rw [hLD]
  change ∑ k ∈ Finset.range (min i.val j.val + 1),
      LMat q a b c d i.val k * DSeq q a b c d k * UMat q a b c d k j.val =
    ∑ k : Fin (n + 1), LMat q a b c d i.val k.val * DSeq q a b c d k.val *
      UMat q a b c d k.val j.val
  rw [Fin.sum_univ_eq_sum_range (fun k =>
    LMat q a b c d i.val k * DSeq q a b c d k * UMat q a b c d k j.val)]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hnot => ?_
  have hgt : min i.val j.val < k := by
    have : ¬ k < min i.val j.val + 1 := fun h => hnot (Finset.mem_range.mpr h)
    omega
  rcases lt_or_ge i.val k with hik | hki
  · rw [LMat_eq_zero_of_lt q a b c d hik, zero_mul, zero_mul]
  · have hjk : j.val < k := by omega
    rw [UMat_eq_zero_of_lt q a b c d hjk, mul_zero]

/-- Express `D_i = ∏_{j=0}^{i-1} g_j` as the Askey-Wilson `q`-Pochhammer ratio. -/
theorem DSeq_eq_qpoch {q a b c d : K} (hnd : NonDeg q a b c d) (i : ℕ) :
    DSeq q a b c d i =
      (qpoch (P a b c d / q) q i * qpoch q q i * qpoch (a * b) q i *
        qpoch (b * c) q i * qpoch (a * d) q i * qpoch (c * d) q i) /
      (qpoch (P a b c d / q) (q ^ 2) i * qpoch (P a b c d) (q ^ 2) i *
        qpoch (P a b c d) (q ^ 2) i * qpoch (P a b c d * q) (q ^ 2) i) := by
  have hq : q ≠ 0 := hnd.q_ne_zero
  unfold DSeq qpoch
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  unfold g gInt
  dsimp only
  have h1 : P a b c d * q ^ ((j : ℤ) - 1) = P a b c d / q * q ^ j := by
    rw [zpow_sub₀ hq, zpow_natCast, zpow_one]; ring
  have h2 : q ^ ((j : ℤ) + 1) = q * q ^ j := by
    rw [zpow_add₀ hq, zpow_natCast, zpow_one]; ring
  have h3 : q ^ (j : ℤ) = q ^ j := zpow_natCast q j
  have h4 : P a b c d * q ^ (2 * (j : ℤ) - 1) = P a b c d / q * (q ^ 2) ^ j := by
    rw [zpow_sub₀ hq, zpow_mul, zpow_ofNat, zpow_natCast, zpow_one]; ring
  have h5 : P a b c d * q ^ (2 * (j : ℤ)) = P a b c d * (q ^ 2) ^ j := by
    rw [zpow_mul, zpow_ofNat, zpow_natCast]
  have h6 : P a b c d * q ^ (2 * (j : ℤ) + 1) = P a b c d * q * (q ^ 2) ^ j := by
    rw [zpow_add₀ hq, zpow_mul, zpow_ofNat, zpow_natCast, zpow_one]; ring
  rw [h1, h2, h3, h4, h5, h6]
  ring

/-- Determinant of `B^{(n)}` equals `∏_{k=0}^n D_k` and the Askey-Wilson `q`-Pochhammer
product (Theorem 1(iii)). -/
theorem bimoment_det_formula {q a b c d : K} (hnd : NonDeg q a b c d)
    {L : Alg K →ₗ[K] K} (hL : IsASEPFunctional q a b c d L) (n : ℕ) :
    (BSub L n).det = ∏ k ∈ Finset.range (n + 1), DSeq q a b c d k ∧
    (BSub L n).det =
      ∏ i ∈ Finset.Icc 1 n,
        (qpoch (P a b c d / q) q i * qpoch q q i * qpoch (a * b) q i *
          qpoch (b * c) q i * qpoch (a * d) q i * qpoch (c * d) q i) /
        (qpoch (P a b c d / q) (q ^ 2) i * qpoch (P a b c d) (q ^ 2) i *
          qpoch (P a b c d) (q ^ 2) i * qpoch (P a b c d * q) (q ^ 2) i) := by
  have hdet : (BSub L n).det = ∏ k ∈ Finset.range (n + 1), DSeq q a b c d k := by
    rw [bimoment_ldu_submatrix hnd hL n, Matrix.det_mul, Matrix.det_mul,
      LSub_det, USub_det, DSub_det, one_mul, mul_one]
  refine ⟨hdet, ?_⟩
  rw [hdet]
  have hrange : ∏ k ∈ Finset.range (n + 1), DSeq q a b c d k =
      ∏ i ∈ Finset.Icc 1 n, DSeq q a b c d i := by
    rw [Finset.prod_range_succ', DSeq_zero, mul_one]
    have himg : Finset.Icc 1 n = (Finset.range n).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨m - 1, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩
        omega
    rw [himg, Finset.prod_map]
    rfl
  rw [hrange]
  exact Finset.prod_congr rfl fun i _ => DSeq_eq_qpoch hnd i

/-- **Theorem 1** (Unconditional Resolution of Brak-Moore Conjecture 1):
Under `NonDeg q a b c d` over an arbitrary field `K`:
- (i) Existence, uniqueness, and rational operator realization `L w = (evalOp w e_0) 0`;
- (ii) Unconditional LDU decomposition `B = L D U`, both entrywise and on every leading
  principal submatrix `B^{(n)} = L^{(n)} D^{(n)} U^{(n)}`;
- (iii) Askey-Wilson `q`-Pochhammer determinant formula for `det B^{(n)}`. -/
theorem brak_moore_conjecture_one
    {K : Type*} [Field K] {q a b c d : K} (hnd : NonDeg q a b c d) :
    (∃! L : Alg K →ₗ[K] K, IsASEPFunctional q a b c d L) ∧
    (∀ L : Alg K →ₗ[K] K, IsASEPFunctional q a b c d L →
      ∀ w : Alg K, L w = (evalOp q a b c d w (Finsupp.single 0 1)) 0) ∧
    (∀ L : Alg K →ₗ[K] K, IsASEPFunctional q a b c d L →
      (∀ i j : ℕ,
        L (genD K ^ i * genE K ^ j) =
          ∑ k ∈ Finset.range (min i j + 1),
            LMat q a b c d i k * DSeq q a b c d k * UMat q a b c d k j) ∧
      (∀ n : ℕ,
        BSub L n = LSub q a b c d n * DSub q a b c d n * USub q a b c d n)) ∧
    (∀ L : Alg K →ₗ[K] K, IsASEPFunctional q a b c d L →
      ∀ n : ℕ,
        (BSub L n).det = ∏ k ∈ Finset.range (n + 1), DSeq q a b c d k ∧
        (BSub L n).det =
          ∏ i ∈ Finset.Icc 1 n,
            (qpoch (P a b c d / q) q i * qpoch q q i * qpoch (a * b) q i *
              qpoch (b * c) q i * qpoch (a * d) q i * qpoch (c * d) q i) /
            (qpoch (P a b c d / q) (q ^ 2) i * qpoch (P a b c d) (q ^ 2) i *
              qpoch (P a b c d) (q ^ 2) i * qpoch (P a b c d * q) (q ^ 2) i)) := by
  refine ⟨existsUnique_isASEPFunctional hnd, ?_, ?_, ?_⟩
  · intro L hL w
    have heq := isASEPFunctional_unique hnd hL (isASEPFunctional_L_tilde hnd)
    rw [heq]
    rfl
  · intro L hL
    exact ⟨bimoment_ldu_entrywise hnd hL, bimoment_ldu_submatrix hnd hL⟩
  · intro L hL n
    exact bimoment_det_formula hnd hL n

/-- Uniqueness of the unit-triangular LDU decomposition whenever `g_k ≠ 0` for all `k`
(Theorem 1(ii), uniqueness clause). -/
theorem ldu_unique {q a b c d : K} (hnd : NonDeg q a b c d)
    (hg : ∀ k : ℕ, g q a b c d k ≠ 0)
    {L : Alg K →ₗ[K] K} (hL : IsASEPFunctional q a b c d L)
    (L' U' : ℕ → ℕ → K) (D' : ℕ → K)
    (hL'_lt : ∀ i j, i < j → L' i j = 0) (hL'_diag : ∀ i, L' i i = 1)
    (hU'_lt : ∀ i j, j < i → U' i j = 0) (hU'_diag : ∀ j, U' j j = 1)
    (hfac : ∀ i j : ℕ, L (genD K ^ i * genE K ^ j) =
      ∑ k ∈ Finset.range (min i j + 1), L' i k * D' k * U' k j) :
    L' = LMat q a b c d ∧ D' = DSeq q a b c d ∧ U' = UMat q a b c d := by
  have hD_ne : ∀ m : ℕ, DSeq q a b c d m ≠ 0 := by
    intro m
    induction m with
    | zero => simp [DSeq_zero]
    | succ m ih =>
        rw [DSeq_succ]
        exact mul_ne_zero ih (hg m)
  have hmatch : ∀ i j : ℕ,
      ∑ k ∈ Finset.range (min i j + 1), L' i k * D' k * U' k j =
      ∑ k ∈ Finset.range (min i j + 1),
        LMat q a b c d i k * DSeq q a b c d k * UMat q a b c d k j := by
    intro i j
    rw [← hfac i j, bimoment_ldu_entrywise hnd hL i j]
  have hind : ∀ m : ℕ,
      D' m = DSeq q a b c d m ∧
      (∀ i : ℕ, L' i m = LMat q a b c d i m) ∧
      (∀ j : ℕ, U' m j = UMat q a b c d m j) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
        have hprev : ∀ i j : ℕ,
            ∑ k ∈ Finset.range m, L' i k * D' k * U' k j =
            ∑ k ∈ Finset.range m,
              LMat q a b c d i k * DSeq q a b c d k * UMat q a b c d k j := by
          intro i j
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkm : k < m := Finset.mem_range.mp hk
          obtain ⟨hDk, hLk, hUk⟩ := ih k hkm
          rw [hDk, hLk i, hUk j]
        have hDm : D' m = DSeq q a b c d m := by
          have hm := hmatch m m
          simp only [min_self, Finset.sum_range_succ, hprev m m,
            hL'_diag m, hU'_diag m, LMat_diag, UMat_diag, one_mul, mul_one] at hm
          exact add_left_cancel hm
        have hLm : ∀ i : ℕ, L' i m = LMat q a b c d i m := by
          intro i
          rcases lt_or_ge i m with him | hmi
          · rw [hL'_lt i m him, LMat_eq_zero_of_lt q a b c d him]
          · have hm := hmatch i m
            have hmin : min i m = m := min_eq_right hmi
            rw [hmin, Finset.sum_range_succ, Finset.sum_range_succ, hprev i m, hDm,
              hU'_diag m, UMat_diag, mul_one, mul_one] at hm
            exact mul_right_cancel₀ (hD_ne m) (add_left_cancel hm)
        have hUm : ∀ j : ℕ, U' m j = UMat q a b c d m j := by
          intro j
          rcases lt_or_ge j m with hjm | hmj
          · rw [hU'_lt m j hjm, UMat_eq_zero_of_lt q a b c d hjm]
          · have hm := hmatch m j
            have hmin : min m j = m := min_eq_left hmj
            rw [hmin, Finset.sum_range_succ, Finset.sum_range_succ, hprev m j, hDm,
              hL'_diag m, LMat_diag, one_mul] at hm
            exact mul_left_cancel₀ (hD_ne m) (add_left_cancel hm)
        exact ⟨hDm, hLm, hUm⟩
  refine ⟨?_, ?_, ?_⟩
  · ext i j; exact (hind j).2.1 i
  · ext m; exact (hind m).1
  · ext i j; exact (hind i).2.2 j

/-- **Corollary 1(a)** (Unconditional invertibility and explicit inverses of `L^{(n)}, U^{(n)}`
together with `D_n` and `det B^{(n)}` under `NonDeg` alone). -/
theorem unlocked_cor1_a {q a b c d : K} (hnd : NonDeg q a b c d) (n : ℕ) :
    IsUnit (LSub q a b c d n) ∧ IsUnit (USub q a b c d n) ∧
    LSub q a b c d n * LInvSub q a b c d n = 1 ∧
    LInvSub q a b c d n * LSub q a b c d n = 1 ∧
    USub q a b c d n * UInvSub q a b c d n = 1 ∧
    UInvSub q a b c d n * USub q a b c d n = 1 := by
  have _ := hnd
  refine ⟨?_, ?_, LSub_mul_LInvSub q a b c d n, LInvSub_mul_LSub q a b c d n,
    USub_mul_UInvSub q a b c d n, UInvSub_mul_USub q a b c d n⟩
  · rw [Matrix.isUnit_iff_isUnit_det, LSub_det]; exact isUnit_one
  · rw [Matrix.isUnit_iff_isUnit_det, USub_det]; exact isUnit_one

end MainTheoremProof

section Eq326Correction

/-- The `(n, m)` entry of `L⁻¹ B`, computed as the finite sum
`∑_{k=0}^n (L⁻¹)_{n,k} B_{k,m}`. -/
noncomputable def LBEntry (q a b c d : K) (L : Alg K →ₗ[K] K) (n m : ℕ) : K :=
  ∑ k ∈ Finset.range (n + 1), LInv q a b c d n k * L (genD K ^ k * genE K ^ m)

/-- Under `B = L D U`, `(L⁻¹ B)_{n,m} = D_n U_{n,m}` identically. -/
theorem LBEntry_eq_D_mul_U {q a b c d : K} (hnd : NonDeg q a b c d)
    {L : Alg K →ₗ[K] K} (hL : IsASEPFunctional q a b c d L) (n m : ℕ) :
    LBEntry q a b c d L n m = DSeq q a b c d n * UMat q a b c d n m := by
  unfold LBEntry
  have h1 : ∀ k ∈ Finset.range (n + 1),
      LInv q a b c d n k * L (genD K ^ k * genE K ^ m) =
      ∑ r ∈ Finset.range (n + 1),
        LInv q a b c d n k * LMat q a b c d k r * (DSeq q a b c d r * UMat q a b c d r m) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [bimoment_ldu_entrywise hnd hL k m, Finset.mul_sum]
    have hsub :
        ∑ r ∈ Finset.range (min k m + 1),
          LInv q a b c d n k * (LMat q a b c d k r * DSeq q a b c d r * UMat q a b c d r m) =
        ∑ r ∈ Finset.range (n + 1),
          LInv q a b c d n k * (LMat q a b c d k r * DSeq q a b c d r * UMat q a b c d r m) := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hnot => ?_
      have hgt : min k m < r := by
        have : ¬ r < min k m + 1 := fun h => hnot (Finset.mem_range.mpr h)
        omega
      rcases lt_or_ge k r with hkr | hrk
      · rw [LMat_eq_zero_of_lt q a b c d hkr, zero_mul, zero_mul, mul_zero]
      · have hmr : m < r := by omega
        rw [UMat_eq_zero_of_lt q a b c d hmr, mul_zero, mul_zero]
    rw [hsub]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ r ∈ Finset.range (n + 1),
      ∑ k ∈ Finset.range (n + 1),
        LInv q a b c d n k * LMat q a b c d k r * (DSeq q a b c d r * UMat q a b c d r m) =
      (if n = r then 1 else 0) * (DSeq q a b c d r * UMat q a b c d r m) := by
    intro r _
    rw [← Finset.sum_mul, LInv_mul_LMat]
  rw [Finset.sum_congr rfl h2]
  rw [Finset.sum_eq_single n]
  · simp
  · intro r _ hrn
    have : n ≠ r := fun h => hrn h.symm
    simp [this]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- Exact corrected recursion for `(L⁻¹ B)_{n,m}` at `n = r + 2` (Remark 4.2, Eq. (4.7) of
paper, correcting the spurious factor `g_m` in printed Eq. (3.26) of Brak-Moore 2019). -/
theorem eq326_corrected_recursion {q a b c d : K}
    {L : Alg K →ₗ[K] K} (hL : IsASEPFunctional q a b c d L) (r m : ℕ) :
    LBEntry q a b c d L (r + 2) m =
      (if m = 0 then 0 else (1 - q ^ m) * LBEntry q a b c d L (r + 1) (m - 1))
        + ((b + d) * q ^ m - d' q a b c d (r + 1)) * LBEntry q a b c d L (r + 1) m
        - b * d * q ^ m * LBEntry q a b c d L (r + 1) (m + 1)
        + b * d * q ^ r * g q a b c d r * LBEntry q a b c d L r m := by
  have hhom := hL.toHom
  have hstep1 :
      LBEntry q a b c d L (r + 2) m =
      (∑ k ∈ Finset.range (r + 2),
          LInv q a b c d (r + 1) k * L (genD K ^ (k + 1) * genE K ^ m))
        - d' q a b c d (r + 1) * LBEntry q a b c d L (r + 1) m
        + b * d * q ^ r * g q a b c d r * LBEntry q a b c d L r m := by
    unfold LBEntry
    rw [Finset.sum_range_succ' (fun k => LInv q a b c d (r + 2) k * L (genD K ^ k * genE K ^ m))]
    simp only [LInv, sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.mul_sum]
    have hzero1 : LInv q a b c d (r + 1) (r + 2) = 0 := LInv_eq_zero_of_lt q a b c d (by omega)
    have hzero2 : LInv q a b c d r (r + 1) = 0 := LInv_eq_zero_of_lt q a b c d (by omega)
    have hzero3 : LInv q a b c d r (r + 2) = 0 := LInv_eq_zero_of_lt q a b c d (by omega)
    have hS1 :
        ∑ k ∈ Finset.range (r + 2),
          d' q a b c d (r + 1) * LInv q a b c d (r + 1) (k + 1) *
            L (genD K ^ (k + 1) * genE K ^ m) +
          d' q a b c d (r + 1) * LInv q a b c d (r + 1) 0 * L (genD K ^ 0 * genE K ^ m) =
        ∑ k ∈ Finset.range (r + 2),
          d' q a b c d (r + 1) * (LInv q a b c d (r + 1) k * L (genD K ^ k * genE K ^ m)) := by
      rw [Finset.sum_range_succ, hzero1, mul_zero, zero_mul, add_zero]
      symm
      rw [Finset.sum_range_succ']
      congr 1
      · refine Finset.sum_congr rfl fun k _ => by ring
      · ring
    have hS2 :
        ∑ k ∈ Finset.range (r + 2),
          b * d * q ^ r * g q a b c d r * LInv q a b c d r (k + 1) *
            L (genD K ^ (k + 1) * genE K ^ m) +
          b * d * q ^ r * g q a b c d r * LInv q a b c d r 0 *
            L (genD K ^ 0 * genE K ^ m) =
        ∑ k ∈ Finset.range (r + 1),
          b * d * q ^ r * g q a b c d r * (LInv q a b c d r k * L (genD K ^ k * genE K ^ m)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hzero3, hzero2]
      simp only [mul_zero, zero_mul, add_zero]
      symm
      rw [Finset.sum_range_succ']
      congr 1
      · refine Finset.sum_congr rfl fun k _ => by ring
      · ring
    linear_combination -hS1 + hS2
  rw [hstep1]
  cases m with
  | zero =>
      simp only [↓reduceIte, zero_add]
      have hB : ∀ k : ℕ, L (genD K ^ (k + 1) * genE K ^ 0) =
          (b + d) * L (genD K ^ k * genE K ^ 0) - b * d * L (genD K ^ k * genE K ^ 1) := by
        intro k
        have hr := hhom.right_bdry_eq (genD K ^ k)
        simpa [pow_succ, pow_zero, pow_one, mul_one] using hr
      simp_rw [hB, mul_sub, Finset.sum_sub_distrib]
      have hsum1 : ∑ k ∈ Finset.range (r + 2),
          LInv q a b c d (r + 1) k * ((b + d) * L (genD K ^ k * genE K ^ 0)) =
          (b + d) * LBEntry q a b c d L (r + 1) 0 := by
        unfold LBEntry; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      have hsum2 : ∑ k ∈ Finset.range (r + 2),
          LInv q a b c d (r + 1) k * (b * d * L (genD K ^ k * genE K ^ 1)) =
          b * d * LBEntry q a b c d L (r + 1) 1 := by
        unfold LBEntry; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsum1, hsum2, pow_zero]
      ring
  | succ m' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hB : ∀ k : ℕ, L (genD K ^ (k + 1) * genE K ^ (m' + 1)) =
          (1 - q ^ (m' + 1)) * L (genD K ^ k * genE K ^ m')
            + (b + d) * q ^ (m' + 1) * L (genD K ^ k * genE K ^ (m' + 1))
            - b * d * q ^ (m' + 1) * L (genD K ^ k * genE K ^ (m' + 2)) :=
        fun k => hhom.bimoment_rec_right k m'
      simp_rw [hB, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hsum1 : ∑ k ∈ Finset.range (r + 2),
          LInv q a b c d (r + 1) k * ((1 - q ^ (m' + 1)) * L (genD K ^ k * genE K ^ m')) =
          (1 - q ^ (m' + 1)) * LBEntry q a b c d L (r + 1) m' := by
        unfold LBEntry; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      have hsum2 : ∑ k ∈ Finset.range (r + 2),
          LInv q a b c d (r + 1) k *
            ((b + d) * q ^ (m' + 1) * L (genD K ^ k * genE K ^ (m' + 1))) =
          (b + d) * q ^ (m' + 1) * LBEntry q a b c d L (r + 1) (m' + 1) := by
        unfold LBEntry; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      have hsum3 : ∑ k ∈ Finset.range (r + 2),
          LInv q a b c d (r + 1) k *
            (b * d * q ^ (m' + 1) * L (genD K ^ k * genE K ^ (m' + 2))) =
          b * d * q ^ (m' + 1) * LBEntry q a b c d L (r + 1) (m' + 2) := by
        unfold LBEntry; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsum1, hsum2, hsum3]
      ring

/-- Right-hand side of printed Eq. (3.26) in Brak-Moore (2019), containing the spurious
factor `g_m` on the third term. -/
noncomputable def eq326PrintedRHS (q a b c d : K) (L : Alg K →ₗ[K] K) (r m : ℕ) : K :=
  (if m = 0 then 0 else (1 - q ^ m) * LBEntry q a b c d L (r + 1) (m - 1))
    + ((b + d) * q ^ m - d' q a b c d (r + 1)) * LBEntry q a b c d L (r + 1) m
    - b * d * q ^ m * g q a b c d m * LBEntry q a b c d L (r + 1) (m + 1)
    + b * d * q ^ r * g q a b c d r * LBEntry q a b c d L r m

/-- Exact Remark 4.2 discrepancy formula: at `n = m + 2`, printed Eq. (3.26) deviates
from `(L⁻¹ B)_{m+2,m}` by `-bd * q^m * (1 - g_m) * D_{m+1}`. -/
theorem eq326_printed_discrepancy {q a b c d : K} (hnd : NonDeg q a b c d)
    {L : Alg K →ₗ[K] K} (hL : IsASEPFunctional q a b c d L) (m : ℕ) :
    LBEntry q a b c d L (m + 2) m - eq326PrintedRHS q a b c d L m m =
      -b * d * q ^ m * (1 - g q a b c d m) * DSeq q a b c d (m + 1) := by
  unfold eq326PrintedRHS
  have h0 : LBEntry q a b c d L (m + 2) m = 0 := by
    rw [LBEntry_eq_D_mul_U hnd hL, UMat_eq_zero_of_lt q a b c d (by omega), mul_zero]
  have h1 : (if m = 0 then (0 : K) else (1 - q ^ m) * LBEntry q a b c d L (m + 1) (m - 1)) = 0 := by
    split_ifs with hm
    · rfl
    · rw [LBEntry_eq_D_mul_U hnd hL, UMat_eq_zero_of_lt q a b c d (by omega), mul_zero, mul_zero]
  have h2 : LBEntry q a b c d L (m + 1) m = 0 := by
    rw [LBEntry_eq_D_mul_U hnd hL, UMat_eq_zero_of_lt q a b c d (by omega), mul_zero]
  have h3 : LBEntry q a b c d L (m + 1) (m + 1) = DSeq q a b c d (m + 1) := by
    rw [LBEntry_eq_D_mul_U hnd hL, UMat_diag, mul_one]
  have h4 : LBEntry q a b c d L m m = DSeq q a b c d m := by
    rw [LBEntry_eq_D_mul_U hnd hL, UMat_diag, mul_one]
  rw [h0, h1, h2, h3, h4, DSeq_succ]
  ring

end Eq326Correction

end BrakMooreASEP
