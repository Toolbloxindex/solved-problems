module

public import PPT2Dim10.Separable
public import PPT2Dim10.Schur
public import PPT2Dim10.SeedChecks
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

namespace QCh
open Matrix Finset
open scoped Kronecker
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

theorem constants : (0 : ℝ) < nu ∧ (0 : ℝ) < kap ∧ (0 : ℝ) < eta ∧ (0 : ℝ) < radius := by
  exact_mod_cast of_decide_eq_true posConstants

theorem B_unit : IsUnit (m10 B) := by
  have ht := triB
  simp only [every_iff, triTest] at ht
  have h : (m10 B).IsUpperTriangular := by
    intro i j h
    have e := ht i i.isLt j j.isLt
    have h' : j.val < i.val := h
    simp [h'] at e
    simp [m10, e]
  rw [isUnit_iff_isUnit_det, det_of_isUpperTriangular h, isUnit_iff_ne_zero]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have e := ht i i.isLt i i.isLt
  simp at e
  exact ne_of_gt (by rw [m10, mat_apply]; exact_mod_cast e)

theorem lipt : IPT (big L) := by
  have ht := partialTests
  simp only [check4, every_iff, ptTest, Bool.and_eq_true, beq_iff_eq] at ht
  constructor <;> intro i j a b
  · exact congrArg Int.cast (ht i i.isLt j j.isLt a a.isLt b b.isLt).1
  · exact congrArg Int.cast (ht i i.isLt j j.isLt a a.isLt b b.isLt).2

lemma strict_dom (A : Big ℝ) (ha : Aᵀ = A) (r : ℝ)
    (h : ∀ i j, 100 * |(A - r • (1 : Big ℝ)) i j| < r) : A.PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos (by simpa [IsHermitian] using ha)
  intro x hx
  let E := A - r • (1 : Big ℝ)
  obtain ⟨p, _, hm'⟩ := Finset.exists_max_image (univ : Finset (Cell × Cell))
    (fun p => |E p.1 p.2|) univ_nonempty
  let m := |E p.1 p.2|
  have hm : 100*m < r := h p.1 p.2
  have hle (i j : Cell) : |E i j| ≤ m := hm' (i,j) (Finset.mem_univ (i,j))
  have hn := (abs_nonneg _).trans (hle (0,0) (0,0))
  have hsx : 0 < x ⬝ᵥ x := by simpa using dotProduct_star_self_pos_iff.mpr hx
  have hq : -(x ⬝ᵥ E *ᵥ x) ≤ m * (∑ i, |x i|)^2 := by
    simp only [dotProduct, mulVec, ← sum_neg_distrib, sq, sum_mul, mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    apply le_trans (neg_le_abs _)
    simp only [abs_mul]
    convert mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hle i j) (abs_nonneg (x j)))
      (abs_nonneg (x i)) using 1
    ring
  have he : (∑ i, |x i|)^2 ≤ 100 * (x ⬝ᵥ x) := by
    have e := sum_mul_sq_le_sq_mul_sq univ (fun _ : Cell => (1:ℝ)) (fun i => |x i|)
    norm_num [Cell, D, dotProduct, sq_abs, sq] at e ⊢
    exact e
  have heq : A = E + r • (1 : Big ℝ) := (sub_add_cancel _ _).symm
  rw [star_trivial, heq, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  linarith only [hq, mul_le_mul_of_nonneg_left he hn, mul_lt_mul_of_pos_right hm hsx]

def kg : Matrix (Fin 15) Cell ℝ :=
  Matrix.of fun k u => (baseK k (10*u.1.val + u.2.val) : ℝ)

lemma gram_eq : big (toFour H) = kgᵀ * kg := by
  have e := hCheck
  simp only [every_iff, beq_iff_eq] at e
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [big_apply, toFour, e i i.isLt a a.isLt _ (by omega)]
  simp [gramZ, total_cast, Matrix.mul_apply, kg]

def scaleD : Big ℝ := diagonal fun u => (↑T : ℝ)^(wt u.1 u.2).toNat
def e3 : Mat ℝ := diagonal (fun i => if i = 3 then 1 else 0)

lemma split_seed :
    big L = (nu : ℝ) • big seed + (m10 defect ⊗ₖ e3) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [L, m10, e3, Matrix.diagonal_apply, show ∀ u : D, u.val = 3 ↔ u = 3 from
    fun u => Fin.val_inj (a := u) (b := 3)]
  split_ifs <;> simp_all

lemma seedPD : (big seed).PosDef := by
  have hr := constants.2.2.2
  have hn := constants.1
  have ht : (0:ℝ) < T := by exact_mod_cast (show (0:ℤ) < T by decide +kernel)
  have hd : (scaleD).PosDef := PosDef.diagonal (fun _ => by positivity)
  have he : e3.PosSemidef := PosSemidef.diagonal (fun _ => by split <;> norm_num)
  have hp := (checked_psd defectPSD).kronecker he
  have hs : (big seed)ᵀ = big seed := by
    have ht' := lipt.symm
    rw [split_seed, transpose_add, transpose_smul,
      show (m10 defect ⊗ₖ e3)ᵀ = m10 defect ⊗ₖ e3 from (by simpa using hp.isHermitian.eq)] at ht'
    exact smul_right_injective _ hn.ne' (add_right_cancel ht')
  have e : big diff = scaleD * big seed * scaleD - ((T:ℝ)^9) • (kgᵀ * kg) := by
    rw [← gram_eq]
    ext ⟨i,a⟩ ⟨j,b⟩
    simp [diff, scaleD, diagonal_mul, mul_diagonal]
  have symd : (big diff)ᵀ = big diff := by
    rw [e]
    simp [hs, show scaleDᵀ = scaleD by simp [scaleD], mul_assoc]
  have hdif : (big diff).PosDef := by
    refine strict_dom _ symd (radius : ℝ) ?_
    rintro ⟨i,a⟩ ⟨j,b⟩
    have ht' := dominance
    simp only [check4, every_iff, domTest, Bool.and_eq_true, beq_iff_eq] at ht'
    specialize ht' i i.isLt j j.isLt a a.isLt b b.isLt
    by_cases h : i = j ∧ a = b
    · obtain ⟨rfl,rfl⟩ := h
      simp at ht'
      simp [ht', hr]
    · have h' : ¬(i.val = j.val ∧ a.val = b.val) := fun e => h ⟨Fin.ext e.1, Fin.ext e.2⟩
      simp [h'] at ht'
      simp [h]
      exact_mod_cast ht'
  have hg : (kgᵀ * kg).PosSemidef := by simpa using posSemidef_conjTranspose_mul_self kg
  have hsum := hdif.add_posSemidef (hg.smul (pow_pos ht 9).le)
  rw [e, sub_add_cancel] at hsum
  apply (Matrix.IsUnit.posDef_star_right_conjugate_iff hd.isUnit).mp
  rwa [show star scaleD = scaleD from hd.isHermitian.eq]

theorem lpd : (big L).PosDef := by
  rw [split_seed]
  have he : e3.PosSemidef := PosSemidef.diagonal (fun _ => by split <;> norm_num)
  exact (seedPD.smul constants.1).add_posSemidef ((checked_psd defectPSD).kronecker he)

end
end QCh
