module

public import PPT2Dim10.Witness

@[expose] public section

namespace QCh
open Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder
noncomputable section
set_option maxHeartbeats 1400000

def cx {n : Type} [ft : Fintype n] [deq : DecidableEq n] : Matrix n n ℝ →+* Matrix n n ℂ :=
  Complex.ofRealHom.mapMatrix

@[simp] lemma cx_apply {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (i j : n) :
    cx A i j = (A i j : ℂ) := rfl

lemma cx_trace {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    trace (cx A) = Complex.ofReal (trace A) := by
  simp [trace]

lemma cx_smul {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (c : ℝ) :
    cx (c • A) = c • cx A := by
  ext i j
  simp [Complex.real_smul]

lemma cx_tensor (A B : Mat ℝ) : cx (A ⊗ₖ B) = cx A ⊗ₖ cx B := by
  ext i j
  simp

lemma cx_pos {A : Big ℝ} (ha : A.PosDef) : (cx A).PosDef := by
  have hp : (cx A).PosSemidef := by
    obtain ⟨B,h⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.posSemidef.nonneg
    have e : cx (star B) = (cx B)ᴴ := by
      ext i j
      simp [star_eq_conjTranspose]
    rw [h, map_mul, e]
    exact posSemidef_conjTranspose_mul_self _
  exact hp.posDef_iff_isUnit.mpr (ha.isUnit.map cx)

lemma IPT.cx {C : Big ℝ} (h : IPT C) : IPT (QCh.cx C) :=
  ⟨fun i j a b => congrArg Complex.ofReal (h.fst i j a b),
    fun i j a b => congrArg Complex.ofReal (h.snd i j a b)⟩

lemma Sep.cx {C : Big ℝ} (h : Sep C) : Sep (QCh.cx C) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | add _ _ h g => rw [map_add]; exact .add h g
  | scale h _ ih => rw [cx_smul]; exact .scale h ih
  | pure u v =>
    convert Sep.pure (fun i => (u i : ℂ)) (fun i => (v i : ℂ)) using 1
    ext i j
    simp [atom, proj, vecMulVec_apply]

def PhiC : Chan ℂ := act (cx (choi Phi))
def WC := cx W

private lemma act_cx_extends (P : Chan ℝ) (X : Mat ℝ) :
    act (cx (choi P)) (cx X) = cx (P X) := by
  ext i j
  conv_rhs => rw [← act_choi P]
  simp [act_apply]

theorem phiC_extends (X : Mat ℝ) : PhiC (cx X) = cx (Phi X) :=
  act_cx_extends Phi X

theorem choi_phiC : choi PhiC = cx (choi Phi) := choi_act _

lemma cx_contract (A B : Big ℝ) : contract (cx A) (cx B) = cx (contract A B) := by
  ext i j
  simp [contract]

theorem choi_twoC : choi (twice PhiC) = cx (choi (twice Phi)) := by
  rw [twice, twice, choi_comp, choi_comp, choi_phiC, cx_contract]

theorem choi_threeC : choi (thrice PhiC) = cx (choi (thrice Phi)) := by
  rw [thrice, thrice, choi_comp, choi_comp, choi_phiC, choi_twoC, cx_contract]

theorem phiC_pd : (choi PhiC).PosDef := by rw [choi_phiC]; exact cx_pos phi_pd
theorem phiC_ipt : IPT (choi PhiC) := by rw [choi_phiC]; exact phi_ipt.cx

theorem trace_phiC (X : Mat ℂ) : trace (PhiC X) = trace X := by
  have h (i j : D) : trace (PhiC (Matrix.single i j 1)) = trace (Matrix.single i j (1:ℂ)) := by
    have e : Matrix.single i j (1:ℂ) = cx (Matrix.single i j (1:ℝ)) := by
      ext a b
      simp [Matrix.single_apply]
      split <;> simp
    rw [e, phiC_extends, cx_trace, cx_trace, trace_phi]
  have e : ∑ i, ∑ j, X i j • Matrix.single i j (1:ℂ) = X := by
    ext a b
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  rw [← e]
  simp only [map_sum, map_smul, trace_sum, trace_smul, h]

def pairing (C : Big ℂ) (X Y : Mat ℂ) := trace (C * (X ⊗ₖ Y))
lemma pairing_sum (C : Big ℂ) (X Y : Mat ℂ) :
    pairing C X Y = ∑ i, ∑ j, ∑ a, ∑ b, C (i,a) (j,b) * (X j i * Y b a) := by
  simp only [pairing, trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply]
  exact sum_congr rfl fun _ _ => sum_comm

lemma pairing_fst {C : Big ℂ} (h : IPT C) (X Y : Mat ℂ) :
    pairing C Xᵀ Y = pairing C X Y := by
  rw [pairing_sum, pairing_sum, sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [h.fst, transpose_apply]

lemma pairing_snd {C : Big ℂ} (h : IPT C) (X Y : Mat ℂ) :
    pairing C X Yᵀ = pairing C X Y := by
  rw [pairing_sum, pairing_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [h.snd, transpose_apply]

def realProj (x : D → ℂ) : Mat ℝ :=
  proj (fun i => (x i).re) + proj (fun i => (x i).im)

lemma split_proj (x : D → ℂ) :
    proj x + (proj x)ᵀ = (2:ℂ) • cx (realProj x) := by
  ext i j
  apply Complex.ext <;> simp [realProj, proj, vecMulVec_apply] <;> ring

lemma pair_real {C : Big ℝ} (h : IPT C) (x y : D → ℂ) :
    trace (cx C * atom x y) = Complex.ofReal (trace (C * (realProj x ⊗ₖ realProj y))) := by
  let X := proj x
  let Y := proj y
  have e : pairing (cx C) (X + Xᵀ) (Y + Yᵀ) = 4 * pairing (cx C) X Y := by
    have hl (A B D' : Mat ℂ) : pairing (cx C) (A+B) D' =
        pairing (cx C) A D' + pairing (cx C) B D' := by
      simp [pairing, add_kronecker, mul_add]
    have hr (A B D' : Mat ℂ) : pairing (cx C) D' (A+B) =
        pairing (cx C) D' A + pairing (cx C) D' B := by
      simp [pairing, kronecker_add, mul_add]
    rw [hl, pairing_fst h.cx, hr, pairing_snd h.cx]
    ring
  change pairing (cx C) X Y = _
  apply mul_left_cancel₀ (show (4:ℂ) ≠ 0 by norm_num)
  rw [← e, ← cx_trace, map_mul, cx_tensor]
  unfold X Y pairing
  rw [split_proj, split_proj, smul_kronecker, kronecker_smul, Matrix.mul_smul, Matrix.mul_smul,
    trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
  ring

lemma block_complex {C : Big ℝ} (h : IPT C) (g : Block C) (u v : D → ℂ) :
    0 ≤ (trace (cx C * atom u v)).re := by
  rw [pair_real h, Complex.ofReal_re, realProj, realProj, add_kronecker, kronecker_add,
    kronecker_add, mul_add, mul_add, mul_add, trace_add, trace_add, trace_add]
  exact add_nonneg (add_nonneg (g _ _) (g _ _)) (add_nonneg (g _ _) (g _ _))

theorem nonneg_real {C : Big ℝ} (g : Block C) {M : Big ℝ} (h : Sep M) :
    0 ≤ trace (C * M) := by
  induction h with
  | zero => simp
  | pure u v => exact g u v
  | add _ _ h k => rw [mul_add, trace_add]; exact add_nonneg h k
  | scale h _ ih =>
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul]
    exact mul_nonneg h ih

theorem nonneg_complex {C : Big ℝ} (g : Block C) (t : IPT C) {M : Big ℂ} (h : Sep M) :
    0 ≤ (trace (cx C * M)).re := by
  induction h with
  | zero => simp
  | pure u v => exact block_complex t g u v
  | add _ _ h k => rw [mul_add, trace_add, Complex.add_re]; exact add_nonneg h k
  | scale h _ ih =>
    rw [Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg h ih

end
end QCh
