module
public import PPTkUnbounded.Operational

/-! Complexification on matrix units. For an IPT witness each leg can be averaged
with its transpose in the pairing. On a complex rank-one projector this average
is the sum of the two real projectors formed from the real and imaginary parts. -/

@[expose] public section
namespace PPT
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section

variable {D : Type} [Fintype D] [DecidableEq D]
abbrev Mat (D K : Type) := Sq D K
abbrev Big (D K : Type) := Sq (D × D) K

def Block (W : Big D ℝ) := ∀ u v, 0 ≤ trace (W * atom u v)

def cx {n : Type} [Fintype n] [DecidableEq n] : Matrix n n ℝ →+* Matrix n n ℂ :=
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

lemma cx_tensor (A B : Mat D ℝ) : cx (A ⊗ₖ B) = cx A ⊗ₖ cx B := by
  ext i j
  simp

lemma cx_pos {A : Big D ℝ} (ha : A.PosDef) : (cx A).PosDef := by
  have hp : (cx A).PosSemidef := by
    obtain ⟨B,h⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.posSemidef.nonneg
    have e : cx (star B) = (cx B)ᴴ := by
      ext i j
      simp [star_eq_conjTranspose]
    rw [h, map_mul, e]
    exact posSemidef_conjTranspose_mul_self _
  exact hp.posDef_iff_isUnit.mpr (ha.isUnit.map cx)

lemma IPT.cx {C : Big D ℝ} (h : IPT C) : IPT (PPT.cx C) :=
  ⟨fun i j a b => congrArg Complex.ofReal (h.fst i j a b),
    fun i j a b => congrArg Complex.ofReal (h.snd i j a b)⟩

lemma Sep.cx {C : Big D ℝ} (h : Sep C) : Sep (PPT.cx C) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | add _ _ h g => rw [map_add]; exact .add h g
  | scale h _ ih => rw [cx_smul]; exact .scale h ih
  | pure u v =>
    convert Sep.pure (fun i => (u i : ℂ)) (fun i => (v i : ℂ)) using 1
    ext i j
    simp [atom, proj, vecMulVec_apply]

def pairing (C : Big D ℂ) (X Y : Mat D ℂ) := trace (C * (X ⊗ₖ Y))
omit [DecidableEq D] in
lemma pairing_sum (C : Big D ℂ) (X Y : Mat D ℂ) :
    pairing C X Y = ∑ i, ∑ j, ∑ a, ∑ b, C (i,a) (j,b) * (X j i * Y b a) := by
  simp only [pairing, trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply]
  exact sum_congr rfl fun _ _ => sum_comm

omit [DecidableEq D] in
lemma pairing_fst {C : Big D ℂ} (h : IPT C) (X Y : Mat D ℂ) :
    pairing C Xᵀ Y = pairing C X Y := by
  rw [pairing_sum, pairing_sum, sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [h.fst, transpose_apply]

omit [DecidableEq D] in
lemma pairing_snd {C : Big D ℂ} (h : IPT C) (X Y : Mat D ℂ) :
    pairing C X Yᵀ = pairing C X Y := by
  rw [pairing_sum, pairing_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [h.snd, transpose_apply]

def realProj (x : D → ℂ) : Mat D ℝ :=
  proj (fun i => (x i).re) + proj (fun i => (x i).im)

lemma split_proj (x : D → ℂ) :
    proj x + (proj x)ᵀ = (2:ℂ) • cx (realProj x) := by
  ext i j
  apply Complex.ext <;> simp [realProj, proj, vecMulVec_apply] <;> ring

lemma pair_real {C : Big D ℝ} (h : IPT C) (x y : D → ℂ) :
    trace (cx C * atom x y) = Complex.ofReal (trace (C * (realProj x ⊗ₖ realProj y))) := by
  let X := proj x
  let Y := proj y
  have e : pairing (cx C) (X + Xᵀ) (Y + Yᵀ) = 4 * pairing (cx C) X Y := by
    have hl (A B D' : Mat D ℂ) : pairing (cx C) (A+B) D' =
        pairing (cx C) A D' + pairing (cx C) B D' := by
      simp [pairing, add_kronecker, mul_add]
    have hr (A B D' : Mat D ℂ) : pairing (cx C) D' (A+B) =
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

lemma block_complex {C : Big D ℝ} (h : IPT C) (g : Block C) (u v : D → ℂ) :
    0 ≤ (trace (cx C * atom u v)).re := by
  rw [pair_real h, Complex.ofReal_re, realProj, realProj, add_kronecker, kronecker_add,
    kronecker_add, mul_add, mul_add, mul_add, trace_add, trace_add, trace_add]
  exact add_nonneg (add_nonneg (g _ _) (g _ _)) (add_nonneg (g _ _) (g _ _))

theorem nonneg_real {C : Big D ℝ} (g : Block C) {M : Big D ℝ} (h : Sep M) :
    0 ≤ trace (C * M) := by
  induction h with
  | zero => simp
  | pure u v => exact g u v
  | add _ _ h k => rw [mul_add, trace_add]; exact add_nonneg h k
  | scale h _ ih =>
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul]
    exact mul_nonneg h ih

theorem nonneg_complex {C : Big D ℝ} (g : Block C) (t : IPT C) {M : Big D ℂ} (h : Sep M) :
    0 ≤ (trace (cx C * M)).re := by
  induction h with
  | zero => simp
  | pure u v => exact block_complex t g u v
  | add _ _ h k => rw [mul_add, trace_add, Complex.add_re]; exact add_nonneg h k
  | scale h _ ih =>
    rw [Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg h ih


def complexify (P : MapR D D) := act (cx (choi P))

theorem extends_real (P : MapR D D) (X : M D) :
    complexify P (cx X) = cx (P X) := by
  ext i j
  conv_rhs => rw [← act_choi P]
  simp [complexify, act_apply]

theorem power_cx (P : MapR D D) (n : ℕ) :
    choi (complexify P ^ n) = cx (choi (P ^ n)) := by
  have pow (X : M D) : (complexify P ^ n) (cx X) = cx ((P ^ n) X) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ' P, mul_apply_eq_comp,
        mul_apply_eq_comp, ih, extends_real]
  ext ⟨i,a⟩ ⟨j,b⟩
  have e : Matrix.single i j (1:ℂ) = cx (Matrix.single i j (1:ℝ)) := by
    ext s t
    simp [Matrix.single_apply]
    split <;> simp
  change (complexify P ^ n) (Matrix.single i j 1) a b = _
  rw [e, pow]; rfl

theorem tp_cx (P : MapR D D) (ht : ∀ X, trace (P X) = trace X) (X : Sq D ℂ) :
    trace (complexify P X) = trace X := by
  have h (i j : D) : trace (complexify P (Matrix.single i j 1)) = trace (Matrix.single i j (1:ℂ)) := by
    have e : Matrix.single i j (1:ℂ) = cx (Matrix.single i j (1:ℝ)) := by
      ext a b
      simp [Matrix.single_apply]
      split <;> simp
    rw [e, extends_real, cx_trace, cx_trace, ht]
  have e : ∑ i, ∑ j, X i j • Matrix.single i j (1:ℂ) = X := by
    ext a b
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  rw [← e]
  simp only [map_sum, map_smul, trace_sum, trace_smul, h]
