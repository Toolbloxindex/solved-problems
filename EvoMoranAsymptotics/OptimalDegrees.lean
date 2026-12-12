module

public import EvoMoranAsymptotics.Orders
public import EvoMoranAsymptotics.Pressure

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

open Real
namespace Optimal
variable {h j i : ℕ}

def C (r : ℝ) := 1 + A r 0 ^ 2 + K r * exp (allowance r) / (r^2-1)

lemma C_spec (hr : 1 < r) : 1 ≤ C r ∧ A r 0 ^ 2 ≤ C r ∧
    K r * exp (allowance r) ≤ C r * (r^2-1) := by
  have a : 0 < r^2 - 1 := by nlinarith
  have kp := K_pos hr
  have z : 0 ≤ K r * exp (allowance r) / (r^2-1) := by positivity
  rw [← div_le_iff₀ a,C]
  constructor
  · linarith [sq_nonneg (A r 0)]
  constructor <;> linarith [sq_nonneg (A r 0)]

lemma C_pos (hr : 1 < r) : 0 < C r := zero_lt_one.trans_le (C_spec hr).1

def width (r : ℝ) (n h i : ℕ) :=
  if i = 0 then 1 else if i ≤ h then volumeAt r n h (i-1) * W r h (i-1) else n

def rows (r : ℝ) (n h i : ℕ) :=
  if i ≤ h then volumeAt r n h i else width r n h h

def groups (r : ℝ) (n h i : ℕ) := volumeAt r n h (i+1) / width r n h i

namespace Depth
variable (d : Depth n r h)
include d
lemma wp (i : ℕ) : 0 < width r n h i := by
  unfold width
  split
  · exact zero_lt_one
  split
  · exact mul_pos (volume_pos _ _ _ _) (W_pos d.fit d.hp _)
  · rw [← d.order_eq]
    exact volume_pos _ _ _ _

omit d in
lemma ws (hj : j < h) :
    width r n h (j+1) = volumeAt r n h j * W r h j := by
  simp [width,show j+1 ≤ h from hj]

lemma wtop : width r n h h ≤ volumeAt r n h (h-1) := by
  rw [width,ite_eq_right d.hp.ne',ite_eq_left le_rfl]
  exact mul_le_of_le_one_right (volume_pos _ _ _ _).le (W_le d.fit d.hp (Nat.sub_le h 1))

lemma wstep (hj : j+1 < h) : width r n h (j+1) ≤ width r n h (j+2) := by
  rw [ws hj,ws (by omega : j < h)]
  exact mul_le_mul (d.next (by omega)) (W_mono d.fit (by omega)) (W_pos d.fit d.hp _).le
    (volume_pos _ _ _ _).le

lemma bound {y : ℝ} (hy : y ≤ exp (shape r h j) * exp (allowance r)) :
    τ r h (j+1) * y ≤ C r * M r h * W r h j := by
  have tp := τ_pos r h (j+1)
  have cp := C_pos d.fit
  have kp := K_pos d.fit
  have e := (C_spec d.fit).2.2
  have z := mul_le_mul_of_nonneg_left (W_low d.fit d.hp j) cp.le
  apply le_of_mul_le_mul_left _ kp
  linarith only [z,mul_le_mul_of_nonneg_left hy
    (show 0 ≤ K r * τ r h (j+1) by positivity),
    mul_le_mul_of_nonneg_right e
      (show 0 ≤ τ r h (j+1) * exp (shape r h j) by positivity)]

lemma wscore (hj : j < h) : volumeAt r n h (j+1) * τ r h (j+1) ≤
    C r * M r h * width r n h (j+1) := by
  rw [ws hj]
  let y := exp (shape r h j) * exp (allowance r)
  have z : volumeAt r n h (j+1) ≤ volumeAt r n h j * y := by
    cases j with
    | zero =>
      rw [(volume_base _ _ _).2,(volume_base _ _ _).1]
      exact le_mul_of_one_le_right (exp_pos _).le
        (d.spread_pos.trans ((d.ratio_bounds hj).1.trans (d.ratio_bounds hj).2))
    | succ j =>
      have g : j < h := by omega
      have m := (premium_pos d.fit (drop_gt d.fit d.hp j))
      have a : shape r h j ≤ shape r h (j+1) := by linarith [shape_step d.fit g]
      rw [volume_step r n h j]
      exact mul_le_mul_of_nonneg_left ((d.ratio_bounds g).2.trans
        (mul_le_mul_of_nonneg_right (exp_le_exp.mpr a) (exp_pos _).le)) (volume_pos _ _ _ _).le
  have a := mul_le_mul_of_nonneg_left (d.bound (y := y) le_rfl) (volume_pos r n h j).le
  linarith only [a,mul_le_mul_of_nonneg_right z (τ_pos r h (j+1)).le]

lemma width_bound (hj : j < h) :
    spread r h * ratio r n h j ≤ C r * width r n h (j+1) := by
  have wp := W_pos d.fit d.hp j
  have cp := C_pos d.fit
  have rp : 0 < ratio r n h j := exp_pos _
  have sp : 0 < spread r h := exp_pos _
  have tp := τ_large d.fit d.hp (j+1)
  rw [ws hj]
  by_cases a : j < 2
  · have z : spread r h * spread r h ≤ exp (shape r h j) := by
      rw [spread,← exp_add,exp_le_exp]
      linarith [(shape_bounds d.fit d.hp hj.le).1]
    have b : spread r h * ratio r n h j ≤ exp (shape r h j) * exp (allowance r) := by
      apply (mul_le_mul_of_nonneg_left (d.first_ratios a) sp.le).trans
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right z (exp_pos _).le
    apply (le_mul_of_one_le_left (mul_pos sp rp).le tp).trans
    apply (d.bound b).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (d.vlarge hj.le) wp.le) cp.le
  · have z := (le_mul_of_one_le_left rp.le tp).trans (d.bound (d.ratio_bounds hj).2)
    linarith only [mul_le_mul_of_nonneg_left z sp.le,
      mul_le_mul_of_nonneg_right (d.second (by omega) hj.le) (mul_pos cp wp).le]

lemma score_bound (hi : i ≤ h+1) :
    rows r n h i * τ r h i ≤ C r * M r h * width r n h i := by
  have hp := d.hp
  have hh := d.height
  have mp : 0 < M r h := exp_pos _
  have cp := C_pos d.fit
  rcases hi.eq_or_lt with g|g
  · subst i
    have low : 1 ≤ exp (shape r h h) :=
      one_le_exp_iff.mpr ((mul_nonneg (Nat.cast_nonneg _) (log_pos d.fit).le).trans
        (shape_bounds d.fit hp le_rfl).1)
    have top := (le_mul_of_one_le_right (τ_pos r h (h+1)).le low).trans (τ_top d.fit hp)
    have high := top.trans (mul_le_mul_of_nonneg_left (C_spec d.fit).2.1 mp.le)
    have u := d.wtop.trans ((d.mono (Nat.sub_le h 1) le_rfl).trans_eq d.order_eq)
    rw [rows,ite_eq_right (by omega),show width r n h (h+1) = n by simp [width]]
    rw [mul_comm (C r),mul_comm _ (n:ℝ)]
    exact mul_le_mul u high (τ_pos _ _ _).le (Nat.cast_nonneg _)
  rw [rows,ite_eq_left (Nat.le_of_lt_succ g)]
  cases i with
  | zero =>
    rw [(volume_base _ _ _).1,show τ r h 0 = 1 by simp [τ],show width r n h 0 = 1 by simp [width]]
    simpa using le_mul_of_one_le_left mp.le (C_spec d.fit).1
  | succ i => exact d.wscore (by omega)

end Depth
end Optimal
end EvoMoranAsymptotics
