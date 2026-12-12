module

public import EvoMoranAsymptotics.OptimalDegrees

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

open Real
namespace Optimal
variable {h j i : ℕ}

structure Ready (n : ℕ) (r : ℝ) (h : ℕ) : Prop extends Depth n r h where
  big : ((h:ℝ)+1)^2 ≤ spread r h
  safe : 8*h*C r ≤ spread r h

namespace Ready
variable (d : Ready n r h)
include d

lemma spread_big : 2*h ≤ spread r h := by
  nlinarith [d.big]

lemma wide (hj : j < h) : 8*h * ratio r n h j ≤ width r n h (j+1) := by
  have a := d.toDepth.width_bound hj
  apply le_of_mul_le_mul_left _ (C_pos d.fit)
  linarith only [a,mul_le_mul_of_nonneg_right d.safe
    (by exact (exp_pos _).le : 0 ≤ ratio r n h j)]

lemma hubs : 2*h ≤ width r n h h := by
  have hh := d.height
  have a := d.wide (show h-1 < h by omega)
  rw [Nat.sub_add_cancel d.toDepth.hp] at a
  have z := d.toDepth.spread_pos.trans (d.toDepth.ratio_bounds (show h-1 < h by omega)).1
  linarith only [a,mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α := ℝ) h),d.toDepth.real_h]

lemma large (_hi : i ≤ h+1) : 2*h ≤ rows r n h i := by
  unfold rows
  split
  next e => exact d.spread_big.trans (d.toDepth.spread_M.trans (d.toDepth.vlarge e))
  next => exact d.hubs

lemma total : (∑ i ∈ range h, rows r n h i) + rows r n h (h+1) ≤ n / ((h:ℝ)+1) := by
  let v := volumeAt r n h (h-1)
  have vp : 0 < v := volume_pos _ _ _ _
  have s : ∑ i ∈ range h, rows r n h i ≤ h*v := by
    apply le_trans (b := ∑ _i ∈ range h, v)
    · apply sum_le_sum
      intro i hi
      have e := mem_range.mp hi
      rw [rows,ite_eq_left e.le]
      exact d.toDepth.mono (by omega) (Nat.sub_le h 1)
    · simp
  rw [show rows r n h (h+1) = width r n h h by simp [rows],le_div_iff₀ (by positivity)]
  have u := mul_le_mul_of_nonneg_right (add_le_add s d.toDepth.wtop)
    (show (0:ℝ) ≤ h+1 by positivity)
  have top : v * ((h:ℝ)+1)^2 ≤ n :=
    (mul_le_mul_of_nonneg_left d.big vp.le).trans d.toDepth.apart

  apply u.trans
  change (h*v + v) * _ ≤ _
  linarith only [top]

lemma cover (hi : i < h) : 2*h ≤ groups r n h i := by
  rw [groups,le_div_iff₀ (d.toDepth.wp i)]
  cases i with
  | zero =>
    rw [show width r n h 0 = 1 by simp [width],mul_one,(volume_base _ _ _).2]
    exact d.spread_big.trans d.toDepth.spread_M
  | succ i =>
    have g : i < h := by omega
    rw [Depth.ws g]
    have w := (mul_le_of_le_one_right (volume_pos r n h i).le
      (W_le d.fit d.toDepth.hp g.le)).trans (d.toDepth.next g)
    rw [mul_comm (2 * _)]
    exact (mul_le_mul w d.spread_big (by positivity) (volume_pos _ _ _ _).le).trans
      (d.toDepth.expand g)


omit d in
lemma count (hi : i < h) :
    rows r n h (i+1) / groups r n h i = width r n h i := by
  rw [rows,ite_eq_left (show i+1 ≤ h from hi),groups,div_div_eq_mul_div]
  exact mul_div_cancel_left₀ _ (volume_pos _ _ _ _).ne'


omit d in
lemma proportion (hi : i < h) :
    rows r n h i / groups r n h i = width r n h i * volumeAt r n h i / volumeAt r n h (i+1) := by
  rw [rows,ite_eq_left hi.le,groups,div_div_eq_mul_div,mul_comm]

lemma space (a : 0 < i) (hi : i < h) : 8*h ≤ rows r n h i / groups r n h i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
  rw [proportion hi,volume_step r n h j,le_div_iff₀
    (mul_pos (volume_pos _ _ _ _) (show 0 < ratio r n h j from exp_pos _))]
  linarith only [mul_le_mul_of_nonneg_right (d.wide (by omega : j < h))
    (volume_pos r n h (j+1)).le]

lemma thin (hi : i < h) :
    h * (rows r n h i / groups r n h i) ≤ width r n h (i+1) := by
  rw [proportion hi]
  cases i with
  | zero =>
    rw [show width r n h 0 = 1 by simp [width],one_mul,(volume_base _ _ _).1,
      (volume_base _ _ _).2,div_self (show 0 < M r h from exp_pos _).ne',mul_one]
    have z := d.toDepth.spread_pos.trans (d.toDepth.ratio_bounds hi).1
    linarith only [d.wide hi,mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α := ℝ) h),d.toDepth.real_h]
  | succ j =>
    have e : j < h := by omega
    have a : (h:ℝ) ≤ ratio r n h j := by
      linarith only [d.spread_big,(d.toDepth.ratio_bounds e).1,d.toDepth.real_h]
    have w := d.toDepth.wp (j+1)
    have v := volume_pos r n h (j+2)
    apply le_trans _ (d.toDepth.wstep hi)
    rw [← mul_div_assoc,div_le_iff₀ v,volume_step r n h j]
    linarith only [mul_le_mul_of_nonneg_left a (mul_pos w (volume_pos r n h (j+1))).le]

end Ready
end Optimal

end EvoMoranAsymptotics
