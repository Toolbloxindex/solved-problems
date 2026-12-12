module

public import EvoMoranAsymptotics.Ratios

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

open Real
namespace Optimal
variable {h j i : ℕ}

def volumeAt (r : ℝ) (n h i : ℕ) :=
  exp (2*h*I r + ∑ j ∈ range (i-1), (base r h j + shift r n h))

lemma volume_pos (r : ℝ) (n h i : ℕ) : 0 < volumeAt r n h i := exp_pos _

lemma volume_base (r : ℝ) (n h : ℕ) :
    volumeAt r n h 0 = M r h ∧ volumeAt r n h 1 = M r h := by simp [volumeAt,M]

lemma volume_step (r : ℝ) (n h j : ℕ) :
    volumeAt r n h (j+2) = volumeAt r n h (j+1) * ratio r n h j := by
  simp only [volumeAt,ratio,show j+2-1 = j+1 by omega,Nat.add_sub_cancel,sum_range_succ,← add_assoc,← exp_add]

namespace Depth
variable (d : Depth n r h)
include d
lemma logpos : 0 < log n := (mul_pos (I_pos d.fit) (by positivity)).trans_le d.below

lemma order_eq : volumeAt r n h h = n := by
  have a : 0 < (n:ℝ) := by
    by_contra! e
    have := d.logpos
    rw [le_antisymm e (Nat.cast_nonneg _),log_zero] at this
    exact lt_irrefl _ this
  have hh := d.height
  have p : 0 < (h:ℝ)-1 := by linarith [d.real_h]
  rw [volumeAt,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub (by omega),
    Nat.cast_one,shift,mul_div_cancel₀ _ p.ne']
  convert! exp_log a using 2
  ring

lemma spread_pos : 1 ≤ spread r h := by
  have := log_pos d.fit
  exact one_le_exp_iff.mpr (by positivity)

lemma spread_M : spread r h ≤ M r h := by
  rw [spread,M,exp_le_exp]
  have z := mul_le_mul_of_nonneg_left (I_ge_log d.fit) (Nat.cast_nonneg (α := ℝ) h)
  linarith only [z,mul_nonneg (Nat.cast_nonneg (α := ℝ) h) (log_pos d.fit).le]

lemma expand (hj : j < h) :
    volumeAt r n h (j+1) * spread r h ≤ volumeAt r n h (j+2) := by
  rw [volume_step]
  exact mul_le_mul_of_nonneg_left (d.ratio_bounds hj).1 (volume_pos _ _ _ _).le

lemma next (hi : i < h) : volumeAt r n h i ≤ volumeAt r n h (i+1) := by
  cases i with
  | zero => exact le_rfl
  | succ i =>
    exact (le_mul_of_one_le_right (volume_pos _ _ _ _).le d.spread_pos).trans
      (d.expand (by omega))

lemma mono (a : i ≤ j) (b : j ≤ h) : volumeAt r n h i ≤ volumeAt r n h j := by
  induction j, a using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (d.next (by omega))

lemma vlarge (hi : i ≤ h) : M r h ≤ volumeAt r n h i :=
  (volume_base r n h).1.ge.trans (d.mono (Nat.zero_le i) hi)

lemma second (hi : 2 ≤ i) (hi' : i ≤ h) :
    M r h * spread r h ≤ volumeAt r n h i := by
  rw [← (volume_base r n h).2]
  exact (d.expand d.hp).trans (d.mono hi hi')

lemma apart : volumeAt r n h (h-1) * spread r h ≤ n := by
  have hh := d.height
  have z := d.expand (show h-2 < h by omega)
  rwa [show h-2+1 = h-1 by omega,show h-2+2 = h by omega,d.order_eq] at z

end Depth
end Optimal

end EvoMoranAsymptotics
