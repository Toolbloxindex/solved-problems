module

public import PPT2Dim10.PackedSemantics
public import PPT2Dim10.ScoreOptim
public import PPT2Dim10.Witness

@[expose] public section

namespace QCh
open Matrix Finset
noncomputable section
set_option maxHeartbeats 1000000

lemma score_rows (i : D) : subFast i = scoreRow i := by
  fin_cases i
  · exact beq_iff_eq.mp score0
  · exact beq_iff_eq.mp score1
  · exact beq_iff_eq.mp score2
  · exact beq_iff_eq.mp score3
  · exact beq_iff_eq.mp score4
  · exact beq_iff_eq.mp score5
  · exact beq_iff_eq.mp score6
  · exact beq_iff_eq.mp score7
  · exact beq_iff_eq.mp score8
  · exact beq_iff_eq.mp score9

lemma pulled_fast_eq (i j a b : D) : pulledFast i j a b = pulled i j a b := by
  have r := zrTest
  have s := zsTest
  simp only [eqT, every_iff, beq_iff_eq] at r s
  unfold pulledFast pulled
  congr 2
  apply total_congr
  intro k hk
  rw [r k hk i i.isLt, r k hk j j.isLt, s k hk a a.isLt, s k hk b b.isLt]

theorem Checked.score_eq (h : Checked) : score = (total 10 scoreRow : ℝ) := by
  rw [score, total_cast]
  simp only [trace, diag_apply, Fintype.sum_prod_type, Matrix.mul_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [← score_rows, subFast, total_cast, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [total_cast]
  refine sum_congr rfl fun a _ => ?_
  rw [total_cast]
  refine sum_congr rfl fun b _ => ?_
  rw [Int.cast_mul, big_apply, big_apply, pulled_fast_eq, h.square j.isLt i.isLt b.isLt a.isLt]

theorem Checked.score_neg (h : Checked) : score < 0 := by
  rw [h.score_eq]
  exact Int.cast_lt_zero.mpr (of_decide_eq_true scoreNeg)

end
end QCh
