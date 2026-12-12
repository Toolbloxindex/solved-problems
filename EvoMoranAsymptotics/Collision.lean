module

public import EvoMoranAsymptotics.MarkScore

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

namespace LabelSystem

variable {H : State n} {q δ K D L : ℝ} (l : LabelSystem G H q δ K D)

def reward (v : Fin n) : ℝ := l.w v * incoming G l.y v

lemma reward_pos (v : Fin n) : 0 ≤ l.reward v :=
  mul_nonneg (l.wpos v) (incoming_nonneg _ l.yPos _)

lemma collision (hl : 0 < L) (hh : ∀ v ∈ H, L ≤ deg G v) (A : Marks n) (w : Fin n) :
    incoming G l.y w - incoming G (availableWeight l.y A) w ≤ marksWeight l.y A / L := by
  rw [unavailable,marksWeight,div_eq_mul_inv,sum_mul]
  refine sum_le_sum fun v hv => ?_
  by_cases e : v ∈ H
  · rw [mul_comm (l.y v)]
    apply mul_le_mul_of_nonneg_right _ (l.yPos _)
    unfold arrow
    split
    · rw [← one_div L]
      exact one_div_le_one_div_of_le hl (hh v e)
    · exact (inv_pos.mpr hl).le
  · simp [l.yOff v e]

lemma local_budget (hq : 1 < q) (hl : 0 < L) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hh : ∀ v ∈ H, L ≤ deg G v) (A : Marks n) (w : Fin n) :
    let a := factorD δ L (marksWeight l.y A)
    a * l.reward w - 6*q ≤
      a * ((q+δ) * incoming G (availableWeight l.y A) w - theta G w * l.y w) := by
  let x := marksWeight l.y A
  let a := factorD δ L x
  have xp : 0 ≤ x := mw_nonneg l.yPos _
  have ep := damping_pos hl xp
  have eu := damping_le hl xp
  have ap : 0 ≤ a := by unfold a factorD; positivity
  have ac : a ≤ 2 := by
    have := mul_le_mul (show 1+δ ≤ 2 by linarith)
      (pow_le_pow_left₀ ep.le eu 2) (sq_nonneg _) zero_le_two
    simpa [a,factorD] using this
  have ax : a * (x / L) ≤ 2 := by
    have c := mul_le_mul (mul_le_mul (show 1+δ ≤ 2 by linarith) eu ep.le zero_le_two)
      (damping_control hl xp) (mul_nonneg ep.le xp) (by norm_num)
    rw [← mul_div_assoc,div_le_iff₀ hl]
    unfold a factorD
    linarith only [c]
  have z := (mul_le_mul_of_nonneg_left (l.collision hl hh A w) ap).trans ax
  have z' := mul_le_mul z (show q+δ ≤ 2*q by linarith) (by linarith) zero_le_two
  have z'' := mul_le_mul ac (l.bcap w) (l.bpos w) zero_le_two
  have u := mul_le_mul_of_nonneg_left (l.gap w)
    (mul_nonneg ap (incoming_nonneg G l.yPos w))
  change a * (l.w w * incoming G l.y w) - 6*q ≤ a * _
  rw [l.dual]
  linarith only [z',z'',u]

lemma global_budget (hq : 1 < q) (hl : 0 < L) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hr : 1 ≤ r) (hs : (q+δ)*(1+δ)^2 ≤ r)
    (hh : ∀ v ∈ H, L ≤ deg G v) (hy : q * D / δ * K ≤ δ*L) (A : Marks n) :
    factorD δ L (marksWeight l.y A) * (∑ w ∈ A.val, l.reward w) - 6*q*A.val.card ≤
      satDrift G r L l.y A := by
  apply le_trans _ (sat_drift hl hd hr hs l.yPos (fun v => (l.yMax v).trans hy) A)
  have e := sum_le_sum (s := A.val) (fun w _ => l.local_budget hq hl hd hd' hh A w)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,← mul_sum,mul_comm (A.val.card : ℝ)] at e
  exact e

end LabelSystem

end EvoMoranAsymptotics
