import Quartic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace DuongHan

noncomputable section

private def delta (n : ℕ) (x : ℝ) := P (n+1) x ^ 2 - P n x ^ 2

private def H (n : ℕ) (x : ℝ) :=
  ((n : ℝ)+1)^2 * (P (n+1) x^2 + P n x^2 - 2*x*P (n+1) x*P n x)

private def R (n : ℕ) (x : ℝ) :=
  H n x + (2*(n : ℝ)+1)*(x^2-1)*P (n+1) x^2*P n x^2/delta n x

private lemma delta_pos (n : ℕ) {x : ℝ} (hx : 1 < x) : 0 < delta n x := by
  unfold delta
  exact sub_pos.mpr (sq_lt_sq' (by linarith [(P_growth hx n).1, (P_growth hx n).2]) (P_growth hx n).2)

private lemma H_step (n : ℕ) (x : ℝ) :
    H (n+1) x = H n x - (2*(n : ℝ)+3)*(x^2-1)*P (n+1) x^2 := by
  unfold H
  push_cast
  rw [show 2*(n : ℝ)+3 = 2*((n : ℝ)+1)+1 by ring]
  let d : ℝ := (n : ℝ)+1
  change (d+1)^2*(P (n+2) x^2 + P (n+1) x^2 - 2*x*P (n+2) x*P (n+1) x) =
    d^2*(P (n+1) x^2 + P n x^2 - 2*x*P (n+1) x*P n x) - (2*d+1)*(x^2-1)*P (n+1) x^2
  have hp : (d+1)*P (n+2) x = (2*d+1)*x*P (n+1) x - d*P n x := by
    convert recP n x using 1
    all_goals dsimp [d]; ring
  linear_combination (((d+1)*P (n+2) x) + ((2*d+1)*x*P (n+1) x-d*P n x)
    - 2*x*(d+1)*P (n+1) x) * hp

private lemma H_neg (n : ℕ) {x : ℝ} (hx : 1 < x) : H n x < 0 := by
  have hxx : 0 < x^2-1 := by nlinarith
  induction n with
  | zero =>
    norm_num [H, P]
    nlinarith
  | succ n ih =>
    rw [H_step]
    exact sub_neg.mpr (lt_of_lt_of_le ih (by positivity))

private lemma R_step (n : ℕ) {x : ℝ} (hx : 1 < x) :
    R (n+1) x - R n x =
      (x^2-1)*P (n+1) x^2*L ((n : ℝ)+1) (P (n+2) x) (P (n+1) x) (P n x)/
        (delta (n+1) x*delta n x) := by
  have ha := (delta_pos n hx).ne'
  have hb := (delta_pos (n+1) hx).ne'
  unfold R
  rw [H_step]
  push_cast
  field_simp [ha,hb]
  unfold delta L
  ring

private lemma R_pos (n : ℕ) {x : ℝ} (hx : 1 < x) : 0 < R n x := by
  have hxx : 0 < x^2-1 := by nlinarith
  induction n with
  | zero =>
    have h : R 0 x = 1 := by
      unfold R H delta
      norm_num [P]
      field_simp [hxx.ne']
      ring
    rw [h]
    norm_num
  | succ n ih =>
    have hL := legendre_quartic n hx
    have hp := (P_growth hx (n+1)).1
    have hd0 := delta_pos n hx
    have hd1 := delta_pos (n+1) hx
    have h : 0 < R (n+1) x - R n x := by rw [R_step n hx]; positivity
    linarith

private lemma scaled_difference (n : ℕ) {x : ℝ} (hx : 1 < x) :
    H n x*P (n+2) x^2 - H (n+1) x*P (n+1) x^2 =
      R (n+1) x*delta (n+1) x := by
  unfold R
  field_simp [(delta_pos (n+1) hx).ne']
  rw [H_step]
  unfold delta
  push_cast
  ring

private def xOf (t : ℝ) := (1+t^2)/(1-t^2)

private lemma xOf_gt_one {t : ℝ} (ht : 0 < t) (ht1 : t < 1) : 1 < xOf t := by
  have h : 0 < 1-t^2 := by nlinarith
  unfold xOf
  apply (lt_div_iff₀ h).2
  nlinarith

/-- This is (2πf)^2 on 0 < t < 1, with n+2 the number of players. -/
def scaledDensitySq (n : ℕ) (t : ℝ) :=
  -H n (xOf t) / (t^2 * P (n+1) (xOf t)^2)

lemma scaledDensitySq_eq35 (n : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    scaledDensitySq n t = (2*((n : ℝ)+1)/(1-t^2))^2 -
      (((n : ℝ)+1)/t*(xOf t-P n (xOf t)/P (n+1) (xOf t)))^2 := by
  have hp := (P_growth (xOf_gt_one ht ht1) (n+1)).1.ne'
  have hd : 0 < 1 - t^2 := by nlinarith
  have hX : xOf t ^ 2 - 1 = 4*t^2/(1-t^2)^2 := by
    unfold xOf
    field_simp [hd.ne']
    ring
  calc
    scaledDensitySq n t =
        (((n : ℝ)+1)^2/t^2) * (xOf t^2-1-(xOf t-P n (xOf t)/P (n+1) (xOf t))^2) := by
      unfold scaledDensitySq H
      field_simp [ht.ne', hp]
      ring
    _ = _ := by
      rw [hX]
      field_simp [ht.ne', hd.ne', hp]
      ring

private lemma scaledDensitySq_lt (n : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    scaledDensitySq n t < scaledDensitySq (n+1) t := by
  let x := xOf t
  have hx : 1 < x := xOf_gt_one ht ht1
  have hp1 := (P_growth hx (n+1)).1
  have hp2 := (P_growth hx (n+2)).1
  have hd := delta_pos (n+1) hx
  have hR := R_pos (n+1) hx
  have hW : 0 < H n x*P (n+2) x^2 - H (n+1) x*P (n+1) x^2 := by
    rw [scaled_difference n hx]
    exact mul_pos hR hd
  unfold scaledDensitySq
  change -H n x/(t^2*P (n+1) x^2) < -H (n+1) x/(t^2*P (n+2) x^2)
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  linarith only [mul_pos (sq_pos_of_pos ht) hW]

private lemma scaledDensitySq_nonneg (n : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    0 ≤ scaledDensitySq n t := by
  have h := H_neg n (xOf_gt_one ht ht1)
  unfold scaledDensitySq
  exact div_nonneg (neg_nonneg.mpr h.le) (by positivity)

private def atOne (n : ℕ) : ℝ := ((n : ℝ)+1) / Real.sqrt (2*(n : ℝ)+1)

private lemma atOne_lt (n : ℕ) : atOne n < atOne (n+1) := by
  let v : ℝ := (n : ℝ)+1
  have hv : 1 ≤ v := by dsimp [v]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1 : 0 < 2*v-1 := by linarith
  have h2 : 0 < 2*v+1 := by linarith
  have ha : 0 ≤ v/Real.sqrt (2*v-1) := by positivity
  have hb : 0 ≤ (v+1)/Real.sqrt (2*v+1) := by positivity
  have hX : v^2/(2*v-1) < (v+1)^2/(2*v+1) := by
    apply (div_lt_div_iff₀ h1 h2).2
    nlinarith [sq_nonneg (v-1)]
  have hs : (v/Real.sqrt (2*v-1))^2 < ((v+1)/Real.sqrt (2*v+1))^2 := by
    rw [div_pow, div_pow, Real.sq_sqrt h1.le, Real.sq_sqrt h2.le]
    exact hX
  have h : v/Real.sqrt (2*v-1) < (v+1)/Real.sqrt (2*v+1) := by
    nlinarith
  unfold atOne
  push_cast
  convert h using 3
  all_goals dsimp [v]; ring

/-- Duong and Han's pointwise density formula, with n+2 the number of players.
The identification with the expected Gaussian root count is the written Kac–Rice argument. -/
def density (n : ℕ) (t : ℝ) : ℝ :=
  if t < 1 then Real.sqrt (scaledDensitySq n t)/(2*Real.pi)
  else if t = 1 then atOne n/(2*Real.pi)
  else Real.sqrt (scaledDensitySq n (1/t))/(2*Real.pi)/t^2

theorem density_strictly_increases (n : ℕ) {t : ℝ} (ht : 0 < t) :
    density n t < density (n+1) t := by
  have hpi : 0 < 2*Real.pi := by positivity
  unfold density
  by_cases ht1 : t < 1
  · rw [if_pos ht1, if_pos ht1]
    exact div_lt_div_of_pos_right (Real.sqrt_lt_sqrt (scaledDensitySq_nonneg n ht ht1)
      (scaledDensitySq_lt n ht ht1)) hpi
  · rw [if_neg ht1, if_neg ht1]
    by_cases he : t = 1
    · rw [if_pos he, if_pos he]
      exact div_lt_div_of_pos_right (atOne_lt n) hpi
    · rw [if_neg he, if_neg he]
      have ht' : 0 < 1 / t := by positivity
      have ht1' : 1 / t < 1 := (div_lt_iff₀ ht).2 (by
        have h : 1 < t := lt_of_le_of_ne (le_of_not_gt ht1) (Ne.symm he)
        simpa using h)
      exact div_lt_div_of_pos_right (div_lt_div_of_pos_right
        (Real.sqrt_lt_sqrt (scaledDensitySq_nonneg n ht' ht1') (scaledDensitySq_lt n ht' ht1')) hpi)
        (by positivity)

theorem density_at_one (n : ℕ) :
    density n 1 = ((n : ℝ)+1)/(2*Real.pi*Real.sqrt (2*(n : ℝ)+1)) := by
  simp only [density, lt_irrefl, if_false, if_true, atOne]
  rw [div_div, mul_comm (Real.sqrt _)]

theorem density_reciprocal (n : ℕ) {t : ℝ} (ht : 1 < t) :
    density n t = t⁻¹ ^ 2 * density n (1/t) := by
  have ht0 : 0 < t := by linarith
  have h : 1/t < 1 := (div_lt_iff₀ ht0).2 (by simpa using ht)
  unfold density
  rw [if_neg ht.not_gt, if_neg (ne_of_gt ht), if_pos h, inv_pow, div_eq_mul_inv, mul_comm]

theorem density_strictMono {t : ℝ} (ht : 0 < t) : StrictMono (fun n => density n t) :=
  strictMono_nat_of_lt_succ fun n => density_strictly_increases n ht

#print axioms scaledDensitySq_eq35
#print axioms density_at_one
#print axioms density_reciprocal
#print axioms density_strictMono

end

end DuongHan
