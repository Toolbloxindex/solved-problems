module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import JacobiDiagonalControls
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Polynomial.Derivative

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option backward.isDefEq.respectTransparency false

@[expose] public section

open scoped BigOperators

namespace JacobiNegativeGap

theorem rate_bound (e : ℝ) (he : e ≤ 21 / 100) :
    (3 / 4) * ((1 - e)⁻¹ ^ 2 - 1) ≤ 11277 / 24964 := by
  have hb : (79 : ℝ) / 100 ≤ 1 - e := by linarith
  have hp : 0 < 1 - e := by linarith
  have hi : (1 - e)⁻¹ ≤ 100 / 79 := by
    rw [inv_eq_one_div, div_le_iff₀ hp]
    linarith
  have hi_nonneg := inv_nonneg.mpr hp.le
  have hs := pow_le_pow_left₀ hi_nonneg hi 2
  calc
    _ ≤ (3 / 4) * (((100 : ℝ) / 79) ^ 2 - 1) := by linarith
    _ = _ := by norm_num

theorem cubic_bound (m : ℕ) (hm : 3 ≤ m) :
    (25 / 16 : ℝ) * (22 / 19) ^ 2 * (11277 / 24964) ^ m < 1 / 5 := by
  have hr := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 11277 / 24964 by norm_num)
    (show (11277 / 24964 : ℝ) ≤ 1 by norm_num) hm
  calc
    _ ≤ (25 / 16 : ℝ) * (22 / 19) ^ 2 * (11277 / 24964) ^ 3 :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ < _ := by norm_num

theorem normalized_derivative_bound {ι : Type*} (roots : Finset ι)
    (z : ι → ℝ) (h c : ℝ) (hz : ∀ i ∈ roots, 0 ≤ z i)
    (hs : ∑ i ∈ roots, z i ≤ 1 / 5) (hh : 1 ≤ h)
    (hc : 0 ≤ c) (hc' : c ≤ 9 / 14) :
    11 / 10 < 3 * ((h + ∑ i ∈ roots, z i) / (1 + c * (h + ∑ i ∈ roots, z i)) -
      ∑ i ∈ roots, z i / (1 - c * z i)) := by
  have hS : 0 ≤ ∑ i ∈ roots, z i := Finset.sum_nonneg hz
  have ht : 1 ≤ h + ∑ i ∈ roots, z i := by linarith
  have hden : 0 < 1 + c * (h + ∑ i ∈ roots, z i) := by
    have := mul_nonneg hc (show 0 ≤ h + ∑ i ∈ roots, z i by linarith)
    linarith
  have hpos : 14 / 23 ≤ (h + ∑ i ∈ roots, z i) / (1 + c * (h + ∑ i ∈ roots, z i)) := by
    apply (le_div_iff₀ hden).2
    have := mul_le_mul_of_nonneg_right hc' (show 0 ≤ h + ∑ i ∈ roots, z i by linarith)
    linarith
  have hterm (i : ι) (hi : i ∈ roots) : z i / (1 - c * z i) ≤ (70 / 61) * z i := by
    have hzS := Finset.single_le_sum hz hi
    have hzi : z i ≤ 1 / 5 := hzS.trans hs
    have hcz : c * z i ≤ 9 / 70 := calc
      c * z i ≤ (9 / 14) * z i := mul_le_mul_of_nonneg_right hc' (hz i hi)
      _ ≤ (9 / 14 : ℝ) * (1 / 5) := mul_le_mul_of_nonneg_left hzi (by norm_num)
      _ = _ := by norm_num
    apply (div_le_iff₀ (show 0 < 1 - c * z i by linarith)).2
    calc
      z i = ((70 / 61) * z i) * (61 / 70) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by norm_num) (hz i hi))
  have hsum : ∑ i ∈ roots, z i / (1 - c * z i) ≤ 14 / 61 := calc
    _ ≤ ∑ i ∈ roots, (70 / 61 : ℝ) * z i := Finset.sum_le_sum hterm
    _ = (70 / 61 : ℝ) * ∑ i ∈ roots, z i := (Finset.mul_sum ..).symm
    _ ≤ (70 / 61 : ℝ) * (1 / 5) := mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = _ := by norm_num
  linarith

theorem operator_ratio_pos (e t mt d : ℝ) (he : 0 < e) (ht : 0 ≤ t)
    (hmt : mt < e / 10) (hd : 11 / 10 < d) :
    0 < (1 + t) * (e * (d - 1)) - mt := by
  have hsmall : e / 10 < e * (d - 1) := by
    have hmul := mul_lt_mul_of_pos_left (show (1 : ℝ) / 10 < d - 1 by linarith) he
    linarith
  have hprod : e * (d - 1) ≤ (1 + t) * (e * (d - 1)) := by
    have hpos : 0 ≤ e * (d - 1) := by linarith
    simpa using mul_le_mul_of_nonneg_right (show 1 ≤ 1 + t by linarith) hpos
  linarith

end JacobiNegativeGap

namespace JacobiNegativeGap

open JacobiDiagonalControls

theorem literal_column_one (e : ℝ) (m : ℕ) : diagonal (-1-e) m 1 = (-e)^m := by
  induction m with
  | zero => simp [diagonal]
  | succ m ih =>
    rw [diagonal]
    change 0 + weight (-1-e) 1 * diagonal (-1-e) m 1 = _
    rw [ih, pow_succ]
    simp only [weight, Nat.cast_one]
    ring

private theorem column_two_succ (e : ℝ) (m : ℕ) :
    diagonal (-1-e) (m+1) 2 = (-e)^(m+1) + 2*(1-e)*diagonal (-1-e) m 2 := by
  change diagonal (-1-e) (m+1) 1 + 2*(2+(-1-e))*diagonal (-1-e) m 2 = _
  rw [literal_column_one]
  ring

private theorem column_three_succ (e : ℝ) (m : ℕ) :
    diagonal (-1-e) (m+1) 3 = diagonal (-1-e) (m+1) 2 +
      3*(2-e)*diagonal (-1-e) m 3 := by
  change diagonal (-1-e) (m+1) 2 + 3*(3+(-1-e))*diagonal (-1-e) m 3 = _
  ring

private theorem column_two_scaled (e : ℝ) (m : ℕ) (B : ℝ) (hB : B = 2*(1-e)) :
    (B+e)*diagonal (-1-e) m 2 = B^(m+1) - (-e)^(m+1) := by
  induction m with
  | zero => simp [diagonal]
  | succ m ih =>
    rw [column_two_succ, ← hB]
    calc
      _ = (B+e)*(-e)^(m+1) + B*((B+e)*diagonal (-1-e) m 2) := by ring
      _ = _ := by
        rw [ih, pow_succ B (m+1), pow_succ (-e) (m+1)]
        ring

private theorem column_two_bounds (e B : ℝ) (m : ℕ) (he : 0 ≤ e) (hB : 0 < B)
    (heB : e ≤ B) (hBdef : B = 2*(1-e)) :
    (1-e/B)*B^m ≤ diagonal (-1-e) m 2 ∧ diagonal (-1-e) m 2 ≤ B^m := by
  have hd := column_two_scaled e m B hBdef
  have hn : 0 < B+e := by linarith
  have hα : 0 ≤ e/B := div_nonneg he hB.le
  have hα' : e/B ≤ 1 := (div_le_iff₀ hB).2 (by simpa using heB)
  have hpow : (-e)^(m+1) = B^m * (B * (-(e/B))^(m+1)) := by
    have hbase : -e = B * (-(e/B)) := by
      field_simp [hB.ne']
    calc
      (-e)^(m+1) = (B * (-(e/B)))^(m+1) := congrArg (fun x : ℝ => x^(m+1)) hbase
      _ = _ := by rw [mul_pow, pow_succ B]; ring
  have abs_term : |(-(e/B))^(m+1)| = (e/B)^(m+1) := by
    rw [abs_pow, abs_neg, abs_of_nonneg hα]
  have hαm : (e/B)^(m+1) ≤ e/B := by
    simpa only [pow_one] using pow_le_pow_of_le_one hα hα' (show 1 ≤ m+1 by omega)
  have hleft : - (e/B) ≤ (-(e/B))^(m+1) := by
    have hl := neg_abs_le ((-(e/B))^(m+1))
    rw [abs_term] at hl
    linarith
  have hmul : B * (e/B) = e := by field_simp [hB.ne']
  constructor
  · cases m with
    | zero => simp [diagonal, hα]
    | succ m =>
      have hα2 : (e/B)^(m+1+1) ≤ (e/B)^2 :=
        pow_le_pow_of_le_one hα hα' (by omega)
      have hright := le_abs_self ((-(e/B))^(m+1+1))
      rw [abs_term] at hright
      apply (mul_le_mul_iff_right₀ hn).1
      rw [hd, hpow, pow_succ B (m+1)]
      have hh := mul_le_mul_of_nonneg_right (hright.trans hα2) (show 0 ≤ B^(m+1)*B by positivity)
      have hmul2 : B * (e/B)^2 = e * (e/B) := by rw [pow_two, ← mul_assoc, hmul]
      calc
        (B+e)*((1-e/B)*B^(m+1)) = B^(m+1)*B - B^(m+1)*(B*(e/B)^2) := by
          rw [hmul2]
          calc
            _ = B^(m+1)*B - B^(m+1)*(e*(e/B)) + B^(m+1)*(e-B*(e/B)) := by ring
            _ = _ := by rw [hmul]; ring
        _ ≤ _ := by linarith
  · apply (mul_le_mul_iff_right₀ hn).1
    rw [hd, hpow, pow_succ B m]
    have hh := mul_le_mul_of_nonneg_right hleft (show 0 ≤ B^m*B by positivity)
    calc
      _ ≤ B^m*B + B^m*(B*(e/B)) := by linarith
      _ = _ := by rw [hmul]; ring

private theorem column_three_bounds (e B W : ℝ) (m : ℕ) (he : 0 ≤ e) (hB : 0 < B)
    (heB : e ≤ B) (hBW : 3*B ≤ W) (hBdef : B = 2*(1-e)) (hWdef : W = 3*(2-e)) :
    0 ≤ diagonal (-1-e) m 3 ∧ diagonal (-1-e) m 3 ≤ (3*W^m-B^m)/2 := by
  have hW : 0 ≤ W := by linarith
  have hα : 0 ≤ 1-e/B := sub_nonneg.mpr ((div_le_iff₀ hB).2 (by simpa using heB))
  induction m with
  | zero => norm_num [diagonal]
  | succ m ih =>
    rw [column_three_succ, ← hWdef]
    have hb := column_two_bounds e B (m+1) he hB heB hBdef
    have hbn : 0 ≤ diagonal (-1-e) (m+1) 2 :=
      (mul_nonneg hα (pow_nonneg hB.le _)).trans hb.1
    refine ⟨add_nonneg hbn (mul_nonneg hW ih.1), ?_⟩
    have hc := mul_le_mul_of_nonneg_left ih.2 hW
    have hratio := mul_le_mul_of_nonneg_right hBW (pow_nonneg hB.le m)
    rw [pow_succ W m, pow_succ B m] at *
    linarith

private theorem normalizing_scale_bound (m : ℕ) (hm : 3 ≤ m) :
    (3*(m : ℝ)+1)*(22/19)*(3/22)^m < 1/30 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hm' : 0 ≤ (m : ℝ) := by positivity
    rw [Nat.cast_succ, pow_succ]
    calc
      _ = ((3*((m : ℝ)+1)+1)*(3/22)) * ((22/19)*(3/22)^m) := by ring
      _ ≤ (3*(m : ℝ)+1) * ((22/19)*(3/22)^m) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
      _ = _ := by rw [← mul_assoc]
      _ < _ := ih

/-- Numerical hypotheses for the odd-rank sign obtained directly from source columns.
The coefficient estimates themselves hold for every rank at least three. -/
theorem literal_column_bounds (e : ℝ) (m : ℕ) (he : 0 < e) (he' : e ≤ 21/100)
    (hm : 3 ≤ m) :
    let b := diagonal (-1-e) m 2
    let c := diagonal (-1-e) m 3
    let g := b/e^m
    0 < g ∧ (3*(m : ℝ)+1)/g < 1/30 ∧ c/e^m/g^2 < 1/5 := by
  let b := diagonal (-1-e) m 2
  let c := diagonal (-1-e) m 3
  let g := b/e^m
  let M : ℝ := 3*(m : ℝ)+1
  let B := 2*(1-e)
  let W := 3*(2-e)
  have hB : 0 < B := by dsimp [B]; linarith
  have heB : e ≤ B := by dsimp [B]; linarith
  have hBW : 3*B ≤ W := by dsimp [B, W]; linarith
  have hW : 0 < W := by linarith
  have halpha : 0 ≤ e/B := div_nonneg he.le hB.le
  have halpha' : e/B ≤ 3/22 := by
    apply (div_le_iff₀ hB).2
    dsimp [B]
    linarith
  have hbeta : 0 ≤ e*W/B^2 := by positivity
  have hbeta' : e*W/B^2 ≤ 11277/24964 := by
    have hident : e*W/B^2 = (3/4)*((1-e)⁻¹^2-1) := by
      have hne : 1-e ≠ 0 := by linarith
      dsimp [B, W]
      field_simp [hne]
      ring
    rw [hident]
    exact rate_bound e he'
  have hbp : (19/22)*B^m ≤ b := calc
    _ ≤ (1-e/B)*B^m := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hB.le _)
    _ ≤ b := (column_two_bounds e B m he.le hB heB rfl).1
  have hbpos : 0 < b := (by positivity : 0 < (19/22)*B^m).trans_le hbp
  have hg : 0 < g := div_pos hbpos (pow_pos he _)
  have hcp : c ≤ (25/16)*W^m := calc
    _ ≤ (3*W^m-B^m)/2 := (column_three_bounds e B W m he.le hB heB hBW rfl rfl).2
    _ ≤ _ := by
      have := pow_nonneg hB.le m
      have := pow_nonneg hW.le m
      linarith
  refine ⟨hg, ?_, ?_⟩
  · have hk : M/g ≤ M*(22/19)*(e/B)^m := by
      have hd : M/g = M*e^m/b := by dsimp [g]; field_simp [he.ne', hbpos.ne']
      rw [hd]
      apply (div_le_iff₀ hbpos).2
      calc
        _ = (M*(22/19)*(e/B)^m)*((19/22)*B^m) := by
          rw [div_pow]
          field_simp [hB.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hbp (by dsimp [M]; positivity)
    refine hk.trans_lt ?_
    have hpow := pow_le_pow_left₀ halpha halpha' m
    exact (mul_le_mul_of_nonneg_left hpow (by dsimp [M]; positivity)).trans_lt
      (normalizing_scale_bound m hm)
  · have hsq := pow_le_pow_left₀ (show 0 ≤ (19/22)*B^m by positivity) hbp 2
    have hk : c/e^m/g^2 ≤ (25/16)*(22/19)^2*(e*W/B^2)^m := by
      have hd : c/e^m/g^2 = c*e^m/b^2 := by dsimp [g]; field_simp [he.ne', hbpos.ne']
      rw [hd]
      apply (div_le_iff₀ (pow_pos hbpos 2)).2
      calc
        _ ≤ ((25/16)*W^m)*e^m := mul_le_mul_of_nonneg_right hcp (pow_nonneg he.le _)
        _ = ((25/16)*(22/19)^2*(e*W/B^2)^m) * (((19/22)*B^m)^2) := by
          rw [div_pow (e*W) (B^2) m, mul_pow e W, ← pow_mul B 2 m, Nat.mul_comm 2 m, pow_mul B m 2]
          field_simp [pow_ne_zero m hB.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)
    have hpow := pow_le_pow_left₀ hbeta hbeta' m
    exact hk.trans_lt ((mul_le_mul_of_nonneg_left hpow (by positivity)).trans_lt (cubic_bound m hm))

end JacobiNegativeGap

open scoped BigOperators
open Polynomial

namespace JacobiNegativeGap

private theorem eval_prod_derivative {ι : Type*} (I : Finset ι) (f : ι → ℝ[X]) (x : ℝ)
    (hn : ∀ i ∈ I, (f i).eval x ≠ 0) :
    (∏ i ∈ I, f i).derivative.eval x =
      (∏ i ∈ I, f i).eval x * ∑ i ∈ I, (f i).derivative.eval x / (f i).eval x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    have hna := hn a (Finset.mem_insert_self a I)
    have hni := ih fun i hi => hn i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, derivative_mul]
    simp only [eval_add, eval_mul, hni]
    field_simp [hna]

/-- In the odd-rank factorization, the isolated positive root has reciprocal
`g * (h + ∑ i ∈ I, z i)`,
and the negative root indexed by `i` has reciprocal `-g*z i`. -/
theorem factored_derivative_bound {ι : Type*} (I : Finset ι) (z : ι → ℝ)
    (p : ℝ[X]) (a e g h : ℝ) (ha : a < 0) (he : 0 < e) (hg : 0 < g)
    (hc : 3 * e ≤ 9 / 14) (hh : 1 ≤ h) (hz : ∀ i ∈ I, 0 ≤ z i)
    (hs : ∑ i ∈ I, z i ≤ 1 / 5)
    (hp : p = C a * (1 - C (g * (h + ∑ i ∈ I, z i)) * X) *
      ∏ i ∈ I, (1 + C (g * z i) * X)) :
    let t := 3 * e / g
    p.eval (-t) < 0 ∧ 11 / 10 < -t * p.derivative.eval (-t) / (e * p.eval (-t)) := by
  let t := 3 * e / g
  let l := h + ∑ i ∈ I, z i
  let B : ℝ[X] := 1 - C (g * l) * X
  let f (i : ι) : ℝ[X] := 1 + C (g * z i) * X
  let P := ∏ i ∈ I, f i
  have hp' : p = C a * B * P := hp
  have ht : g * t = 3 * e := by
    dsimp [t]
    field_simp [hg.ne']
  have hl : 0 ≤ l := by
    have := Finset.sum_nonneg hz
    dsimp [l]
    linarith
  have hB : 0 < 1 + 3 * e * l := by positivity
  have hzi (i : ι) (hi : i ∈ I) : 0 < 1 - 3 * e * z i := by
    have hle := (Finset.single_le_sum hz hi).trans hs
    have hmul := mul_le_mul_of_nonneg_right hc (hz i hi)
    linarith
  have hBeval : B.eval (-t) = 1 + 3 * e * l := by
    simp only [B, eval_sub, eval_one, eval_mul, eval_C, eval_X]
    linear_combination l * ht
  have hfeval (i : ι) : (f i).eval (-t) = 1 - 3 * e * z i := by
    simp only [f, eval_add, eval_one, eval_mul, eval_C, eval_X]
    linear_combination -z i * ht
  have hBder : B.derivative.eval (-t) = -(g * l) := by simp [B]
  have hfder (i : ι) : (f i).derivative.eval (-t) = g * z i := by simp [f]
  have hPeval : 0 < P.eval (-t) := by
    rw [show P.eval (-t) = ∏ i ∈ I, (f i).eval (-t) from eval_prod I f _]
    exact Finset.prod_pos fun i hi => hfeval i ▸ hzi i hi
  have hPder : P.derivative.eval (-t) =
      P.eval (-t) * (g * ∑ i ∈ I, z i / (1 - 3 * e * z i)) := by
    rw [show P.derivative.eval (-t) = P.eval (-t) *
      ∑ i ∈ I, (f i).derivative.eval (-t) / (f i).eval (-t) from
        eval_prod_derivative I f _ fun i hi => (hfeval i).trans_ne (hzi i hi).ne']
    simp only [hfeval, hfder, Finset.mul_sum, mul_div_assoc]
  have hval : p.eval (-t) = a * (1 + 3 * e * l) * P.eval (-t) := by
    simp only [hp', eval_mul, eval_C, hBeval]
  have hval_neg : p.eval (-t) < 0 := by
    rw [hval]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ha hB) hPeval
  have hder : p.derivative.eval (-t) = p.eval (-t) *
      (g * ((∑ i ∈ I, z i / (1 - 3 * e * z i)) - l / (1 + 3 * e * l))) := by
    rw [hval, hp']
    simp only [derivative_mul, derivative_C, zero_mul, zero_add, eval_add, eval_mul,
      eval_C, hBeval, hBder, hPder]
    field_simp [hB.ne']
    ring
  have hratio : -t * p.derivative.eval (-t) / (e * p.eval (-t)) =
      3 * (l / (1 + 3 * e * l) - ∑ i ∈ I, z i / (1 - 3 * e * z i)) := by
    apply (div_eq_iff (mul_ne_zero he.ne' hval_neg.ne)).2
    rw [hder]
    linear_combination -p.eval (-t) *
      ((∑ i ∈ I, z i / (1 - 3 * e * z i)) - l / (1 + 3 * e * l)) * ht
  refine ⟨hval_neg, ?_⟩
  rw [hratio]
  exact normalized_derivative_bound I z h (3 * e) hz hs hh (by positivity) hc

/-- The local sign used in the odd-to-even step. For the source numerator the
scale `g` and bounds on the reciprocal roots come from its first coefficients. -/
theorem source_factored_sign {ι : Type*} (I : Finset ι) (s : ι → ℝ)
    (p : ℝ[X]) (a e g L M : ℝ) (ha : a < 0) (he : 0 < e) (hg : 0 < g)
    (hc : 3 * e ≤ 9 / 14) (hM : 0 ≤ M) (hMg : M / g < 1 / 30)
    (hs : ∀ i ∈ I, 0 ≤ s i) (hsum : (∑ i ∈ I, s i) / g ≤ 1 / 5)
    (hcoeff : L - ∑ i ∈ I, s i = g + M)
    (hp : p = C a * (1 - C L * X) * ∏ i ∈ I, (1 + C (s i) * X)) :
    let t := 3 * e / g
    (∀ i ∈ I, t * s i < 1) ∧
      (X * (1 - X) * p.derivative + (C (-e) + C (M + e) * X) * p).eval (-t) < 0 := by
  let t := 3 * e / g
  let z (i : ι) := s i / g
  let h := (L - ∑ i ∈ I, s i) / g
  let q := X * (1 - X) * p.derivative + (C (-e) + C (M + e) * X) * p
  have hzs : ∑ i ∈ I, z i = (∑ i ∈ I, s i) / g := by
    simp only [z, div_eq_mul_inv, Finset.sum_mul]
  have hh : 1 ≤ h := by
    dsimp [h]
    rw [hcoeff]
    exact (le_div_iff₀ hg).2 (by linarith)
  have hscale : g * (h + ∑ i ∈ I, z i) = L := by
    rw [hzs]
    dsimp [h]
    field_simp [hg.ne']
    ring
  have hscale_z (i : ι) : g * z i = s i := by
    dsimp [z]
    field_simp [hg.ne']
  have hp' : p = C a * (1 - C (g * (h + ∑ i ∈ I, z i)) * X) *
      ∏ i ∈ I, (1 + C (g * z i) * X) := by
    simpa only [hscale, hscale_z] using hp
  have hz (i : ι) (hi : i ∈ I) : 0 ≤ z i := div_nonneg (hs i hi) hg.le
  have hzs_bound : ∑ i ∈ I, z i ≤ 1 / 5 := hzs.trans_le hsum
  obtain ⟨hp_neg, hd⟩ := factored_derivative_bound I z p a e g h ha he hg hc hh hz hzs_bound hp'
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hmt : M * t < e / 10 := by
    have h := mul_lt_mul_of_pos_left hMg (show 0 < 3 * e by positivity)
    dsimp [t]
    convert h using 1 <;> ring
  have hratio := operator_ratio_pos e t (M * t) _ he ht hmt hd
  have hident : q.eval (-t) / p.eval (-t) = (1 + t) *
      (e * (-t * p.derivative.eval (-t) / (e * p.eval (-t)) - 1)) - M * t := by
    have hpn : p.eval (-t) ≠ 0 := hp_neg.ne
    simp only [q, eval_add, eval_mul, eval_sub, eval_one, eval_X, eval_C]
    field_simp [he.ne', hpn]
    ring
  have hq : q.eval (-t) < 0 := by
    have hquot : 0 < q.eval (-t) / p.eval (-t) := hident.symm ▸ hratio
    have hprod := mul_neg_of_pos_of_neg hquot hp_neg
    rwa [div_mul_cancel₀ _ hp_neg.ne] at hprod
  refine ⟨?_, hq⟩
  intro i hi
  have hz_bound := (Finset.single_le_sum hz hi).trans hzs_bound
  have hm := mul_le_mul_of_nonneg_right hc (hz i hi)
  have heq : t * s i = 3 * e * z i := by
    dsimp [t, z]
    ring
  rw [heq]
  linarith

end JacobiNegativeGap
