import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Algebraic certificate for the normalized coefficient bounds.
The permutation count and the identification of the correction with a
hypergeometric expectation are supplied by the written proof. -/

namespace SkewMergedLIS

theorem correction_bound (p1 p2 rest correction : ℝ)
    (hrest : 0 ≤ rest) (hmass : p1 + p2 + rest ≤ 1) (horder : p1 ≤ p2)
    (hcorrection : correction ≤ p1 + (2 / 3) * (p2 + rest)) :
    correction ≤ 5 / 6 := by
  linarith

private theorem small_gap (a b : ℝ) (ha : 2 ≤ a) (hb : 1 ≤ b) (hb4 : b ≤ 4) :
    (a ^ 2 - 1) * (a * b / ((a + 1) * (b + 1))) ^ 2 < (a - 1) ^ 2 := by
  have ha1 : 0 < a + 1 := by linarith
  have hb1 : 0 < b + 1 := by linarith
  have hden : 0 < ((a + 1) * (b + 1)) ^ 2 := by positivity
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ hden]
  have ha2 : 0 ≤ a ^ 2 - 4 := by nlinarith [mul_nonneg (show 0 ≤ a - 2 by linarith) (show 0 ≤ a + 2 by linarith)]
  have hinner : 0 < (a ^ 2 - 1) * (b + 1) ^ 2 - a ^ 2 * b ^ 2 := by
    calc
      0 < (a ^ 2 - 4) * (2 * b + 1) + b * (6 - b) + 3 := by
        have h₁ := mul_nonneg ha2 (show 0 ≤ 2 * b + 1 by linarith)
        have h₂ := mul_nonneg (show 0 ≤ b by linarith) (show 0 ≤ 6 - b by linarith)
        linarith
      _ = _ := by ring
  have ha3 : 0 < a ^ 2 - 1 := by linarith
  have hproduct := mul_pos ha3 hinner
  nlinarith only [hproduct]

private theorem large_gap (a b : ℝ) (ha : 2 ≤ a) (hb : 1 ≤ b) :
    (a ^ 2 - 1) * (a * b / ((a + 1) * (b + 1))) ^ 2 < (a - 5 / 6) ^ 2 := by
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have ha1 : 0 < a + 1 := by linarith
  have hb1 : 0 < b + 1 := by linarith
  have ha2 : 0 ≤ a ^ 2 - 1 := by nlinarith [mul_nonneg (show 0 ≤ a - 2 by linarith) (show 0 ≤ a + 2 by linarith)]
  have hratio : a * b / ((a + 1) * (b + 1)) ≤ a / (a + 1) := by
    apply (div_le_div_iff₀ (mul_pos ha1 hb1) ha1).2
    have hprod := mul_nonneg ha0 (le_of_lt ha1)
    nlinarith only [hprod]
  calc
    _ ≤ (a ^ 2 - 1) * (a / (a + 1)) ^ 2 := by
      gcongr
    _ < _ := by
      rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < (a + 1) ^ 2)]
      have hshift : 0 ≤ a - 2 := by linarith
      have hpoly : 0 < 12 * (a - 2) ^ 3 + 49 * (a - 2) ^ 2 + 42 * (a - 2) + 9 := by positivity
      nlinarith only [hpoly]

/-- The normalized hypergeometric bounds suffice for the exact strict inequality. -/
theorem strict_of_bounds (a b center left right scale : ℝ)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hscale : 0 < scale)
    (hright0 : 0 ≤ right)
    (hleft : left ≤ scale * (a - 1) * (a / (b + 1)) ^ 2)
    (hright : right ≤ scale * (a + 1) * (b / (a + 1)) ^ 2)
    (hcenterSmall : scale * (a - 1) ≤ center)
    (hcenterLarge : 5 ≤ b → scale * (a - 5 / 6) ≤ center)
    (hbCases : b ≤ 4 ∨ 5 ≤ b) : left * right < center ^ 2 := by
  have ha1 : 0 < a + 1 := by linarith
  have hb1 : 0 < b + 1 := by linarith
  have ha2 : 0 ≤ a - 1 := by linarith
  have ha3 : 0 ≤ a - 5 / 6 := by linarith
  have hprod := mul_le_mul hleft hright hright0 (by positivity : 0 ≤ scale * (a - 1) * (a / (b + 1)) ^ 2)
  have hbase : left * right ≤ scale ^ 2 * ((a ^ 2 - 1) * (a * b / ((a + 1) * (b + 1))) ^ 2) := by
    calc
      _ ≤ _ := hprod
      _ = _ := by
        field_simp [ne_of_gt ha1, ne_of_gt hb1]
        ring
  rcases hbCases with hb4 | hb5
  · calc
      _ ≤ _ := hbase
      _ < scale ^ 2 * (a - 1) ^ 2 := mul_lt_mul_of_pos_left (small_gap a b ha hb hb4) (by positivity)
      _ = (scale * (a - 1)) ^ 2 := by ring
      _ ≤ _ := by gcongr
  · have hcl := hcenterLarge hb5
    have hcl0 : 0 ≤ scale * (a - 5 / 6) := mul_nonneg hscale.le ha3
    calc
      _ ≤ _ := hbase
      _ < scale ^ 2 * (a - 5 / 6) ^ 2 := mul_lt_mul_of_pos_left (large_gap a b ha hb) (by positivity)
      _ = (scale * (a - 5 / 6)) ^ 2 := by ring
      _ ≤ _ := by gcongr

#print axioms correction_bound
#print axioms strict_of_bounds

end SkewMergedLIS
