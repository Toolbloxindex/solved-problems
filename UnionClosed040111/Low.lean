module

public import UnionClosed040111.Scalar
public import UnionClosed040111.LowChecks

@[expose] public section

namespace UnionClosed040111
open Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000

def bonusShape (x : ℝ) := x*√(1-x^2)
def singleRate (x y : ℝ) := (x*(1-y)+y*(1-x))/(1-x*y)

lemma bonus_pointwise {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    2/3*bonusShape x*bonusShape y ≤ B₀ (x*y) := by
  have hh : x*y ∈ Set.Icc (0:ℝ) 1 := ⟨mul_nonneg hx.1 hy.1,
    (mul_le_of_le_one_left hy.1 hx.2).trans hy.2⟩
  have h1 : 0 ≤ 1 - x^2 := by nlinarith [hx.1,hx.2]
  have h2 : 0 ≤ 1 - y^2 := by nlinarith [hy.1,hy.2]
  have h3 : √(1-x^2)*√(1-y^2) ≤ 1-x*y := by
    rw [← sqrt_mul h1, sqrt_le_iff]
    exact ⟨sub_nonneg.mpr hh.2, by nlinarith [sq_nonneg (x-y)]⟩
  apply le_trans _ (B₀_quadratic hh)
  unfold bonusShape
  linarith [mul_le_mul_of_nonneg_left h3 hh.1]

lemma h_lower_parabola {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    x*(1-x) ≤ binEntropy x := by
  rcases hx.1.eq_or_lt with he|ha
  · simp [← he]
  rcases hx.2.eq_or_lt with he|hb
  · simp [he]
  have h1 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos ha) ha.le
  have h2 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (sub_pos.mpr hb))
    (sub_nonneg.mpr hb.le)
  simp only [binEntropy_log_inv,log_inv]
  nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hb.le)]

lemma single_rate_bounds {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (h : x*y < 1) :
    x ≤ singleRate x y ∧ singleRate x y ≤ 1 := by
  unfold singleRate
  rw [le_div_iff₀ (sub_pos.mpr h),div_le_iff₀ (sub_pos.mpr h)]
  constructor
  · nlinarith [mul_nonneg hy.1 (sq_nonneg (1-x))]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2)]

lemma single_root {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (h : x*y < 1) :
    √(1-x^2) * √(1-y) ≤ √(1-singleRate x y ^ 2) := by
  have hxy := mul_nonneg hx.1 hy.1
  have hh := single_rate_bounds hx hy h
  have hu : 0 ≤ 1-x^2 := by nlinarith [hx.1,hx.2]
  have he : (1-singleRate x y)*(1-x*y) = (1-x)*(1-y) := by
    unfold singleRate
    rw [sub_mul,div_mul_cancel₀ _ (sub_pos.mpr h).ne']
    ring
  have hs : (1-x)*(1-y) ≤ 1-singleRate x y := by
    rw [← he]
    nlinarith [mul_nonneg hxy (sub_nonneg.mpr hh.2)]
  rw [← sqrt_mul hu]
  apply sqrt_le_sqrt
  linarith [mul_le_mul hs (add_le_add_right hh.1 1) (by linarith [hx.1])
    (sub_nonneg.mpr hh.2)]

lemma half_bonus {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (h : x*y < 1) :
    bonusShape x*(1-y-binEntropy y) ≤ x*(1-y)*√(1-singleRate x y^2) := by
  have hn := sub_nonneg.mpr hy.2
  have hs : 1-y-binEntropy y ≤ (1-y)*√(1-y) := by
    have hr : 1-y ≤ √(1-y) := by
      nlinarith [sq_sqrt hn,sqrt_nonneg (1-y),mul_nonneg hy.1 hn]
    nlinarith [h_lower_parabola hy,mul_le_mul_of_nonneg_left hr hn]
  have hp := mul_nonneg hx.1 (sqrt_nonneg (1-x^2))
  unfold bonusShape
  linarith [mul_le_mul_of_nonneg_left hs hp,
    mul_le_mul_of_nonneg_left (single_root hx hy h) (mul_nonneg hx.1 hn)]

theorem rate_bonus {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) :
    bonusShape x*(1-y-binEntropy y) + bonusShape y*(1-x-binEntropy x) ≤
      (1-x*y)*bonusShape (singleRate x y) := by
  rcases ((mul_le_of_le_one_left hy.1 hx.2).trans hy.2).eq_or_lt with he|h
  · have hx1 : x = 1 := by nlinarith [hx.1,hx.2,hy.2]
    have hy1 : y = 1 := by nlinarith [hy.1,hy.2,hx.2]
    simp [hx1,hy1,bonusShape]
  have hs := half_bonus hy hx (by rwa [mul_comm])
  rw [show singleRate y x = singleRate x y by unfold singleRate; rw [add_comm,mul_comm y x]] at hs
  change _ ≤ (1-x*y)*(singleRate x y * √(1-singleRate x y^2))
  rw [← mul_assoc, show (1-x*y)*singleRate x y =
      x*(1-y)+y*(1-x) from mul_div_cancel₀ _ (sub_pos.mpr h).ne',add_mul]
  exact add_le_add (half_bonus hx hy h) hs

private lemma low_numeric {z m k e : ℝ}
    (hz : 0 ≤ z) (hm : 59889/100000 ≤ m) (hzm : z ≤ 13/100*m)
    (hk : k ∈ Set.Icc (0:ℝ) (3/2)) (he : e ≤ 3/10000) :
    (3-3/2*(13/100))*m + k*(278/1000-15/10000)^2 ≤
    3*m - 3/2*z + k*(max (√z-√e/12) 0)^2 := by
  have hd : √e/12 ≤ 15/10000 := by
    rw [div_le_iff₀ (by norm_num), sqrt_le_iff]
    constructor <;> linarith
  have h1 : (278/1000-15/10000)^2 ≤ (max (√z-√e/12) 0)^2 + (13/100*m-z) := by
    rcases le_total (√z) (278/1000) with h|h
    · have h2 : (√z-15/10000)^2 ≤ (max (√z-√e/12) 0)^2 + (15/10000)^2 := by
        by_cases h3 : 0 ≤ √z - 15/10000
        · have hs : √z-15/10000 ≤ max (√z-√e/12) 0 :=
            (by linarith : √z-15/10000 ≤ √z-√e/12).trans (le_max_left _ _)
          nlinarith [pow_le_pow_left₀ h3 hs 2]
        · nlinarith [sqrt_nonneg z,sq_nonneg (max (√z-√e/12) 0)]
      nlinarith [sq_sqrt hz]
    · have hs : 278/1000-15/10000 ≤ max (√z-√e/12) 0 :=
        (by linarith : 278/1000-15/10000 ≤ √z-√e/12).trans (le_max_left _ _)
      linarith [pow_le_pow_left₀ (by norm_num) hs 2]
  nlinarith [mul_le_mul_of_nonneg_left h1 hk.1,
    mul_le_mul_of_nonneg_right hk.2 (sub_nonneg.mpr hzm)]

def coefficient (m : ℝ) := 8*(1-m-3/10000)^2 / (3*(1-m^2)*(21/25)^2)

theorem low_finish {m z e bonus : ℝ} (hm : 59889/100000 ≤ m)
    (he : e ≤ 3/10000) (hz : 0 ≤ z) (hzm : z ≤ 13/100*m)
    (hb : 0 ≤ bonus) (hbonus : m ≤ 65/100 →
      coefficient m * (max (√z-√e/12) 0)^2 ≤ bonus) :
    7/4*(1+1/10000000) < 3*m-3/2*z+bonus := by
  by_cases hu : m ≤ 65/100
  · have hn : 0 < 3*(1-m^2)*(21/25)^2 := by nlinarith
    by_cases h : m ≤ 605/1000
    · have hc : 925/1000 ≤ coefficient m := by
        apply (le_div_iff₀ hn).mpr
        nlinarith [sq_nonneg (m-605/1000)]
      linarith [low_numeric hz hm hzm (show (925:ℝ)/1000 ∈ Set.Icc 0 (3/2) by
        constructor <;> norm_num) he, hbonus hu,
        mul_le_mul_of_nonneg_right hc (sq_nonneg (max (√z-√e/12) 0))]
    · have hc : 4/5 ≤ coefficient m := by
        apply (le_div_iff₀ hn).mpr
        nlinarith [sq_nonneg (m-65/100)]
      linarith [low_numeric hz hm hzm (show (4:ℝ)/5 ∈ Set.Icc 0 (3/2) by
        constructor <;> norm_num) he, hbonus hu,
        mul_le_mul_of_nonneg_right hc (sq_nonneg (max (√z-√e/12) 0))]
  · linarith

end
end UnionClosed040111
