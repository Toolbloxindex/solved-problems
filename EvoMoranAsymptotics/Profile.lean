module

public import EvoMoranAsymptotics.SharpScale
public import EvoMoranAsymptotics.PathProduct

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

open Real
open Set (Icc Ico Ioo left_mem_Icc right_mem_Icc)
variable {x a : ℝ}

lemma root_id (hr : 1 < r) (hx : x ∈ Icc (0:ℝ) 1) :
    1 < A r x ∧ A r x ^ 2 + 1 = 2 * u r x * A r x := by
  have b := (u_range hr hx).1
  have d := sq_sqrt (show 0 ≤ u r x ^ 2 - 1 by nlinarith)
  unfold A
  exact ⟨lt_add_of_lt_of_nonneg b (sqrt_nonneg _),by linarith⟩

lemma root_gt (hr : 1 < r) (hx : x ∈ Ico (0:ℝ) 1) : r < A r x := by
  obtain ⟨ha,e⟩ := root_id hr ⟨hx.1,hx.2.le⟩
  have rp := zero_lt_one.trans hr
  have d : 0 < (r^2-1)*(1-x) := mul_pos (by nlinarith) (sub_pos.mpr hx.2)
  have f : 0 < 2 * r * u r x - r^2 - 1 := by
    have z : 2 * r * u r x - r^2 - 1 = (r^2-1)*(1-x) := by
      unfold u
      field_simp
      ring
    rwa [z]
  have z : 0 < (A r x-r)*(A r x*r-1) := by
    linarith only [mul_pos (zero_lt_one.trans ha) f,congrArg (fun y => r*y) e]
  exact sub_pos.mp (pos_of_mul_pos_left z (by nlinarith))

def premium (r a : ℝ) := log (r*a-1) - log (a-r)
def fee (r x a : ℝ) := log a + (1-x) * premium r a
def profile (r x : ℝ) := fee r x (A r x)
def rateSlope (r x a : ℝ) := 1/a + (1-x)*(r/(r*a-1)-1/(a-r))

lemma premium_pos (hr : 1 < r) (ha : r < a) : 0 < premium r a := by
  apply sub_pos.mpr
  exact log_lt_log (sub_pos.mpr ha) (by nlinarith)

lemma fee_gamma (hr : 1 < r) (ha : r < a) (x : ℝ) :
    fee r x a = x * log a + (1-x) * log (Gamma r a) := by
  have ap := (zero_lt_one.trans hr).trans ha
  have b : 0 < r*a-1 := by nlinarith
  have d := sub_pos.mpr ((div_lt_one ap).mpr ha)
  rw [Gamma,log_div b.ne' d.ne',
    show (1-r/a) = (a-r)/a by rw [sub_div,div_self ap.ne'],
    log_div (sub_pos.mpr ha).ne' ap.ne']
  unfold fee premium
  ring

lemma fee_deriv (hr : 1 < r) (ha : r < a) (x : ℝ) :
    HasDerivAt (fee r x) (rateSlope r x a) a := by
  have ap := (zero_lt_one.trans hr).trans ha
  have b : 0 < r*a-1 := by nlinarith
  have z := (hasDerivAt_id' a)
  have t := ((z.const_mul r).sub_const 1).log b.ne'
  have w := (z.sub_const r).log (sub_pos.mpr ha).ne'
  have zz := (z.log ap.ne').add ((t.sub w).const_mul (1-x))
  simp only [mul_one] at zz
  exact zz

lemma slope_id (hr : 1 < r) (ha : r < a) (hx : x ∈ Icc (0:ℝ) 1) :
    rateSlope r x a * (a*(r*a-1)*(a-r)*A r x) = r*(a-A r x)*(a*A r x-1) := by
  have ap := (zero_lt_one.trans hr).trans ha
  have b : 0 < r*a-1 := by nlinarith
  have c := sub_pos.mpr ha
  have e := (root_id hr hx).2
  calc
    _ = ((r*a-1)*(a-r) + (1-x) * (a*r*(a-r) - a*(r*a-1))) * A r x := by
      unfold rateSlope
      generalize r*a-1 = z at b ⊢
      generalize a-r = w at c ⊢
      field_simp
    _ = r * (a^2 + 1 - 2*u r x*a) * A r x := by
      have rp := zero_lt_one.trans hr
      unfold u
      field_simp
      ring
    _ = _ := by linarith only [congrArg (fun y => r*a*y) e]

lemma slope_sign (hr : 1 < r) (ha : r < a) (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ c : ℝ, 0 < c ∧ rateSlope r x a = c * (a-A r x) := by
  have h := (root_id hr hx).1
  have rp := zero_lt_one.trans hr
  have ap := rp.trans ha
  have bp : 0 < r*a-1 := by nlinarith
  have tp : 0 < a*A r x-1 := by nlinarith
  have p := mul_pos (mul_pos (mul_pos ap bp) (sub_pos.mpr ha)) (A_pos hr hx)
  refine ⟨r * (a*A r x-1) / _, div_pos (mul_pos rp tp) p,?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff p.ne',slope_id hr ha hx]
  ring

theorem profile_min (hr : 1 < r) (hx : x ∈ Ico (0:ℝ) 1) (ha : r < a) :
    profile r x ≤ fee r x a := by
  have hu := root_gt hr hx
  have hd : ∀ b, r < b → HasDerivAt (fee r x) (rateSlope r x b) b :=
    fun _ e => fee_deriv hr e x
  have cmp (b c : ℝ) (hb : r < b) (h : b < c) :
      ∃ y ∈ Ioo b c, rateSlope r x y = (fee r x c - fee r x b)/(c-b) :=
    exists_hasDerivAt_eq_slope _ _ h
      (fun z hz => (hd z (hb.trans_le hz.1)).continuousAt.continuousWithinAt)
      (fun z hz => hd z (hb.trans hz.1))
  unfold profile
  rcases lt_trichotomy a (A r x) with h|h|h
  · obtain ⟨y,hy,d⟩ := cmp _ _ ha h
    obtain ⟨c,p,e⟩ := slope_sign hr (ha.trans hy.1) ⟨hx.1,hx.2.le⟩
    rw [eq_div_iff (sub_pos.mpr h).ne',e] at d
    linarith only [d,mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg p (sub_neg.mpr hy.2))
      (sub_pos.mpr h)]
  · rw [h]
  · obtain ⟨y,hy,d⟩ := cmp _ _ hu h
    obtain ⟨c,p,e⟩ := slope_sign hr (hu.trans hy.1) ⟨hx.1,hx.2.le⟩
    rw [eq_div_iff (sub_pos.mpr h).ne',e] at d
    linarith only [d,mul_pos (mul_pos p (sub_pos.mpr hy.1)) (sub_pos.mpr h)]

end EvoMoranAsymptotics
