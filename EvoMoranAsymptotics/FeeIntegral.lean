module

public import EvoMoranAsymptotics.ProfileIntegral

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

open Real intervalIntegral
open MeasureTheory (volume)

namespace Path
def chargeAt (r : ℝ) (j k : ℕ) :=
  if k = 0 then 0 else ((j:ℝ)+k) * profile r (j / (j+k))

lemma charge_bound (hr : 1 < r) (j k : ℕ) (a : ℝ) (ha : r < a) :
    chargeAt r j k ≤ j * log a + k * log (Gamma r a) := by
  unfold chargeAt
  split
  next e =>
    subst k
    rw [Nat.cast_zero,zero_mul,add_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (log_nonneg (hr.trans ha).le)
  next e =>
    have kp : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero e
    have d : 0 < (j:ℝ) + k := by positivity
    have h := profile_min hr (show (j:ℝ)/(j+k) ∈ Set.Ico (0:ℝ) 1 from
      ⟨by positivity, (div_lt_one d).mpr (by linarith)⟩) ha
    apply (mul_le_mul_of_nonneg_left h d.le).trans
    rw [fee_gamma hr ha]
    exact le_of_eq (by field_simp; ring)

lemma rectangle (hr : 1 < r) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    (∫ z in x..y, profile r z) ≤ (y-x) * profile r x := by
  have int : IntervalIntegrable (profile r) volume x y :=
    AntitoneOn.intervalIntegrable (by
      rw [Set.uIcc_of_le hxy]
      exact (profile_decreases hr).mono (Set.Icc_subset_Icc hx hy))
  apply le_trans (b := ∫ _ in x..y, profile r x)
  · apply integral_mono_on hxy int intervalIntegrable_const
    exact fun z hz => profile_decreases hr ⟨hx,hxy.trans hy⟩
      ⟨hx.trans hz.1,hz.2.trans hy⟩ hz.1
  · rw [integral_const,smul_eq_mul]

lemma fees_lower (hr : 1 < r) (j k : ℕ) :
    ((j:ℝ)+k)^2 * (∫ z in ((j:ℝ)/(j+k))..1, profile r z) ≤ fees (chargeAt r) j k := by
  induction k generalizing j with
  | zero =>
    by_cases e : j = 0
    · simp [e,fees]
    simp [e,fees]
  | succ k ih =>
    let d := (j:ℝ)+((k:ℝ)+1)
    have dp : 0 < d := by unfold d; positivity
    let x := (j:ℝ)/d
    let y := ((j:ℝ)+1)/d
    have hx : 0 ≤ x := by unfold x; positivity
    have hxy : x ≤ y := div_le_div_of_nonneg_right (by linarith) dp.le
    have hy : y ≤ 1 := (div_le_one dp).mpr (by unfold d; linarith)
    have int {a b : ℝ} (p : 0 ≤ a) (q : a ≤ b) (z : b ≤ 1) :
        IntervalIntegrable (profile r) volume a b :=
      AntitoneOn.intervalIntegrable (by
        rw [Set.uIcc_of_le q]
        exact (profile_decreases hr).mono (Set.Icc_subset_Icc p z))
    rw [fees,chargeAt,ite_eq_right (Nat.succ_ne_zero _),Nat.cast_succ]
    change d^2 * (∫ z in x..1, profile r z) ≤ d * profile r x + _
    rw [← integral_add_adjacent_intervals (int hx hxy hy)
      (int (hx.trans hxy) hy le_rfl),mul_add]
    apply add_le_add
    · apply (mul_le_mul_of_nonneg_left (rectangle hr hx hxy hy) (sq_nonneg d)).trans
      rw [← mul_assoc,show d^2 * (y-x) = d by unfold x y; field_simp; ring]
    · specialize ih (j+1)
      rw [Nat.cast_succ,show (j:ℝ)+1+k = d by unfold d; ring] at ih
      exact ih

theorem order_inequality (h : Valid G) (hr : 1 < r) {t : Fin n → ℝ}
    (ht : ∀ i, t i = 0 ∨ 1 ≤ t i) {v : Fin n} {x B L : ℝ}
    (path : route G r t L v x) (hv : 0 < t v) (hb : x ≤ B) :
    ∃ k : ℕ, log (deg G v) - log L ≤
      ((k:ℝ)+1) * log (B / (k+1)) - k^2 * I r := by
  obtain ⟨k,d⟩ := product_bound h hr ht (charge_bound hr) path hv hb
  refine ⟨k,d.trans (sub_le_sub le_rfl ?_)⟩
  simpa only [Nat.cast_zero,zero_add,zero_div,profile_integral hr] using fees_lower hr 0 k
end Path

end EvoMoranAsymptotics
