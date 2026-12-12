module

public import EvoMoranAsymptotics.Sensitivity

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

open Real Filter
namespace Rigidity

lemma overtake {d : ℝ} (hd : 0 < d) (C : ℝ) :
    ∀ᶠ y : ℝ in atTop, C * y < exp (d*y) := by
  filter_upwards [eventually_gt_atTop (4*C/d^2),eventually_gt_atTop 0] with y h hy
  rw [div_lt_iff₀ (by positivity)] at h
  have a : d*y/2 ≤ exp (d*y/2) := by linarith [add_one_le_exp (d*y/2)]
  have z := pow_le_pow_left₀ (by positivity) a 2
  rw [sq (exp _),← exp_add,add_halves] at z
  linarith only [z,mul_lt_mul_of_pos_right h hy]

lemma headroom {d : ℝ} (hd : 0 < d) (C : ℝ) :
    ∀ᶠ y : ℝ in atTop, C ≤ d*y ∧ C ≤ exp (d*y) := by
  filter_upwards [eventually_ge_atTop (C/d)] with y h
  rw [div_le_iff₀' hd] at h
  exact ⟨h,by linarith [add_one_le_exp (d*y)]⟩

lemma payable {d η ε : ℝ} (hd : 0 < d) (hp : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, ∀ U A H J : ℝ, 1 ≤ U → 1 ≤ H → A = U * exp (d*y) →
      A ≤ H → J ≤ 2*η*y → 0 ≤ J → (1/ε + J) * (U+U+2/H^3*A) < ε/2*A := by
  filter_upwards [overtake hd (8*(1/ε+2*η)/ε),eventually_ge_atTop 1] with y a hy
  intro U A H J hu hh ax hA hj nj
  have up := zero_lt_one.trans_le hu
  have hp' := zero_lt_one.trans_le hh
  have w : 2/H^3*A ≤ 2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [hA,le_self_pow₀ hh (n := 3) (by decide)]
  apply (mul_le_mul_of_nonneg_left (show U+U+2/H^3*A ≤ 4*U by linarith) (by positivity :
    0 ≤ 1/ε + J)).trans_lt
  rw [div_mul_eq_mul_div,div_lt_iff₀ hp] at a
  have b := mul_le_mul_of_nonneg_left hy (one_div_pos.mpr hp).le
  rw [ax]
  linarith only [mul_lt_mul_of_pos_right a up,mul_le_mul_of_nonneg_right b up.le,
    mul_le_mul_of_nonneg_right hj up.le]

lemma ceiling {η : ℝ} (he : 0 < η) :
    ∀ᶠ y : ℝ in atTop, η*y ≤ (⌈η*y⌉₊:ℝ) ∧ (⌈η*y⌉₊:ℝ) ≤ 2*η*y := by
  filter_upwards [eventually_ge_atTop (1/η)] with y hy
  rw [div_le_iff₀' he] at hy
  exact ⟨Nat.le_ceil _,by linarith [Nat.ceil_lt_add_one (show 0 ≤ η*y by linarith)]⟩

end Rigidity

end EvoMoranAsymptotics
