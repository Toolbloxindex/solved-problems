module

public import EvoMoranAsymptotics.GateProfit
public import EvoMoranAsymptotics.Excess

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

namespace Amplifier
variable {X Y : Type} [Fintype X] [Fintype Y] {m b : ℕ}
namespace Frame
variable (F : Frame X Y n m b)

open Real Filter
def pressure (r : ℝ) (m : ℕ) := log (1+(r-1)/2)/(m:ℝ)^3

lemma heat_pos (hr : 1 < r) (mp : 1 ≤ m) : 0 < pressure r m :=
  div_pos (log_pos (by linarith)) (by positivity)

lemma late_bound (hr : 1 < r) (mp : 1 ≤ m) :
    ∀ᶠ b : ℕ in atTop, b ≤ exp ((b-1:ℝ)*log r) ∧
      exp (-(b^2 * pressure r m / 2)) * (r*b * (102*(b:ℝ)^2)) ≤ (r-1)/b^2 := by
  let C := 1 + r*102/(r-1)
  have rp := zero_lt_one.trans hr
  have gp := sub_pos.mpr hr
  have cp : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  have pp := heat_pos hr mp
  have lp := log_pos hr
  have z : r*102 ≤ (r-1)*C^6 := by
    rw [← div_le_iff₀' gp]
    apply le_trans _ (le_self_pow₀ cp (by decide : 6 ≠ 0))
    unfold C
    linarith
  filter_upwards [eventually_ge_atTop (2:ℕ),
    tendsto_natCast_atTop_atTop.eventually (Rigidity.overtake (half_pos lp) 1),
    tendsto_natCast_atTop_atTop.eventually (Rigidity.overtake (show 0 < pressure r m / 12 by positivity)
      C)] with b hb a e
  have bp : (2:ℝ) ≤ b := by exact_mod_cast hb
  have p : (0:ℝ) < b := by linarith
  constructor
  · rw [one_mul] at a
    exact a.le.trans (exp_le_exp.mpr (by nlinarith))
  have g : C * b ≤ exp ((b:ℝ)^2*pressure r m/12) :=
    e.le.trans (exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_right (show (b:ℝ) ≤ b^2 by nlinarith) pp.le]))
  have v := pow_le_pow_left₀ (by have := zero_lt_one.trans_le cp; positivity) g 6
  rw [← exp_natCast_mul,mul_pow] at v
  norm_num at v
  rw [show (6:ℝ) * (b^2 * pressure r m / 12) = b^2 * pressure r m / 2 by ring] at v
  have u := mul_le_mul z (show (b:ℝ)^5 ≤ b^6 by
    exact pow_le_pow_right₀ (by linarith) (by decide)) (by positivity)
    (by have := zero_lt_one.trans_le cp; positivity)
  rw [exp_neg,inv_mul_eq_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [u,mul_le_mul_of_nonneg_left v gp.le]

lemma late (hr : 1 < r) (hs : b^2/(m:ℝ)^3 ≤ 2*((F.marked S).card:ℝ))
    (he : exp (-(b^2 * pressure r m / 2)) * (r*b * (102*(b:ℝ)^2)) ≤ (r-1)/b^2)
    (v : Fin n) : residual (F.bets r) S * (F.bets r v * deg F.graph v) ≤ (r-1)/b^2 := by
  have sub : (F.marked S).image F.core ⊆ S := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    exact (mem_filter.mp (mem_filter.mp hi).1).2
  have d : b^2 * pressure r m / 2 ≤ ∑ v ∈ S, log (1+F.bets r v) := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ =>
      log_nonneg (le_add_of_nonneg_right (F.bets_nn hr i))))
    rw [sum_image F.ci.injOn]
    have e (i) (hi : i ∈ F.marked S) : F.bets r (F.core i) = (r-1)/2 := by
      rw [F.bet_core,ite_eq_left (mem_filter.mp hi).2]
    apply le_trans _ (le_of_eq (sum_congr rfl fun i hi =>
      congrArg (fun z => log (1+z)) (e i hi).symm))
    rw [sum_const,nsmul_eq_mul,pressure]
    rw [show (b:ℝ)^2 * (log (1+(r-1)/2) / m^3) / 2 =
      b^2/(m:ℝ)^3 * log (1+(r-1)/2) / 2 by ring]
    linarith only [mul_le_mul_of_nonneg_right hs (log_pos (show 1 < 1+(r-1)/2 by linarith)).le]
  apply le_trans _ he
  apply mul_le_mul (exp_le_exp.mpr (neg_le_neg d)) _
    (mul_nonneg (F.bets_nn hr v) (F.positive _).le) (exp_pos _).le
  exact mul_le_mul (F.bets_max hr _) (F.all_bounds v).2 (F.positive _).le
    (mul_nonneg (zero_lt_one.trans hr).le (Nat.cast_nonneg _))

def errorFactor (r : ℝ) (m : ℕ) := 1 / stake r m + 4

lemma factor_positive (hr : 1 < r) (m : ℕ) : 0 < errorFactor r m :=
  add_pos (one_div_pos.mpr (stake_pos hr m)) (by norm_num)

lemma low_failure (h : Valid F.graph) (hr : 1 < r) (hm : Adequate r m)
    (hh : b ≤ exp ((b-1:ℝ)*log r))
    (he : exp (-(b^2 * pressure r m / 2)) * (r*b * (102*(b:ℝ)^2)) ≤ (r-1)/b^2)
    (y : Y) : failure F.graph r (F.low y) ≤ (1/stake r m+2)/b := by
  have bp : (0:ℝ) < b := by have := F.bp; positivity
  have sp := stake_pos hr m
  have z := product_test h hr (F.bets_nn hr) bp hh (fun T => by
    rcases le_total (2*((F.marked T).card:ℝ)) (b^2/(m:ℝ)^3) with e|e
    · exact Or.inl (F.ordinary hr hm e)
    · exact Or.inr (F.late hr e he)) (F.low y)
  rw [F.bet_low] at z
  have d := one_div_le_one_div_of_le (mul_pos sp bp)
    (le_add_of_nonneg_left zero_le_one)
  rw [failure,add_div,show 1/stake r m/(b:ℝ) = 1/(stake r m*b) by field_simp]
  linarith only [z,d]

end Frame
end Amplifier

end EvoMoranAsymptotics
