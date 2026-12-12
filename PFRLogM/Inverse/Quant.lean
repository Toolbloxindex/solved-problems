module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
The threshold a costs nine powers of the input parameter and the graph
density r costs 37. The difference doubling constant costs 384 powers before
applying the covering exponent. All estimates use real inequalities.
-/

namespace PFRLogM.Inverse
noncomputable section

theorem k_bound {η a r : ℝ} (hη : 0 < η) (hhalf : η ≤ 1/2)
    (ha : a = η^8/2) (hr : r = a^4/2) :
    η^9 ≤ a ∧ η^37 ≤ r ∧ η^384*(16384/r^10) ≤ 1 := by
  have ha' : η^9 ≤ a := by
    rw [ha,pow_succ]
    linarith [mul_le_mul_of_nonneg_left hhalf (pow_nonneg hη.le 8)]
  have hr' : η^37 ≤ r := by
    rw [hr,show 37=9*4+1 by decide,pow_succ,pow_mul]
    have h := pow_le_pow_left₀ (by positivity) ha' 4
    linarith [mul_le_mul_of_nonneg_left hhalf (show 0 ≤ (η^9)^4 by positivity)]
  have rp : 0 < r := lt_of_lt_of_le (by positivity) hr'
  refine ⟨ha',hr',?_⟩
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  calc
    _ = (η^37)^10 * (2*η)^14 := by ring
    _ ≤ r^10 * 1 := mul_le_mul (pow_le_pow_left₀ (by positivity) hr' 10)
      (pow_le_one₀ (by positivity) (by linarith)) (by positivity) (by positivity)
    _ = _ := mul_one _

theorem r_bound {p : ℕ} {η C K : ℝ} (hc : 1 ≤ C) (hη : 0 < η) (hhalf : η ≤ 1/2)
    (hk : 0 ≤ K) (hK : η^384*K ≤ 1) :
    η ^ ((Nat.clog 2 p:ℝ) + 384*C) * (p*K^C) ≤ 1 := by
  have hp : (p:ℝ) ≤ 2^(Nat.clog 2 p) := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) p
  have hl : η^(Nat.clog 2 p) * (p:ℝ) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans ?_
    rw [← mul_pow]
    exact pow_le_one₀ (by positivity) (by linarith)
  have he : (η^384 * K)^C ≤ 1 := Real.rpow_le_one (by positivity) hK (by linarith)
  rw [Real.mul_rpow (by positivity) hk] at he
  rw [Real.rpow_add hη,Real.rpow_natCast,show (384:ℝ) = ((384:ℕ):ℝ) by norm_num,
    Real.rpow_natCast_mul hη.le,mul_mul_mul_comm]
  exact (mul_le_of_le_one_left (by positivity) hl).trans he

theorem mean_bound {η a r R L : ℝ} (hη : 0 < η) (hhalf : η ≤ 1/2)
    (ha : η^9 ≤ a) (hr : η^37 ≤ r) (hp : 0 < R) (hR : η^L*R ≤ 1) :
    η^(((57:ℕ):ℝ) + L*((2:ℕ):ℝ)) ≤ a^2*r/(4*R^2) := by
  rw [le_div_iff₀ (by positivity),Real.rpow_add hη,Real.rpow_natCast,Real.rpow_mul_natCast hη.le]
  calc
    _ = ((η^9)^2*η^37) * ((2*η)^2 * (η^L*R)^2) := by ring
    _ ≤ ((η^9)^2*η^37) * 1 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) (by linarith))).trans
        (pow_le_one₀ (by positivity) hR)
    _ ≤ _ := by rw [mul_one]; gcongr

end
end PFRLogM.Inverse
