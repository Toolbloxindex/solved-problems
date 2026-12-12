module

public import EvoMoranAsymptotics.Growth

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

open Filter Real Construction

lemma log_depth_bound {i : ℕ} (e : (available n).Nonempty) (hi : i = (available n).max' e)
    (hn : 2 ≤ n) (hi4 : 4 ≤ i) :
    log n ≤ 240 * (i:ℝ)^2 * log (log n) := by
  obtain ⟨_,B,hB,hpow,_⟩ := fits_bound (universal_fits e) (by omega) hn
  rw [← hi] at hpow
  have two : (2:ℝ)^(i+2) ≤ n := by
    exact_mod_cast (Nat.pow_le_pow_left (by omega : 2 ≤ B) (i+2)).trans hpow
  have t := log_le_log (by positivity) two
  rw [log_pow] at t
  push_cast at t
  have i4 : 4 ≤ (i:ℝ) := by exact_mod_cast hi4
  have a : (1:ℝ)/2 ≤ log 2 := by
    have := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at this ⊢
    linarith
  have b : ((i:ℝ)+2) * (1/2) ≤ log n :=
    (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (i:ℝ)+2)).trans t
  have c : (i:ℝ)+3 ≤ (log n)^2 := by
    have sq := pow_le_pow_left₀ (by positivity) b 2
    nlinarith
  have d := log_le_log (by positivity) c
  rw [log_pow] at d
  norm_num at d
  have pos := log_nonneg (by linarith : 1 ≤ log n)
  apply (height_log e hi hn).trans
  apply le_trans (mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ 30 * ((i:ℝ)+3)^2))
  have g := pow_le_pow_left₀ (by positivity) (show (i:ℝ)+3 ≤ 2*i by linarith) 2
  linarith only [mul_le_mul_of_nonneg_right g pos]

theorem universal_rate (hr : 1 < r) :
    ∀ᶠ n : ℕ in atTop, log (n * rho (universalGraph n) r) ≤
      64 * √(log n * log (log n)) := by
  obtain ⟨j,hj⟩ := exists_nat_gt (max r 4)
  have jr := (le_max_left r 4).trans_lt hj
  have j4 : 4 < j := by exact_mod_cast (le_max_right r 4).trans_lt hj
  filter_upwards [eventually_ge_atTop j,eventually_ge_atTop (start j)] with n hn hs
  have mem : j ∈ available n := mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,hs⟩
  have e : (available n).Nonempty := ⟨_,mem⟩
  let i := (available n).max' e
  have ji : j ≤ i := le_max' _ _ mem
  have i4 : 4 ≤ i := by omega
  have n2 : 2 ≤ n := by omega
  have ir : r ≤ (i:ℝ) := jr.le.trans (by exact_mod_cast ji)
  have b := log_depth_bound e (i := i) rfl n2 i4
  obtain ⟨nonneg,p⟩ := universal_estimate n2 hr ((available n).max'_mem e) ir
  have l := log_nonneg (by exact_mod_cast (show 1 ≤ n by omega) : (1:ℝ) ≤ n)
  have ip : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
  let x := log (n * rho (universalGraph n) r)
  change (i:ℝ) * x ≤ _ at p
  have q := pow_le_pow_left₀ (mul_nonneg ip.le nonneg) p 2
  have z : (x / 64)^2 ≤ log n * log (log n) := by
    apply le_of_mul_le_mul_left _ (pow_pos ip 2)
    linarith only [q,mul_le_mul_of_nonneg_right b l,sq_nonneg (log n)]
  rw [mul_comm (64:ℝ), ← div_le_iff₀ (by norm_num : (0:ℝ) < 64)]
  exact le_sqrt_of_sq_le z

theorem minimum_exponent (hr : 1 < r) :
    Tendsto (fun n : ℕ => log (n * p_min n r) / log n) atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (universal_suppression hr) ?_ ?_
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    obtain ⟨G,hG,e⟩ := (minimum_attained hn r).1
    rw [← e]
    exact div_nonneg (log_nonneg (mass_ge_one ⟨hn,hG⟩ hr))
      (log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    obtain ⟨⟨G,hG,e⟩,le⟩ := minimum_attained hn r
    rw [← e] at le ⊢
    refine div_le_div_of_nonneg_right (log_le_log (zero_lt_one.trans_le
      (mass_ge_one ⟨hn,hG⟩ hr)) ?_) (log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
    exact mul_le_mul_of_nonneg_left (le _ (universal_connected hn)) (by positivity)

end EvoMoranAsymptotics
