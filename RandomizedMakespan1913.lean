module

public import RandomizedMakespan1913.UpperBound
public import RandomizedMakespan1913.LowerBound

@[expose] public section

/-!
# A 1.913-Competitive Randomized Online Algorithm for Makespan Minimization on Identical Machines

Master hub module re-exporting all definitions, supporting lemmas, pure-kernel certificates,
and main theorems:

* `RandomizedMakespan1913.alg1913_competitive`: the `(11/20, 9/20)` mixture of the two
  coordinated deterministic schedules `schedA` and `schedB` is `1913 / 1000`-competitive
  for all `m ≥ 10000`.
* `RandomizedMakespan1913.thm_upper_1913` (Theorem 1): `R_m m ≤ 1913 / 1000` for all `m ≥ 10000`.
* `RandomizedMakespan1913.thm_lower_158337` (Theorem 2):
  `9896104151 / 6250000000 - 1 / (m : ℝ) ≤ R_m m` for all `m ≥ 10000`.
* `RandomizedMakespan1913.cor_asymptotic_bounds`:
  `9896104151 / 6250000000 ≤ liminf R_m ≤ limsup R_m ≤ 1913 / 1000`.
-/

namespace RandomizedMakespan1913

/-- Asymptotic corollary of Theorems 1 and 2:
`1.58337666416 ≤ liminf_{m → ∞} R_m ≤ limsup_{m → ∞} R_m ≤ 1.913`. -/
theorem cor_asymptotic_bounds :
    (9896104151 : ℝ) / 6250000000 ≤ Filter.liminf R_m Filter.atTop ∧
    Filter.liminf R_m Filter.atTop ≤ Filter.limsup R_m Filter.atTop ∧
    Filter.limsup R_m Filter.atTop ≤ 1913 / 1000 := by
  have hbdd_above : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop R_m :=
    ⟨2, Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨1, fun m hm => R_m_le_two hm⟩)⟩
  have hbdd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop R_m :=
    ⟨1, Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨1, fun m hm => one_le_R_m hm⟩)⟩
  refine ⟨?_, ?_, ?_⟩
  · refine le_of_forall_lt_imp_le_of_dense (fun b hb => ?_)
    refine Filter.le_liminf_of_le hbdd_above.isCoboundedUnder_ge ?_
    have hε : 0 < (9896104151 : ℝ) / 6250000000 - b := sub_pos.mpr hb
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine Filter.eventually_atTop.mpr ⟨max 10000 (N + 1), fun m hm => ?_⟩
    have hm10k : 10000 ≤ m := le_trans (le_max_left _ _) hm
    have hmN : N + 1 ≤ m := le_trans (le_max_right _ _) hm
    have hlow := thm_lower_158337 m hm10k
    have hdiv_le : 1 / (m : ℝ) ≤ 1 / ((N : ℝ) + 1) := by
      have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hcast : (N : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hmN
      exact one_div_le_one_div_of_le hpos hcast
    linarith only [hlow, hdiv_le, hN]
  · exact Filter.liminf_le_limsup hbdd_above hbdd_below
  · exact Filter.limsup_le_of_le hbdd_below.isCoboundedUnder_le
      (Filter.eventually_atTop.mpr ⟨10000, fun m hm => thm_upper_1913 m hm⟩)

end RandomizedMakespan1913
