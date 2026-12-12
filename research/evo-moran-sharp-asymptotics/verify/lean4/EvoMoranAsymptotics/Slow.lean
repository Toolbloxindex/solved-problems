module

public import EvoMoranAsymptotics.Replacement

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

lemma access_nonneg (G : Graph n) (v : Fin n) : 0 ≤ access G v := by
  apply sum_nonneg
  intro u _
  have := theta_nonneg G u
  exact mul_nonneg (arrow_nonneg _ _ _) (by positivity)

lemma access_sum (h : Valid G) (hr : 1 < r) :
    ∑ v, access G v ≤ r * (n * extinction G r) := by
  have hp := zero_lt_one.trans hr
  unfold access
  rw [sum_comm, ← failure_sum h, mul_sum]
  apply sum_le_sum
  intro u _
  rw [← sum_mul]
  change theta G u * (1 / (1 + theta G u)) ≤ _
  have hn := theta_nonneg G u
  have he := failure_nonneg h hp u
  have a : theta G u * (1 - failure G r u) ≤ r * failure G r u := by
    rw [failure, sub_sub_cancel, singleton_balance h hp]
    exact mul_le_mul_of_nonneg_left (gain_bound h r hp _ _) hp.le
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
  have b := mul_le_mul_of_nonneg_right hr.le (mul_nonneg hn he)
  linarith only [a,b]

lemma half_small {w : Fin n → ℝ} {a : ℝ} (ha : 0 < a) (hw : ∀ v, 0 ≤ w v)
    (hs : ∑ v, w v ≤ n * a) :
    ∃ U : State n, n ≤ 2 * U.card ∧ ∀ v ∈ U, w v ≤ 2 * a := by
  let U := univ.filter (fun v => w v ≤ 2 * a)
  refine ⟨U, ?_, fun v hv => (mem_filter.mp hv).2⟩
  have bd : (Uᶜ.card : ℝ) * (2 * a) ≤ n * a := by
    calc
      _ = ∑ _v ∈ Uᶜ, 2 * a := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ v ∈ Uᶜ, w v := sum_le_sum fun v hv => le_of_not_ge
        (fun e => (mem_compl.mp hv) (mem_filter.mpr ⟨mem_univ _,e⟩))
      _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun v _ _ => hw v)).trans hs
  have e : (Uᶜ.card : ℝ) * 2 ≤ n :=
    le_of_mul_le_mul_right (by rw [mul_assoc]; exact bd) ha
  have ei : Uᶜ.card * 2 ≤ n := by exact_mod_cast e
  rw [card_compl,Fintype.card_fin] at ei
  omega

def slowConstant (r : ℝ) := 128 * r ^ 3

theorem slow_vertices (h : Valid G) (hr : 1 < r) :
    ∃ U : State n, n ≤ 2 * U.card ∧
      ∀ v ∈ U, theta G v ≤ slowConstant r * extinction G r ^ 2 := by
  have hp := zero_lt_one.trans hr
  have he := extinction_pos h hp
  have cr : 128 ≤ slowConstant r := by
    have := one_le_pow₀ hr.le (n := 3)
    unfold slowConstant
    linarith
  by_cases small : extinction G r ≤ 1 / 8
  · let w := fun v => r * failure G r v + access G v
    have pos (v : Fin n) : 0 ≤ w v :=
      add_nonneg (mul_nonneg hp.le (failure_nonneg h hp v)) (access_nonneg G v)
    have sum : ∑ v, w v ≤ n * (2 * r * extinction G r) := by
      unfold w
      rw [sum_add_distrib, ← mul_sum, failure_sum h]
      linarith only [access_sum h hr]
    obtain ⟨U,hu,hv⟩ := half_small (by positivity) pos sum
    refine ⟨U,hu,fun v hv' => ?_⟩
    have b := hv v hv'
    unfold w at b
    have f := failure_nonneg h hp v
    have a := access_nonneg G v
    have ef : failure G r v ≤ 4 * extinction G r :=
      le_of_mul_le_mul_left (by linarith only [b,a]) hp
    have ea : access G v ≤ 4 * r * extinction G r := by
      linarith only [b,mul_nonneg hp.le f]
    have q : 1/2 ≤ fixationProb G r {v} := by unfold failure at ef; linarith
    have d := mul_le_mul_of_nonneg_left q (theta_nonneg G v)
    have e := mul_le_mul_of_nonneg_left (mul_le_mul ef ea a (by positivity)) (sq_nonneg r)
    unfold slowConstant
    linarith only [d,e,replacement_bound h hr v,show 0 ≤ r^3 * extinction G r ^ 2 by positivity]
  · obtain ⟨U,hu,hv⟩ := half_small zero_lt_one (theta_nonneg G) (by rw [theta_sum h,mul_one])
    refine ⟨U,hu,fun v hv' => (hv v hv').trans ?_⟩
    have p : 1 / 8 ≤ extinction G r := (not_le.mp small).le
    have a := mul_le_mul cr (pow_le_pow_left₀ (by norm_num) p 2)
      (sq_nonneg _) (by linarith : 0 ≤ slowConstant r)
    norm_num at a ⊢
    exact a

end EvoMoranAsymptotics
