module

public import EvoMoranAsymptotics.Cap
public import EvoMoranAsymptotics.UniversalRate
public import EvoMoranAsymptotics.Rigidity

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

open Real intervalIntegral
open MeasureTheory (volume)

/-- The second fitness caps the logarithm of the optimal drop. -/
def I₂ (r R : ℝ) : ℝ :=
  arcosh R + (1 / 2) * ∫ x in (0:ℝ)..1, min (log (A r x)) (cap r R)

lemma I₂_formula {R : ℝ} (hr : 1 < r) :
    I₂ r R = log (A R 0) + (1 / 2) *
      ∫ x in (0:ℝ)..1, log (min (A r x) (exp (arcosh R - arcosh (R / r)))) := by
  rw [I₂, log_A_zero]
  congr 2
  apply integral_congr
  intro x hx
  rw [Set.uIcc_of_le zero_le_one] at hx
  have ha := A_pos hr hx
  dsimp only [cap]
  rcases le_total (A r x) (exp (arcosh R - arcosh (R / r))) with e|e
  · rw [min_eq_left e, min_eq_left]
    exact (log_le_log ha e).trans (log_exp _).le
  · rw [min_eq_right e, log_exp, min_eq_right]
    exact (log_exp _).ge.trans (log_le_log (exp_pos _) e)

private lemma triangle_bound {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0:ℝ) 1))
    {h m : ℝ} (hh : 0 < h) (hm : 0 < m)
    (hb : ∀ x ∈ Set.Icc (0:ℝ) 1, f x ≤ max (h - m * x) 0) :
    (∫ x in (0:ℝ)..1, f x) ≤ h ^ 2 / (2 * m) := by
  let w := min 1 (h / m)
  have hw : 0 ≤ w := le_min zero_le_one (by positivity)
  have hw' : w ≤ 1 := min_le_left _ _
  have left : IntervalIntegrable f volume 0 w :=
    ContinuousOn.intervalIntegrable_of_Icc hw (hf.mono (Set.Icc_subset_Icc le_rfl hw'))
  have right : IntervalIntegrable f volume w 1 :=
    ContinuousOn.intervalIntegrable_of_Icc hw' (hf.mono (Set.Icc_subset_Icc hw le_rfl))
  have p : (∫ x in (0:ℝ)..w, f x) ≤ ∫ x in (0:ℝ)..w, h - m * x := by
    refine integral_mono_on hw left (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
    intro x hx
    have z := (le_div_iff₀ hm).mp (hx.2.trans (min_le_right 1 (h / m)))
    exact (hb x ⟨hx.1,hx.2.trans hw'⟩).trans (max_le le_rfl (by linarith))
  have q : (∫ x in w..1, f x) ≤ 0 := by
    by_cases e : 1 ≤ h / m
    · simp [w,min_eq_left e]
    have w' : w = h / m := min_eq_right (not_le.mp e).le
    apply le_trans _ (show (∫ _x in w..(1:ℝ), (0:ℝ)) ≤ 0 by simp)
    refine integral_mono_on hw' right intervalIntegrable_const ?_
    intro x hx
    have z := (div_le_iff₀ hm).mp (w'.ge.trans hx.1)
    exact (hb x ⟨hw.trans hx.1,hx.2⟩).trans (max_le (by linarith) le_rfl)
  rw [← integral_add_adjacent_intervals left right]
  apply le_trans (add_le_add p q)
  rw [integral_sub intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_const,integral_const_mul,integral_id,smul_eq_mul]
  rw [le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (h - m * w)]

theorem two_fitness_separation {R : ℝ} (hr : 1 < r) (hR : r < R) : I r < I₂ r R := by
  let F := fun x => log (A r x)
  let B := fun x => min (F x) (cap r R)
  have hf : ContinuousOn F (Set.Icc (0:ℝ) 1) := log_A_cont hr
  have hb : ContinuousOn B (Set.Icc (0:ℝ) 1) := hf.inf continuousOn_const
  obtain ⟨pos,gap⟩ := cap_gap hr hR
  have hm := slopeAtZero_pos hr
  have bd := triangle_bound (hf.sub hb) pos hm (by
    intro x hx
    change F x - min (F x) (cap r R) ≤ _
    have a : F x ≤ arcosh r - slopeAtZero r * x := log_A_tangent hr hx
    rcases le_total (F x) (cap r R) with h|h
    · rw [min_eq_left h,sub_self]
      exact le_max_right _ _
    · rw [min_eq_right h]
      exact le_trans (by linarith : F x - cap r R ≤ arcosh r - cap r R - slopeAtZero r * x)
        (le_max_left _ _))
  have lt := lt_of_le_of_lt bd (show (arcosh r - cap r R) ^ 2 / (2 * slopeAtZero r) <
      2 * (arcosh R - arcosh r) from (div_lt_iff₀ (by positivity)).mpr (by linarith))
  simp only [Pi.sub_apply] at lt
  rw [integral_sub (log_A_integrable hr)
    (ContinuousOn.intervalIntegrable_of_Icc zero_le_one hb)] at lt
  rw [I,I₂,log_A_zero]
  unfold B F at lt
  linarith

end EvoMoranAsymptotics
