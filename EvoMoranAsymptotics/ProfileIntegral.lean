module

public import EvoMoranAsymptotics.Profile
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

open Real Filter intervalIntegral
open MeasureTheory (volume)
open Set (Icc Ico Ioo left_mem_Icc right_mem_Icc uIcc_of_le)
variable {x : ℝ}

lemma root_end (hr : 1 < r) : A r 1 = r := by
  obtain ⟨a,b⟩ := root_id hr (right_mem_Icc.mpr zero_le_one)
  have e : (A r 1 - r) * (r * A r 1 - 1) = 0 := by
    have d : 2*r*u r 1 = r^2+1 := by
      have rp := zero_lt_one.trans hr
      unfold u
      field_simp
      ring
    linarith only [congrArg (fun z => z * A r 1) d,congrArg (fun z => r*z) b]
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (by nlinarith))

lemma profile_start (hr : 1 < r) : profile r 0 = 2 * log (A r 0) := by
  have ha := root_gt hr (show (0:ℝ) ∈ Ico 0 1 from ⟨le_rfl,zero_lt_one⟩)
  have p := (zero_lt_one.trans hr).trans ha
  have e : r * A r 0 - 1 = A r 0 * (A r 0 - r) := by
    have := (root_id hr (left_mem_Icc.mpr zero_le_one)).2
    simp [u] at this
    linarith
  rw [profile,fee,premium,e,log_mul p.ne' (sub_pos.mpr ha).ne']
  ring

lemma profile_min_log (hr : 1 < r) (hx : x ∈ Icc (0:ℝ) 1) : log r ≤ profile r x := by
  rcases hx.2.eq_or_lt with e|e
  · rw [e,profile,fee,root_end hr,sub_self,zero_mul,add_zero]
  have z := root_gt hr ⟨hx.1,e⟩
  exact le_add_of_le_of_nonneg (log_le_log (zero_lt_one.trans hr) z.le)
    (mul_nonneg (sub_nonneg.mpr hx.2) (premium_pos hr z).le)

lemma profile_decreases (hr : 1 < r) : AntitoneOn (profile r) (Icc 0 1) := by
  intro x hx y hy hxy
  rcases hy.2.eq_or_lt with e|e
  · rw [e,profile,fee,root_end hr,sub_self,zero_mul,add_zero]
    exact profile_min_log hr hx
  have z := root_gt hr ⟨hx.1,hxy.trans_lt e⟩
  exact (profile_min hr ⟨hy.1,e⟩ z).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (by linarith) (premium_pos hr z).le))

lemma profile_deriv (hr : 1 < r) (hx : x ∈ Ico (0:ℝ) 1) :
    HasDerivAt (profile r) (-premium r (A r x)) x := by
  have hu := (u_range hr ⟨hx.1,hx.2.le⟩).1
  have ha := root_gt hr hx
  have hp := (zero_lt_one.trans hr).trans ha
  have hd : DifferentiableAt ℝ (A r) x := by
    have hh : u r x ^ 2 - 1 ≠ 0 := by nlinarith
    unfold A
    have h : DifferentiableAt ℝ (u r) x := by unfold u; fun_prop
    exact h.add (((h.pow 2).sub_const 1).sqrt hh)
  have h₁ := (fee_deriv hr ha x).comp x hd.hasDerivAt
  have h₂ := ((hd.hasDerivAt.const_mul r).sub_const 1).log
    (by change r * A r x - 1 ≠ 0; nlinarith)
  have h₃ := (hd.hasDerivAt.sub_const r).log (sub_pos.mpr ha).ne'
  obtain ⟨c,_,e⟩ := slope_sign hr ha ⟨hx.1,hx.2.le⟩
  rw [e,sub_self,mul_zero,zero_mul] at h₁
  have z := h₁.add (((hasDerivAt_const x x).sub (hasDerivAt_id' x)).mul (h₂.sub h₃))
  convert! z using 1
  · ext a
    simp only [profile,Function.comp_apply,fee,premium,Pi.add_apply,Pi.mul_apply,Pi.sub_apply]
    ring
  · simp [premium]

lemma profile_primitive (hr : 1 < r) :
    ContinuousOn (fun x => (x-1)*profile r x) (Icc 0 1) := by
  intro x hx
  rcases hx.2.eq_or_lt with e|e
  · subst x
    have l : ContinuousAt (fun x : ℝ => (x-1)*profile r 0) 1 := by fun_prop
    change Tendsto _ _ _
    simp only [sub_self,zero_mul]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun x => (x-1)*profile r 0)
      (f := fun x => (x-1)*profile r x) (h := fun _ => 0) ?_ tendsto_const_nhds ?_ ?_
    · simpa [ContinuousWithinAt] using l.continuousWithinAt (s := Icc 0 1)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_le_mul_of_nonpos_left
        (profile_decreases hr (left_mem_Icc.mpr zero_le_one) hx hx.1) (sub_nonpos.mpr hx.2)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2)
        ((log_pos hr).le.trans (profile_min_log hr hx))
  · exact ((continuousAt_id.sub continuousAt_const).mul
      (profile_deriv hr ⟨hx.1,e⟩).continuousAt).continuousWithinAt

lemma profile_integrable (hr : 1 < r) : IntervalIntegrable (profile r) volume (0:ℝ) 1 :=
  AntitoneOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact profile_decreases hr)

theorem profile_integral (hr : 1 < r) : (∫ x in (0:ℝ)..1, profile r x) = I r := by
  have z : IntervalIntegrable (fun x => 2 * profile r x - log (A r x)) volume (0:ℝ) 1 :=
    ((profile_integrable hr).const_mul 2).sub (log_A_integrable hr)
  have d (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun y => (y-1)*profile r y) (2 * profile r x - log (A r x)) x := by
    convert! ((hasDerivAt_id' x).sub_const 1).mul (profile_deriv hr ⟨hx.1.le,hx.2⟩) using 1
    unfold profile fee
    ring
  have e := integral_eq_sub_of_hasDerivAt_of_le zero_le_one (profile_primitive hr) d z
  rw [integral_sub ((profile_integrable hr).const_mul 2) (log_A_integrable hr),
    integral_const_mul,profile_start hr] at e
  unfold I
  linarith

end EvoMoranAsymptotics
