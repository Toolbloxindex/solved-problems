module

public import EvoMoranAsymptotics.ProfileIntegral

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

open Real intervalIntegral
open Set (Icc)
variable {q p : ℝ}

lemma root_lower (hr : 1 < r) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : r ≤ A r x := by
  rcases hx.2.eq_or_lt with e|e
  · rw [e,root_end hr]
  exact (root_gt hr ⟨hx.1,e⟩).le

lemma log_A_lipschitz (hp : 1 < p) (hq : p ≤ q) (hr : q ≤ r) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) : log (A r x) ≤ log (A q x) + (r-q)/log p := by
  have pq := hp.trans_le hq
  have pr := pq.trans_le hr
  have pp := zero_lt_one.trans hp
  have qp := zero_lt_one.trans pq
  have lp := log_pos hp
  have z : log p ≤ log (A q x) := log_le_log pp (hq.trans (root_lower pq hx))
  rcases le_or_gt (log (A r x)) (log (A q x)) with h|h
  · exact h.trans (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hr) lp.le))
  have a : u r x - u q x ≤ r-q := by
    have e := one_div_le_one_div_of_le qp hr
    unfold u
    linarith only [mul_nonneg (sub_nonneg.mpr hr) hx.1,
      mul_le_mul_of_nonneg_right e hx.1]
  obtain ⟨c,hc,d⟩ := exists_hasDerivAt_eq_slope cosh sinh h continuous_cosh.continuousOn
    (fun z _ => hasDerivAt_cosh z)
  have f := z.trans hc.1.le
  have b := f.trans (self_le_sinh_iff.mpr (lp.le.trans f))
  have e := mul_le_mul_of_nonneg_right b (sub_nonneg.mpr h.le)
  rw [eq_div_iff (sub_pos.mpr h).ne',log_A,log_A,cosh_arcosh (u_range pr hx).1.le,
    cosh_arcosh (u_range pq hx).1.le] at d
  rw [← sub_le_iff_le_add',le_div_iff₀ lp,log_A,log_A]
  rw [log_A,log_A] at e
  linarith only [d,a,e]

lemma I_ge_log (hr : 1 < r) : log r ≤ I r := by
  have z := integral_mono_on zero_le_one intervalIntegrable_const (profile_integrable hr)
    (fun _ hx => profile_min_log hr hx)
  simpa [integral_const, profile_integral hr] using z

theorem I_lipschitz (hp : 1 < p) (hq : p ≤ q) (hr : q ≤ r) :
    I r ≤ I q + 2 * ((r-q)/log p) := by
  have pq := hp.trans_le hq
  have pr := pq.trans_le hr
  have e := log_A_lipschitz hp hq hr (Set.left_mem_Icc.mpr zero_le_one)
  have b := integral_mono_on zero_le_one (log_A_integrable pr)
    ((log_A_integrable pq).add (intervalIntegrable_const (c := (r-q)/log p)))
    (fun x hx => log_A_lipschitz hp hq hr hx)
  rw [integral_add (log_A_integrable pq) intervalIntegrable_const,integral_const,smul_eq_mul] at b
  unfold I
  linarith only [e,b,div_nonneg (sub_nonneg.mpr hr) (log_pos hp).le]

end EvoMoranAsymptotics
