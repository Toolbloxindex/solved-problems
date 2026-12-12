module

public import EvoMoranAsymptotics.Drift
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

open Real MeasureTheory

def u (r x : ℝ) : ℝ := r - (r - 1 / r) * x / 2
def A (r x : ℝ) : ℝ := u r x + √(u r x ^ 2 - 1)

def I (r : ℝ) : ℝ := log (A r 0) + (1 / 2) * ∫ x in (0:ℝ)..1, log (A r x)

def sharpScale (n : ℕ) (r : ℝ) : ℝ :=
  √(log n) / n * exp (2 * √(I r * log n))

def cap (r R : ℝ) : ℝ := arcosh R - arcosh (R / r)

/-- The second fitness caps the logarithm of the optimal drop. -/
def I₂ (r R : ℝ) : ℝ :=
  arcosh R + (1 / 2) * ∫ x in (0:ℝ)..1, min (log (A r x)) (cap r R)

lemma log_A (r x : ℝ) : log (A r x) = arcosh (u r x) := rfl
lemma log_A_zero (r : ℝ) : log (A r 0) = arcosh r := by simp [log_A,u]

lemma u_range (hr : 1 < r) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    1 < u r x ∧ u r x ≤ r := by
  have hp := zero_lt_one.trans hr
  have a : 0 < r - 1 / r := sub_pos.mpr
    (lt_trans ((div_lt_one hp).mpr hr) hr)
  have e : 2 < r + 1 / r := by
    field_simp
    linarith [sq_pos_of_pos (sub_pos.mpr hr)]
  unfold u
  constructor
  · linarith [mul_le_of_le_one_right a.le hx.2]
  · linarith [mul_nonneg a.le hx.1]

lemma A_pos (hr : 1 < r) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : 0 < A r x :=
  add_pos_of_pos_of_nonneg (zero_lt_one.trans (u_range hr hx).1) (sqrt_nonneg _)

lemma log_A_cont (hr : 1 < r) :
    ContinuousOn (fun x => log (A r x)) (Set.Icc (0:ℝ) 1) := by
  simp_rw [log_A]
  apply continuousOn_arcosh.comp (f := u r) (by unfold u; fun_prop)
  exact fun _ hx => (u_range hr hx).1.le

lemma log_A_integrable (hr : 1 < r) :
    IntervalIntegrable (fun x => log (A r x)) volume (0:ℝ) 1 :=
  ContinuousOn.intervalIntegrable_of_Icc zero_le_one (log_A_cont hr)

theorem I_pos (hr : 1 < r) : 0 < I r := by
  rw [I, log_A_zero]
  apply add_pos_of_pos_of_nonneg (arcosh_pos hr)
  refine mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg zero_le_one ?_)
  intro x hx
  rw [log_A]
  exact arcosh_nonneg (u_range hr hx).1.le

/-- A direct lower bound for the minimum which holds even at finite orders. -/
theorem inverse_order_bound (h : Valid G) (hr : 1 < r) :
    (1 - 1 / r) / n ≤ rho G r := by
  have hn := h.npos
  have hp := zero_lt_one.trans hr
  have he : 0 ≤ 1 - 1 / r := sub_nonneg.mpr ((div_le_one hp).mpr hr.le)
  have e : 1 ≤ ∑ v, 1 / deg G v := by
    calc
      _ = ∑ _v : Fin n, 1 / (n : ℝ) := by
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one_div_cancel hn.ne']
      _ ≤ _ := by
        apply sum_le_sum
        intro v _
        apply one_div_le_one_div_of_le (h.deg_pos v)
        unfold deg
        exact_mod_cast (show G.degree v ≤ n by simpa using
          (G.degree_lt_card_verts v).le)
  rw [div_le_iff₀ hn, mul_comm (rho G r)]
  exact (le_mul_of_one_le_right he e).trans (lower_drift_test h hr).2

theorem minimum_inverse_order (hn : 2 ≤ n) (hr : 1 < r) :
    (1 - 1 / r) / n ≤ p_min n r := by
  obtain ⟨G,hG,e⟩ := (minimum_attained hn r).1
  exact (inverse_order_bound ⟨hn,hG⟩ hr).trans e.le

end EvoMoranAsymptotics
