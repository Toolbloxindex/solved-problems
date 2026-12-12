module

public import EvoMoranAsymptotics.Matching
public import EvoMoranAsymptotics.EdgeCount
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

namespace Amplifier
variable {X Y : Type} [Fintype X] [Fintype Y] {m b : ℕ}
open Real

lemma convert_scale {B L E c C T : ℝ} (hb : 0 < B) (hl : 0 ≤ L) (hp : 0 < c)
    (he : c/B ≤ E ∧ E ≤ C/B)
    (ht : c*(L*B^2) ≤ T ∧ T ≤ C*(L*B^2)) :
    c^3*(L/E^2) ≤ T ∧ T ≤ C^3*(L/E^2) := by
  have ep := (div_pos hp hb).trans_le he.1
  have s := (div_le_iff₀ hb).mp he.1
  have u := (le_div_iff₀ hb).mp he.2
  have cp := (mul_pos ep hb).trans_le u
  constructor
  · apply le_trans _ ht.1
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le s 2) (mul_nonneg hp.le hl)]
  · apply ht.2.trans
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) u 2)
      (mul_nonneg cp.le hl)]

end Amplifier

open Real Amplifier

/-- Both upper and lower bounds on the constructed sequence, with the time
expressed using its actual extinction probability. -/
theorem strong_amplification_tradeoff (hr : 1 < r) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B →
      ∀ n : ℕ, B^2*(B+3) ≤ n →
        let G := network B n
        let ε := extinction G r
        let L := (n:ℝ)*log n / ε^2
        Valid G ∧ (c/B ≤ ε ∧ ε ≤ C/B) ∧
        (c^3*L ≤ absTime G r ∧ absTime G r ≤ C^3*L) ∧
        (c^3*L ≤ fixTime G r ∧ fixTime G r ≤ C^3*L) := by
  obtain ⟨c,C,cp,Cp,B₀,t⟩ := matching_amplifiers hr
  refine ⟨c,C,cp,Cp,max 1 B₀,?_⟩
  intro B hB n hn G ε L
  have bp : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  obtain ⟨h,e,a,f⟩ := t B (by omega) n hn
  have l : 0 ≤ (n:ℝ) * log n := mul_nonneg h.npos.le
    (log_nonneg (by exact_mod_cast (show 1 ≤ n by have := h.size; omega)))
  rw [show (n:ℝ)*B^2*log n = n*log n*B^2 by ring] at a f
  exact ⟨h,e,convert_scale bp l cp e a,convert_scale bp l cp e f⟩

open Filter

/-- The order constraint can be imposed eventually along any diverging sequence. -/
theorem vanishing_extinction (hr : 1 < r) {B : ℕ → ℕ} (hb : Tendsto B atTop atTop)
    (hn : ∀ᶠ n in atTop, B n ^ 2 * (B n + 3) ≤ n) :
    Tendsto (fun n => extinction (network (B n) n) r) atTop (nhds 0) := by
  obtain ⟨c,C,_,_,B₀,t⟩ := matching_amplifiers hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((tendsto_const_div_atTop_nhds_zero_nat c).comp hb)
    ((tendsto_const_div_atTop_nhds_zero_nat C).comp hb) ?_ ?_
  · filter_upwards [hb.eventually (eventually_ge_atTop B₀),hn] with n a b
    exact (t _ a n b).2.1.1
  · filter_upwards [hb.eventually (eventually_ge_atTop B₀),hn] with n a b
    exact (t _ a n b).2.1.2

end EvoMoranAsymptotics
