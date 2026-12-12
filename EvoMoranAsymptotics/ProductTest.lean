module

public import EvoMoranAsymptotics.TimeBound

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

namespace Amplifier
variable {X Y : Type} [Fintype X] [Fintype Y] {m b : ℕ}
open Real

def fraction (a : ℝ) := a/(1+a)
def residual (z : Fin n → ℝ) (S : State n) := exp (-(∑ v ∈ S, log (1+z v)))
def profit (G : Graph n) (r : ℝ) (z : Fin n → ℝ) (v w : Fin n) :=
  arrow G v w * (r * fraction (z w)) - arrow G w v * z v
def trial (G : Graph n) (z : Fin n → ℝ) (B : ℝ) (S : State n) :=
  1 - residual z S - 2/B + min (phi G S) B / B^2

variable {z : Fin n → ℝ} {B : ℝ}

lemma take (hz : 0 ≤ z) {w : Fin n} (hw : w ∉ S) :
    residual z (insert w S) = residual z S / (1+z w) := by
  have a : 0 ≤ z w := hz w
  rw [residual,residual,sum_insert hw,add_comm,neg_add,exp_add,exp_neg (log _),
    exp_log (by positivity),div_eq_mul_inv]

lemma give (hz : 0 ≤ z) {v : Fin n} (hv : v ∈ S) :
    residual z (S.erase v) = residual z S * (1+z v) := by
  have a : 0 ≤ z v := hz v
  have e := take hz (notMem_erase v S)
  rw [insert_erase hv] at e
  exact (div_eq_iff (by positivity)).mp e.symm

lemma trial_cap (bp : 0 < B) (G : Graph n) (z : Fin n → ℝ) (S : State n) :
    trial G z B S ≤ 1 - 1/B := by
  have a := div_le_div_of_nonneg_right (min_le_right (phi G S) B) (sq_nonneg B)
  rw [show B/B^2 = 1/B by field_simp] at a
  unfold trial
  rw [show 2/B = 2*(1/B) by ring]
  linarith [show 0 < residual z S from exp_pos _]

lemma trial_gen (h : Valid G) (hz : 0 ≤ z) (hs : phi G S < B-1) (r : ℝ) :
    gen G r S (trial G z B) =
      residual z S * (∑ v ∈ S, ∑ w ∈ Sᶜ, profit G r z v w) +
      (r-1)/B^2 * capacity G S := by
  rw [gen_cut]
  simp only [capacity,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun v hv => sum_congr rfl fun w hw => ?_
  have u := mem_compl.mp hw
  have it : phi G (insert w S) = 1/deg G w + phi G S := score_insert u _ _
  have et : phi G (S.erase v) = phi G S - 1/deg G v := score_erase hv _ _
  have sv : phi G S - 1/deg G v ≤ B := by linarith [(one_div_pos.mpr (h.deg_pos v))]
  have sw : 1/deg G w + phi G S ≤ B := by linarith [recip_unit h w]
  have wp : 0 < 1+z w := add_pos_of_pos_of_nonneg zero_lt_one (hz w)
  have e : residual z S / (1+z w) = residual z S - residual z S * fraction (z w) := by
    unfold fraction
    field_simp
    ring
  have c := conduct_symm G v w
  unfold conduct at c
  simp only [trial,take hz u,give hz hv,it,et,min_eq_left sv,min_eq_left sw,
    min_eq_left (show phi G S ≤ B by linarith),e,profit,conduct]
  simp only [div_eq_mul_inv] at c ⊢
  linarith only [congrArg (fun x => x * (B^2)⁻¹) c]

lemma covered (h : Valid G) (hr : 1 < r) (hz : 0 ≤ z)
    (hs : phi G S < B-1)
    (hc : ∀ v, residual z S * (z v * deg G v) ≤ (r-1)/B^2) :
    0 ≤ gen G r S (trial G z B) := by
  have rp := zero_lt_one.trans hr
  have zpos : 0 < residual z S := exp_pos _
  rw [trial_gen h hz hs]
  simp only [capacity,mul_sum,← sum_add_distrib]
  apply sum_nonneg
  intro v _
  apply sum_nonneg
  intro w _
  have a := mul_le_mul_of_nonneg_right (hc v) (conduct_nonneg G w v)
  have e : deg G v * conduct G w v = arrow G w v := by
    rw [conduct,mul_left_comm,mul_one_div_cancel (h.deg_pos v).ne',mul_one]
  rw [mul_assoc,mul_assoc,e,conduct_symm G w v] at a
  have f : 0 ≤ fraction (z w) := div_nonneg (hz _) (add_nonneg zero_le_one (hz _))
  unfold profit
  linarith only [a,mul_nonneg zpos.le (mul_nonneg (arrow_nonneg G v w) (mul_nonneg rp.le f))]

theorem product_test (h : Valid G) (hr : 1 < r) (hz : 0 ≤ z) (bp : 0 < B)
    (high : B ≤ exp ((B-1)*log r))
    (ok : ∀ S : State n,
      (∀ v ∈ S, 0 ≤ ∑ w ∈ Sᶜ, profit G r z v w) ∨
      (∀ v, residual z S * (z v * deg G v) ≤ (r-1)/B^2)) (v : Fin n) :
    1 - 1/(1+z v) - 2/B ≤ fixationProb G r {v} := by
  have rp := zero_lt_one.trans hr
  have a : trial G z B ≤ fixationProb G r := by
    apply compare h rp
    · simp [trial,residual,phi,score,min_eq_left bp.le,(fixation_spec h rp).1,
        (show 0 ≤ 2/B by positivity)]
    · rw [(fixation_spec h rp).2.1]
      exact (trial_cap bp _ _ _).trans (sub_le_self _ (by positivity))
    intro S hs hyp
    have low : phi G S < B-1 := by
      by_contra! e
      have u := (lower_drift_test h hr).1 S
      rw [rpow_def_of_pos rp,mul_neg,exp_neg] at u
      have m : B ≤ exp (log r * phi G S) := high.trans (exp_le_exp.mpr (by
        linarith only [mul_le_mul_of_nonneg_right e (log_pos hr).le]))
      have l := one_div_le_one_div_of_le bp m
      rw [one_div] at l
      linarith only [u,l,hyp,trial_cap bp G z S]
    rw [fix_gen h rp hs]
    rcases ok S with g|g
    · rw [trial_gen h hz low]
      exact add_nonneg (mul_nonneg (exp_pos _).le (sum_nonneg g))
        (mul_nonneg (div_nonneg (sub_nonneg.mpr hr.le) (sq_nonneg _))
          (sum_nonneg fun _ _ => sum_nonneg fun _ _ => conduct_nonneg _ _ _))
    exact covered h hr hz low g
  apply le_trans _ (a {v})
  have e : residual z {v} = 1/(1+z v) := by
    simpa [show residual z ∅ = 1 by simp [residual]] using take hz (notMem_empty v)
  rw [trial,e]
  exact le_add_of_nonneg_right (div_nonneg (le_min (phi_nonneg h _) bp.le) (sq_nonneg _))
end Amplifier

end EvoMoranAsymptotics
