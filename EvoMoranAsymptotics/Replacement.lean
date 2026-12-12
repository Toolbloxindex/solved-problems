module

public import EvoMoranAsymptotics.Times

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

def theta (G : Graph n) (v : Fin n) : ℝ := ∑ u, arrow G u v
def failure (G : Graph n) (r : ℝ) (v : Fin n) : ℝ := 1 - fixationProb G r {v}
def access (G : Graph n) (v : Fin n) : ℝ := ∑ u, arrow G v u * (1 / (1 + theta G u))

lemma theta_nonneg (G : Graph n) (v : Fin n) : 0 ≤ theta G v :=
  sum_nonneg fun _ _ => arrow_nonneg _ _ _

lemma theta_sum (h : Valid G) : ∑ v, theta G v = n := by
  unfold theta
  rw [sum_comm]
  simp [h.arrow_sum]

lemma arrow_le_one (h : Valid G) (v u : Fin n) : arrow G v u ≤ 1 :=
  (single_le_sum (f := arrow G v) (fun _ _ => arrow_nonneg _ _ _) (mem_univ u)).trans
    (h.arrow_sum v).le

lemma failure_nonneg (h : Valid G) (hr : 0 < r) (v : Fin n) : 0 ≤ failure G r v :=
  sub_nonneg.mpr (fix_le_one h hr _)

lemma failure_sum (h : Valid G) (r : ℝ) : ∑ v, failure G r v = n * extinction G r := by
  unfold failure extinction
  rw [sum_sub_distrib, mul_sub, scale_rho h]
  simp

lemma extinction_pos (h : Valid G) (hr : 0 < r) : 0 < extinction G r := by
  apply pos_of_mul_pos_right _ h.npos.le
  rw [← failure_sum h]
  have := h.conn.nonempty
  refine sum_pos (fun v _ => ?_) univ_nonempty
  have hs : ({v} : State n).Nonempty := singleton_nonempty v
  have hi : Interior ({v} : State n) := by
    refine ⟨hs.ne_empty,fun e => ?_⟩
    have := congrArg card e
    simp at this
    have := h.size
    omega
  by_contra! hbad
  have e : fixationProb G r {v} = 1 :=
    le_antisymm (fix_le_one h hr _) (sub_nonpos.mp hbad)
  have hn (a b : Fin n) : arrow G a b * (fit r {v} a *
      (fixationProb G r (copySite {v} a b) - fixationProb G r {v})) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (arrow_nonneg _ _ _)
      (mul_nonpos_of_nonneg_of_nonpos (fit_pos hr _ _).le (sub_nonpos.mpr
        ((show fixationProb G r _ ≤ 1 from fix_le_one h hr _).trans e.ge)))
  obtain ⟨x,hx,u,hu,ha⟩ := h.cross hi
  rw [mem_singleton] at hx
  subst x
  apply (fix_gen h hr hi).ge.not_gt
  refine sum_neg' (fun a _ => sum_nonpos fun b _ => hn a b) ⟨u,mem_univ _,?_⟩
  refine sum_neg' (fun b _ => hn u b) ⟨v,mem_univ _,?_⟩
  apply mul_neg_of_pos_of_neg (h.arrow_pos ha.symm)
  apply mul_neg_of_pos_of_neg (fit_pos hr _ _)
  rw [copySite,ite_eq_right hu,erase_singleton,(fixation_spec h hr).1,e]
  simp

def gain (G : Graph n) (r : ℝ) (S : State n) (v : Fin n) : ℝ :=
  ∑ u, arrow G v u * (fixationProb G r (insert u S) - fixationProb G r S)

def loss (G : Graph n) (r : ℝ) (S : State n) (v : Fin n) : ℝ :=
  (theta G v - ∑ u ∈ S, arrow G u v) *
    (fixationProb G r S - fixationProb G r (S.erase v))

lemma gain_bound (h : Valid G) (r : ℝ) (hr : 0 < r) (S : State n) (v : Fin n) :
    gain G r S v ≤ 1 - fixationProb G r S := by
  calc
    _ ≤ ∑ u, arrow G v u * (1 - fixationProb G r S) := by
      exact sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
        (sub_le_sub (fix_le_one h hr _) le_rfl) (arrow_nonneg _ _ _)
    _ = _ := by rw [← sum_mul, h.arrow_sum, one_mul]

lemma loss_nonneg (h : Valid G) (hr : 0 < r) (S : State n) (v : Fin n) : 0 ≤ loss G r S v :=
  mul_nonneg (sub_nonneg.mpr (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => arrow_nonneg _ _ _)))
    (sub_nonneg.mpr (fixation_mono h hr le_rfl (erase_subset _ _)))

lemma gain_loss (h : Valid G) (hr : 0 < r) (S : State n) :
    ∑ v ∈ S, loss G r S v = r * ∑ v ∈ S, gain G r S v := by
  have z : gen G r S (fixationProb G r) = 0 := by
    by_cases hs : S = ∅
    · simp [gen_cut, hs]
    by_cases hu : S = univ
    · simp [gen_cut, hu]
    exact fix_gen h hr ⟨hs,hu⟩
  rw [gen_cut] at z
  apply sub_eq_zero.mp
  rw [mul_sum, ← sum_sub_distrib, ← neg_zero, ← z, ← sum_neg_distrib]
  refine sum_congr rfl fun v _ => ?_
  unfold gain loss theta
  rw [← sum_add_sum_compl S, ← sum_add_sum_compl S
    (fun u => arrow G v u * (fixationProb G r (insert u S) - fixationProb G r S))]
  rw [sum_eq_zero (s := S) (f := fun u =>
    arrow G v u * (fixationProb G r (insert u S) - fixationProb G r S))]
  · rw [zero_add, add_sub_cancel_left, sum_mul, mul_sum, ← sum_sub_distrib, ← sum_neg_distrib]
    exact sum_congr rfl fun u _ => by ring
  · intro u hu
    simp [insert_eq_of_mem hu]

lemma singleton_balance (h : Valid G) (hr : 0 < r) (v : Fin n) :
    theta G v * fixationProb G r {v} = r * gain G r {v} v := by
  simpa [loss, arrow, (fixation_spec h hr).1] using gain_loss h hr {v}

lemma pair_contribution (h : Valid G) (hr : 1 < r) (v u : Fin n) :
    fixationProb G r (insert u {v}) - fixationProb G r {v} ≤
      1 / (1 + theta G u) * (2 * r * failure G r v) := by
  have hp := zero_lt_one.trans hr
  have hn := theta_nonneg G u
  have hf := failure_nonneg h hp v
  by_cases e : u = v
  · subst u
    rw [insert_eq_of_mem (mem_singleton_self _), sub_self]
    positivity
  let T : State n := insert u {v}
  have eq := gain_loss h hp T
  unfold T at eq
  rw [sum_pair e, sum_pair e] at eq
  have l : loss G r T u ≤ 2 * r * (1 - fixationProb G r T) := by
    have a := gain_bound h r hp T u
    have b := gain_bound h r hp T v
    have m := mul_le_mul_of_nonneg_left (add_le_add a b) hp.le
    change loss G r T u + loss G r T v = r * (gain G r T u + gain G r T v) at eq
    linarith only [m,eq,loss_nonneg h hp T v]
  have hd := fixation_mono h hp le_rfl (subset_insert u ({v} : State n))
  have a : (1 + arrow G v u) ≤ 2 * r := by linarith [arrow_le_one h v u]
  have aux := mul_le_mul_of_nonneg_right a (sub_nonneg.mpr hd)
  simp only [loss,T,sum_pair e,erase_insert (by simpa using e : u ∉ ({v} : State n))] at l
  have d : arrow G u u = 0 := by simp [arrow]
  rw [d] at l
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  unfold failure
  linarith only [aux,l]

theorem replacement_bound (h : Valid G) (hr : 1 < r) (v : Fin n) :
    theta G v * fixationProb G r {v} ≤ 2 * r ^ 2 * failure G r v * access G v := by
  have hp := zero_lt_one.trans hr
  rw [singleton_balance h hp]
  calc
    _ ≤ r * ∑ u, arrow G v u * (1 / (1 + theta G u) * (2 * r * failure G r v)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun u _ =>
        mul_le_mul_of_nonneg_left (pair_contribution h hr v u) (arrow_nonneg _ _ _)) hp.le
    _ = _ := by
      simp_rw [← mul_assoc, ← sum_mul]
      unfold access
      ring

end EvoMoranAsymptotics
