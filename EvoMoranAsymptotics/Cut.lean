module

public import EvoMoranAsymptotics.Monotonicity

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

/-- The two possible changes on each oriented cut edge. -/
theorem gen_cut (G : Graph n) (r : ℝ) (S : State n) (f : State n → ℝ) :
    gen G r S f = ∑ v ∈ S, ∑ u ∈ Sᶜ,
      (arrow G v u * (r * (f (insert u S) - f S)) +
       arrow G u v * (f (S.erase v) - f S)) := by
  unfold gen
  rw [← sum_add_sum_compl S]
  simp_rw [sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun v hv => ?_
    rw [← sum_add_sum_compl S]
    simp only [copySite, fit, ite_eq_left hv]
    rw [sum_eq_zero (s := S), zero_add]
    intro u hu
    simp [insert_eq_of_mem hu]
  · conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun u hu => ?_
    rw [← sum_add_sum_compl S]
    simp only [copySite, fit, ite_eq_right (mem_compl.mp hu), one_mul]
    rw [sum_eq_zero (s := Sᶜ), add_zero]
    intro v hv
    simp [erase_eq_of_notMem (mem_compl.mp hv)]

def conduct (G : Graph n) (v u : Fin n) : ℝ := arrow G v u * (1 / deg G u)

lemma conduct_eq (G : Graph n) (v u : Fin n) :
    conduct G v u = if G.Adj v u then 1 / (deg G v * deg G u) else 0 := by
  unfold conduct arrow
  split <;> simp [div_eq_mul_inv, mul_comm]

lemma conduct_symm (G : Graph n) (v u : Fin n) : conduct G v u = conduct G u v := by
  rw [conduct_eq, conduct_eq, SimpleGraph.adj_comm, mul_comm]

lemma conduct_nonneg (G : Graph n) (v u : Fin n) : 0 ≤ conduct G v u :=
  mul_nonneg (arrow_nonneg _ _ _) (by unfold deg; positivity)

def weight (G : Graph n) (t : Fin n → ℝ) (v : Fin n) : ℝ := t v / deg G v
def score (G : Graph n) (t : Fin n → ℝ) (S : State n) : ℝ := ∑ v ∈ S, weight G t v
def drift (G : Graph n) (r : ℝ) (t : Fin n → ℝ) (S : State n) : ℝ :=
  ∑ v ∈ S, ∑ u ∈ Sᶜ, conduct G v u * (r * t u - t v)
def balance (G : Graph n) (r : ℝ) (t : Fin n → ℝ) (v : Fin n) : ℝ :=
  ∑ u, conduct G v u * (t v - r * t u)

lemma score_insert {v : Fin n} (hv : v ∉ S) (G : Graph n) (t : Fin n → ℝ) :
    score G t (insert v S) = weight G t v + score G t S := sum_insert hv

lemma score_erase {v : Fin n} (hv : v ∈ S) (G : Graph n) (t : Fin n → ℝ) :
    score G t (S.erase v) = score G t S - weight G t v :=
  eq_sub_of_add_eq (sum_erase_add _ _ hv)

theorem score_gen (G : Graph n) (r : ℝ) (t : Fin n → ℝ) (S : State n) :
    gen G r S (score G t) = drift G r t S := by
  rw [gen_cut]
  refine sum_congr rfl fun v hv => sum_congr rfl fun u hu => ?_
  rw [score_insert (mem_compl.mp hu), score_erase hv]
  have e := conduct_symm G u v
  calc
    _ = conduct G v u * (r * t u) - conduct G u v * t v := by unfold weight conduct; ring
    _ = _ := by rw [e, mul_sub]

lemma score_step (h : Valid G) (hr : 0 < r) (S : State n) (t : Fin n → ℝ) :
    step G r S (score G t) - score G t S = drift G r t S / total r S := by
  rw [h.step_eq hr, score_gen, add_sub_cancel_left]

/-- Summing the source label over internal directed edges counts both endpoint
labels exactly once per undirected internal edge. -/
theorem cut_identity (G : Graph n) (r : ℝ) (t : Fin n → ℝ) (S : State n) :
    -drift G r t S = ∑ v ∈ S, balance G r t v +
      (r - 1) * ∑ v ∈ S, ∑ u ∈ S, conduct G v u * t v := by
  have e : (∑ v ∈ S, ∑ u ∈ S, conduct G v u * t u) =
      ∑ v ∈ S, ∑ u ∈ S, conduct G v u * t v := by
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [conduct_symm]
  have splitBal (v : Fin n) : balance G r t v =
      (∑ u ∈ S, conduct G v u * t v) - r * (∑ u ∈ S, conduct G v u * t u) -
      ∑ u ∈ Sᶜ, conduct G v u * (r * t u - t v) := by
    rw [balance, ← sum_add_sum_compl S, sub_eq_add_neg, ← sum_neg_distrib, mul_sum,
      ← sum_sub_distrib]
    congr 1
    · exact sum_congr rfl fun u _ => by ring
    · exact sum_congr rfl fun u _ => by ring
  simp_rw [splitBal, sum_sub_distrib, ← mul_sum, e]
  unfold drift
  ring

end EvoMoranAsymptotics
