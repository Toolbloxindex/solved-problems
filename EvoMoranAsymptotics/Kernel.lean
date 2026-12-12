module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EvoMoranAsymptotics
abbrev State (n : ℕ) := Finset (Fin n)
abbrev Graph (n : ℕ) := SimpleGraph (Fin n)

variable {n : ℕ} (G : Graph n) (r : ℝ) (S : State n)

def deg (v : Fin n) : ℝ := G.degree v

def arrow (v u : Fin n) : ℝ := if G.Adj v u then 1 / deg G v else 0

def fit (v : Fin n) : ℝ := if v ∈ S then r else 1

def total : ℝ := n + (r - 1) * S.card

def copySite (v u : Fin n) : State n := if v ∈ S then insert u S else S.erase u

/-- Mean increment multiplied by total fitness. -/
def gen (f : State n → ℝ) : ℝ :=
  ∑ v, ∑ u, arrow G v u * (fit r S v * (f (copySite S v u) - f S))

def step (f : State n → ℝ) : ℝ :=
  (∑ v, ∑ u, arrow G v u * (fit r S v * f (copySite S v u))) / total r S

def kernel (T : State n) : ℝ :=
  step G r S (fun U => if U = T then 1 else 0)

variable {G r S}
structure Valid (G : Graph n) : Prop where
  size : 2 ≤ n
  conn : G.Connected

def Interior (S : State n) : Prop := S ≠ ∅ ∧ S ≠ univ

lemma Valid.npos (h : Valid G) : 0 < (n : ℝ) :=
  by exact_mod_cast (show 0 < n from lt_of_lt_of_le (by decide) h.size)

lemma Valid.deg_one (h : Valid G) (v : Fin n) : 1 ≤ deg G v := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr h.size
  unfold deg
  exact_mod_cast (show 1 ≤ G.degree v from h.conn.preconnected.degree_pos_of_nontrivial v)

lemma Valid.deg_pos (h : Valid G) (v : Fin n) : 0 < deg G v :=
  zero_lt_one.trans_le (h.deg_one v)

lemma arrow_nonneg (G : Graph n) (v u : Fin n) : 0 ≤ arrow G v u := by
  unfold arrow deg
  split <;> positivity

lemma Valid.arrow_pos (h : Valid G) {v u : Fin n} (e : G.Adj v u) : 0 < arrow G v u := by
  rw [arrow, ite_eq_left e]
  exact one_div_pos.mpr (h.deg_pos v)

lemma fit_pos (hr : 0 < r) (S : State n) (v : Fin n) : 0 < fit r S v := by
  unfold fit
  split <;> positivity

lemma Valid.arrow_sum (h : Valid G) (v : Fin n) : ∑ u, arrow G v u = 1 := by
  have he : univ.filter (G.Adj v) = G.neighborFinset v := by ext; simp
  unfold arrow
  rw [← sum_filter, he, sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
  change deg G v * _ = _
  exact mul_one_div_cancel (h.deg_pos v).ne'

lemma fit_sum (r : ℝ) (S : State n) : ∑ v, fit r S v = total r S := by
  have e (v : Fin n) : fit r S v = 1 + if v ∈ S then r - 1 else 0 := by
    unfold fit
    split <;> ring
  simp_rw [e]
  rw [sum_add_distrib, ← sum_filter]
  simp [total]
  ring

lemma Valid.total_pos (h : Valid G) (hr : 0 < r) (S : State n) : 0 < total r S := by
  have := h.conn.nonempty
  rw [← fit_sum]
  exact sum_pos (fun i _ => fit_pos hr S i) univ_nonempty

lemma Valid.step_eq (h : Valid G) (hr : 0 < r) (S : State n) (f : State n → ℝ) :
    step G r S f = f S + gen G r S f / total r S := by
  unfold gen step
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, h.arrow_sum, one_mul, ← sum_mul, fit_sum]
  field_simp [(h.total_pos hr S).ne']
  ring

lemma step_kernel (G : Graph n) (r : ℝ) (S : State n) (f : State n → ℝ) :
    step G r S f = ∑ T, kernel G r S T * f T := by
  unfold kernel step
  simp_rw [div_mul_eq_mul_div, div_eq_mul_inv]
  rw [← sum_mul]
  congr 1
  simp_rw [sum_mul, mul_assoc]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  simp

lemma kernel_nonneg (h : Valid G) (hr : 0 < r) (S T : State n) : 0 ≤ kernel G r S T := by
  apply div_nonneg _ (h.total_pos hr S).le
  exact sum_nonneg fun v _ => sum_nonneg fun u _ =>
    mul_nonneg (arrow_nonneg G v u) (mul_nonneg (fit_pos hr S v).le (by simp only; split <;> simp))

lemma kernel_sum (h : Valid G) (hr : 0 < r) (S : State n) : ∑ T, kernel G r S T = 1 := by
  simpa [gen] using (step_kernel G r S (fun _ => 1)).symm.trans (h.step_eq hr S _)

lemma Valid.cross (h : Valid G) (hs : Interior S) :
    ∃ v ∈ S, ∃ u ∉ S, G.Adj v u := by
  by_contra! hh
  obtain ⟨v,hv⟩ := ne_empty_iff_nonempty.mp hs.1
  apply hs.2
  apply eq_univ_of_forall
  intro u
  obtain ⟨p⟩ := h.conn v u
  induction p with
  | nil => exact hv
  | @cons a b _ e _ ih =>
    apply ih
    exact by_contra fun hb => hh a hv b hb e

end EvoMoranAsymptotics
