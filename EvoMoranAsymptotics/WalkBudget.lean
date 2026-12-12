module

public import EvoMoranAsymptotics.Walk

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

namespace Rigidity
variable {t : Fin n → ℝ} {ε L A : ℝ} {m p : Flow G t ε}

def error (G : Graph n) (t : Fin n → ℝ) (L : ℝ) :=
  ∑ v ∈ Path.exceptional G t L, theta G v / deg G v

def expense (G : Graph n) (t : Fin n → ℝ) (L A : ℝ) :=
  phi G univ + (∑ v, t v / deg G v) + error G t L * A

lemma balance (h : Valid G) (ha : 0 < A) (ht : 0 ≤ t) (he : 0 < ε)
    (f g : Flow G t ε) (j : ℕ) :
    ε * g.mass (prices m p L A j) + f.spent (prices m p L A j) ≤
      f.mass (prices m p L A j) + error G t L * A := by
  let V := prices m p L A j
  unfold Flow.mass Flow.spent error
  unfold Path.exceptional
  rw [sum_mul,sum_filter]
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  have a := price_spec (m := m) (p := p) (L := L) (j := j) (v := v) h ha
  have nn := div_nonneg (theta_nonneg G v) (h.deg_pos v).le
  rcases (show 0 ≤ t v from ht _).eq_or_lt with e|e
  · rw [g.zero_row ht v e.symm,f.zero_row ht v e.symm,zero_mul,mul_zero,zero_add,zero_add]
    by_cases z : L ≤ deg G v
    · rw [ite_eq_left ⟨e.symm,z⟩]
      apply mul_le_mul _ a.2.1 a.1 nn
      rw [← Path.sum_conduct]
      apply sum_le_sum
      intro u _
      rw [f.ends u v e.symm,mul_one]
      exact (f.bounds _ _).2
    · have eq : V v = 0 := le_antisymm (a.2.2 _ (.stop e.symm (not_le.mp z))) a.1
      rw [ite_eq_right (fun c => z c.2)]
      change _ * V v ≤ _
      rw [eq,mul_zero]
  · rw [ite_eq_right (fun c => e.ne' c.1),add_zero]
    rw [← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right ((add_le_add
      (mul_le_mul_of_nonneg_left (g.bound_sum v) he.le) le_rfl).trans (f.reserve v e)) a.1

lemma mass_bound (h : Valid G) (ha : 0 < A) (ht : 0 ≤ t) (he : 0 < ε)
    (m p : Flow G t ε) (j : ℕ) (L : ℝ) :
    m.mass (prices m p L A j) ≤ (1/ε + j) * expense G t L A := by
  induction j with
  | zero =>
    have a := mass_step h ha ht m p 0 L
    simp only [current,ite_true,Nat.zero_sub] at a
    have b := balance (m := m) (p := p) (L := L) h ha ht he p m 0
    rw [Nat.cast_zero,add_zero,one_div,inv_mul_eq_div,le_div_iff₀ he]
    unfold expense
    linarith only [a,b]
  | succ j ih =>
    have a := mass_step h ha ht m p (j+1) L
    simp only [current,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] at a
    have b := balance (m := m) (p := p) (L := L) h ha ht he m m j
    have z : 0 ≤ m.mass (prices m p L A j) :=
      sum_nonneg fun v _ => mul_nonneg (sum_nonneg fun u _ => (m.bounds v u).1)
        (price_spec h ha).1
    rw [Nat.cast_succ]
    unfold expense at ih ⊢
    linarith only [a,b,ih,mul_nonneg he.le z]

lemma mass_start (he : 0 < ε) (m : Flow G t ε) (hs : ∀ v ∈ S, 0 < t v)
    (hd : 1/2 ≤ ∑ v ∈ S, ∑ u ∈ S, conduct G v u) :
    ε / 2 ≤ ∑ v ∈ S, ∑ u, m.b v u := by
  rw [div_eq_mul_one_div]
  apply (mul_le_mul_of_nonneg_left hd he.le).trans
  rw [mul_sum]
  apply sum_le_sum
  intro v hv
  apply le_trans _ (m.reserve v (hs v hv))
  apply le_add_of_le_of_nonneg _ (sum_nonneg fun u _ =>
    mul_nonneg (m.bounds u v).1 (zero_le_one.trans (m.gain _ _)))
  apply mul_le_mul_of_nonneg_left _ he.le
  rw [← Path.sum_conduct]
  simp_rw [conduct_symm G v]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => conduct_nonneg _ _ _)

theorem cheap_walk (h : Valid G) (ha : 0 < A) (ht : 0 ≤ t) (he : 0 < ε)
    (m p : Flow G t ε) (j : ℕ) (hs : ∀ v ∈ S, 0 < t v)
    (hd : 1/2 ≤ ∑ v ∈ S, ∑ u ∈ S, conduct G v u)
    (hb : (1/ε + j) * expense G t L A < ε / 2 * A) :
    ∃ v ∈ S, ∃ x, Walk m p L j v x ∧ x < A := by
  by_contra! e
  have d := mass_bound h ha ht he m p j L
  apply (not_le_of_gt (d.trans_lt hb))
  apply (mul_le_mul_of_nonneg_right (mass_start he m hs hd) ha.le).trans
  rw [sum_mul]
  have nn (v) : 0 ≤ ∑ u, m.b v u := sum_nonneg fun u _ => (m.bounds v u).1
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun v _ _ => mul_nonneg (nn v) (price_spec h ha).1))
  apply sum_le_sum
  intro v hv
  apply mul_le_mul_of_nonneg_left _ (nn _)
  apply le_csInf (show {x : ℝ | x = A ∨ Walk m p L j v x}.Nonempty from ⟨_,Or.inl rfl⟩)
  intro x hx
  rcases hx with rfl|a
  · exact le_rfl
  · exact e v hv x a

end Rigidity

end EvoMoranAsymptotics
