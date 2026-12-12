module

public import EvoMoranAsymptotics.DualFlow

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

namespace Rigidity
variable {t : Fin n → ℝ} {ε L A : ℝ} (m p : Flow G t ε)

def current (j : ℕ) := if j = 0 then p else m

inductive Walk (L : ℝ) : ℕ → Fin n → ℝ → Prop where
| stop {j u} : t u = 0 → deg G u < L → Walk L j u 0
| move {j v u x} : 0 < (current m p j).b v u → Walk L (j-1) u x →
    Walk L j v (Path.cost G t v u + (current m p j).g v u * x)

def prices (L A : ℝ) (j : ℕ) (v : Fin n) :=
  sInf {x : ℝ | x = A ∨ Walk m p L j v x}

variable {m p} {v u : Fin n} {j : ℕ}

lemma price_spec (h : Valid G) (ha : 0 < A) :
    0 ≤ prices m p L A j v ∧ prices m p L A j v ≤ A ∧
    ∀ x, Walk m p L j v x → prices m p L A j v ≤ x := by
  let D := {x : ℝ | x = A ∨ Walk m p L j v x}
  have ae : A ∈ D := Or.inl rfl
  have pos (x : ℝ) (hx : x ∈ D) : 0 ≤ x := by
    rcases hx with e|e
    · exact e.symm ▸ ha.le
    clear ae D
    induction e with
    | stop _ _ => exact le_rfl
    | move _ _ ih =>
      exact add_nonneg (Path.cost_nonneg h t _ _)
        (mul_nonneg (zero_le_one.trans (Flow.gain _ _ _)) ih)
  have bd : BddBelow D := ⟨0,pos⟩
  exact ⟨le_csInf ⟨_,ae⟩ pos,csInf_le bd ae,fun x e => csInf_le bd (show x ∈ D from Or.inr e)⟩

lemma advance (h : Valid G) (ha : 0 < A) (e : 0 < (current m p j).b v u) :
    prices m p L A j v ≤ Path.cost G t v u +
      (current m p j).g v u * prices m p L A (j-1) u := by
  have a := (current m p j).gain v u
  have d := price_spec (m := m) (p := p) (L := L) (j := j) (v := v) h ha
  rw [← sub_le_iff_le_add',← div_le_iff₀' (zero_lt_one.trans_le a)]
  apply le_csInf (show {x : ℝ | x = A ∨ Walk m p L (j-1) u x}.Nonempty from ⟨_,Or.inl rfl⟩)
  intro x hx
  rw [div_le_iff₀' (zero_lt_one.trans_le a)]
  rcases hx with rfl|e'
  · exact (sub_le_self _ (Path.cost_nonneg h t v u)).trans
      (d.2.1.trans (le_mul_of_one_le_left ha.le a))
  · exact sub_le_iff_le_add'.mpr (d.2.2 _ (.move e e'))

namespace Flow
variable (f : Flow G t ε)

def mass (V : Fin n → ℝ) := ∑ v, (∑ u, f.b v u) * V v
def spent (V : Fin n → ℝ) := ∑ v, (∑ u, f.b u v * f.g u v) * V v

lemma cost_limit (h : Valid G) (ht : 0 ≤ t) :
    ∑ v, ∑ u, f.b v u * Path.cost G t v u ≤
      phi G univ + ∑ v, t v / deg G v := by
  rw [sum_comm]
  unfold phi score weight
  rw [← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  calc
    _ ≤ ∑ v, arrow G u v * (max 1 (t u) / deg G u) := by
      refine sum_le_sum fun v _ => le_trans
        (mul_le_mul_of_nonneg_right (f.bounds v u).2 (Path.cost_nonneg h t v u)) ?_
      rw [conduct_symm, conduct,Path.cost]
      apply le_of_eq
      calc
        _ = arrow G u v * (deg G v * (1 / deg G v)) * (max 1 (t u) / deg G u) := by ring
        _ = _ := by rw [mul_one_div_cancel (h.deg_pos v).ne',mul_one]
    _ ≤ _ := by
      rw [← sum_mul,h.arrow_sum,one_mul,← add_div]
      exact div_le_div_of_nonneg_right
        (max_le (le_add_of_nonneg_right (ht u)) (le_add_of_nonneg_left zero_le_one))
        (h.deg_pos u).le

lemma bound_sum (v : Fin n) : ∑ u, f.b v u ≤ theta G v / deg G v := by
  rw [← Path.sum_conduct]
  exact sum_le_sum fun u _ => (f.bounds v u).2.trans_eq (conduct_symm _ _ _)

lemma zero_row (ht : 0 ≤ t) (v : Fin n) (hv : t v = 0) : ∑ u, f.b v u = 0 := by
  refine sum_eq_zero fun u _ => le_antisymm (le_of_not_gt fun e => ?_) (f.bounds v u).1
  exact (not_lt.mpr (show t v ≤ t u by rw [hv]; exact ht _)) (f.drops v u e)

end Flow

lemma mass_step (h : Valid G) (ha : 0 < A) (ht : 0 ≤ t) (m p : Flow G t ε) (j : ℕ) (L : ℝ) :
    (current m p j).mass (prices m p L A j) ≤ phi G univ + (∑ v, t v / deg G v) +
      (current m p j).spent (prices m p L A (j-1)) := by
  let f := current m p j
  apply le_trans _ (add_le_add (f.cost_limit h ht) le_rfl)
  unfold Flow.mass Flow.spent
  simp only [sum_mul]
  rw [sum_comm (f := fun v u => f.b u v * f.g u v * prices m p L A (j-1) v),
    ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  rcases (f.bounds v u).1.eq_or_lt with e|e
  · change f.b v u * _ ≤ _
    simp only [f] at e
    simp [f,e.symm]
  · have z := mul_le_mul_of_nonneg_left (advance (m := m) (p := p) (j := j) (L := L)
      (v := v) (u := u) h ha e) e.le
    simpa only [f,mul_add,mul_assoc] using z

end Rigidity

end EvoMoranAsymptotics
