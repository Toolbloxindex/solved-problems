module

public import EvoMoranAsymptotics.Auxiliary

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

variable {α : Type}

/-- A finite path, with its total cost calculated backwards. An edge multiplies
all later costs by its amplification factor. -/
inductive Escape (endAt : α → Prop) (b c g : α → α → ℝ) : α → ℝ → Prop
| stop {u : α} : endAt u → Escape endAt b c g u 0
| move {u v : α} {x : ℝ} : 0 < b v u → Escape endAt b c g u x →
    Escape endAt b c g v (c v u + g v u * x)

namespace Escape

variable {b c g : α → α → ℝ} {endAt : α → Prop} {A : ℝ}

def options (endAt : α → Prop) (b c g : α → α → ℝ) (A : ℝ) (v : α) : Set ℝ :=
  {x | x = A ∨ Escape endAt b c g v x}

def price (endAt : α → Prop) (b c g : α → α → ℝ) (A : ℝ) (v : α) :=
  sInf (options endAt b c g A v)

lemma price_le (ha : 0 ≤ A) (hc : ∀ v u, 0 ≤ c v u) (hg : ∀ v u, 0 ≤ g v u)
    {v : α} {x : ℝ} (hx : x ∈ options endAt b c g A v) :
    price endAt b c g A v ≤ x := by
  apply csInf_le _ hx
  refine ⟨0,fun y hy => ?_⟩
  rcases hy with e|e
  · exact e.symm ▸ ha
  clear hx
  induction e with
  | stop _ => exact le_rfl
  | move _ _ ih => exact add_nonneg (hc _ _) (mul_nonneg (hg _ _) ih)

lemma price_nonneg (ha : 0 ≤ A) (hc : ∀ v u, 0 ≤ c v u) (hg : ∀ v u, 0 ≤ g v u)
    (v : α) : 0 ≤ price endAt b c g A v := by
  apply le_csInf (show (options endAt b c g A v).Nonempty from ⟨A,Or.inl rfl⟩)
  intro x hx
  rcases hx with e|e
  · exact e.symm ▸ ha
  induction e with
  | stop _ => exact le_rfl
  | move _ _ ih => exact add_nonneg (hc _ _) (mul_nonneg (hg _ _) ih)

lemma price_edge (hc : ∀ v u, 0 ≤ c v u)
    {v u : α} {k : ℝ} (he : 0 < b v u) (hgu : 0 < g v u) (hlim : k ≤ g v u * A)
    (hh : ∀ x, Escape endAt b c g v x → k ≤ x) :
    k ≤ c v u + g v u * price endAt b c g A u := by
  rw [← sub_le_iff_le_add',← div_le_iff₀' hgu]
  apply le_csInf (show (options endAt b c g A u).Nonempty from ⟨A,Or.inl rfl⟩)
  intro x hx
  rw [div_le_iff₀' hgu]
  rcases hx with rfl|e
  · exact (sub_le_self _ (hc _ _)).trans hlim
  · exact sub_le_iff_le_add'.mpr (hh _ (move he e))

variable [Fintype α]

/-- Dual form of the weighted path argument. The truncated minimum cost of
escape is a potential, so there is no need to choose a probability on paths. -/
theorem exists_path (ha : 0 < A) {m : ℝ} (hm : 1 < m)
    (hb : ∀ v u, 0 ≤ b v u) (hc : ∀ v u, 0 ≤ c v u) (hg : ∀ v u, 0 ≤ g v u)
    (he : ∀ v u, 0 < b v u → m ≤ g v u)
    (start : Finset α) (bad : α → ℝ) (hn : ∀ u, 0 ≤ bad u)
    (inflow : ∀ u, ¬ endAt u → (∑ v, b v u * g v u) ≤ (∑ v, b u v) + bad u)
    (budget : (∑ v, ∑ u, b v u * c v u) + (∑ u, bad u) * A <
      (∑ v ∈ start, ∑ u, b v u) * ((m-1)*A)) :
    ∃ v ∈ start, ∃ x, Escape endAt b c g v x ∧ x < m*A := by
  by_contra! h
  let V := price endAt b c g A
  have pos (v) : 0 ≤ V v := price_nonneg ha.le hc hg _
  have cap (v) : V v ≤ A := price_le ha.le hc hg (Or.inl rfl)
  let d := fun v => if v ∈ start then (m-1)*A else 0
  have edge (v u) : b v u * (V v + d v) ≤ b v u * c v u + b v u * g v u * V u := by
    rcases (hb v u).eq_or_lt with z|z
    · simp [← z]
    rw [mul_assoc, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hb v u)
    apply price_edge hc z (lt_trans zero_lt_one (hm.trans_le (he _ _ z)))
    · have a := mul_le_mul_of_nonneg_right (he _ _ z) ha.le
      unfold d
      split <;> linarith [cap v,le_mul_of_one_le_left ha.le hm.le]
    intro x hx
    unfold d
    split
    next hv => linarith [h v hv x hx,cap v]
    · rw [add_zero]
      exact price_le ha.le hc hg (Or.inr hx)
  have col (u) : ∑ v, b v u * g v u * V u ≤ (∑ v, b u v) * V u + bad u * A := by
    rw [← sum_mul]
    by_cases hu : endAt u
    · have z : V u = 0 := le_antisymm (price_le ha.le hc hg (Or.inr (stop hu))) (pos u)
      rw [z,mul_zero,mul_zero,zero_add]
      exact mul_nonneg (hn _) ha.le
    · apply (mul_le_mul_of_nonneg_right (inflow u hu) (pos u)).trans
      rw [add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (cap u) (hn u))
  have a := sum_le_sum (s := univ) (fun v _ => sum_le_sum (s := univ) (fun u _ => edge v u))
  simp only [← sum_mul,mul_add,sum_add_distrib] at a
  have z : ∑ v, (∑ u, b v u) * d v = (∑ v ∈ start, ∑ u, b v u) * ((m-1)*A) := by
    simp only [d,mul_ite,mul_zero,← sum_filter]
    rw [show univ.filter (fun v => v ∈ start) = start by ext; simp, ← sum_mul]
  have e := sum_le_sum (s := univ) (fun u _ => col u)
  rw [sum_comm,sum_add_distrib,← sum_mul] at e
  linarith only [a,z,e,budget]

end Escape

end EvoMoranAsymptotics
