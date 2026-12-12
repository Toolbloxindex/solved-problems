module

public import EvoMoranAsymptotics.Marks

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

lemma gen_expectation {α : Type} [Fintype α] (p : α → ℝ) (f : α → State n → ℝ)
    (G : Graph n) (r : ℝ) (S : State n) :
    gen G r S (fun T => ∑ i, p i * f i T) = ∑ i, p i * gen G r S (f i) := by
  simp only [gen,← sum_sub_distrib,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro v _
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun w _ => sum_congr rfl fun i _ => ?_
  ring

lemma fixation_of_stationary (h : Valid G) (hr : 1 ≤ r) {p : Marks n → ℝ}
    (hp : (ancestorRates h hr).IsStationary p) (S : State n) :
    fixationProb G r S = ∑ A, p A * hit A S := by
  have pos := zero_lt_one.trans_le hr
  let f := fun T => ∑ A, p A * hit A T
  have e : f = fixationProb G r := by
    apply value_unique h pos
    refine ⟨?_,?_,fun T _ => ?_⟩
    · simp [f,hit]
    · have a (A : Marks n) : hit A univ = 1 := ite_eq_left (by
        obtain ⟨v,hv⟩ := A.property
        exact ⟨v,hv,mem_univ _⟩)
      simpa [f,a] using hp.2.1
    · have zero := hp.2.2 (fun B => hit B T)
      change ∑ A, p A * ∑ B, markedStep G r A B * (hit B T - hit A T) = 0 at zero
      simp_rw [dual_step] at zero
      rw [h.step_eq pos]
      unfold f
      rw [gen_expectation,zero]
      simp
  exact congrFun e.symm S

lemma hit_singleton (A : Marks n) (v : Fin n) : hit A {v} = if v ∈ A.val then 1 else 0 := by
  simp [hit]

lemma hit_sum (A : Marks n) : ∑ v, hit A {v} = A.val.card := by
  simp_rw [hit_singleton]
  rw [← sum_filter]
  simp

/-- Stationary branching and coalescing marks represent fixation on every
initial state. The mean number of marks equals n times uniform fixation. -/
theorem ancestry (h : Valid G) (hr : 1 ≤ r) :
    ∃ p : Marks n → ℝ, (ancestorRates h hr).IsStationary p ∧
      (∀ S, fixationProb G r S = ∑ A, p A * hit A S) ∧
      (∑ A, p A * A.val.card) = n * rho G r := by
  have := h.conn.nonempty
  have : Nonempty (Marks n) := ⟨univ,univ_nonempty⟩
  obtain ⟨p,hp⟩ := (ancestorRates h hr).stationary
  have hf := fixation_of_stationary h hr hp
  refine ⟨p,hp,hf,?_⟩
  rw [scale_rho h]
  simp_rw [hf]
  rw [sum_comm (s := (univ : State n))]
  simp_rw [← mul_sum,hit_sum]

end EvoMoranAsymptotics
