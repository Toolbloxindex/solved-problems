module

public import EvoMoranAsymptotics.ScaleChoice
public import EvoMoranAsymptotics.FrameBounds
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

namespace Amplifier
variable {X Y : Type} [Fintype X] [Fintype Y] {m b : ℕ}
namespace Frame
variable (F : Frame X Y n m b)
include F

lemma low_number : Fintype.card Y ≤ Fintype.card X * (100*b) := by
  have t : (univ : Finset Y) ⊆ univ.biUnion F.incident := by
    intro y _
    exact mem_biUnion.mpr ⟨F.src y,mem_univ _,mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩⟩
  rw [← card_univ]
  apply (card_le_card t).trans
  apply card_biUnion_le.trans
  exact (sum_le_sum (fun x _ => F.localCount x)).trans (by simp)

theorem frame_edges :
    n*b ≤ 204 * F.graph.edgeFinset.card ∧ F.graph.edgeFinset.card ≤ 103 * (n*b) := by
  have a := Equiv.sum_comp F.coord (fun v => F.graph.degree v)
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,
    SimpleGraph.sum_degrees_eq_twice_card_edges] at a
  change (∑ x, F.graph.degree (F.gate x)) + ((∑ x, F.graph.degree (F.core x)) +
    (∑ y, F.graph.degree (F.low y))) = 2 * F.graph.edgeFinset.card at a
  have l : Fintype.card X * b^2 ≤ ∑ x, F.graph.degree (F.gate x) := by
    simpa using sum_le_sum (s := univ) (fun x _ =>
      show b^2 ≤ F.graph.degree (F.gate x) by have d := (F.gate_bounds x).1; unfold deg at d; exact_mod_cast d)
  have u (f : X → Fin n) : ∑ x, F.graph.degree (f x) ≤ Fintype.card X * (102*b^2) := by
    simpa using sum_le_sum (s := univ) (fun x _ =>
      show F.graph.degree (f x) ≤ 102*b^2 by have d := (F.all_bounds (f x)).2; unfold deg at d; exact_mod_cast d)
  have w : ∑ y, F.graph.degree (F.low y) ≤ Fintype.card Y * 2 := by
    simpa using sum_le_sum (s := univ) (fun y _ =>
      show F.graph.degree (F.low y) ≤ 2 by have d := (F.low_bounds y).2; unfold deg at d; exact_mod_cast d)
  have p := F.bp
  have e := F.order
  have q := F.many
  have z := F.low_number
  have b1 : Fintype.card X ≤ Fintype.card X * b := Nat.le_mul_of_pos_right _ (by omega)
  have y : Fintype.card Y ≤ n*b := (show Fintype.card Y ≤ n by omega).trans
    (Nat.le_mul_of_pos_right _ (by omega))
  constructor
  · have r : n ≤ 102 * (Fintype.card X * b) := by linarith
    linarith only [Nat.mul_le_mul_right b r,l,a,
      Nat.zero_le (∑ x, F.graph.degree (F.core x)),Nat.zero_le (∑ y, F.graph.degree (F.low y))]
  · have r : Fintype.card X * b ≤ n := by omega
    linarith only [Nat.mul_le_mul_right b r,w,y,a,u F.gate,u F.core]

end Frame

/-- Uniform edge count for the same graph as in the time estimates. -/
theorem network_edges {B : ℕ} (h : 512 ≤ B) (hn : B^2*(B+3) ≤ n) :
    n*B ≤ 52224 * (network B n).edgeFinset.card ∧
    (network B n).edgeFinset.card ≤ 103 * (n*B) := by
  obtain ⟨a,c⟩ := limits (show 32 ≤ B by omega)
  obtain ⟨F,e⟩ := network_spec (le_refl 1) (by norm_num; omega) (by omega) hn
  rw [e]
  obtain ⟨u,v⟩ := F.frame_edges
  refine ⟨?_,v.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))⟩
  linarith only [u,Nat.mul_le_mul_left n c]
end Amplifier

end EvoMoranAsymptotics
