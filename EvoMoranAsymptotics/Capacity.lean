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

lemma capacity_flip (G : Graph n) (S : State n) : capacity G Sᶜ = capacity G S := by
  rw [capacity,compl_compl,capacity,sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => conduct_symm _ _ _

def opposite (S : State n) (v : Fin n) := if v ∈ S then Sᶜ else S
def load (G : Graph n) (S : State n) (v : Fin n) :=
  ∑ w ∈ opposite S v, conduct G v w

lemma load_nn (G : Graph n) (S : State n) (v : Fin n) : 0 ≤ load G S v :=
  sum_nonneg fun _ _ => conduct_nonneg _ _ _

lemma load_sum (G : Graph n) (S : State n) :
    ∑ v, load G S v = 2*capacity G S := by
  rw [← sum_add_sum_compl S,two_mul,← capacity_flip G S]
  have z : ∑ v ∈ S, load G S v = capacity G S :=
    sum_congr rfl fun v hv => by rw [load,opposite,ite_eq_left hv]
  rw [z,capacity_flip]
  congr 1
  conv_rhs => rw [← capacity_flip G S,capacity,compl_compl]
  exact sum_congr rfl fun v hv => by rw [load,opposite,ite_eq_right (mem_compl.mp hv)]

lemma opp_edge (G : Graph n) {v w : Fin n} (e : G.Adj v w) (a : w ∈ opposite S v) :
    1/(deg G v * deg G w) ≤ load G S v := by
  have b := single_le_sum (f := conduct G v) (fun u _ => conduct_nonneg _ _ _) a
  rwa [conduct_eq,ite_eq_left e] at b

lemma charge {Z : Type} [Fintype Z] {a : ℝ} (ha : 0 ≤ a)
    {f : Z → Fin n} (hi : Function.Injective f) {g : Z → ℝ} (T : Finset Z)
    (e : ∀ i ∈ T, g i ≤ a*load G S (f i)) :
    ∑ i ∈ T, g i ≤ a * (2 * capacity G S) := by
  rw [← load_sum]
  apply (sum_le_sum e).trans
  rw [← mul_sum,← sum_image (f := load G S) (hi.injOn)]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (subset_univ _) (fun v _ _ => load_nn _ _ v)) ha

lemma charge_count {Z : Type} [Fintype Z] {a : ℝ} (ha : 0 ≤ a)
    {f : Z → Fin n} (hi : Function.Injective f) {T : Finset Z}
    (e : ∀ i ∈ T, 1 ≤ a*load G S (f i)) :
    (T.card : ℝ) ≤ a * (2 * capacity G S) := by
  simpa using charge (g := fun _ => 1) ha hi T e

lemma good_valid (hn : 2 ≤ n) {K : ℝ} (h : GoodCuts G K) : Valid G := by
  have nn (T : State n) : 0 ≤ phi G T := by
    unfold phi score weight
    exact sum_nonneg fun v _ => by unfold deg; positivity
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  refine ⟨hn,⟨fun v w => ?_⟩⟩
  let T := univ.filter (G.Reachable v)
  have a : v ∈ T := mem_filter.mpr ⟨mem_univ _,SimpleGraph.Reachable.rfl⟩
  by_contra e
  have b : w ∉ T := fun hw => e (mem_filter.mp hw).2
  have c := h T ⟨ne_empty_iff_nonempty.mpr ⟨_,a⟩,by intro d; rw [d] at b; exact b (mem_univ _)⟩
  have z : capacity G T = 0 := by
    refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
    have d : ¬G.Adj x y := fun edge => (mem_compl.mp hy) (mem_filter.mpr
      ⟨mem_univ _,((mem_filter.mp hx).2).trans edge.reachable⟩)
    rw [conduct_eq,ite_eq_right d]
  rw [z,mul_zero] at c
  linarith [le_min (nn T) (nn Tᶜ)]
end Amplifier

end EvoMoranAsymptotics
