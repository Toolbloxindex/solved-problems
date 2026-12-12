module

public import EvoMoranAsymptotics.FrameBounds
public import EvoMoranAsymptotics.Capacity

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

def ceiling (b : ℕ) := 102*(b:ℝ)^2

lemma ceiling_pos (hb : 2 ≤ b) : 0 < ceiling b := by
  unfold ceiling
  positivity

lemma low_edge {y : Y} {x : X} (e : F.graph.Adj (F.low y) (F.gate x))
    (h : F.gate x ∈ opposite S (F.low y)) :
    1 ≤ 2*ceiling b * load F.graph S (F.low y) := by
  have a := (F.low_bounds y).2
  have d := (F.gate_bounds x).2
  have p := mul_pos (F.positive (F.low y)) (F.positive (F.gate x))
  exact (mul_one_div_cancel p.ne').ge.trans (mul_le_mul
    (mul_le_mul a d (F.positive _).le (by norm_num)) (opp_edge _ e h)
    (one_div_pos.mpr p).le (by have := ceiling_pos F.bp; positivity))

lemma gate_cut (hs : 2*(inside F.gate S).card ≤ Fintype.card X) :
    b * ((inside F.gate S).card : ℝ) ≤ 8*ceiling b*capacity F.graph S := by
  let T := univ.filter (fun y => F.gate (F.src y) ∈ S ∧ F.gate (F.dst y) ∉ S)
  have e : b*(inside F.gate S).card ≤ 2*T.card := by
    simpa [T,inside] using F.expansion _ hs
  have z : (T.card : ℝ) ≤ 2*ceiling b * (2 * capacity F.graph S) := by
    apply charge_count (by have := ceiling_pos F.bp; positivity) F.li
    intro y hy
    obtain ⟨a,d⟩ := (mem_filter.mp hy).2
    by_cases q : F.low y ∈ S
    · exact F.low_edge (x := F.dst y)
        (by rw [SimpleGraph.adj_comm,F.adjGL]; exact Or.inr rfl)
        (by rw [opposite,ite_eq_left q]; exact mem_compl.mpr d)
    · exact F.low_edge (x := F.src y)
        (by rw [SimpleGraph.adj_comm,F.adjGL]; exact Or.inl rfl)
        (by rw [opposite,ite_eq_right q]; exact a)
  linarith only [z,show (b:ℝ)*(inside F.gate S).card ≤ 2*T.card by exact_mod_cast e]

lemma low_cut (S : State n) :
    ((inside F.low S).card : ℝ) ≤ 100*b*(inside F.gate S).card +
      4*ceiling b*capacity F.graph S := by
  let T := (inside F.low S).filter fun y => F.gate (F.src y) ∉ S
  have z : (T.card : ℝ) ≤ 2*ceiling b * (2*capacity F.graph S) := by
    apply charge_count (by have := ceiling_pos F.bp; positivity) F.li
    intro y hy
    obtain ⟨a,d⟩ := mem_filter.mp hy
    exact F.low_edge (x := F.src y)
      (by rw [SimpleGraph.adj_comm,F.adjGL]; exact Or.inl rfl)
      (by rw [opposite,ite_eq_left (mem_filter.mp a).2]; exact mem_compl.mpr d)
  let A := (inside F.gate S).biUnion F.incident
  have u : A.card ≤ (inside F.gate S).card * (100*b) := by
    apply card_biUnion_le.trans
    exact (sum_le_sum (fun x _ => F.localCount x)).trans (by simp)
  have c : inside F.low S ⊆ T ∪ A := by
    intro y hy
    by_cases q : F.gate (F.src y) ∈ S
    · exact mem_union_right _ (mem_biUnion.mpr ⟨F.src y,mem_filter.mpr ⟨mem_univ _,q⟩,
        mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,q⟩)
  have d : ((inside F.low S).card : ℝ) ≤ T.card + (inside F.gate S).card * (100*b) := by
    exact_mod_cast (card_le_card c).trans ((card_union_le _ _).trans (Nat.add_le_add_left u _))
  linarith only [d,z]

lemma core_cut (S : State n) :
    (∑ x ∈ inside F.core S, 1 / deg F.graph (F.core x)) ≤
      (inside F.gate S).card + ceiling b * (2*capacity F.graph S) := by
  let T := inside F.core S \ inside F.gate S
  have z : ∑ x ∈ T, 1 / deg F.graph (F.core x) ≤ ceiling b * (2*capacity F.graph S) := by
    apply charge (by exact (ceiling_pos F.bp).le) F.ci
    intro x hx
    obtain ⟨a,d⟩ := mem_sdiff.mp hx
    have e := (F.adjCG x x).mpr (F.gears_mem x)
    have c := opp_edge F.graph (S := S) e (by
      rw [opposite,ite_eq_left (mem_filter.mp a).2,mem_compl]
      exact fun q => d (mem_filter.mpr ⟨mem_univ _,q⟩))
    apply le_trans _ (mul_le_mul (F.gate_bounds x).2 c
      (one_div_pos.mpr (mul_pos (F.positive _) (F.positive _))).le (ceiling_pos F.bp).le)
    have gp := F.positive (F.gate x)
    have cp := F.positive (F.core x)
    exact le_of_eq (by field_simp)
  rw [← sum_inter_add_sum_sdiff (inside F.core S) (inside F.gate S)]
  apply add_le_add _ z
  apply le_trans (b := ∑ _x ∈ inside F.core S ∩ inside F.gate S, (1:ℝ))
  · exact sum_le_sum fun x _ => (div_le_one (F.positive _)).mpr (F.all_bounds _).1
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast card_le_card (inter_subset_right (s₂ := inside F.gate S) (s₁ := inside F.core S))

lemma phi_cut (S : State n) :
    phi F.graph S ≤ 2*(inside F.gate S).card + (inside F.low S).card +
      ceiling b * (2*capacity F.graph S) := by
  let f := fun v => if v ∈ S then 1 / deg F.graph v else 0
  have e := Equiv.sum_comp F.coord f
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at e
  unfold f at e
  simp only [← sum_filter] at e
  rw [show univ.filter (fun v => v ∈ S) = S by ext; simp] at e
  have u {Z : Type} [Fintype Z] (g : Z → Fin n) :
      ∑ x ∈ inside g S, 1 / deg F.graph (g x) ≤ ((inside g S).card:ℝ) := by
    apply le_trans (b := ∑ _x ∈ inside g S, (1:ℝ))
    · exact sum_le_sum fun x _ => (div_le_one (F.positive _)).mpr (F.all_bounds _).1
    simp
  change (∑ x ∈ inside F.gate S, 1 / deg F.graph (F.gate x)) +
    ((∑ x ∈ inside F.core S, 1 / deg F.graph (F.core x)) +
     (∑ y ∈ inside F.low S, 1 / deg F.graph (F.low y))) = phi F.graph S at e
  linarith only [e,u F.gate,u F.low,F.core_cut S]

end Frame
end Amplifier

end EvoMoranAsymptotics
