module

public import EvoMoranAsymptotics.Frame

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
lemma order : Fintype.card X + (Fintype.card X + Fintype.card Y) = n := by
  simpa only [Fintype.card_sum,Fintype.card_fin] using Fintype.card_congr F.coord

lemma card (S : State n) :
    S.card = (inside F.gate S).card + ((inside F.core S).card + (inside F.low S).card) := by
  let f := fun v : Fin n => if v ∈ S then (1:ℕ) else 0
  have e := Equiv.sum_comp F.coord f
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at e
  unfold f at e
  simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at e
  rw [show univ.filter (fun v => v ∈ S) = S by ext; simp] at e
  exact e.symm

lemma number (hn : 2 ≤ n) : 0 < Fintype.card X := by
  by_contra! h
  have y : 0 < Fintype.card Y := by have := F.order; omega
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp y
  exact (not_lt.mpr h) (Fintype.card_pos_iff.mpr ⟨F.src i⟩)

lemma core_degree (x : X) : F.graph.degree (F.core x) = (F.gears x).card + ((F.clan x).card-1) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,F.hood_core,card_union_of_disjoint,
    card_image_of_injective _ F.gi,card_image_of_injective _ F.ci,
    card_erase_of_mem (F.clan_mem x)]
  rw [disjoint_left]
  simp

lemma gate_degree (x : X) :
    F.graph.degree (F.gate x) = b^2-1 + (F.fan x).card + (F.incident x).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,F.hood_gate,card_union_of_disjoint,
    card_union_of_disjoint,card_image_of_injective _ F.gi,card_image_of_injective _ F.ci,
    card_image_of_injective _ F.li,card_erase_of_mem (F.large_mem x),F.large_size]
  · rw [disjoint_left]; simp; rintro _ _ _ _ rfl _ _; simp
  · rw [disjoint_union_left]; constructor <;> rw [disjoint_left] <;> simp
    rintro _ _ _ _ rfl _ _; simp

lemma gate_bounds (x : X) :
    (b:ℝ)^2 ≤ deg F.graph (F.gate x) ∧ deg F.graph (F.gate x) ≤ 102*(b:ℝ)^2 := by
  have e : b ≤ b^2 := Nat.le_self_pow (by decide) b
  have a : (F.incident x).card ≤ 100*b := F.localCount _
  have f : (F.fan x).card ≤ b^2 := (card_le_card (F.fan_sub x)).trans_eq (F.large_size x)
  have w := card_pos.mpr (show (F.fan x).Nonempty from
    ⟨x,(F.fan_sym x x).mpr (F.gears_mem x)⟩)
  unfold deg
  rw [F.gate_degree]
  exact_mod_cast (show b^2 ≤ b^2-1 + (F.fan x).card + (F.incident x).card ∧
    b^2-1 + (F.fan x).card + (F.incident x).card ≤ 102*b^2 by omega)

lemma gears_max (x : X) : (F.gears x).card ≤ b^2 :=
  (card_le_card (F.gears_sub x)).trans_eq (F.large_size x)

lemma core_bounds (x : X) :
    (b:ℝ) ≤ deg F.graph (F.core x) ∧ deg F.graph (F.core x) ≤ 2*((F.gears x).card:ℝ) := by
  have a := F.gears_min x
  have e := card_le_card (F.clan_sub x)
  unfold deg
  rw [F.core_degree]
  exact_mod_cast (show b ≤ (F.gears x).card + ((F.clan x).card-1) ∧
    (F.gears x).card + ((F.clan x).card-1) ≤ 2*(F.gears x).card by omega)

lemma size_fine (x : X) : ((F.fine x).card:ℝ) = b^2/(m:ℝ)^3 := by
  have := F.mp
  rw [eq_div_iff (by positivity),mul_comm]
  exact_mod_cast F.fine_count x

lemma size_gear (x : X) (h : F.active x) : ((F.gears x).card:ℝ) = b^2/(m:ℝ)^2 := by
  have := F.mp
  rw [eq_div_iff (by positivity),mul_comm]
  exact_mod_cast F.gear_count x h

lemma deg_active {x y : X} (hx : F.active x) (hy : F.active y) :
    deg F.graph (F.core y) = deg F.graph (F.core x) := by
  have a : (F.gears y).card = (F.gears x).card := by
    exact_mod_cast (F.size_gear y hy).trans (F.size_gear x hx).symm
  have d : (F.fine y).card = (F.fine x).card := by
    exact_mod_cast (F.size_fine y).trans (F.size_fine x).symm
  rw [deg,deg,F.core_degree,F.core_degree,F.fine_eq y hy,F.fine_eq x hx,a,d]

lemma low_bounds (y : Y) :
    1 ≤ deg F.graph (F.low y) ∧ deg F.graph (F.low y) ≤ 2 := by
  unfold deg
  rw [← SimpleGraph.card_neighborFinset_eq_degree,F.hood_low]
  by_cases e : F.src y = F.dst y
  · simp [e]
  · simp [F.gi.eq_iff,e]

lemma all_bounds (v : Fin n) : 1 ≤ deg F.graph v ∧ deg F.graph v ≤ 102*(b:ℝ)^2 := by
  have h : (2:ℝ) ≤ b := by exact_mod_cast F.bp
  rcases F.cases v with ⟨x,rfl⟩|⟨x,rfl⟩|⟨y,rfl⟩
  · exact ⟨le_trans (by nlinarith) (F.gate_bounds x).1,(F.gate_bounds x).2⟩
  · have z : ((F.gears x).card:ℝ) ≤ (b:ℝ)^2 := by exact_mod_cast F.gears_max x
    exact ⟨le_trans (by nlinarith) (F.core_bounds x).1,(F.core_bounds x).2.trans (by nlinarith)⟩
  · exact ⟨(F.low_bounds y).1,(F.low_bounds y).2.trans (by nlinarith)⟩

lemma positive (v : Fin n) : 0 < deg F.graph v := zero_lt_one.trans_le (F.all_bounds v).1

lemma mem_low {v : Fin n} {y : Y} (e : F.graph.Adj (F.low y) v) :
    ∃ x, v = F.gate x := by
  rw [← SimpleGraph.mem_neighborFinset,F.hood_low,mem_insert,mem_singleton] at e
  rcases e with g|g <;> exact ⟨_,g⟩

lemma mem_core {v : Fin n} {x : X} (e : F.graph.Adj (F.core x) v) :
    (∃ i, v = F.gate i) ∨ ∃ i, v = F.core i := by
  rcases F.cases v with a|a|⟨y,rfl⟩
  · exact Or.inl a
  · exact Or.inr a
  · exact (F.adjCL x y e).elim

end Frame
end Amplifier

end EvoMoranAsymptotics
