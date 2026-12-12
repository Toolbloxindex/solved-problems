module

public import EvoMoranAsymptotics.RowProfit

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

lemma gate_heat (x : X) : theta F.graph (F.gate x) ≤ 202*(b:ℝ) := by
  let T := (F.incident x).image F.low
  let g := F.gate x
  have b1 : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by have := F.bp; omega)
  have bp := zero_lt_one.trans_le b1
  let f := fun v : Fin n => if v ∈ T then (1:ℝ) else 0
  have z : (∑ v, f v) ≤ 100*b := by
    unfold f
    rw [← sum_filter,show univ.filter (fun v => v ∈ T) = T by ext; simp,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (show T.card ≤ 100*b from card_image_le.trans (F.localCount _))
  have a : ∑ v, (if v ∈ F.graph.neighborFinset g then 1/(b:ℝ) else 0) ≤ 102*(b:ℝ) := by
    rw [← sum_filter,show univ.filter (fun v => v ∈ F.graph.neighborFinset g) =
      F.graph.neighborFinset g by ext; simp,sum_const,nsmul_eq_mul,
      SimpleGraph.card_neighborFinset_eq_degree,mul_one_div,div_le_iff₀ (by positivity)]
    rw [mul_assoc,← sq]
    exact (F.gate_bounds x).2
  have e : theta F.graph g ≤ ∑ v, ((if v ∈ F.graph.neighborFinset g then 1/(b:ℝ) else 0) +
      f v) := by
    apply sum_le_sum
    intro v _
    rw [arrow]
    have nn : 0 ≤ f v := by unfold f; split <;> norm_num
    by_cases h : F.graph.Adj v g
    · have hv : v ∈ F.graph.neighborFinset g := by rw [SimpleGraph.mem_neighborFinset]; exact h.symm
      rw [ite_eq_left h,ite_eq_left hv]
      by_cases hT : v ∈ T
      · rw [show f v = 1 from ite_eq_left hT]
        exact ((div_le_one (F.positive v)).mpr (F.all_bounds v).1).trans
          (le_add_of_nonneg_left (by positivity))
      apply le_add_of_le_of_nonneg _ nn
      apply one_div_le_one_div_of_le (by positivity)
      rcases F.cases v with ⟨y,rfl⟩|⟨y,rfl⟩|⟨y,rfl⟩
      · exact (le_self_pow₀ b1 (by decide : 2 ≠ 0)).trans (F.gate_bounds y).1
      · exact (F.core_bounds y).1
      · exact (hT (mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,(F.adjGL x y).mp h.symm⟩,rfl⟩)).elim
    · rw [ite_eq_right h]
      exact add_nonneg (by split <;> positivity) nn
  rw [sum_add_distrib] at e
  change theta F.graph g ≤ _
  linarith only [e,a,z]

lemma gate_profit (hr : 1 < r) (hs : 2*((F.marked S).card:ℝ) ≤ b^2/(m:ℝ)^3) (x : X) :
    0 ≤ ∑ w ∈ Sᶜ, profit F.graph r (F.bets r) (F.gate x) w := by
  let g := F.gate x
  let c := (r-1)/2
  let cost := fun w => arrow F.graph w g * F.bets r g
  let a := 1/deg F.graph g * (r * fraction c)
  have rp := zero_lt_one.trans hr
  have cp : 0 < c := by unfold c; linarith
  have fp : 0 < fraction c := by unfold fraction; positivity
  have bp : (0:ℝ) < b := by have := F.bp; positivity
  have sp := (seed_bounds hr m).1
  have mp : (0:ℝ) < m := by have := F.mp; positivity
  have gp := F.positive g
  have nn : 0 ≤ cost := fun w => mul_nonneg (arrow_nonneg _ _ _) (F.bets_nn hr g)
  apply row_estimate (a := a) (F.zone_sub x S) nn
  · intro w _
    have z : 0 ≤ fraction (F.bets r w) := div_nonneg (F.bets_nn hr _)
      (add_nonneg zero_le_one (F.bets_nn hr _))
    unfold profit cost g
    rw [sub_add_cancel]
    exact mul_nonneg (arrow_nonneg _ _ _) (mul_nonneg rp.le z)
  · intro w hw
    obtain ⟨y,e,rfl⟩ := mem_image.mp (mem_sdiff.mp hw).1
    unfold profit cost a g c
    simp only [sub_add_cancel,arrow,ite_eq_left ((F.adjGC x y).mpr (F.fine_sub x e)),bet_core,
      ite_eq_left (F.fine_active x y e),le_refl]
  · unfold cost
    rw [← sum_mul,show F.bets r g = seed r m/b from F.bet_gate r x]
    apply (mul_le_mul_of_nonneg_right (F.gate_heat x) (by positivity : 0 ≤ seed r m/b)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (F.zone_size x hs)
      (by unfold a; positivity))
    have z : a ≥ 1/(102*(b:ℝ)^2)*fraction c :=
      mul_le_mul (one_div_le_one_div_of_le gp (F.gate_bounds x).2)
        (le_mul_of_one_le_left fp.le hr.le) fp.le (one_div_pos.mpr gp).le
    apply le_trans _ (mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ b^2/(m:ℝ)^3 /2))
    unfold seed
    change _ * (fraction c / _ / _) ≤ _
    field_simp
    linarith [show 0 ≤ (m:ℝ)^3 by positivity]

lemma ordinary (hr : 1 < r) (hm : Adequate r m)
    (hs : 2*((F.marked S).card:ℝ) ≤ b^2/(m:ℝ)^3) :
    ∀ v ∈ S, 0 ≤ ∑ w ∈ Sᶜ, profit F.graph r (F.bets r) v w := by
  intro v hv
  rcases F.cases v with ⟨x,rfl⟩|⟨x,rfl⟩|⟨y,rfl⟩
  · exact F.gate_profit hr hs x
  · exact F.core_profit hr hm hs x hv
  · exact sum_nonneg fun w _ => F.low_profit hr y w

end Frame
end Amplifier

end EvoMoranAsymptotics
