module

public import EvoMoranAsymptotics.FrameCuts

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

lemma solitary {x : X} (hx : F.core x ∈ S) (hg : (inside F.gate S).card = 0) :
    1 ≤ 2*ceiling b * capacity F.graph S := by
  have bp : (0:ℝ) < b := by have := F.bp; positivity
  have ep := ceiling_pos F.bp
  have gp : (0:ℝ) < (F.gears x).card := by exact_mod_cast (show 0 < (F.gears x).card from (by have := F.bp; omega : 0 < b).trans_le (F.gears_min x))
  have sub : (F.gears x).image F.gate ⊆ Sᶜ := by
    intro v hv
    obtain ⟨y,_,rfl⟩ := mem_image.mp hv
    exact mem_compl.mpr fun h => (card_pos.mpr
      (show (inside F.gate S).Nonempty from ⟨y,mem_filter.mpr ⟨mem_univ _,h⟩⟩)).ne' hg
  have a : ∑ v ∈ (F.gears x).image F.gate, conduct F.graph (F.core x) v ≤ capacity F.graph S :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => conduct_nonneg _ _ _)).trans
      (single_le_sum (f := fun u => ∑ v ∈ Sᶜ, conduct F.graph u v)
        (fun _ _ => sum_nonneg fun _ _ => conduct_nonneg _ _ _) hx)
  rw [sum_image F.gi.injOn] at a
  have z : ∑ _y ∈ F.gears x, 1 / (2*((F.gears x).card:ℝ)*ceiling b) ≤ capacity F.graph S := by
    apply le_trans _ a
    refine sum_le_sum fun y hy => ?_
    rw [conduct_eq,ite_eq_left ((F.adjCG x y).mpr hy)]
    exact one_div_le_one_div_of_le (mul_pos (F.positive _) (F.positive _))
      (mul_le_mul (F.core_bounds x).2 (F.gate_bounds y).2 (F.positive _).le (by positivity))
  rw [sum_const,nsmul_eq_mul] at z
  apply le_trans _ (mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ 2*ceiling b))
  exact le_of_eq (by field_simp)

lemma side (hs : S.Nonempty) (h : 2*(inside F.gate S).card ≤ Fintype.card X) :
    1 + phi F.graph S ≤ 2000*ceiling b * capacity F.graph S := by
  have a := F.gate_cut h
  have c := F.low_cut S
  have b1 : (1:ℝ) ≤ b := by have := F.bp; exact_mod_cast (show 1 ≤ b by omega)
  have z := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) (inside F.gate S).card) b1
  have e : 0 ≤ ceiling b * capacity F.graph S := mul_nonneg (ceiling_pos F.bp).le
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => conduct_nonneg _ _ _)
  have d : 1 ≤ ((inside F.gate S).card : ℝ) + (inside F.low S).card +
      2*ceiling b * capacity F.graph S := by
    by_cases w : 0 < (inside F.gate S).card + (inside F.low S).card
    · have l : (1:ℝ) ≤ ((inside F.gate S).card : ℝ) + (inside F.low S).card :=
        by exact_mod_cast (show 1 ≤ (inside F.gate S).card + (inside F.low S).card from w)
      linarith
    obtain ⟨v,hv⟩ := hs
    rcases F.cases v with ⟨x,rfl⟩|⟨x,rfl⟩|⟨y,rfl⟩
    · have := card_pos.mpr (show (inside F.gate S).Nonempty from
        ⟨x,mem_filter.mpr ⟨mem_univ _,hv⟩⟩)
      omega
    · exact le_add_of_nonneg_of_le (by positivity) (F.solitary hv (by omega))
    · have := card_pos.mpr (show (inside F.low S).Nonempty from
        ⟨y,mem_filter.mpr ⟨mem_univ _,hv⟩⟩)
      omega
  linarith only [F.phi_cut S,a,c,d,z,e]

theorem cuts : GoodCuts F.graph (2000*ceiling b) := by
  intro S hs
  by_cases a : 2*(inside F.gate S).card ≤ Fintype.card X
  · exact (add_le_add le_rfl (min_le_left _ _)).trans
      (F.side (ne_empty_iff_nonempty.mp hs.1) a)
  have eq : inside F.gate Sᶜ = (inside F.gate S)ᶜ := by ext; simp [inside]
  have z : 2*(inside F.gate Sᶜ).card ≤ Fintype.card X := by
    rw [eq,card_compl]; omega
  have w : Sᶜ.Nonempty := ne_empty_iff_nonempty.mp (by simpa using hs.2)
  have c := F.side w z
  rw [capacity_flip] at c
  exact (add_le_add le_rfl (min_le_right _ _)).trans c

theorem valid (hn : 2 ≤ n) : Valid F.graph := good_valid hn F.cuts

end Frame
end Amplifier

end EvoMoranAsymptotics
