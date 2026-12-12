module

public import EvoMoranAsymptotics.Weights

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

def zone (x : X) (S : State n) := (F.fine x).image F.core \ S

def marked (S : State n) := (inside F.core S).filter F.active

lemma zone_size (x : X) (h : 2*((F.marked S).card:ℝ) ≤ b^2/(m:ℝ)^3) :
    b^2/(m:ℝ)^3 / 2 ≤ (F.zone x S).card := by
  let T := (F.fine x).image F.core
  have a : T ∩ S ⊆ (F.marked S).image F.core := by
    intro v hv
    obtain ⟨e,z⟩ := mem_inter.mp hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp e
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,z⟩,
      F.fine_active x y hy⟩,rfl⟩
  have z : ((T ∩ S).card:ℝ) ≤ (F.marked S).card := by
    exact_mod_cast (card_le_card a).trans card_image_le
  have e : (T.card:ℝ) = b^2/(m:ℝ)^3 := by
    unfold T
    rw [card_image_of_injective _ F.ci,F.size_fine]
  have u : ((T \ S).card:ℝ) + (T ∩ S).card = T.card := by
    exact_mod_cast card_sdiff_add_card_inter T S
  change _ ≤ ((T \ S).card:ℝ)
  linarith

lemma zone_sub (x : X) (S : State n) : F.zone x S ⊆ Sᶜ :=
  fun _ e => mem_compl.mpr (mem_sdiff.mp e).2

lemma row_estimate {f cost : Fin n → ℝ} {a : ℝ} {T : State n}
    (ht : T ⊆ Sᶜ) (hc : 0 ≤ cost)
    (h : ∀ w ∈ Sᶜ, 0 ≤ f w + cost w) (g : ∀ w ∈ T, a ≤ f w + cost w)
    (z : ∑ w, cost w ≤ (T.card : ℝ) * a) : 0 ≤ ∑ w ∈ Sᶜ, f w := by
  have u := (sum_le_sum g).trans (sum_le_sum_of_subset_of_nonneg ht (fun w e _ => h w e))
  rw [sum_const,nsmul_eq_mul,sum_add_distrib] at u
  linarith only [u,z,sum_le_sum_of_subset_of_nonneg (subset_univ (Sᶜ))
    (f := cost) (fun w _ _ => hc w)]

lemma core_profit (hr : 1 < r) (hm : Adequate r m)
    (hs : 2*((F.marked S).card:ℝ) ≤ b^2/(m:ℝ)^3) (x : X) (hx : F.core x ∈ S) :
    0 ≤ ∑ w ∈ Sᶜ, profit F.graph r (F.bets r) (F.core x) w := by
  by_cases ha : F.active x
  case neg =>
    apply sum_nonneg
    intro v _
    rw [profit,F.bet_core,ite_eq_right ha,mul_zero,sub_zero]
    have z := F.bets_nn hr v
    exact mul_nonneg (arrow_nonneg _ _ _) (mul_nonneg (zero_lt_one.trans hr).le
      (div_nonneg z (add_nonneg zero_le_one z)))
  let c := (r-1)/2
  let D := r * fraction c - c
  have cp : 0 < c := by unfold c; linarith
  have dp : 0 < D := core_gain hr
  have mp : (0:ℝ) < m := by have := F.mp; positivity
  have bp : (0:ℝ) < b := by have := F.bp; positivity
  let H := (F.gears x).image F.gate
  let bill := fun w => if w ∈ H then c / (b:ℝ)^2 else 0
  have nn : 0 ≤ bill := by intro w; change 0 ≤ bill w; unfold bill; split <;> positivity
  let f := profit F.graph r (F.bets r) (F.core x)
  have fine (w) (hw : w ∈ F.zone x S) : D/(2*(b^2/(m:ℝ)^2)) ≤ f w + bill w := by
    obtain ⟨z,a⟩ := mem_sdiff.mp hw
    obtain ⟨y,e,rfl⟩ := mem_image.mp z
    have ne : y ≠ x := fun he => a (he.symm ▸ hx)
    have ya := F.fine_active x y e
    have ad := (F.adjCC x y).mpr ⟨by rwa [F.fine_eq x ha],ne⟩
    have eq : deg F.graph (F.core y) = deg F.graph (F.core x) := F.deg_active ha ya
    apply le_add_of_le_of_nonneg _ (nn _)
    apply (div_le_div_of_nonneg_left dp.le (F.positive _)
      (show deg F.graph (F.core x) ≤ 2*(b^2/(m:ℝ)^2) by
        rw [← F.size_gear x ha]; exact (F.core_bounds x).2)).trans
    unfold f profit
    rw [arrow,arrow,ite_eq_left ad,ite_eq_left ad.symm,eq,bet_core,bet_core,ite_eq_left ha,ite_eq_left ya]
    unfold D c
    exact le_of_eq (by ring)
  refine row_estimate (F.zone_sub x S) nn ?_ fine ?_
  · intro w hw
    by_cases ad : F.graph.Adj (F.core x) w
    · rcases F.mem_core ad with ⟨y,rfl⟩|⟨y,rfl⟩
      · have hy : F.gate y ∈ H := mem_image.mpr ⟨y,(F.adjCG x y).mp ad,rfl⟩
        unfold bill profit
        rw [ite_eq_left hy,arrow,arrow,ite_eq_left ad,ite_eq_left ad.symm,bet_core,ite_eq_left ha,bet_gate]
        have e := mul_le_mul_of_nonneg_right
          (one_div_le_one_div_of_le (by positivity) (F.gate_bounds y).1) cp.le
        have a := seed_bounds hr m
        have t := a.1
        have z : 0 ≤ 1 / deg F.graph (F.core x) * (r * fraction (seed r m / b)) := by
          have := F.positive (F.core x)
          have := zero_lt_one.trans hr
          unfold fraction
          positivity
        unfold c at *
        simp only [div_eq_mul_inv] at e z ⊢
        linarith only [e,z]
      · have h := (F.adjCC x y).mp ad
        have u : F.core y ∈ F.zone x S :=
          mem_sdiff.mpr ⟨mem_image.mpr ⟨y,by rw [← F.fine_eq x ha]; exact h.1,rfl⟩,mem_compl.mp hw⟩
        exact (by positivity : 0 ≤ D/(2*(b^2/(m:ℝ)^2))).trans (fine _ u)
    · unfold profit
      rw [arrow,ite_eq_right ad,arrow,ite_eq_right (mt SimpleGraph.Adj.symm ad),zero_mul,zero_mul,sub_zero,
        zero_add]
      exact nn _
  · unfold bill
    rw [← sum_filter,show univ.filter (fun w => w ∈ H) = H by ext; simp,sum_const,nsmul_eq_mul]
    have h : (H.card:ℝ) = b^2/(m:ℝ)^2 := by
      unfold H
      rw [card_image_of_injective _ F.gi,F.size_gear x ha]
    rw [h]
    apply le_trans _ (mul_le_mul_of_nonneg_right (F.zone_size x hs)
      (by positivity : 0 ≤ D/(2*(b^2/(m:ℝ)^2))))
    change 4*c ≤ m*D at hm
    field_simp
    linarith only [hm]

end Frame
end Amplifier

end EvoMoranAsymptotics
