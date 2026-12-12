module

public import PFRLogM.Inverse.Popular

@[expose] public section

namespace PFRLogM.Inverse
noncomputable section
open scoped BigOperators ComplexConjugate Pointwise
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G]

theorem neighborhood {S D : Finset G} (hs : S.Nonempty) {r : ℝ} (hr : 0 < r)
    (hd : r*(S.card:ℝ)^2 ≤ ∑ v ∈ S, ((nb S D v).card : ℝ)) :
    ∃ U ⊆ S, r*S.card/2 ≤ U.card ∧
      16 * loss S D (r^2*S.card/32) U ≤ (U.card:ℝ)^2 := by
  let t := r^2*S.card/32
  have hp : (0:ℝ) < S.card := by exact_mod_cast hs.card_pos
  have hc := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun v => ((nb S D v).card:ℝ))
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hc
  have hh : r^2*(S.card:ℝ)^3 ≤ ∑ i ∈ S, ((nb S D i).card:ℝ)^2 := by
    apply le_of_mul_le_mul_left _ hp
    exact (by ring : (S.card:ℝ)*(r^2*(S.card:ℝ)^3) = (r*(S.card:ℝ)^2)^2).trans_le
      ((pow_le_pow_left₀ (by positivity) hd 2).trans hc)
  have he : ∑ _v ∈ S, (r*S.card)^2 / 2 ≤ ∑ v ∈ S,
      (((nb S D v).card:ℝ)^2 - 16 * loss S D t (nb S D v)) := by
    rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
    have hl := loss_total S D (t := t) (by unfold t; positivity)
    unfold t at *
    linarith
  obtain ⟨v,_,hv⟩ := Finset.exists_le_of_sum_le hs he
  refine ⟨nb S D v,filter_subset _ _,?_,?_⟩
  · have hl : 0 ≤ loss S D t (nb S D v) := by unfold loss; positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) (nb S D v).card]
  · nlinarith [sq_nonneg (r*S.card)]


theorem trim {S D U : Finset G} {t : ℝ} (hu : (0:ℝ) < U.card)
    (h : 16 * loss S D t U ≤ (U.card:ℝ)^2) :
    ∃ T ⊆ U, (U.card:ℝ)/2 ≤ T.card ∧ ∀ u ∈ T, ∀ v ∈ T,
      ∃ Z : Finset G, (U.card:ℝ)/2 ≤ Z.card ∧ ∀ z ∈ Z,
        t ≤ (joint S D u z).card ∧ t ≤ (joint S D v z).card := by
  let B := U.filter fun u => (U.card:ℝ) / 4 < (bad S D t U u).card
  have hb (u : G) (hu' : u ∈ U \ B) : ((bad S D t U u).card:ℝ) ≤ (U.card:ℝ)/4 :=
    le_of_not_gt fun hh => (mem_sdiff.mp hu').2 (mem_filter.mpr ⟨(mem_sdiff.mp hu').1,hh⟩)
  refine ⟨U \ B,sdiff_subset,?_,?_⟩
  · have hh : ∑ _u ∈ B, (U.card:ℝ)/4 ≤ loss S D t U := by
      exact (Finset.sum_le_sum (g := fun u => ((bad S D t U u).card:ℝ))
        (fun u hu => (mem_filter.mp hu).2.le)).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity))
    rw [Finset.sum_const,nsmul_eq_mul] at hh
    have hc : (U.card:ℝ) ≤ (U \ B).card + (B.card:ℝ) := by exact_mod_cast card_le_card_sdiff_add_card
    apply le_of_mul_le_mul_left _ hu
    nlinarith
  · intro u hu' v hv
    let W := bad S D t U u ∪ bad S D t U v
    refine ⟨U \ W,?_,?_⟩
    · have h1 : (U.card:ℝ) ≤ (U \ W).card + (W.card:ℝ) := by exact_mod_cast card_le_card_sdiff_add_card
      have h2 : (W.card:ℝ) ≤ (bad S D t U u).card + ((bad S D t U v).card:ℝ) := by
        exact_mod_cast card_union_le _ _
      linarith [hb u hu',hb v hv]
    · intro z hz
      obtain ⟨hz',hn⟩ := mem_sdiff.mp hz
      exact ⟨le_of_not_gt fun ht => hn (mem_union_left _ (mem_filter.mpr ⟨hz',ht⟩)),
        le_of_not_gt fun ht => hn (mem_union_right _ (mem_filter.mpr ⟨hz',ht⟩))⟩

end
end PFRLogM.Inverse
