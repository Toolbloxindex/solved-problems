module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Prod
public import PFRLogM.Inverse.Graph

@[expose] public section

/-!
A linear section over the range of the first projection extends to the whole
space. Within a coset of the subgroup, a graph point and any vertical residual
determine a subgroup element. Injectivity bounds the number of residuals.
-/

namespace PFRLogM.Inverse
noncomputable section
open scoped BigOperators ComplexConjugate Pointwise
open Finset
variable {p n : ℕ} [Fact p.Prime]

abbrev MatrixMap (p n : ℕ) [Fact p.Prime] := V p n →ₗ[ZMod p] V p n

theorem lift_linear (H : AddSubgroup (Pair p n)) :
    ∃ M : MatrixMap p n, ∀ a ∈ H, (a.1, M a.1) ∈ H := by
  let L := AddSubgroup.toZModSubmodule p H
  let π := (LinearMap.fst (ZMod p) (V p n) (V p n)).comp L.subtype
  obtain ⟨g,hg⟩ := π.rangeRestrict.exists_rightInverse_of_surjective π.range_rangeRestrict
  obtain ⟨F,hF⟩ := g.exists_extend
  refine ⟨(LinearMap.snd (ZMod p) (V p n) (V p n)).comp (L.subtype.comp F),?_⟩
  intro a ha
  let x : L := ⟨a,ha⟩
  have he : π (F a.1) = a.1 := by
    have hh : F a.1 = g (π.rangeRestrict x) := LinearMap.congr_fun hF (π.rangeRestrict x)
    rw [hh]
    exact congrArg Subtype.val (LinearMap.congr_fun hg (π.rangeRestrict x))
  have hm : (F a.1).val ∈ H := (F a.1).property
  exact (show (F a.1).val = (a.1,(F a.1).val.2) from Prod.ext he rfl) ▸ hm

theorem big_fibre {α β : Type} [DecidableEq β] {A : Finset α} (ha : A.Nonempty)
    {X : Finset β} (f : α → β) (hf : ∀ a ∈ A, f a ∈ X) :
    ∃ x ∈ X, A.card ≤ X.card * (A.filter fun a => f a = x).card := by
  obtain ⟨a,h⟩ := ha
  obtain ⟨x,hx,he⟩ := Finset.exists_max_image X (fun x => (A.filter fun a => f a = x).card)
    ⟨f a,hf a h⟩
  refine ⟨x,hx,?_⟩
  conv_lhs => rw [card_eq_sum_card_fiberwise hf]
  simpa only [Finset.sum_const,smul_eq_mul] using Finset.sum_le_sum he


theorem graph_coset {H : AddSubgroup (Pair p n)} {A : Finset (Pair p n)}
    (hi : Set.InjOn Prod.fst (A : Set (Pair p n))) {x : Pair p n} (hx : ∀ a ∈ A, a-x ∈ H) :
    ∃ (M : MatrixMap p n) (b : Pair p n → V p n),
      A.card * (A.image b).card ≤ Nat.card H ∧
      ∀ a : Pair p n, a.2 = M a.1 + (b a + (x.2 - M x.1)) := by
  classical
  obtain ⟨M,hm⟩ := lift_linear H
  let b := fun a : Pair p n => (a-x).2 - M (a-x).1
  refine ⟨M,b,?_,fun a => by simp only [b,Prod.fst_sub,Prod.snd_sub,map_sub]; abel⟩
  let T := A ×ˢ A.image b
  let g : Pair p n × V p n → Pair p n :=
    fun z => ((z.1-x).1, M (z.1-x).1 + z.2)
  have hg : Set.InjOn g (T : Set _) := by
    rintro ⟨a,u⟩ h1 ⟨c,v⟩ h2 he
    simp only [g,Prod.fst_sub,Prod.mk.injEq,sub_left_inj] at he
    obtain rfl := hi (mem_product.mp h1).1 (mem_product.mp h2).1 he.1
    exact Prod.ext rfl (add_left_cancel he.2)
  have he : T.image g ⊆ (H : Set (Pair p n)).toFinset := by
    intro z hz
    obtain ⟨⟨a,u⟩,h,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hu⟩ := mem_product.mp h
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hu
    have hc' : ((0:V p n),b c) ∈ H := by
      have he : c-x - ((c-x).1,M (c-x).1) = ((0:V p n),b c) :=
        Prod.ext (sub_self _) rfl
      rw [← he]
      exact H.sub_mem (hx c hc) (hm _ (hx c hc))
    simpa [g] using H.add_mem (hm _ (hx a ha)) hc'
  have hc := Finset.card_le_card he
  rw [card_image_of_injOn hg,Set.toFinset_card] at hc
  rw [← Finset.card_product,Nat.card_eq_fintype_card]
  exact hc


theorem covered_graph {T : Finset (Pair p n)} (ht : T.Nonempty)
    (hi : Set.InjOn Prod.fst (T : Set (Pair p n))) {H : AddSubgroup (Pair p n)}
    (hh : Nat.card H ≤ T.card) {X : Finset (Pair p n)}
    (hx : ∀ a ∈ T, ∃ x ∈ X, a-x ∈ H) :
    ∃ (M : MatrixMap p n) (w : V p n) (B : Finset (Pair p n)), B ⊆ T ∧
      T.card ≤ X.card^2*B.card ∧ ∀ a ∈ B, a.2 = M a.1 + w := by
  classical
  choose! g hg hg' using hx
  obtain ⟨x,_,hc⟩ := big_fibre ht g hg
  let A := T.filter fun a => g a = x
  have ha : A ⊆ T := filter_subset _ _
  have hp : A.Nonempty := by
    exact Finset.card_pos.mp (Nat.pos_of_mul_pos_left (ht.card_pos.trans_le hc))
  obtain ⟨M,b,hb,he⟩ := graph_coset (H := H) (x := x) (hi.mono ha)
    (fun a h => by rw [← (mem_filter.mp h).2]; exact hg' a (ha h))
  have hk : (A.image b).card ≤ X.card := by
    apply Nat.le_of_mul_le_mul_left _ hp.card_pos
    rw [mul_comm _ X.card]
    exact hb.trans (hh.trans hc)
  obtain ⟨z,_,hz⟩ := big_fibre (X := A.image b) hp b (fun a h => mem_image_of_mem b h)
  refine ⟨M,z + (x.2-M x.1),A.filter (fun a => b a = z),(filter_subset _ _).trans ha,?_,?_⟩
  · rw [sq,mul_assoc]
    exact hc.trans (Nat.mul_le_mul_left _ (hz.trans (Nat.mul_le_mul_right _ hk)))
  · intro a h
    rw [he a,(mem_filter.mp h).2]

end
end PFRLogM.Inverse
