module

public import EvoMoranAsymptotics.Expander

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

namespace Amplifier
variable {X Y : Type} [Fintype X] [Fintype Y] {m b : ℕ}
open Expander
abbrev Wire (X : Type) (b w : ℕ) := ((Fin 32 × X) × Fin b) ⊕ Fin w

namespace Wire
variable {w : ℕ} (f : Family X) (e : Fin w ↪ X × Fin (34*b))

def source : Wire X b w → X
  | .inl z => z.1.2
  | .inr i => (e i).1

def target : Wire X b w → X
  | .inl z => f z.1.1 z.1.2
  | .inr i => (e i).1

lemma count (x : X) :
    (univ.filter (fun y => source e y = x ∨ target f e y = x)).card ≤ 100*b := by
  let a : Fin 32 × Fin b → Wire X b w := fun z : Fin 32 × Fin b => Sum.inl ((z.1,x),z.2)
  let d : Fin 32 × Fin b → Wire X b w := fun z : Fin 32 × Fin b => Sum.inl ((z.1,(f z.1).symm x),z.2)
  let T := univ.filter (fun i : Fin w => (e i).1 = x)
  have ht : T.card ≤ 34*b := by
    have hi : Set.InjOn (fun i => (e i).2) (T : Set (Fin w)) := by
      intro i hi j hj z
      exact e.injective (Prod.ext (((mem_filter.mp hi).2).trans (mem_filter.mp hj).2.symm) z)
    rw [← card_image_of_injOn hi]
    simpa using card_le_univ (T.image (fun i => (e i).2))
  have sub : univ.filter (fun y => source e y = x ∨ target f e y = x) ⊆
      (univ.image a ∪ univ.image d) ∪ T.image Sum.inr := by
    rintro (⟨⟨j,u⟩,i⟩|i) hy
    · rcases (mem_filter.mp hy).2 with h|h
      · change u = x at h
        subst u
        exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨(j,i),mem_univ _,rfl⟩))
      · change f j u = x at h
        exact mem_union_left _ (mem_union_right _ (mem_image.mpr
          ⟨(j,i),mem_univ _,by simp [d,← h]⟩))
    · have h : (e i).1 = x := Or.elim (mem_filter.mp hy).2 id id
      exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (card_union_le _ _) card_image_le).trans
  apply (Nat.add_le_add (Nat.add_le_add card_image_le card_image_le) ht).trans
  simp only [card_univ,Fintype.card_prod,Fintype.card_fin]
  omega

lemma expands (hf : Expands f) (s : Finset X) (hs : 2*s.card ≤ Fintype.card X) :
    b*s.card ≤ 2*(univ.filter (fun y => source e y ∈ s ∧ target f e y ∉ s)).card := by
  let A := leaves f s ×ˢ (univ : Finset (Fin b))
  have sub : A.image (Sum.inl : _ → Wire X b w) ⊆
      univ.filter (fun y => source e y ∈ s ∧ target f e y ∉ s) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨h,a⟩ := mem_filter.mp (mem_product.mp hz).1
    exact mem_filter.mpr ⟨mem_univ _,(mem_product.mp h).2,a⟩
  apply le_trans _ (Nat.mul_le_mul_left 2 (card_le_card sub))
  rw [card_image_of_injective _ Sum.inl_injective]
  unfold A
  rw [card_product,card_univ,Fintype.card_fin]
  linarith only [Nat.mul_le_mul_left b (hf s hs)]

end Wire
end Amplifier

end EvoMoranAsymptotics
