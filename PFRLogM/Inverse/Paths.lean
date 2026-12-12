module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Abel
public import PFRLogM.Inverse.Trim

@[expose] public section

namespace PFRLogM.Inverse
noncomputable section
open scoped BigOperators ComplexConjugate Pointwise
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G]

abbrev Quad (G : Type) := (G × G) × G × G
def gap (x : Quad G) := x.1.1 - x.1.2 + x.2.1 - x.2.2
def quad (D : Finset G) := (D ×ˢ D) ×ˢ (D ×ˢ D)

theorem paths {S D Z : Finset G} {u v : G} {t : ℝ} (ht : 0 ≤ t)
    (hz : ∀ z ∈ Z, t ≤ (joint S D u z).card ∧ t ≤ (joint S D v z).card) :
    (Z.card:ℝ)*t^2 ≤ ((quad D).filter (fun x => gap x = u-v)).card := by
  let P := Z.sigma (fun z => joint S D u z ×ˢ joint S D v z)
  let f : (Σ _z : G, G × G) → Quad G := fun ⟨z,w,w'⟩ => ((u-w,z-w),(z-w',v-w'))
  have hi : Function.Injective f := by
    rintro ⟨z,w,w'⟩ ⟨a,b,c⟩ h
    simp only [f,Prod.mk.injEq,sub_right_inj] at h
    obtain ⟨⟨rfl,hz'⟩,_,rfl⟩ := h
    obtain rfl := sub_left_inj.mp hz'
    rfl
  have hc : P.image f ⊆ (quad D).filter (fun x => gap x = u-v) := by
    intro x hx
    obtain ⟨⟨z,w,w'⟩,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨_,h⟩ := mem_sigma.mp hy
    obtain ⟨h1,h2⟩ := mem_product.mp h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr (mem_filter.mp h1).2,
      mem_product.mpr (mem_filter.mp h2).2.symm⟩,by simp only [f,gap]; abel⟩
  have he := card_le_card hc
  rw [card_image_of_injective _ hi] at he
  refine le_trans ?_ (Nat.cast_le.mpr he)
  unfold P
  rw [card_sigma,Nat.cast_sum,← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro z h
  rw [card_product,Nat.cast_mul,sq]
  exact mul_le_mul (hz z h).1 (hz z h).2 ht (by positivity)

end
end PFRLogM.Inverse
