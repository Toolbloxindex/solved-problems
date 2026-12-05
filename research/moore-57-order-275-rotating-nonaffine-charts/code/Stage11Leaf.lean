/- Arithmetic kernel of the leaf-phase sum; not the graph reduction. -/
import Mathlib

open scoped BigOperators

namespace Stage11Leaf

lemma telescopes (f : ZMod 5 → ZMod 5) :
    ∑ s : ZMod 5, (f (s+1) - f s) = 0 := by
  let e := Equiv.addRight (1 : ZMod 5)
  have he : ∑ s : ZMod 5, f (s+1) = ∑ s : ZMod 5, f s := Equiv.sum_comp e f
  rw [Finset.sum_sub_distrib, he, sub_self]

theorem leaf_shift_zero (h : ZMod 5) (f : Fin 10 → ZMod 5 → ZMod 5)
    (hs : h + ((1 : ZMod 5) + 2 + 3 + 4) +
      (∑ b : Fin 10, ∑ s : ZMod 5, (f b (s+1) - f b s)) = 0) : h = 0 := by
  have h₁ : ((1 : ZMod 5) + 2 + 3 + 4) = 0 := by decide
  have h₂ : (∑ b : Fin 10, ∑ s : ZMod 5, (f b (s+1) - f b s)) = 0 :=
    Finset.sum_eq_zero (fun b _ => telescopes (f b))
  simpa only [h₁, h₂, add_zero] using hs

#print axioms leaf_shift_zero

end Stage11Leaf
