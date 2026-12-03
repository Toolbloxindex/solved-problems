import Mathlib

/-!
# Free action of the Klein four group on the infinite sphere

Source: https://mathoverflow.net/questions/208110 (Jens Reinhold, 2015-06-01; CC BY-SA).
Credit: @Toolbloxindex

The question is “But can it act freely on $S^{\infty}$?” Here “it” is
$\mathbb Z/2 \times \mathbb Z/2$. The assertion is that this group has a free
continuous action on the weak colimit of the finite-dimensional spheres.

Conventions: The coordinates are real and indexed by `ℕ` from zero. Stage `n` is
 the unit sphere on coordinates `0` through `n`, extended by zeros and given the
 subspace topology from the product `ℕ → ℝ`. The underlying colimit is the indexed
 union. Its weak topology is the supremum of the Mathlib coinduced topologies for
 the stage inclusions, so openness is tested on every stage. The Klein four group
 is `Multiplicative (ZMod 2 × ZMod 2)`. Its action is a `MonoidHom` to the group
 of `Homeomorph`s of the colimit. Freeness means that an element fixing any
 point is the identity.

Not stated here: The introductory finite-sphere obstruction and its periodic
cohomology justification, contractibility of the colimit, and the alternative
models discussed in the comments.
-/

namespace OMA.S_mo_208110

/-- The real unit `n`-sphere with all coordinates after `n` set to zero. -/
def finiteSphere (n : ℕ) : Set (ℕ → ℝ) :=
  {x | (∀ i : ℕ, (n < i → x i = 0)) ∧ (∑ i ∈ Finset.range (n + 1), x i ^ 2) = 1}

/-- The underlying set of the union of the finite spheres. -/
def InfiniteSphere : Type :=
  ↥(⋃ n : ℕ, finiteSphere n)

/-- The inclusion of the `n`-sphere into the union. -/
def stageInclusion (n : ℕ) (x : ↥(finiteSphere n)) : InfiniteSphere :=
  ⟨x.val, Set.mem_iUnion.mpr ⟨n, x.property⟩⟩

/-- The final topology for the inclusions of the finite spheres. -/
instance : TopologicalSpace InfiniteSphere :=
  ⨆ n : ℕ, TopologicalSpace.coinduced (stageInclusion n) inferInstance

theorem main :
    ∃ ρ : Multiplicative (ZMod 2 × ZMod 2) →* (InfiniteSphere ≃ₜ InfiniteSphere),
      ∀ g x, (ρ g x = x → g = 1) := by
  sorry

end OMA.S_mo_208110
