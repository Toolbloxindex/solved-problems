module

public import Mathlib

/-!
# A free Klein four action on the infinite sphere

The Klein four group acts freely by homeomorphisms on the union of finite-dimensional spheres with the weak topology determined by the inclusions.

Mathematical source: https://mathoverflow.net/questions/208110
-/

@[expose] public section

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

/-- The proposition from the audited LeftToSolve statement. -/
abbrev claim : Prop :=
    ∃ ρ : Multiplicative (ZMod 2 × ZMod 2) →* (InfiniteSphere ≃ₜ InfiniteSphere),
      ∀ g x, (ρ g x = x → g = 1)

end OMA.S_mo_208110

theorem OMA.solution : @OMA.S_mo_208110.claim := by
  sorry
