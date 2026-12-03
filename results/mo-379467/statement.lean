import Mathlib

/-!
# Weaker version of the Borel lemma for vector-valued functions

Source: https://mathoverflow.net/questions/379467 (Jannik Pitt, 2020-12-21; CC BY-SA).
Credit: @Toolbloxindex

Is there a space $V$ such that (ii) holds but (i) doesn't? The question asks for a locally convex
space in which every sequence is realized by a single function with the prescribed Peano expansion
at zero to every order, but some sequence is not realized as the derivatives at zero of any smooth
function on the real line.

Conventions: The witness is a Hausdorff real topological vector space with carrier in `Type`, using Mathlib's
`AddCommGroup`, `Module`, `TopologicalSpace`, `IsTopologicalAddGroup`, `ContinuousSMul`,
`LocallyConvexSpace`, and `T2Space`. The Hausdorff convention gives unique limits for the
derivatives in (i). The sequence index and expansion order are naturals starting at zero. The
Taylor sum includes both 0 and the stated order, with powers and factorial quotients in ℝ acting
by scalar multiplication. In (ii) the function is arbitrary subject to the expansion. Its little-o
remainder means convergence to zero in the topology of the witness space after division by
`|t ^ N|` along the punctured neighborhood of zero. Smoothness
on ℝ means that all successive derivatives exist and are continuous. They are expressed using
Mathlib's `Tendsto` for the difference quotients along punctured neighborhoods, with the original
function as the zeroth derivative.

Not stated here: Borel's lemma for Fréchet spaces, or the failure of (i) for general locally convex
spaces as a separate assertion.
-/

namespace OMA.S_mo_379467

open Filter
open scoped Topology

/-- A Hausdorff locally convex real topological vector space, bundled for existential quantification. -/
structure RealLocallyConvexSpace where
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [realModule : Module ℝ carrier]
  [topology : TopologicalSpace carrier]
  [topologicalAddGroup : IsTopologicalAddGroup carrier]
  [continuousSMul : ContinuousSMul ℝ carrier]
  [locallyConvexSpace : LocallyConvexSpace ℝ carrier]
  [hausdorff : T2Space carrier]

variable {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- The sequence `d` lists the continuous successive derivatives of `f` on the real line. -/
def IsSuccessiveDerivativeFamily (f : ℝ → V) (d : ℕ → ℝ → V) : Prop :=
  d 0 = f ∧
    (∀ j : ℕ, Continuous (d j)) ∧
    (∀ (j : ℕ) (x : ℝ),
      Tendsto (fun h : ℝ => h⁻¹ • (d j (x + h) - d j x))
        (𝓝[≠] (0 : ℝ)) (𝓝 (d (j + 1) x)))

/-- The function `f` has the Peano expansions at zero with prescribed coefficients `v j / j!`. -/
def HasPeanoJet (f : ℝ → V) (v : ℕ → V) : Prop :=
  ∀ N : ℕ,
    Tendsto (fun t : ℝ =>
      (|t ^ N|)⁻¹ • (f t - (Finset.range (N + 1)).sum
        (fun j => (t ^ j / (Nat.factorial j : ℝ)) • v j)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (0 : V))

theorem main :
    ∃ S : RealLocallyConvexSpace,
      letI := S.addCommGroup
      letI := S.realModule
      letI := S.topology
      (∀ v : ℕ → S.carrier, ∃ f : ℝ → S.carrier, HasPeanoJet f v) ∧
      ¬ (∀ v : ℕ → S.carrier,
        ∃ (f : ℝ → S.carrier) (d : ℕ → ℝ → S.carrier),
          IsSuccessiveDerivativeFamily f d ∧ (∀ j : ℕ, d j 0 = v j)) := by
  sorry

end OMA.S_mo_379467
