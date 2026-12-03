import Mathlib

/-!
# Simple local equiconnections on compact metric ANRs

Source: https://mathoverflow.net/questions/364554 (Cihan, 2020-07-01; CC BY-SA).
Credit: @Toolbloxindex

The question asks whether every compact metric absolute neighborhood retract admits a
continuous local equiconnection that fixes the diagonal and joins distinct endpoints
by simple paths. The asking sentence is: Can we choose the $V$ and $f$ such that when $x \neq y$ in the 1st condition, the path connecting them is a simple path?

Conventions: A metric ANR is a space whose image under every closed embedding into a
metric space is a retract of an open neighborhood of that image. The retraction is
expressed as a continuous map back to the original space that is a left inverse on
the embedded copy. The space and the ambient metric spaces are taken in the same
arbitrary Lean universe. Compactness uses `CompactSpace`. The set `V` belongs to
Mathlib's neighborhood filter `𝓝ˢ (Set.diagonal X)` and carries the subspace topology.
The parameter space is Mathlib's real `unitInterval` with endpoints `0` and `1`.
The map `f` is a `ContinuousMap` on the product. A simple path is an injective
parametrized path, equivalently an embedding of the interval into this metric space.

Not stated here: The general local equiconnectivity of metric ANRs, the equivalence
with the diagonal being a Hurewicz cofibration, or the cited finite-simplicial-complex
result as a separate assertion.
-/

namespace OMA.S_mo_364554

open scoped Topology unitInterval

universe u

/-- A metric absolute neighborhood retract. Every closed embedding into a metric
space has a continuous left inverse on an open neighborhood of its image. -/
def IsMetricANR (X : Type u) [MetricSpace X] : Prop :=
  ∀ (Y : Type u) [MetricSpace Y] (e : X → Y), (Topology.IsClosedEmbedding e →
    ∃ (U : Set Y) (_ : IsOpen U) (hU : Set.range e ⊆ U) (r : C(U, X)),
      ∀ x : X, r ⟨e x, hU (Set.mem_range_self x)⟩ = x)

theorem main :
    ∀ (X : Type u) [MetricSpace X] [CompactSpace X], (IsMetricANR X →
      ∃ (V : Set (X × X)) (hV : V ∈ 𝓝ˢ (Set.diagonal X))
        (f : C(V × unitInterval, X)),
        (∀ p : V, f (p, 0) = p.val.1 ∧ f (p, 1) = p.val.2) ∧
        (∀ (x : X) (t : unitInterval),
          f (⟨(x, x), subset_of_mem_nhdsSet hV rfl⟩, t) = x) ∧
        (∀ p : V, (p.val.1 ≠ p.val.2 → Function.Injective (fun t => f (p, t))))) := by
  sorry

end OMA.S_mo_364554
