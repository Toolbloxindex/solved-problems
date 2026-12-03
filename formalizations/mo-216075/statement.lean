import Mathlib

/-!
# Adjunctions of uniformly locally connected spaces

Source: https://mathoverflow.net/questions/216075 (Simon, 2015-08-31; CC BY-SA).
Credit: @Toolbloxindex

Let $i: A \to X$ be a closed cofibration, $f: A \to Y$ a continuous map and $X, Y$ ULC perfectly normal Hausdorff spaces with perfectly normal squares. Then the adjunction space $Z=X \cup_f Y$ is ULC provided its square is perfectly normal.

Conventions: Spaces have arbitrary topologies and share a universe. Squares have the product
topology and the open neighborhood has the subspace topology. `HomotopicRel` fixes the points
of the diagonal and uses the real unit interval as the first factor of the cylinder. A closed
cofibration is a `Topology.IsClosedEmbedding` with the homotopy extension property for
continuous maps into any topological type in the same universe. `PerfectlyNormalSpace` means
normality with every closed set a G-delta, and `T2Space` means Hausdorffness. The adjunction
space is the pushout of the two continuous maps in `TopCat`.

Not stated here: The contextual characterization of uniform local connectedness by a diagonal
cofibration.
-/

namespace OMA.S_mo_216075

universe u

/-- On an open neighborhood of the diagonal, the two projections are homotopic relative
to the diagonal. -/
def UniformlyLocallyConnected (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ U : Set (X × X), IsOpen U ∧ Set.diagonal X ⊆ U ∧
    (ContinuousMap.restrict U ContinuousMap.fst).HomotopicRel
      (ContinuousMap.restrict U ContinuousMap.snd) (Subtype.val ⁻¹' Set.diagonal X)

/-- A closed embedding with the homotopy extension property. -/
def IsClosedCofibration {A X : Type u} [TopologicalSpace A] [TopologicalSpace X]
    (i : C(A, X)) : Prop :=
  Topology.IsClosedEmbedding i ∧
    ∀ (T : Type u) [TopologicalSpace T] (g : C(X, T)) (h : C(unitInterval × A, T)),
      ((∀ a : A, h (0, a) = g (i a)) →
        ∃ H : C(unitInterval × X, T),
          (∀ x : X, H (0, x) = g x) ∧
          (∀ (t : unitInterval) (a : A), H (t, i a) = h (t, a)))

theorem main :
    ∀ (A X : Type u) [TopologicalSpace A] [TopologicalSpace X] (i : C(A, X)),
      (IsClosedCofibration i →
        ∀ (Y : Type u) [TopologicalSpace Y] (f : C(A, Y)),
          (UniformlyLocallyConnected X →
            UniformlyLocallyConnected Y →
            PerfectlyNormalSpace X →
            PerfectlyNormalSpace Y →
            T2Space X →
            T2Space Y →
            PerfectlyNormalSpace (X × X) →
            PerfectlyNormalSpace (Y × Y) →
            let Z := CategoryTheory.Limits.pushout (TopCat.ofHom i) (TopCat.ofHom f)
            (PerfectlyNormalSpace (Z × Z) → UniformlyLocallyConnected Z))) := by
  sorry

end OMA.S_mo_216075
