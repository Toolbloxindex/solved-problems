module

public import Mathlib

/-!
# A mapping path space without a CW structure

The mapping path space of a cellular map between finite Hausdorff CW complexes need not admit a CW structure.

Mathematical source: https://mathoverflow.net/questions/137614
-/

@[expose] public section

namespace OMA.S_mo_137614

open Topology

universe u v

/-- A continuous map is cellular if it sends each skeleton into the corresponding skeleton. -/
def IsCellular {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [CWComplex (Set.univ : Set X)] [CWComplex (Set.univ : Set Y)]
    (g : C(X, Y)) : Prop :=
  ∀ n : ℕ, Set.MapsTo g
    (RelCWComplex.skeleton (Set.univ : Set X) n).carrier
    (RelCWComplex.skeleton (Set.univ : Set Y) n).carrier

/-- The mapping path space with the subspace topology from the product with the path space. -/
abbrev MappingPathSpace {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) :=
  {p : X × C(↑unitInterval, Y) // p.2 0 = g p.1}

/-- The proposition from the audited LeftToSolve statement. -/
abbrev claim : Prop :=
    ∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y]
      [T2Space X] [T2Space Y] [CWComplex (Set.univ : Set X)] [CWComplex (Set.univ : Set Y)]
      [RelCWComplex.Finite (Set.univ : Set X)] [RelCWComplex.Finite (Set.univ : Set Y)]
      (g : C(X, Y)),
      (IsCellular g → Nonempty (CWComplex (Set.univ : Set (MappingPathSpace g))))

end OMA.S_mo_137614

theorem OMA.disproof : ¬ (@OMA.S_mo_137614.claim) := by
  sorry
