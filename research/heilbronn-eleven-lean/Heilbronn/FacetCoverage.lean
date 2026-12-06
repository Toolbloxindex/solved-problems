import Heilbronn.Facets

namespace Heilbronn.Facets

/-- The excluded signs at wall coordinates cannot occur on a displacement
facet inside the square. The other signed coordinates need a dual. -/
def feasible (i : Fin 22) (upper : Bool) : Bool :=
  if upper then decide (goldbergCoordinate i ≠ 18) else decide (goldbergCoordinate i ≠ 0)

private def hasFacet (i : Fin 22) (upper : Bool) : Bool :=
  certificates.any fun d => decide (d.axis = i ∧ d.upper = upper)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coverage_checked :
    (List.finRange 22).all (fun i => [false, true].all fun b =>
      decide (hasFacet i b = feasible i b)) = true := by decide +kernel

theorem facet_count : certificates.length = 36 := by decide

theorem feasible_has_certificate (i : Fin 22) (upper : Bool) (h : feasible i upper = true) :
    ∃ d ∈ certificates, d.axis = i ∧ d.upper = upper := by
  have range := List.all_eq_true.mp coverage_checked i (List.mem_finRange i)
  have bit : upper ∈ [false, true] := by cases upper <;> decide
  have check := of_decide_eq_true (List.all_eq_true.mp range upper bit)
  have result : hasFacet i upper = true := check.trans h
  obtain ⟨d, hd, he⟩ := List.any_eq_true.mp result
  exact ⟨d, hd, of_decide_eq_true he⟩

#print axioms feasible_has_certificate
#print axioms facet_count

end Heilbronn.Facets
