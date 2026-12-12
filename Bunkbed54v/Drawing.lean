module

public import Bunkbed54v.Segments

@[expose] public section

namespace Bunkbed.Planar.Drawing

theorem row_valid {e : Arc} (he : e ∈ P57.edges) :
    vertices.all (offLine e) = true ∧ P57.edges.all (separate e) = true := by
  have h := List.all_eq_true.mp checked_rows e he
  rw [rowOK,Bool.and_eq_true] at h
  exact h

theorem vertex_clear {e : Arc} (he : e ∈ P57.edges)
    (v : Vertex) (a : v ≠ e.1) (b : v ≠ e.2) : point v ∉ interior e := by
  have hc := List.all_eq_true.mp (row_valid he).1 v (mem_vertices v)
  simp [offLine,a,b] at hc
  intro h
  have eq := area_line h
  rw [area_vertex, sub_eq_zero, Nat.cast_inj] at eq
  exact hc eq

theorem no_crossing {e f : Arc} (he : e ∈ P57.edges) (hf : f ∈ P57.edges) (hne : e ≠ f) :
    Disjoint (interior e) (interior f) :=
  disjoint_of_check hne (List.all_eq_true.mp (row_valid he).2 f hf)

/-- Distinct vertex positions, no unrelated vertex in an edge interior and
pairwise disjoint open segments, including for incident edges. -/
theorem straight_line :
    Function.Injective point ∧
    (∀ e ∈ P57.edges, ∀ v, v ≠ e.1 → v ≠ e.2 → point v ∉ interior e) ∧
    (∀ e ∈ P57.edges, ∀ f ∈ P57.edges, e ≠ f → Disjoint (interior e) (interior f)) :=
  ⟨injective, fun _ h => vertex_clear h, fun _ h _ k => no_crossing h k⟩

end Bunkbed.Planar.Drawing
