import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic

namespace CubeSlides

/-- Ports use the masks of the three active directions, in order i, j, k. -/
def patch : Fin 5 → List (Fin 8 × Fin 8) :=
  ![[(0, 2), (2, 3), (4, 6), (3, 7)],
    [(1, 3), (2, 3), (4, 6), (3, 7)],
    [(5, 7), (2, 3), (4, 6), (3, 7)],
    [(5, 7), (2, 3), (4, 6), (2, 6)],
    [(5, 7), (2, 3), (0, 2), (2, 6)]]

/-- Class zero consists of root-side ports. The other classes contain one tail each. -/
def portClass : Fin 8 → Fin 5 := ![0, 0, 1, 2, 0, 0, 3, 4]

def quotientPatch (s : Fin 5) : List (Fin 5 × Fin 5) :=
  (patch s).map (fun (u, v) => (portClass u, portClass v))

def link [DecidableEq α] (edges : List (α × α)) (u v : α) : Bool :=
  edges.contains (u, v) || edges.contains (v, u)

def canReach (edges : List (Fin 5 × Fin 5)) : ℕ → Fin 5 → Fin 5 → Bool
  | 0, u, v => u == v
  | n + 1, u, v => (u == v) || ([0, 1, 2, 3, 4] : List (Fin 5)).any
      (fun w => link edges u w && canReach edges n w v)

private theorem reach_sound {edges : List (Fin 5 × Fin 5)} {u v : Fin 5} {n : ℕ}
    (h : canReach edges n u v = true) :
    Relation.ReflTransGen (fun a b => link edges a b = true) u v := by
  induction n generalizing u with
  | zero =>
    simp [canReach] at h
    subst u
    exact .refl
  | succ n ih =>
    simp only [canReach, Bool.or_eq_true, beq_iff_eq, List.any_eq_true,
      Bool.and_eq_true] at h
    rcases h with rfl | ⟨w, _, ha, hb⟩
    · exact .refl
    · exact (Relation.ReflTransGen.single (r := fun a b => link edges a b = true) ha).trans (ih hb)

set_option maxRecDepth 4096 in
theorem quotient_patch_connected (s : Fin 5) (u : Fin 5) :
    Relation.ReflTransGen (fun a b => link (quotientPatch s) a b = true) u 0 := by
  apply reach_sound (n := 4)
  fin_cases s <;> fin_cases u <;> decide

private theorem patch_link {s q r : Fin 5} (h : link (quotientPatch s) q r = true) :
    ∃ uv ∈ patch s, (portClass uv.1 = q ∧ portClass uv.2 = r) ∨
      (portClass uv.1 = r ∧ portClass uv.2 = q) := by
  simp only [link, Bool.or_eq_true, List.contains_iff_mem, quotientPatch, List.mem_map] at h
  rcases h with ⟨⟨u, v⟩, huv, hp⟩ | ⟨⟨u, v⟩, huv, hp⟩
  · exact ⟨(u, v), huv, Or.inl (Prod.mk.inj hp)⟩
  · exact ⟨(u, v), huv, Or.inr (Prod.mk.inj hp)⟩

/-- The five stages are connected whenever the unchanged forest connects each port class. -/
theorem patch_connected {V : Type} (forest : SimpleGraph V) (component : V → Fin 5)
    (point : Fin 8 → V) (classes : ∀ u, component (point u) = portClass u)
    (inside : ∀ u v, component u = component v → forest.Reachable u v)
    (stage : Fin 5) (G : SimpleGraph V) (kept : forest ≤ G)
    (additions : ∀ uv ∈ patch stage, G.Adj (point uv.1) (point uv.2)) :
    G.Connected := by
  have within : ∀ u v, component u = component v → G.Reachable u v :=
    fun u v h => (inside u v h).mono kept
  have edges : ∀ q r, link (quotientPatch stage) q r = true →
      ∀ u v, component u = q → component v = r → G.Reachable u v := by
    intro q r h u v hu hv
    obtain ⟨⟨a, b⟩, hm, hab | hab⟩ := patch_link h
    · exact (within u (point a) (hu.trans ((classes a).trans hab.1).symm)).trans
        ((additions (a, b) hm).reachable.trans
        (within (point b) v (((classes b).trans hab.2).trans hv.symm)))
    · exact (within u (point b) (hu.trans ((classes b).trans hab.2).symm)).trans
        ((additions (a, b) hm).symm.reachable.trans
        (within (point a) v (((classes a).trans hab.1).trans hv.symm)))
  have lift {q r : Fin 5}
      (h : Relation.ReflTransGen (fun a b => link (quotientPatch stage) a b = true) q r) :
      ∀ u v, component u = q → component v = r → G.Reachable u v := by
    induction h with
    | refl => exact fun u v hu hv => within u v (hu.trans hv.symm)
    | tail _ hlink ih =>
      intro u v hu hv
      obtain ⟨⟨a, b⟩, hm, hcase | hcase⟩ := patch_link hlink
      · have ha := (classes a).trans hcase.1
        exact (ih u (point a) hu ha).trans (edges _ _ hlink (point a) v ha hv)
      · have hb := (classes b).trans hcase.2
        exact (ih u (point b) hu hb).trans (edges _ _ hlink (point b) v hb hv)
  refine (SimpleGraph.connected_iff_exists_forall_reachable G).2 ⟨point 0, ?_⟩
  intro u
  exact (lift (quotient_patch_connected stage (component u)) u (point 0) rfl (classes 0)).symm

/-- The contracted V-move gives spanning trees at every stage when each replacement preserves
the edge count. The cube interpretation of the ports is the three-bit translation table below. -/
theorem patch_is_tree {V : Type} [Finite V] (forest : SimpleGraph V)
    (component : V → Fin 5) (point : Fin 8 → V)
    (classes : ∀ u, component (point u) = portClass u)
    (inside : ∀ u v, component u = component v → forest.Reachable u v)
    (stage : Fin 5) (G : SimpleGraph V) (kept : forest ≤ G)
    (additions : ∀ uv ∈ patch stage, G.Adj (point uv.1) (point uv.2))
    (count : Nat.card G.edgeSet + 1 = Nat.card V) : G.IsTree :=
  SimpleGraph.isTree_iff_connected_and_card.2
    ⟨patch_connected forest component point classes inside stage G kept additions, count⟩

def removed : Fin 4 → Fin 8 × Fin 8 := ![(0, 2), (1, 3), (3, 7), (4, 6)]
def inserted : Fin 4 → Fin 8 × Fin 8 := ![(1, 3), (5, 7), (2, 6), (0, 2)]
def slideMask : Fin 4 → Nat := ![1, 4, 1, 4]

/-- Each new edge is the translate of the corresponding removed edge in another direction. -/
theorem patch_translates (i : Fin 4) :
    ((removed i).1.val ^^^ slideMask i, (removed i).2.val ^^^ slideMask i) =
      ((inserted i).1.val, (inserted i).2.val) ∧
    ((removed i).1.val ^^^ (removed i).2.val) ≠ slideMask i := by
  fin_cases i <;> decide

#print axioms quotient_patch_connected
#print axioms patch_is_tree
#print axioms patch_translates

end CubeSlides
