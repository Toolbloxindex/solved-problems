module

public import Mathlib.Data.List.Sort
public import Bunkbed54v.RotationData
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.GroupTheory.Perm.List

@[expose] public section

namespace Bunkbed.Planar

abbrev G := base P57

def vertices : List Vertex :=
  List.ofFn (fun i : Fin 54 => Sum.inl i) ++ List.ofFn (fun h : Hub => Sum.inr h)

theorem mem_vertices (x : Vertex) : x ∈ vertices := by
  cases x <;> simp only [vertices,List.mem_append,List.mem_ofFn] <;>
    first | exact .inl ⟨_,rfl⟩ | exact .inr ⟨_,rfl⟩

def darts := P57.edges ++ P57.edges.map Prod.swap
def rotated := vertices.flatMap (fun x => (rotation x).map (fun y => (x,y)))

theorem mem_darts (x y : Vertex) : (x,y) ∈ darts ↔ G.Adj x y := by
  change _ ↔ ∃ i, Inc (P57.edges.get i) x y
  rw [darts, List.mem_append, List.mem_map]
  constructor
  · rintro (h|⟨⟨a,b⟩,h,e⟩)
    · obtain ⟨i,hi⟩ := List.mem_iff_get.mp h
      exact ⟨i,by rw [hi]; exact .inl ⟨rfl,rfl⟩⟩
    · obtain ⟨i,hi⟩ := List.mem_iff_get.mp h
      cases e
      exact ⟨i,by rw [hi]; exact .inr ⟨rfl,rfl⟩⟩
  · rintro ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact .inl (P57.edges.get_mem _)
    · exact .inr ⟨_,P57.edges.get_mem i,rfl⟩

theorem mem_rotated (x y : Vertex) : (x,y) ∈ rotated ↔ y ∈ rotation x := by
  simp [rotated,mem_vertices]

def encode (d : Arc) := 64 * rankV d.1 + rankV d.2

theorem rank_inj : Function.Injective (rankV (n := 53)) := by
  rintro (x|x) (y|y) h <;> simp [rankV,Fin.ext_iff] at * <;> omega

theorem encode_inj : Function.Injective encode := by
  have bound (v : Vertex) : rankV v < 64 := by cases v <;> simp [rankV] <;> omega
  intro p q h
  have a := bound p.2
  have b := bound q.2
  unfold encode at h
  exact Prod.ext (rank_inj (by omega)) (rank_inj (by omega))

def ordered (ds : List Arc) := List.insertionSort (· ≤ ·) (ds.map encode)

theorem mem_ordered (d : Arc) (ds : List Arc) : encode d ∈ ordered ds ↔ d ∈ ds := by
  rw [ordered, (List.perm_insertionSort _ _).mem_iff, List.mem_map]
  constructor
  · rintro ⟨e,h,p⟩
    exact encode_inj p ▸ h
  · exact fun h => ⟨_,h,rfl⟩

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option Elab.async false

/- Mathlib exposes the equations of insertion sort. This version on natural
numbers also exposes its body so the kernel can evaluate the certificate. -/
private def insertCode (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: insertCode a l

private theorem ordered_fold (ds : List Arc) :
    ordered ds = (ds.map encode).foldr insertCode [] := by
  have ins (a : ℕ) (l : List ℕ) : List.orderedInsert (· ≤ ·) a l = insertCode a l := by
    induction l with
    | nil => rw [List.orderedInsert_nil, insertCode]
    | cons b l ih => rw [List.orderedInsert_cons, insertCode, ih]
  unfold ordered
  induction ds with
  | nil => rw [List.map_nil, List.insertionSort_nil, List.foldr_nil]
  | cons d ds ih => rw [List.map_cons, List.insertionSort_cons, List.foldr_cons, ih, ins]

theorem order_match : ordered rotated = ordered darts := by
  rw [ordered_fold, ordered_fold]
  decide +kernel

theorem rotation_exact (x y : Vertex) : y ∈ rotation x ↔ G.Adj x y := by
  rw [← mem_rotated, ← mem_darts, ← mem_ordered, order_match, mem_ordered]

theorem rotation_nodup (x : Vertex) : (rotation x).Nodup := by
  have h : vertices.all (fun v => decide (rotation v).Nodup) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h x (mem_vertices x))

theorem dart_count : Nat.card G.Dart = 262 := by
  classical
  rw [Nat.card_eq_fintype_card, SimpleGraph.dart_card_eq_twice_card_edges,
    SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card]
  exact congrArg (2 * ·) pSize.2.1

theorem successor (x : Vertex) (i : ℕ) (h : i < (rotation x).length) :
    (rotation x).formPerm (rotation x)[i] =
      (rotation x)[(i+1) % (rotation x).length]'(Nat.mod_lt _ (by omega)) :=
  List.formPerm_apply_getElem _ (rotation_nodup x) i h

end Bunkbed.Planar
