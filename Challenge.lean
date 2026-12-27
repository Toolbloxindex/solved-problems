module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

/-!
# Disproof of the Cranston-West MED Decomposition Conjecture

Challenge interface for Theorem 1 (triangle-covering MED dichotomy), explicit 22-vertex
counterexample `G22`, Theorem 4 (complete classification of all 1,024 partial truncations of
the Petersen graph), Theorem 2 (3-connected simple cubic counterexamples of every even order
`n ≥ 22`), and Theorem 5 (truncated Isaacs flower snarks of orders `8k + 2` and `12k` for all
odd `k ≥ 5`), disproving Conjecture 9 of Cranston and West (SIAM J. Discrete Math. 23(2), 2009)
from [Zenodo DOI 10.5281/zenodo.25062409](https://doi.org/10.5281/zenodo.25062409).
-/

@[expose] public section

namespace CranstonWestMED

open SimpleGraph

section Definitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A simple finite graph is cubic (3-regular) if every vertex has degree 3. -/
def IsCubic (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.IsRegularOfDegree 3

/-- Standard vertex 3-connectivity: `|V| ≥ 4` and deleting any `≤ 2` vertices leaves a
connected induced subgraph. -/
def Is3Connected (G : SimpleGraph V) : Prop :=
  4 ≤ Fintype.card V ∧ ∀ S : Finset V, S.card ≤ 2 → (G.induce (Sᶜ : Set V)).Connected

/-- Proper 3-edge-coloring using `SimpleGraph.EdgeLabeling G (Fin 3)`:
distinct edges sharing an endpoint receive distinct colors. -/
def HasProper3EdgeColoring (G : SimpleGraph V) : Prop :=
  ∃ c : G.EdgeLabeling (Fin 3),
    ∀ ⦃u v w : V⦄ (huv : G.Adj u v) (huw : G.Adj u w), v ≠ w → c.get u v huv ≠ c.get u w huw

/-- Vertex `v` lies in a triangle (`K_3`) of `G`. -/
def InTriangle (G : SimpleGraph V) (v : V) : Prop :=
  ∃ a b : V, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b

/-- Every edge of `G` has at least one endpoint in a triangle of `G`. -/
def IsTriangleCovering (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → InTriangle G u ∨ InTriangle G v

/-- `G₁` is a matching subgraph: every vertex has degree at most 1. -/
def IsMatchingGraph (G₁ : SimpleGraph V) [DecidableRel G₁.Adj] : Prop :=
  ∀ v : V, G₁.degree v ≤ 1

/-- `G₂` is a union of vertex-disjoint even cycles: every non-isolated vertex has degree 2
(`G₂.IsCycles`) and every nontrivial connected component has even order. -/
def IsEvenCycleUnion (G₂ : SimpleGraph V) : Prop :=
  G₂.IsCycles ∧ ∀ c : G₂.ConnectedComponent, c.supp.ncard ≠ 1 → Even c.supp.ncard

/-- `G₃` consists of independent 6-vertex double-stars in `G` (Cranston-West Definition 4):
each nontrivial component is a 6-vertex tree with two adjacent degree-3 centers and four
degree-1 leaves, and the union of ALL leaf sets across all components is independent in `G`. -/
def IsIndepDoubleStars (G G₃ : SimpleGraph V) [DecidableRel G₃.Adj] : Prop :=
  (∀ v : V, G₃.degree v = 0 ∨ G₃.degree v = 1 ∨ G₃.degree v = 3) ∧
  (∀ c : G₃.ConnectedComponent, 1 < c.supp.ncard →
    c.toSimpleGraph.IsTree ∧ c.supp.ncard = 6 ∧
    ∃ u v : V, u ∈ c.supp ∧ v ∈ c.supp ∧ G₃.Adj u v ∧
      G₃.degree u = 3 ∧ G₃.degree v = 3 ∧
      ∀ w ∈ c.supp, w ≠ u → w ≠ v → G₃.degree w = 1) ∧
  G.IsIndepSet {v : V | G₃.degree v = 1}

/-- A concrete MED decomposition `(G₁, G₂, G₃)` of `G`. -/
def IsMEDDecomp (G G₁ G₂ G₃ : SimpleGraph V)
    [DecidableRel G₁.Adj] [DecidableRel G₃.Adj] : Prop :=
  G₁ ⊔ G₂ ⊔ G₃ = G ∧ Disjoint G₁ G₂ ∧ Disjoint G₁ G₃ ∧ Disjoint G₂ G₃ ∧
  IsMatchingGraph G₁ ∧ IsEvenCycleUnion G₂ ∧ IsIndepDoubleStars G G₃

/-- Exact faithful Definition 4 of Cranston and West (2009):
an edge-disjoint decomposition `G = G₁ ⊔ G₂ ⊔ G₃` into a matching `G₁`, vertex-disjoint
even cycles `G₂`, and independent 6-vertex double-stars `G₃`. -/
def HasMED (G : SimpleGraph V) : Prop :=
  ∃ (G₁ G₂ G₃ : SimpleGraph V),
    haveI := Classical.decRel G₁.Adj
    haveI := Classical.decRel G₃.Adj
    IsMEDDecomp G G₁ G₂ G₃

end Definitions

/-- Canonical enumeration of the 3 neighbors of `v` in a cubic graph `H`. -/
noncomputable def cubicNbrEquiv {V : Type*} (H : SimpleGraph V) (v : V) : Fin 3 → V :=
  @dite _ (Nonempty (Fin 3 ≃ H.neighborSet v)) (Classical.propDecidable _)
    (fun h => fun i => (Classical.choice h i).1)
    (fun _ => fun _ => v)

/-- Vertex type for partial truncation `Tr_S(H)`: each `v ∈ S` expands to `Fin 3`,
each `v ∉ S` remains `Unit`. -/
abbrev TruncVert {V : Type*} [DecidableEq V] (S : Finset V) :=
  (v : V) × (if v ∈ S then Fin 3 else Unit)

instance instFintypeTruncFiber {V : Type*} [DecidableEq V] (S : Finset V) (v : V) :
    Fintype (if v ∈ S then Fin 3 else Unit) :=
  dite (v ∈ S) (fun h => (ite_eq_left h) ▸ (inferInstance : Fintype (Fin 3)))
    (fun h => (ite_eq_right h) ▸ (inferInstance : Fintype Unit))

instance instDecidableEqTruncFiber {V : Type*} [DecidableEq V] (S : Finset V) (v : V) :
    DecidableEq (if v ∈ S then Fin 3 else Unit) :=
  dite (v ∈ S) (fun h => (ite_eq_left h) ▸ (inferInstance : DecidableEq (Fin 3)))
    (fun h => (ite_eq_right h) ▸ (inferInstance : DecidableEq Unit))

/-- Whether a vertex `x : TruncVert S` matches a cross-fiber target vertex `target : V`. -/
noncomputable def slotMatches {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) (S : Finset V) (x : TruncVert S) (target : V) : Prop :=
  if h : x.1 ∈ S then
    cubicNbrEquiv H x.1 (cast (ite_eq_left h) x.2) = target
  else
    True

/-- Partial truncation `Tr_S(H)` of a simple graph `H` at vertex subset `S`. -/
noncomputable def partialTrunc {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) (S : Finset V) : SimpleGraph (TruncVert S) where
  Adj x y :=
    (x.1 = y.1 ∧ x ≠ y) ∨
    (x.1 ≠ y.1 ∧ H.Adj x.1 y.1 ∧ slotMatches H S x y.1 ∧ slotMatches H S y x.1)
  symm := ⟨fun _ _ h => Or.elim h
    (fun ⟨h1, h2⟩ => Or.inl ⟨h1.symm, h2.symm⟩)
    (fun ⟨h1, h2, h3, h4⟩ => Or.inr ⟨h1.symm, h2.symm, h4, h3⟩)⟩
  loopless := ⟨fun _ h => Or.elim h
    (fun ⟨_, h2⟩ => h2 rfl)
    (fun ⟨h1, _⟩ => h1 rfl)⟩

/-- The 3 neighbors of each vertex in the standard Petersen graph:
outer 5-cycle `0-1-2-3-4-0`, inner pentagram `5-7-9-6-8-5`, spokes `i-(i+5)`. -/
def petNbrs : Fin 10 → List (Fin 10)
  | ⟨0, _⟩ => [1, 4, 5]
  | ⟨1, _⟩ => [0, 2, 6]
  | ⟨2, _⟩ => [1, 3, 7]
  | ⟨3, _⟩ => [2, 4, 8]
  | ⟨4, _⟩ => [3, 0, 9]
  | ⟨5, _⟩ => [0, 7, 8]
  | ⟨6, _⟩ => [1, 8, 9]
  | ⟨7, _⟩ => [2, 5, 9]
  | ⟨8, _⟩ => [3, 5, 6]
  | ⟨9, _⟩ => [4, 6, 7]

/-- Decidable adjacency predicate for `petGraph`. -/
def petAdj (u v : Fin 10) : Bool :=
  (petNbrs u).contains v

lemma petAdj_symm : ∀ u v : Fin 10, petAdj u v = true → petAdj v u = true := by
  decide

lemma petAdj_irrefl : ∀ u : Fin 10, ¬ (petAdj u u = true) := by
  decide

/-- The Petersen graph on `Fin 10`. -/
def petGraph : SimpleGraph (Fin 10) where
  Adj u v := petAdj u v = true
  symm := ⟨fun u v h => petAdj_symm u v h⟩
  loopless := ⟨fun u h => petAdj_irrefl u h⟩

instance instDecidableRelPetGraph : DecidableRel petGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (petAdj u v = true))

/-- Explicit computable neighbor bijection `Fin 3 → Fin 10` at each vertex of `petGraph`. -/
def petNbrAt (v : Fin 10) (i : Fin 3) : Fin 10 :=
  match v, i with
  | ⟨0, _⟩, 0 => 1 | ⟨0, _⟩, 1 => 4 | ⟨0, _⟩, 2 => 5
  | ⟨1, _⟩, 0 => 0 | ⟨1, _⟩, 1 => 2 | ⟨1, _⟩, 2 => 6
  | ⟨2, _⟩, 0 => 1 | ⟨2, _⟩, 1 => 3 | ⟨2, _⟩, 2 => 7
  | ⟨3, _⟩, 0 => 2 | ⟨3, _⟩, 1 => 4 | ⟨3, _⟩, 2 => 8
  | ⟨4, _⟩, 0 => 3 | ⟨4, _⟩, 1 => 0 | ⟨4, _⟩, 2 => 9
  | ⟨5, _⟩, 0 => 0 | ⟨5, _⟩, 1 => 7 | ⟨5, _⟩, 2 => 8
  | ⟨6, _⟩, 0 => 1 | ⟨6, _⟩, 1 => 8 | ⟨6, _⟩, 2 => 9
  | ⟨7, _⟩, 0 => 2 | ⟨7, _⟩, 1 => 5 | ⟨7, _⟩, 2 => 9
  | ⟨8, _⟩, 0 => 3 | ⟨8, _⟩, 1 => 5 | ⟨8, _⟩, 2 => 6
  | ⟨9, _⟩, 0 => 4 | ⟨9, _⟩, 1 => 6 | ⟨9, _⟩, 2 => 7

/-- Explicit decoding of `Fin 22` into `(petVertex, Option (Fin 3))` representing `Tr_{S₆}(Pet)`. -/
def g22Decode : Fin 22 → Fin 10 × Option (Fin 3)
  | ⟨0, _⟩ => (0, none) | ⟨1, _⟩ => (2, none) | ⟨2, _⟩ => (8, none) | ⟨3, _⟩ => (9, none)
  | ⟨4, _⟩ => (1, some 0) | ⟨5, _⟩ => (1, some 1) | ⟨6, _⟩ => (1, some 2)
  | ⟨7, _⟩ => (3, some 0) | ⟨8, _⟩ => (3, some 1) | ⟨9, _⟩ => (3, some 2)
  | ⟨10, _⟩ => (4, some 0) | ⟨11, _⟩ => (4, some 1) | ⟨12, _⟩ => (4, some 2)
  | ⟨13, _⟩ => (5, some 0) | ⟨14, _⟩ => (5, some 1) | ⟨15, _⟩ => (5, some 2)
  | ⟨16, _⟩ => (6, some 0) | ⟨17, _⟩ => (6, some 1) | ⟨18, _⟩ => (6, some 2)
  | ⟨19, _⟩ => (7, some 0) | ⟨20, _⟩ => (7, some 1) | _ => (7, some 2)

def g22SlotOk (v : Fin 10) (slot : Option (Fin 3)) (target : Fin 10) : Bool :=
  match slot with
  | none => true
  | some i => petNbrAt v i == target

/-- Computable adjacency relation of the minimal 22-vertex counterexample `G₂₂`. -/
def g22Adj (x y : Fin 22) : Bool :=
  let (vx, sx) := g22Decode x
  let (vy, sy) := g22Decode y
  (vx == vy && x != y) ||
  (vx != vy && petAdj vx vy && g22SlotOk vx sx vy && g22SlotOk vy sy vx)

lemma g22Adj_symm : ∀ x y : Fin 22, g22Adj x y = true → g22Adj y x = true := by
  decide

lemma g22Adj_irrefl : ∀ x : Fin 22, ¬ (g22Adj x x = true) := by
  decide

/-- Explicit 22-vertex 3-connected simple cubic counterexample `G₂₂ = Tr_{S₆}(Pet)`. -/
def G22 : SimpleGraph (Fin 22) where
  Adj x y := g22Adj x y = true
  symm := ⟨fun x y h => g22Adj_symm x y h⟩
  loopless := ⟨fun x h => g22Adj_irrefl x h⟩

instance instDecidableRelG22 : DecidableRel G22.Adj := fun x y =>
  inferInstanceAs (Decidable (g22Adj x y = true))

end CranstonWestMED

open CranstonWestMED

set_option warn.sorry false

/-- Theorem 1: A triangle-covering simple cubic graph admits a MED decomposition if and only if
it is properly 3-edge-colorable. -/
theorem cranston_west_theorem1_triangle_covering_dichotomy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcub : IsCubic G) (htc : IsTriangleCovering G) :
    HasMED G ↔ HasProper3EdgeColoring G := by sorry

/-- Explicit 22-vertex counterexample `G22`: cubic, 3-connected, triangle-covering, and
admitting no MED decomposition, disproving Cranston-West Conjecture 9. -/
theorem cranston_west_g22_counterexample :
    IsCubic G22 ∧ Is3Connected G22 ∧ IsTriangleCovering G22 ∧ ¬ HasMED G22 := by sorry

/-- Theorem 4: A partial truncation `Tr_S(Pet)` admits a MED decomposition if and only if `S` is
not a vertex cover of the Petersen graph; among all 1,024 subsets, exactly 76 fail MED and
948 admit MED. -/
theorem cranston_west_theorem4_pet_partial_truncations :
    (∀ S : Finset (Fin 10),
      HasMED (partialTrunc petGraph S) ↔ ¬ petGraph.IsVertexCover (S : Set (Fin 10))) ∧
    (Finset.univ.filter (fun S : Finset (Fin 10) =>
      @decide (¬ HasMED (partialTrunc petGraph S)) (Classical.propDecidable _))).card = 76 ∧
    (Finset.univ.filter (fun S : Finset (Fin 10) =>
      @decide (HasMED (partialTrunc petGraph S)) (Classical.propDecidable _))).card = 948 := by
  sorry

/-- Theorem 2: For every even integer `n ≥ 22`, there exists a 3-connected simple cubic
triangle-covering graph on `Fin n` admitting no MED decomposition. -/
theorem cranston_west_theorem2_all_even_counterexamples (n : ℕ) (hn : 22 ≤ n) (heven : Even n) :
    ∃ G : SimpleGraph (Fin n),
      haveI := Classical.decRel G.Adj
      IsCubic G ∧ Is3Connected G ∧ IsTriangleCovering G ∧ ¬ HasMED G := by sorry

/-- Theorem 5: For every odd `k ≥ 5`, truncated Isaacs flower snarks yield 3-connected simple
cubic counterexamples on `Fin (8 * k + 2)` and `Fin (12 * k)`. -/
theorem cranston_west_theorem5_isaacs_min_and_full (k : ℕ) (hk : 5 ≤ k) (hodd : Odd k) :
    (∃ G : SimpleGraph (Fin (8 * k + 2)),
      haveI := Classical.decRel G.Adj; IsCubic G ∧ Is3Connected G ∧ ¬ HasMED G) ∧
    (∃ G : SimpleGraph (Fin (12 * k)),
      haveI := Classical.decRel G.Adj; IsCubic G ∧ Is3Connected G ∧ ¬ HasMED G) := by sorry
