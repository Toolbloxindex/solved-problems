import Mathlib

/-!
# Tiling space with a supertile of hypercube unfoldings

Source: https://mathoverflow.net/questions/420028 (Joseph O'Rourke, 2022-04-09; CC BY-SA).
Credit: @Toolbloxindex

The question asks for a single supertile assembled from all congruence classes of hypercube nets. Can the
$261$ unfoldings of the hypercube
be face-to-face glued together, each used
exactly once, to form a supertile that can then tile $3$-space
monohedrally?

Conventions: The hypercube is the real unit $4$-cube. Its eight cubical facets are
indexed by an axis in `Fin 4` and a side in `Bool`, with false for 0 and true
for 1. Each facet is identified with the unit cube in Mathlib's real Euclidean
$3$-space by deleting its fixed coordinate. An unfolding places those cubes by
isometries with pairwise disjoint interiors. The placements agree pointwise on
the retained square hinges and the hinges connect all eight cubes. Connectivity
is expressed by Mathlib's reflexive transitive closure. The `Fin 261` indices
enumerate the resulting unions up to Euclidean congruence, allowing reflections.
The assembled copies have disjoint cube interiors, and full common unit-square
faces connect the copies. The supertile is their union. A monohedral tiling is
a set of Euclidean-isometric copies covering the whole space with pairwise
disjoint interiors. Its copies may have arbitrary orientations and positions.

Not stated here: The count of planar cube nets, the plane tilings by individual
cube nets, the four planar supertiles and their tilings, the space tilings
by individual hypercube nets, and the comment about the Conway criterion and a
possible three-dimensional analogue.
-/

namespace OMA.S_mo_420028

/-- The ambient space of a net, supertile, or tiling. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A facet of the hypercube, specified by its fixed axis and side. -/
abbrev Facet := Fin 4 × Bool

/-- A rigid placement of a unit cube in three-space. -/
abbrev Placement := Space ≃ᵢ Space

/-- The real coordinate selected by a side of a unit cube. -/
def sideCoordinate (side : Bool) : ℝ :=
  if side then 1 else 0

/-- The closed unit cube in three-space. -/
def unitCube : Set Space :=
  {x | ∀ k, x k ∈ Set.Icc 0 1}

/-- The square face of the unit cube on the given axis and side. -/
def unitSquare (axis : Fin 3) (side : Bool) : Set Space :=
  {x ∈ unitCube | x axis = sideCoordinate side}

/-- The facet coordinates of a hypercube point after deleting the fixed axis. -/
def facetCoordinates (facet : Facet) (x : Fin 4 → ℝ) : Space :=
  WithLp.toLp 2 (fun k => x (facet.1.succAbove k))

/-- The common square of the two indicated hypercube facets when their axes differ. -/
def commonRidge (a b : Facet) : Set (Fin 4 → ℝ) :=
  {x | (∀ k, x k ∈ Set.Icc 0 1) ∧
    x a.1 = sideCoordinate a.2 ∧ x b.1 = sideCoordinate b.2}

/-- Two facets are joined by a retained hinge if their common square agrees pointwise
in both placements. -/
def hinge (p : Facet → Placement) (a b : Facet) : Prop :=
  a.1 ≠ b.1 ∧
    ∀ x ∈ commonRidge a b, p a (facetCoordinates a x) = p b (facetCoordinates b x)

/-- A hypercube unfolding keeps its eight cube interiors disjoint and connects the
facets through retained hinges. -/
def IsUnfolding (p : Facet → Placement) : Prop :=
  (∀ a b, (a ≠ b → Disjoint (interior (p a '' unitCube)) (interior (p b '' unitCube)))) ∧
    ∀ a b, Relation.ReflTransGen (hinge p) a b

/-- The solid occupied by the placed facets of a single unfolding. -/
def unfoldingSolid (p : Facet → Placement) : Set Space :=
  ⋃ a, p a '' unitCube

/-- Two placed cubes meet in a full square face of each cube. -/
def ShareSquare (p q : Placement) : Prop :=
  ∃ (i j : Fin 3) (s t : Bool),
    (p '' unitCube) ∩ (q '' unitCube) = p '' unitSquare i s ∧
      (p '' unitCube) ∩ (q '' unitCube) = q '' unitSquare j t

/-- Distinct unfolded copies are adjacent if a cube in each shares a full square. -/
def gluingAdjacent (p : Fin 261 → Facet → Placement) (i j : Fin 261) : Prop :=
  i ≠ j ∧ ∃ a b, ShareSquare (p i a) (p j b)

/-- A monohedral tiling by a solid covers three-space with congruent copies whose
interiors are pairwise disjoint. -/
def TilesSpace (solid : Set Space) : Prop :=
  ∃ copies : Set (Set Space),
    (∀ tile ∈ copies, ∃ move : Placement, tile = move '' solid) ∧
    (⋃ tile ∈ copies, tile) = Set.univ ∧
    ∀ a ∈ copies, ∀ b ∈ copies, (a ≠ b → Disjoint (interior a) (interior b))

theorem main :
    ∃ p : Fin 261 → Facet → Placement,
      (∀ i, IsUnfolding (p i)) ∧
      (∀ q : Facet → Placement, (IsUnfolding q →
        ∃! i : Fin 261, ∃ move : Placement, unfoldingSolid (p i) = move '' unfoldingSolid q)) ∧
      (∀ (i j : Fin 261) (a b : Facet), (i ≠ j →
        Disjoint (interior (p i a '' unitCube)) (interior (p j b '' unitCube)))) ∧
      (∀ i j, Relation.ReflTransGen (gluingAdjacent p) i j) ∧
      TilesSpace (⋃ i, unfoldingSolid (p i)) := by
  sorry

end OMA.S_mo_420028
