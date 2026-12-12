module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Uniform bunkbed percolation with three fixed posts

Kasteleyn's bunkbed inequality predicts that starting in the upper layer,
one is at least as likely to reach the upper copy of a target as the lower copy.
Both examples below reverse this inequality. The second base graph also has
a crossing-free straight-line drawing in the real plane.

Source: Tomás Correia, https://doi.org/10.5281/zenodo.25114707.
-/

@[expose] public section

namespace BunkbedModel

variable {V : Type*}

/-- An outcome specifies one independent fair bit per layer and unordered base edge.
All outcomes have equal weight. The upper layer is indexed by `true`. -/
abbrev Outcome (G : SimpleGraph V) := Bool → G.edgeSet → Bool

/-- Vertical edges are present exactly at the posts in `T`. Within each layer,
a horizontal edge is present exactly when its bit is true. -/
def percolated (G : SimpleGraph V) (T : Finset V) (ω : Outcome G) :
    SimpleGraph (V × Bool) where
  Adj x y := (x.1 = y.1 ∧ x.2 ≠ y.2 ∧ x.1 ∈ T) ∨
    (x.2 = y.2 ∧ ∃ e : G.edgeSet, s(x.1, y.1) = e.val ∧ ω x.2 e = true)
  symm := ⟨fun _x _y h => h.elim
    (fun v => .inl ⟨v.1.symm, Ne.symm v.2.1, (congrArg (fun z => z ∈ T) v.1).mp v.2.2⟩)
    (fun a => .inr ⟨a.1.symm, a.2.elim fun e he =>
      ⟨e, Sym2.eq_swap.trans he.1, (congrArg (fun b => ω b e) a.1.symm).trans he.2⟩⟩)⟩
  loopless := ⟨fun _x h => h.elim (fun v => v.2.1 rfl)
    (fun a => a.2.elim fun e he =>
      (G.mem_edgeSet.mp ((congrArg (fun z => z ∈ G.edgeSet) he.1).mpr e.property)).ne rfl)⟩

/-- The probability of an open path from `x` to `y` is the fraction of all
assignments of the horizontal bits for which the vertices are reachable. -/
noncomputable def probability [_vertices : Fintype V] [_eqV : DecidableEq V]
    (G : SimpleGraph V)
    (T : Finset V) (x y : V × Bool) : ℚ :=
  (Nat.card {ω : Outcome G // (percolated G T ω).Reachable x y} : ℚ) /
    Nat.card (Outcome G)

/-- The open line segment from `p` to `q` in the real plane. -/
def openEdge (p q : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    z = ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2)}

/-- A straight-line planar embedding has distinct vertex positions, no vertex
inside a nonincident edge, and disjoint interiors for distinct unordered edges. -/
def StraightLine (G : SimpleGraph V) (pos : V → ℝ × ℝ) : Prop :=
  Function.Injective pos ∧
  (∀ a b, G.Adj a b → ∀ v, v ≠ a → v ≠ b → pos v ∉ openEdge (pos a) (pos b)) ∧
  (∀ a b c d, G.Adj a b → G.Adj c d → s(a, b) ≠ s(c, d) →
    Disjoint (openEdge (pos a) (pos b)) (openEdge (pos c) (pos d)))

end BunkbedModel

open BunkbedModel

set_option warn.sorry false

/-- A connected 54-vertex graph with 130 edges violates the fixed-post
bunkbed inequality at probability one half, with the exact gap shown. -/
theorem bunkbed_counterexample_54v :
    ∃ (G : SimpleGraph (Fin 54)) (T : Finset (Fin 54)) (u v : Fin 54),
      G.Connected ∧ Nat.card G.edgeSet = 130 ∧ T.card = 3 ∧
      probability G T (u, true) (v, true) < probability G T (u, true) (v, false) ∧
      probability G T (u, true) (v, true) - probability G T (u, true) (v, false) =
        -44048346544912417043202761606423595644343 / 2^260 := by sorry

/-- The inequality also fails on a straight-line planar 57-vertex graph
with 131 edges and three posts, with the exact gap shown. -/
theorem bunkbed_planar_counterexample_57v :
    ∃ (G : SimpleGraph (Fin 57)) (pos : Fin 57 → ℝ × ℝ)
      (T : Finset (Fin 57)) (u v : Fin 57),
      G.Connected ∧ Nat.card G.edgeSet = 131 ∧ StraightLine G pos ∧ T.card = 3 ∧
      probability G T (u, true) (v, true) < probability G T (u, true) (v, false) ∧
      probability G T (u, true) (v, true) - probability G T (u, true) (v, false) =
        -188535583004119652535772314039030761360823 / 2^262 := by sorry
