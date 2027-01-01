module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Relation
public import Mathlib.Order.Lattice.Nat

/-!
# A Strict Quarter Bound for Packing Dijoins and Tree-Peeling Strengthenings

Statements for Theorems 1 to 4 of
[the manuscript](https://doi.org/10.5281/zenodo.25404975).
-/

@[expose] public section

namespace WoodallStrictQuarter

/-- A finite directed multigraph with vertex type `V` and arc type `E`.
Parallel arcs are allowed; loops belong to no cut and may be discarded via `delLoops`. -/
structure Digraph (V E : Type*) where
  tail : E → V
  head : E → V

namespace Digraph

variable {V E : Type*}

/-- A shore is a nonempty proper subset of `V`. -/
def IsShore [Fintype V] [DecidableEq V] (S : Finset V) : Prop :=
  S.Nonempty ∧ S ≠ Finset.univ

/-- A nontrivial shore has at least 2 vertices on both sides. -/
def IsNontrivialShore [Fintype V] [DecidableEq V] (S : Finset V) : Prop :=
  2 ≤ S.card ∧ 2 ≤ Sᶜ.card

section BasicArcs

variable [DecidableEq V] [Fintype E]

/-- Arcs leaving `S`. -/
def outArcs (D : Digraph V E) (S : Finset V) : Finset E :=
  Finset.univ.filter (fun e => D.tail e ∈ S ∧ D.head e ∉ S)

/-- Arcs entering `S`. -/
def inArcs (D : Digraph V E) (S : Finset V) : Finset E :=
  Finset.univ.filter (fun e => D.tail e ∉ S ∧ D.head e ∈ S)

/-- Number of arcs leaving `S`, denoted `d^+(S)`. -/
def outDeg (D : Digraph V E) (S : Finset V) : ℕ :=
  (D.outArcs S).card

/-- Number of arcs entering `S`, denoted `d^-(S)`. -/
def inDeg (D : Digraph V E) (S : Finset V) : ℕ :=
  (D.inArcs S).card

variable [DecidableEq E]

/-- Undirected boundary `C(S)` of `S`. -/
def cut (D : Digraph V E) (S : Finset V) : Finset E :=
  D.outArcs S ∪ D.inArcs S

/-- Boundary size `d(S) = |C(S)|`. -/
def cutDeg (D : Digraph V E) (S : Finset V) : ℕ :=
  (D.cut S).card

end BasicArcs

section Cuts

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- An ideal shore is a shore `I` with `d^-(I) = 0`. -/
def IsIdealShore (D : Digraph V E) (I : Finset V) : Prop :=
  IsShore I ∧ D.inDeg I = 0

/-- A filter shore is a shore `F` with `d^+(F) = 0`. -/
def IsFilterShore (D : Digraph V E) (F : Finset V) : Prop :=
  IsShore F ∧ D.outDeg F = 0

/-- A dicut shore is an ideal shore with nonempty boundary `C(I)` (i.e. `d^+(I) > 0`). -/
def IsDicutShore (D : Digraph V E) (I : Finset V) : Prop :=
  D.IsIdealShore I ∧ 0 < D.outDeg I

/-- `D` has a dicut. -/
def HasDicut (D : Digraph V E) : Prop :=
  ∃ I : Finset V, D.IsDicutShore I

/-- A dijoin meets every dicut of `D`. -/
def IsDijoin (D : Digraph V E) (J : Finset E) : Prop :=
  ∀ I : Finset V, D.IsDicutShore I → (D.cut I ∩ J).Nonempty

/-- `D` packs `k` pairwise arc-disjoint dijoins. -/
def PacksDijoins (D : Digraph V E) (k : ℕ) : Prop :=
  ∃ f : Fin k → Finset E,
    (∀ i : Fin k, D.IsDijoin (f i)) ∧ Pairwise (fun i j => Disjoint (f i) (f j))

/-- Minimum size `τ(D)` of a dicut of `D` (0 when `D` has no dicut). -/
noncomputable def tau (D : Digraph V E) : ℕ :=
  sInf {n : ℕ | ∃ I : Finset V, D.IsDicutShore I ∧ D.cutDeg I = n}

/-- Maximum number `ν(D)` of pairwise arc-disjoint dijoins of `D`. -/
noncomputable def nu (D : Digraph V E) : ℕ :=
  sSup {k : ℕ | D.PacksDijoins k}

/-- `D` is `d`-edge-connected (underlying multigraph has every shore cut of size at least `d`). -/
def IsEdgeConnected (D : Digraph V E) (d : ℕ) : Prop :=
  ∀ S : Finset V, IsShore S → d ≤ D.cutDeg S

end Cuts

section Connectivity

/-- Undirected adjacency in an arc subset `H`. -/
def AdjIn (D : Digraph V E) (H : Finset E) (u v : V) : Prop :=
  ∃ e ∈ H, (D.tail e = u ∧ D.head e = v) ∨ (D.tail e = v ∧ D.head e = u)

/-- Weak reachability in an arc subset `H`. -/
def WeakReach (D : Digraph V E) (H : Finset E) (u v : V) : Prop :=
  Relation.ReflTransGen (D.AdjIn H) u v

/-- Weak connectivity of `(V, H)`. -/
def IsWeaklyConnected (D : Digraph V E) (H : Finset E) : Prop :=
  ∀ u v : V, D.WeakReach H u v

/-- `D` is weakly connected (using all arcs). -/
def IsWeaklyConnectedGraph [Fintype E] (D : Digraph V E) : Prop :=
  D.IsWeaklyConnected Finset.univ

section FiniteConnectivity

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- A spanning tree of `D` is a weakly connected arc set of size `|V| - 1`. -/
def IsSpanningTree (D : Digraph V E) (T : Finset E) : Prop :=
  D.IsWeaklyConnected T ∧ T.card + 1 = Fintype.card V

/-- Signed divergence `(N z)_v = ∑_{tail e = v} z e - ∑_{head e = v} z e`. -/
def divergence {R : Type*} [AddCommGroup R] (D : Digraph V E) (z : E → R) (v : V) : R :=
  (∑ e ∈ Finset.univ.filter (fun e => D.tail e = v), z e) -
  (∑ e ∈ Finset.univ.filter (fun e => D.head e = v), z e)

/-- A partition `P` of `V` into nonempty pairwise-disjoint parts covering `V`. -/
def IsPartition (P : Finset (Finset V)) : Prop :=
  (∀ S ∈ P, S.Nonempty) ∧
  Set.PairwiseDisjoint (P : Set (Finset V)) id ∧
  P.biUnion id = Finset.univ

/-- Arcs crossing between distinct parts of a partition `P`. -/
def crossingArcs (D : Digraph V E) (P : Finset (Finset V)) : Finset E :=
  Finset.univ.filter (fun e => ∀ S ∈ P, ¬ (D.tail e ∈ S ∧ D.head e ∈ S))

/-- Number `e_G(P)` of arcs joining distinct parts of `P`. -/
def crossingCount (D : Digraph V E) (P : Finset (Finset V)) : ℕ :=
  (D.crossingArcs P).card

end FiniteConnectivity

end Connectivity

end Digraph

section DualAndBarriers

open Digraph

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Red arc load `r_e = ∑_{I : e ∈ outArcs I} mR I`. -/
def redLoad (D : Digraph V E) (mR : Finset V → ℝ) (e : E) : ℝ :=
  ∑ I : Finset V, if e ∈ D.outArcs I then mR I else 0

/-- Blue arc load `s_e = ∑_{F : e ∈ inArcs F} mB F`. -/
def blueLoad (D : Digraph V E) (mB : Finset V → ℝ) (e : E) : ℝ :=
  ∑ F : Finset V, if e ∈ D.inArcs F then mB F else 0

/-- Combined edge weight `w_e = max(r_e, s_e)`. -/
def edgeWeight (D : Digraph V E) (mR mB : Finset V → ℝ) (e : E) : ℝ :=
  max (redLoad D mR e) (blueLoad D mB e)

/-- Total edge weight `W = ∑_e w_e`. -/
def totalWeight (D : Digraph V E) (mR mB : Finset V → ℝ) : ℝ :=
  ∑ e : E, edgeWeight D mR mB e

open Classical in
/-- Spanning-tree reserve `B = max_{T spanning tree} ∑_{e ∉ T} w_e = W - min_T w(T)`
(0 if no spanning tree exists). -/
noncomputable def treeReserve (D : Digraph V E) (mR mB : Finset V → ℝ) : ℝ :=
  if h : (Finset.univ.filter fun T : Finset E => D.IsSpanningTree T).Nonempty then
    (Finset.univ.filter fun T : Finset E => D.IsSpanningTree T).sup' h
      (fun T => ∑ e ∈ Finset.univ \ T, edgeWeight D mR mB e)
  else 0

open Classical in
/-- Strength `σ(D) = min_{P partition, |P| ≥ 2} e_G(P) / (|P| - 1)` of the underlying multigraph
(`0` if `|V| ≤ 1`). -/
noncomputable def strength (D : Digraph V E) : ℝ :=
  let parts : Finset (Finset (Finset V)) :=
    Finset.univ.filter fun P => IsPartition P ∧ 2 ≤ P.card
  if h : parts.Nonempty then
    parts.inf' h fun P => (D.crossingCount P : ℝ) / ((P.card - 1 : ℕ) : ℝ)
  else 0

/-- Parity lattice `L_T = { b : V → ℤ | ∑ b = 0 ∧ ∀ v, b v ≡ d(v) (mod 2) }`. -/
def InParityLattice (D : Digraph V E) (b : V → ℤ) : Prop :=
  ∑ v : V, b v = 0 ∧ ∀ v : V, (b v - (D.cutDeg {v} : ℤ)) % 2 = 0

/-- Reorientation of `D` keeping arcs in `R` forward and reversing arcs outside `R`. -/
def reorient (D : Digraph V E) (R : Finset E) : Digraph V E where
  tail e := if e ∈ R then D.tail e else D.head e
  head e := if e ∈ R then D.head e else D.tail e

/-- A circular `r`-flow on `D` (`2 ≤ r`): an orientation `R` and a real circulation `f`
in `reorient D R` with `1 ≤ f e ≤ r - 1` on every arc. -/
def AdmitsCircularFlow (D : Digraph V E) (r : ℝ) : Prop :=
  2 ≤ r ∧ ∃ (R : Finset E) (f : E → ℝ),
    (∀ v : V, (reorient D R).divergence f v = 0) ∧
    (∀ e : E, 1 ≤ f e ∧ f e ≤ r - 1)

/-- Circular flow number `φ_c(D) = inf { r ≥ 2 : D admits a circular r-flow }`. -/
noncomputable def circularFlowNumber (D : Digraph V E) : ℝ :=
  sInf {r : ℝ | AdmitsCircularFlow D r}

/-- Minimum parity discrepancy
`α(D) = inf { α ≥ 0 : ∃ b ∈ L_T, ∀ Z shore, |b(Z)| ≤ α d(Z) }`. -/
noncomputable def minParityDiscrepancy (D : Digraph V E) : ℝ :=
  sInf {α : ℝ | 0 ≤ α ∧ ∃ b : V → ℤ, InParityLattice D b ∧
    ∀ Z : Finset V, IsShore Z → |(∑ v ∈ Z, (b v : ℝ))| ≤ α * (D.cutDeg Z : ℝ)}

end DualAndBarriers

end WoodallStrictQuarter

open WoodallStrictQuarter WoodallStrictQuarter.Digraph

set_option warn.sorry false

/-- Theorem 1 (Universal strict quarter bound): every finite unweighted digraph `D`
having a dicut with `τ(D) ≥ 4` packs at least `⌊τ(D)/4⌋ + 1` pairwise arc-disjoint dijoins. -/
theorem woodall_strict_quarter_bound
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (D : Digraph V E) (hD : D.HasDicut) (htau : 4 ≤ D.tau) :
    D.tau / 4 + 1 ≤ D.nu := by sorry

/-- Theorem 2(a) (Spanning-tree packing +1): if `H₀` meets every dicut in at least `k` arcs
(`k ≥ 2`) and contains `k - 1` pairwise arc-disjoint spanning trees, then `H₀` contains `k`
pairwise arc-disjoint dijoins. -/
theorem woodall_tree_peeling
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (D : Digraph V E) (k : ℕ) (hk : 2 ≤ k) (H₀ : Finset E)
    (hdicut : ∀ I : Finset V, D.IsDicutShore I → k ≤ (D.cut I ∩ H₀).card)
    (htrees : ∃ T : Fin (k - 1) → Finset E,
      (∀ i, T i ⊆ H₀ ∧ D.IsSpanningTree (T i)) ∧
      Pairwise (fun i j => Disjoint (T i) (T j))) :
    ∃ J : Fin k → Finset E,
      (∀ i, J i ⊆ H₀ ∧ D.IsDijoin (J i)) ∧
      Pairwise (fun i j => Disjoint (J i) (J j)) := by sorry

/-- Theorem 2(c) (Mixed independent-set criterion and sparse witness family): if every dicut
of `D` has size at least `3`, `I` is an independent vertex set in which each vertex has positive
out-degree and in-degree, and `T₁` is a spanning tree containing all arcs incident to `I` whose
complement weakly connects `Iᶜ`, then `D` packs `3` pairwise arc-disjoint dijoins. Also proves
the existence for every `s ≥ 2` of a 3-edge-connected witness digraph on `n = 3s + 1` vertices
and `5s + 1 < 2n - 2` arcs having a dicut, `τ = ν = 3`, and no two disjoint spanning trees. -/
theorem woodall_mixed_independent_set.{u, v} :
    (∀ {V : Type u} {E : Type v} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (D : Digraph V E),
      (∀ U : Finset V, D.IsDicutShore U → 3 ≤ D.cutDeg U) →
      ∀ I : Finset V,
        (∀ e : E, ¬ (D.tail e ∈ I ∧ D.head e ∈ I)) →
        (∀ v ∈ I, 1 ≤ D.outDeg {v} ∧ 1 ≤ D.inDeg {v}) →
        ∀ T₁ : Finset E, D.IsSpanningTree T₁ →
          (∀ e : E, D.tail e ∈ I ∨ D.head e ∈ I → e ∈ T₁) →
          (∀ u ∈ Iᶜ, ∀ v ∈ Iᶜ, D.WeakReach (Finset.univ \ T₁) u v) →
          D.PacksDijoins 3) ∧
    (∀ s : ℕ, 2 ≤ s →
      ∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V)
        (_ : Fintype E) (_ : DecidableEq E) (D : Digraph V E),
        Fintype.card V = 3 * s + 1 ∧
        Fintype.card E = 5 * s + 1 ∧
        Fintype.card E < 2 * Fintype.card V - 2 ∧
        D.IsEdgeConnected 3 ∧
        D.HasDicut ∧
        D.tau = 3 ∧
        D.nu = 3 ∧
        (¬ ∃ T₁ T₂ : Finset E,
          D.IsSpanningTree T₁ ∧ D.IsSpanningTree T₂ ∧ Disjoint T₁ T₂)) := by sorry

/-- Theorem 3 (Strength and `d`-edge-connected linear bounds): for a digraph `D` having a dicut,
proves the strength bound `⌈(1/2 - 1/(2σ(D))) τ(D)⌉ ≤ ν(D)` when `D` is weakly connected with
`σ(D) > 1`, and the `d`-edge-connected bound `⌊(1/2 - 1/d) τ(D)⌋ + 1 ≤ ν(D)` when `d ≥ 4` and
`D` is `d`-edge-connected. -/
theorem woodall_strength_and_connectivity_bounds
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (D : Digraph V E) (hD : D.HasDicut) :
    (D.IsWeaklyConnectedGraph → 1 < strength D →
      Nat.ceil ((1 / 2 - 1 / (2 * strength D)) * (D.tau : ℝ)) ≤ D.nu) ∧
    (∀ d : ℕ, 4 ≤ d → D.IsEdgeConnected d →
      Nat.floor ((1 / 2 - 1 / (d : ℝ)) * (D.tau : ℝ)) + 1 ≤ D.nu) := by sorry

/-- Theorem 4(a)-(b) (Vertex-parity demand equivalence and circular-flow equality): for arbitrary
nonnegative integer demands `jR, jB`, a single arc coloring `R` meets the red demand `jR I` on
every ideal shore `I`'s outgoing cut and the blue demand `jB Iᶜ` on the complementary filter
shore `Iᶜ`'s incoming cut if and only if a zero-sum integer vertex labeling `b` with `b v ≡ d(v)
(mod 2)` satisfies the absolute cut bounds `|b(Z)| ≤ d(Z)` and both demand bounds
`2 * jR I - d(I) ≤ b(I) ≤ d(I) - 2 * jB Iᶜ` on every ideal shore `I`; and for every
2-edge-connected multigraph, `α(D) = 1 - 2 / φ_c(D)`. -/
theorem woodall_vertex_parity_and_circular_flow
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (D : Digraph V E) :
    (∀ jR jB : Finset V → ℕ,
      (∃ R : Finset E, ∀ I : Finset V, D.IsIdealShore I →
        jR I ≤ (D.outArcs I ∩ R).card ∧
        jB Iᶜ ≤ (D.inArcs Iᶜ ∩ (Finset.univ \ R)).card) ↔
      (∃ b : V → ℤ, InParityLattice D b ∧
        (∀ Z : Finset V, |∑ v ∈ Z, b v| ≤ (D.cutDeg Z : ℤ)) ∧
        ∀ I : Finset V, D.IsIdealShore I →
          2 * (jR I : ℤ) - (D.cutDeg I : ℤ) ≤ ∑ v ∈ I, b v ∧
          ∑ v ∈ I, b v ≤ (D.cutDeg I : ℤ) - 2 * (jB Iᶜ : ℤ))) ∧
    (D.IsEdgeConnected 2 →
      minParityDiscrepancy D = 1 - 2 / circularFlowNumber D) := by sorry

/-- Theorem 4(c) (Explicit `τ = 7` quantitative barrier): existence of a 234-vertex,
459-arc 3-edge-connected digraph with no nontrivial 3-edge cut, no two disjoint spanning
trees, a dicut, and `τ = ν = 7`, such that for every root `o` there exist nonnegative weights
`mR` on ideal shores avoiding `o` and `mB` on filter shores avoiding `o` with combined shore
weight `144`, total edge weight `554`, and maximum off-tree weight (spanning-tree reserve) `282`,
giving reserve ratio `282 / 144 = 47 / 24`. -/
theorem woodall_tau7_barrier_D234 :
    ∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V)
      (_ : Fintype E) (_ : DecidableEq E) (D : Digraph V E),
      Fintype.card V = 234 ∧
      Fintype.card E = 459 ∧
      D.IsEdgeConnected 3 ∧
      (∀ Z : Finset V, IsNontrivialShore Z → 4 ≤ D.cutDeg Z) ∧
      (¬ ∃ T₁ T₂ : Finset E,
        D.IsSpanningTree T₁ ∧ D.IsSpanningTree T₂ ∧ Disjoint T₁ T₂) ∧
      D.HasDicut ∧
      D.tau = 7 ∧
      D.nu = 7 ∧
      ∀ o : V, ∃ mR mB : Finset V → ℝ,
        (∀ U, 0 ≤ mR U) ∧ (∀ U, 0 < mR U → D.IsIdealShore U ∧ o ∉ U) ∧
        (∀ U, 0 ≤ mB U) ∧ (∀ U, 0 < mB U → D.IsFilterShore U ∧ o ∉ U) ∧
        (∑ U : Finset V, mR U + ∑ U : Finset V, mB U = 144) ∧
        totalWeight D mR mB = 554 ∧
        treeReserve D mR mB = 282 ∧
        treeReserve D mR mB / (∑ U : Finset V, mR U + ∑ U : Finset V, mB U) = 47 / 24 := by sorry
