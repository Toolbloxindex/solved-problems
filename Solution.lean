module

public import Bunkbed54v
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Logic.Equiv.Prod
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

namespace Bunkbed

variable {n : ℕ} {W : Type} {D : Board n} {G : SimpleGraph W}

/- Relabel the board by any graph isomorphism. The three hubs become the
fixed posts, and the index of each stored edge becomes an unordered edge. -/
private def posts (φ : base D ≃g G) : Finset W :=
  Finset.univ.map ⟨fun h : Hub => φ (.inr h), fun _ _ h => Sum.inr.inj (φ.injective h)⟩

private theorem card_posts (φ : base D ≃g G) : (posts φ).card = 3 := by
  simp [posts, Hub]

private theorem mem_posts (φ : base D ≃g G) (x : V n) : φ x ∈ posts φ ↔ Post x := by
  simp only [posts, Finset.mem_map, Finset.mem_univ, true_and]
  change (∃ h : Hub, φ (.inr h) = φ x) ↔ ∃ h : Hub, x = .inr h
  exact exists_congr fun _ => φ.injective.eq_iff.trans eq_comm

private noncomputable def edgeIndex (φ : base D ≃g G) : Fin D.edges.length ≃ G.edgeSet :=
  (Equiv.ofBijective _ (edge_bijection D)).trans φ.mapEdgeSet

/-- Pull both layers back along the edge bijection, putting the upper layer first. -/
private noncomputable def coinsEquiv (φ : base D ≃g G) : Outcome G ≃ Sample D :=
  let layer := (edgeIndex φ).symm.arrowCongr (Equiv.refl Bool)
  (Equiv.boolArrowEquivProd _).trans
    ((Equiv.prodComm _ _).trans (Equiv.prodCongr layer layer))

private theorem selected_relabel (φ : base D ≃g G) (ω : Outcome G) (b : Bool) (x y : V n) :
    (∃ e : G.edgeSet, s(φ x, φ y) = e.val ∧ ω b e = true) ↔
      Selected D.edges (fun i => ω b (edgeIndex φ i)) x y := by
  unfold Selected
  refine ((edgeIndex φ).exists_congr ?_).symm
  intro i
  change _ ∧ Inc (D.edges.get i) x y ↔
    s(φ x, φ y) = s(φ (D.edges.get i).1, φ (D.edges.get i).2) ∧ _
  simp only [Inc, Sym2.eq_iff, φ.injective.eq_iff, and_comm]

/-- Every single outcome gives isomorphic open graphs. -/
private noncomputable def openIso (φ : base D ≃g G) (ω : Outcome G) :
    percolated D (coinsEquiv φ ω) ≃g BunkbedModel.percolated G (posts φ) ω where
  toEquiv := φ.toEquiv.prodCongr (Equiv.refl Bool)
  map_rel_iff' := by
    rintro ⟨x, b⟩ ⟨y, c⟩
    change ((φ x = φ y ∧ b ≠ c ∧ φ x ∈ posts φ) ∨
      (b = c ∧ ∃ e : G.edgeSet, s(φ x, φ y) = e.val ∧ ω b e = true)) ↔
      OpenAdj D (coinsEquiv φ ω) (x, b) (y, c)
    rw [φ.injective.eq_iff, mem_posts, selected_relabel]
    cases b <;> cases c <;> simp [OpenAdj, Stack, Vertical, Layer] <;> rfl

/-- The bijection on outcomes restricts to a bijection on successful outcomes.
The library counts these by summing their indicator functions. -/
private theorem probability_relabel [Fintype W] [DecidableEq W] (φ : base D ≃g G) (b : Bool) :
    BunkbedModel.probability G (posts φ) (φ (pt n 0), true) (φ (pt n n), b) =
      probability D b := by
  classical
  let success (σ : Sample D) :=
    Relation.ReflTransGen (percolated D σ).Adj (pt n 0, true) (pt n n, b)
  have event : {ω : Outcome G // (BunkbedModel.percolated G (posts φ) ω).Reachable
      (φ (pt n 0), true) (φ (pt n n), b)} ≃ {σ : Sample D // success σ} :=
    (coinsEquiv φ).subtypeEquiv fun ω =>
      (SimpleGraph.Iso.reachable_iff (φ := openIso φ ω)
        (u := (pt n 0, true)) (v := (pt n n, b))).trans
        (SimpleGraph.reachable_iff_reflTransGen _ _)
  have counts : Nat.card {σ : Sample D // success σ} = count D b := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    rfl
  rw [BunkbedModel.probability, Nat.card_congr event, counts, Nat.card_congr (coinsEquiv φ),
    Nat.card_eq_fintype_card]
  rfl

end Bunkbed

namespace Bunkbed.Planar.Drawing

private theorem reverse_subset (p q : Point) : openEdge p q ⊆ openEdge q p := by
  rintro _ ⟨t, h, k, rfl⟩
  refine ⟨1 - t, sub_pos.mpr k, sub_lt_self _ h, ?_⟩
  simp only [sub_sub_cancel]
  exact Prod.ext (add_comm _ _) (add_comm _ _)

/- The certificate gives each undirected edge one orientation. Reversing
the parametrization does not change the open segment. -/
private theorem arc_geometry {a b : Vertex} (h : G.Adj a b) :
    ∃ e ∈ P57.edges, s(a, b) = s(e.1, e.2) ∧ openEdge (point a) (point b) = interior e := by
  obtain ⟨i, hi⟩ := h
  refine ⟨_, P57.edges.get_mem i, Sym2.eq_iff.mpr hi, ?_⟩
  rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Set.Subset.antisymm (reverse_subset _ _) (reverse_subset _ _)

private theorem planar : StraightLine G point := by
  refine ⟨injective, ?_, ?_⟩
  · intro a b hab v ha hb
    obtain ⟨e, he, eq, seg⟩ := arc_geometry hab
    rw [seg]
    rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact vertex_clear he v ha hb
    · exact vertex_clear he v hb ha
  · intro a b c d hab hcd h
    obtain ⟨e, he, eq, seg⟩ := arc_geometry hab
    obtain ⟨f, hf, eq', seg'⟩ := arc_geometry hcd
    rw [seg, seg']
    exact no_crossing he hf (fun ef => h (eq.trans (ef.symm ▸ eq'.symm)))

private theorem planar_relabel {W : Type} (e : W ≃ Vertex) :
    StraightLine (G.comap e) (point ∘ e) := by
  refine ⟨injective.comp e.injective, ?_, ?_⟩
  · intro a b hab v ha hb
    exact planar.2.1 _ _ hab _ (e.injective.ne ha) (e.injective.ne hb)
  · intro a b c d hab hcd h
    exact planar.2.2 _ _ _ _ hab hcd ((Sym2.map.injective e.injective).ne h)

end Bunkbed.Planar.Drawing

/-- A connected 54-vertex graph with 130 edges violates the fixed-post
bunkbed inequality at probability one half, with the exact gap shown. -/
theorem bunkbed_counterexample_54v :
    ∃ (G : SimpleGraph (Fin 54)) (T : Finset (Fin 54)) (u v : Fin 54),
      G.Connected ∧ Nat.card G.edgeSet = 130 ∧ T.card = 3 ∧
      probability G T (u, true) (v, true) < probability G T (u, true) (v, false) ∧
      probability G T (u, true) (v, true) - probability G T (u, true) (v, false) =
        -44048346544912417043202761606423595644343 / 2^260 := by
  let φ := (Bunkbed.base Bunkbed.H54).overFinIso Bunkbed.hSize.1
  refine ⟨_, Bunkbed.posts φ, φ (Bunkbed.pt 50 0), φ (Bunkbed.pt 50 50),
    φ.connected_iff.mp Bunkbed.hConnected,
    (Nat.card_congr φ.mapEdgeSet).symm.trans Bunkbed.hSize.2.1, Bunkbed.card_posts φ, ?_⟩
  rw [Bunkbed.probability_relabel, Bunkbed.probability_relabel]
  exact ⟨Bunkbed.hProbability, Bunkbed.hProbabilityGap⟩

/-- The inequality also fails on a straight-line planar 57-vertex graph
with 131 edges and three posts, with the exact gap shown. -/
theorem bunkbed_planar_counterexample_57v :
    ∃ (G : SimpleGraph (Fin 57)) (pos : Fin 57 → ℝ × ℝ)
      (T : Finset (Fin 57)) (u v : Fin 57),
      G.Connected ∧ Nat.card G.edgeSet = 131 ∧ StraightLine G pos ∧ T.card = 3 ∧
      probability G T (u, true) (v, true) < probability G T (u, true) (v, false) ∧
      probability G T (u, true) (v, true) - probability G T (u, true) (v, false) =
        -188535583004119652535772314039030761360823 / 2^262 := by
  let e := (Fintype.equivFinOfCardEq Bunkbed.pSize.1).symm
  let φ := Bunkbed.Planar.G.overFinIso Bunkbed.pSize.1
  refine ⟨_, Bunkbed.Planar.Drawing.point ∘ e, Bunkbed.posts φ,
    φ (Bunkbed.pt 53 0), φ (Bunkbed.pt 53 53), φ.connected_iff.mp Bunkbed.Planar.connected,
    (Nat.card_congr φ.mapEdgeSet).symm.trans Bunkbed.pSize.2.1,
    Bunkbed.Planar.Drawing.planar_relabel e, Bunkbed.card_posts φ, ?_⟩
  rw [Bunkbed.probability_relabel, Bunkbed.probability_relabel]
  exact ⟨Bunkbed.pProbability, Bunkbed.pProbabilityGap⟩

#print axioms bunkbed_counterexample_54v
#print axioms bunkbed_planar_counterexample_57v
