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
# Core Definitions for Cranston-West MED Decompositions

This module provides the exact Lean 4 formalization of Definition 4 of Daniel W. Cranston and
Douglas B. West (*SIAM J. Discrete Math.* 23(2), 2009, 872-881; `arXiv:0806.1348v1`), together
with basic degree-partition identities and graph-isomorphism invariance lemmas.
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

/-! ### Basic Degree and Subgraph Identities -/

lemma degree_congr_fintype {V : Type*} (G : SimpleGraph V) (v : V)
    (f₁ f₂ : Fintype (G.neighborSet v)) :
    @SimpleGraph.degree V G v f₁ = @SimpleGraph.degree V G v f₂ := by
  congr
  exact Subsingleton.elim f₁ f₂

lemma isCubic_iff_dec {V : Type*} [Fintype V] (G : SimpleGraph V)
    (d₁ d₂ : DecidableRel G.Adj) :
    @IsCubic V _ G d₁ ↔ @IsCubic V _ G d₂ := by
  constructor
  · intro h v
    rw [degree_congr_fintype G v]
    exact h v
  · intro h v
    rw [degree_congr_fintype G v]
    exact h v

lemma isMEDDecomp_iff_dec {V : Type*} [Fintype V]
    {G G₁ G₂ G₃ : SimpleGraph V}
    (d₁ d₁' : DecidableRel G₁.Adj) (d₃ d₃' : DecidableRel G₃.Adj) :
    @IsMEDDecomp V _ G G₁ G₂ G₃ d₁ d₃ ↔ @IsMEDDecomp V _ G G₁ G₂ G₃ d₁' d₃' := by
  constructor
  · rintro ⟨hsup, h12, h13, h23, hM, hE, hD1, hD2, hD3⟩
    refine ⟨hsup, h12, h13, h23, fun v => ?_, hE, fun v => ?_, fun c hc => ?_, ?_⟩
    · rw [degree_congr_fintype G₁ v]; exact hM v
    · rw [degree_congr_fintype G₃ v]; exact hD1 v
    · obtain ⟨ht, h6, u, v, hu, hv, huv, hdu, hdv, hlv⟩ := hD2 c hc
      refine ⟨ht, h6, u, v, hu, hv, huv, by rw [degree_congr_fintype G₃ u]; exact hdu,
        by rw [degree_congr_fintype G₃ v]; exact hdv,
        fun w hw hwu hwv => by rw [degree_congr_fintype G₃ w]; exact hlv w hw hwu hwv⟩
    · intro x hx y hy hxy hadj
      apply hD3 _ _ hxy hadj
      · change _ = 1 at hx ⊢; rw [degree_congr_fintype G₃ x]; exact hx
      · change _ = 1 at hy ⊢; rw [degree_congr_fintype G₃ y]; exact hy
  · rintro ⟨hsup, h12, h13, h23, hM, hE, hD1, hD2, hD3⟩
    refine ⟨hsup, h12, h13, h23, fun v => ?_, hE, fun v => ?_, fun c hc => ?_, ?_⟩
    · rw [degree_congr_fintype G₁ v]; exact hM v
    · rw [degree_congr_fintype G₃ v]; exact hD1 v
    · obtain ⟨ht, h6, u, v, hu, hv, huv, hdu, hdv, hlv⟩ := hD2 c hc
      refine ⟨ht, h6, u, v, hu, hv, huv, by rw [degree_congr_fintype G₃ u]; exact hdu,
        by rw [degree_congr_fintype G₃ v]; exact hdv,
        fun w hw hwu hwv => by rw [degree_congr_fintype G₃ w]; exact hlv w hw hwu hwv⟩
    · intro x hx y hy hxy hadj
      apply hD3 _ _ hxy hadj
      · change _ = 1 at hx ⊢; rw [degree_congr_fintype G₃ x]; exact hx
      · change _ = 1 at hy ⊢; rw [degree_congr_fintype G₃ y]; exact hy

lemma hasMED_of_isMEDDecomp {V : Type*} [Fintype V]
    {G G₁ G₂ G₃ : SimpleGraph V}
    [d₁ : DecidableRel G₁.Adj] [d₃ : DecidableRel G₃.Adj]
    (h : IsMEDDecomp G G₁ G₂ G₃) : HasMED G :=
  ⟨G₁, G₂, G₃, (isMEDDecomp_iff_dec d₁ (Classical.decRel G₁.Adj) d₃ (Classical.decRel G₃.Adj)).mp h⟩

lemma neighborFinset_sup {V : Type*} [Fintype V] [DecidableEq V]
    {A B : SimpleGraph V}
    [DecidableRel A.Adj] [DecidableRel B.Adj] [DecidableRel (A ⊔ B).Adj] (v : V) :
    (A ⊔ B).neighborFinset v = A.neighborFinset v ∪ B.neighborFinset v := by
  ext w
  simp [mem_neighborFinset]

lemma degree_sup_of_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {A B : SimpleGraph V}
    [DecidableRel A.Adj] [DecidableRel B.Adj] [DecidableRel (A ⊔ B).Adj]
    (hAB : Disjoint A B) (v : V) :
    (A ⊔ B).degree v = A.degree v + B.degree v := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    ← card_neighborFinset_eq_degree, neighborFinset_sup]
  refine Finset.card_union_of_disjoint ?_
  rw [Finset.disjoint_left]
  intro w hwA hwB
  exact SimpleGraph.disjoint_left.mp hAB v w ((mem_neighborFinset A v w).mp hwA)
    ((mem_neighborFinset B v w).mp hwB)

lemma degree_triple_sum {V : Type*} [Fintype V] [DecidableEq V]
    {G G₁ G₂ G₃ : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    (hsup : G₁ ⊔ G₂ ⊔ G₃ = G)
    (h12 : Disjoint G₁ G₂) (h13 : Disjoint G₁ G₃) (h23 : Disjoint G₂ G₃) (v : V) :
    G₁.degree v + G₂.degree v + G₃.degree v = G.degree v := by
  classical
  have h12_3 : Disjoint (G₁ ⊔ G₂) G₃ := disjoint_sup_left.mpr ⟨h13, h23⟩
  have hdeg12 : (G₁ ⊔ G₂).degree v = G₁.degree v + G₂.degree v :=
    degree_sup_of_disjoint h12 v
  have hdeg123 : (G₁ ⊔ G₂ ⊔ G₃).degree v = (G₁ ⊔ G₂).degree v + G₃.degree v :=
    degree_sup_of_disjoint h12_3 v
  rw [← hdeg12, ← hdeg123]
  subst hsup
  exact degree_congr_fintype _ v _ _

lemma ncard_neighborSet_eq_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.neighborSet v).ncard = G.degree v := by
  rw [← card_neighborFinset_eq_degree, Set.ncard_eq_toFinset_card']
  congr 1

lemma isCycles_iff_degree_zero_or_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsCycles ↔ ∀ v : V, G.degree v = 0 ∨ G.degree v = 2 := by
  constructor
  · intro h v
    by_cases hne : (G.neighborSet v).Nonempty
    · right
      rw [← ncard_neighborSet_eq_degree]
      exact h hne
    · left
      rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [← ncard_neighborSet_eq_degree, hne, Set.ncard_empty]
  · intro h v hne
    rw [ncard_neighborSet_eq_degree]
    rcases h v with h0 | h2
    · exfalso
      obtain ⟨w, hw⟩ := hne
      have : w ∈ G.neighborFinset v := (mem_neighborFinset G v w).mpr hw
      have hpos : 0 < (G.neighborFinset v).card := Finset.card_pos.mpr ⟨w, this⟩
      rw [card_neighborFinset_eq_degree] at hpos
      omega
    · exact h2

lemma med_degree_cases {V : Type*} [Fintype V] [DecidableEq V]
    {G G₁ G₂ G₃ : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj]
    (hcub : IsCubic G) (hmed : IsMEDDecomp G G₁ G₂ G₃) (v : V) :
    (G₁.degree v = 1 ∧ G₂.degree v = 2 ∧ G₃.degree v = 0) ∨
    (G₁.degree v = 0 ∧ G₂.degree v = 2 ∧ G₃.degree v = 1) ∨
    (G₁.degree v = 0 ∧ G₂.degree v = 0 ∧ G₃.degree v = 3) := by
  rcases hmed with ⟨hsup, h12, h13, h23, hM, hE, hD⟩
  have hsum : G₁.degree v + G₂.degree v + G₃.degree v = 3 := by
    rw [degree_triple_sum hsup h12 h13 h23 v, hcub v]
  have h1 : G₁.degree v ≤ 1 := hM v
  have h2 : G₂.degree v = 0 ∨ G₂.degree v = 2 :=
    (isCycles_iff_degree_zero_or_two G₂).mp hE.1 v
  have h3 : G₃.degree v = 0 ∨ G₃.degree v = 1 ∨ G₃.degree v = 3 := hD.1 v
  omega

lemma bot_connectedComponent_supp {V : Type*} (v : V) :
    ((⊥ : SimpleGraph V).connectedComponentMk v).supp = {v} := by
  ext w
  simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_singleton_iff]
  constructor
  · intro hr
    obtain ⟨p⟩ := hr
    cases p with
    | nil => rfl
    | cons hadj _ => exact False.elim hadj
  · rintro rfl
    exact Reachable.refl _

lemma isEvenCycleUnion_bot {V : Type*} : IsEvenCycleUnion (⊥ : SimpleGraph V) := by
  refine ⟨fun v hv => ?_, fun c => ?_⟩
  · exfalso
    obtain ⟨w, hw⟩ := hv
    exact hw
  · refine ConnectedComponent.ind (fun v hc => ?_) c
    exact absurd (by rw [bot_connectedComponent_supp, Set.ncard_singleton]) hc

lemma isIndepDoubleStars_bot {V : Type*} [Fintype V] (G : SimpleGraph V) :
    haveI : DecidableRel (⊥ : SimpleGraph V).Adj := fun _ _ => isFalse id
    IsIndepDoubleStars G (⊥ : SimpleGraph V) := by
  let : DecidableRel (⊥ : SimpleGraph V).Adj := fun _ _ => isFalse id
  have hdeg0 : ∀ v : V, (⊥ : SimpleGraph V).degree v = 0 := fun v => by
    rw [SimpleGraph.degree_eq_zero]
    intro w hw
    exact hw
  refine ⟨fun v => Or.inl (hdeg0 v), fun c hc => ?_, ?_⟩
  · exfalso
    have h1 : c.supp.ncard = 1 :=
      ConnectedComponent.ind (fun v => by rw [bot_connectedComponent_supp v, Set.ncard_singleton]) c
    omega
  · intro u hu
    change (⊥ : SimpleGraph V).degree u = 1 at hu
    rw [hdeg0 u] at hu
    omega

/-! ### Graph Isomorphism Invariance -/

lemma iso_degree_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) [Fintype (G.neighborSet v)] [Fintype (H.neighborSet (e v))] :
    G.degree v = H.degree (e v) := by
  let eqv : G.neighborSet v ≃ H.neighborSet (e v) :=
    { toFun := fun x => ⟨e x.1, e.map_rel_iff.mpr x.2⟩
      invFun := fun y => ⟨e.symm y.1, by simpa using e.symm.map_rel_iff.mpr y.2⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_congr eqv

lemma isCubic_iso_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    IsCubic G ↔ IsCubic H := by
  constructor
  · intro h w
    have hdeg : G.degree (e.symm w) = H.degree (e (e.symm w)) := iso_degree_eq e (e.symm w)
    rw [e.apply_symm_apply] at hdeg
    rw [← hdeg, h (e.symm w)]
  · intro h v
    rw [iso_degree_eq e v, h (e v)]

lemma is3Connected_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hG : Is3Connected G) : Is3Connected H := by
  refine ⟨?_, fun S hS => ?_⟩
  · rw [← Fintype.card_congr e.toEquiv]; exact hG.1
  · let S' : Finset V := S.map e.symm.toEquiv.toEmbedding
    have hS' : S'.card ≤ 2 := by simpa [S'] using hS
    have hconn := hG.2 S' hS'
    have hmem : ∀ v : V, v ∈ (S'ᶜ : Set V) ↔ e v ∈ (Sᶜ : Set W) := by
      intro v
      simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_map, S',
        Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
      constructor
      · intro h hev
        exact h ⟨e v, hev, e.symm_apply_apply v⟩
      · rintro h ⟨y, hy, rfl⟩
        exact h (by simpa using hy)
    let eInd : G.induce (S'ᶜ : Set V) ≃g H.induce (Sᶜ : Set W) :=
      { toFun := fun x => ⟨e x.1, (hmem x.1).mp x.2⟩
        invFun := fun y => ⟨e.symm y.1, (hmem (e.symm y.1)).mpr (by simp [y.2])⟩
        left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
        map_rel_iff' := fun {x y} => by
          change H.Adj (e x.1) (e y.1) ↔ G.Adj x.1 y.1
          exact e.map_rel_iff }
    exact eInd.connected_iff.mp hconn

lemma is3Connected_iso_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    Is3Connected G ↔ Is3Connected H :=
  ⟨is3Connected_of_iso e, is3Connected_of_iso e.symm⟩

lemma hasProper3EdgeColoring_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : HasProper3EdgeColoring G) : HasProper3EdgeColoring H := by
  obtain ⟨c, hc⟩ := hG
  refine ⟨c.pullback e.symm.toHom, ?_⟩
  intro u v w huv huw hvw
  have h1 : G.Adj (e.symm u) (e.symm v) := e.symm.map_rel_iff.mpr huv
  have h2 : G.Adj (e.symm u) (e.symm w) := e.symm.map_rel_iff.mpr huw
  have hne : e.symm v ≠ e.symm w := fun h => hvw (e.symm.injective h)
  exact hc h1 h2 hne

lemma hasProper3EdgeColoring_iso_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    HasProper3EdgeColoring G ↔ HasProper3EdgeColoring H :=
  ⟨hasProper3EdgeColoring_of_iso e, hasProper3EdgeColoring_of_iso e.symm⟩

lemma inTriangle_iso_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) :
    InTriangle G v ↔ InTriangle H (e v) := by
  constructor
  · rintro ⟨a, b, hva, hvb, hab⟩
    exact ⟨e a, e b, e.map_rel_iff.mpr hva, e.map_rel_iff.mpr hvb, e.map_rel_iff.mpr hab⟩
  · rintro ⟨a, b, hva, hvb, hab⟩
    refine ⟨e.symm a, e.symm b, ?_, ?_, ?_⟩
    · simpa using e.symm.map_rel_iff.mpr hva
    · simpa using e.symm.map_rel_iff.mpr hvb
    · exact e.symm.map_rel_iff.mpr hab

lemma isTriangleCovering_iso_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    IsTriangleCovering G ↔ IsTriangleCovering H := by
  constructor
  · intro h u v huv
    have huv' : G.Adj (e.symm u) (e.symm v) := e.symm.map_rel_iff.mpr huv
    rcases h huv' with hu | hv
    · left; simpa using (inTriangle_iso_iff e (e.symm u)).mp hu
    · right; simpa using (inTriangle_iso_iff e (e.symm v)).mp hv
  · intro h u v huv
    rcases h (e.map_rel_iff.mpr huv) with hu | hv
    · left; exact (inTriangle_iso_iff e u).mpr hu
    · right; exact (inTriangle_iso_iff e v).mpr hv

/-- Transport a simple graph along an equivalence of vertex types. -/
def transportGraph {V W : Type*} (e : V ≃ W) (G : SimpleGraph V) : SimpleGraph W :=
  G.comap e.symm

def transportGraphIso {V W : Type*} (e : V ≃ W) (G : SimpleGraph V) : G ≃g transportGraph e G where
  toEquiv := e
  map_rel_iff' := by intro a b; simp [transportGraph]

lemma transportGraph_le {V W : Type*} {G H : SimpleGraph V} (e : V ≃ W) (h : G ≤ H) :
    transportGraph e G ≤ transportGraph e H :=
  fun _ _ hab => h hab

lemma transportGraph_disjoint {V W : Type*} {G H : SimpleGraph V} (e : V ≃ W)
    (h : Disjoint G H) :
    Disjoint (transportGraph e G) (transportGraph e H) := by
  rw [SimpleGraph.disjoint_left]
  intro u v hG hH
  exact SimpleGraph.disjoint_left.mp h _ _ hG hH

lemma transportGraph_sup {V W : Type*} {G H : SimpleGraph V} (e : V ≃ W) :
    transportGraph e (G ⊔ H) = transportGraph e G ⊔ transportGraph e H := by
  ext u v; simp [transportGraph]

lemma connectedComponent_supp_transport {V W : Type*} {G : SimpleGraph V} (e : V ≃ W) (w : W) :
    ((transportGraph e G).connectedComponentMk w).supp =
      e '' (G.connectedComponentMk (e.symm w)).supp := by
  let iso := transportGraphIso e G
  ext y
  simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_image]
  constructor
  · intro hr
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    have hr' : (transportGraph e G).Reachable (iso (e.symm y)) (iso (e.symm w)) := by
      simpa [iso, transportGraphIso] using hr
    exact iso.reachable_iff.mp hr'
  · rintro ⟨x, hx, rfl⟩
    have hr' : (transportGraph e G).Reachable (iso x) (iso (e.symm w)) := iso.reachable_iff.mpr hx
    simpa [iso, transportGraphIso] using hr'

lemma isMEDDecomp_transport {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {G₁ G₂ G₃ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₃.Adj]
    (hmed : IsMEDDecomp G G₁ G₂ G₃) :
    haveI := Classical.decRel (transportGraph e.toEquiv G₁).Adj
    haveI := Classical.decRel (transportGraph e.toEquiv G₃).Adj
    IsMEDDecomp H (transportGraph e.toEquiv G₁) (transportGraph e.toEquiv G₂)
      (transportGraph e.toEquiv G₃) ∧
    ∀ w : W, (transportGraph e.toEquiv G₃).degree w = G₃.degree (e.symm w) := by
  classical
  rcases hmed with ⟨hsup, h12, h13, h23, hM, hE, hD⟩
  let H₁ := transportGraph e.toEquiv G₁
  let H₂ := transportGraph e.toEquiv G₂
  let H₃ := transportGraph e.toEquiv G₃
  let e₁ : G₁ ≃g H₁ := transportGraphIso e.toEquiv G₁
  let e₂ : G₂ ≃g H₂ := transportGraphIso e.toEquiv G₂
  let e₃ : G₃ ≃g H₃ := transportGraphIso e.toEquiv G₃
  have hsupH : H₁ ⊔ H₂ ⊔ H₃ = H := by
    ext u v
    have h1 : (H₁ ⊔ H₂ ⊔ H₃).Adj u v ↔ (G₁ ⊔ G₂ ⊔ G₃).Adj (e.symm u) (e.symm v) := by
      simp only [SimpleGraph.sup_adj, H₁, H₂, H₃, transportGraph, comap_adj]
      rfl
    rw [h1, hsup]
    exact e.symm.map_rel_iff
  have hdeg1 : ∀ w : W, H₁.degree w = G₁.degree (e.symm w) := fun w => by
    have h := (iso_degree_eq e₁ (e.symm w)).symm
    have hew : e₁ (e.symm w) = w := e.apply_symm_apply w
    rw [hew] at h
    exact (degree_congr_fintype H₁ w _ _).trans (h.trans (degree_congr_fintype G₁ _ _ _))
  have hdeg2 : ∀ w : W, H₂.degree w = G₂.degree (e.symm w) := fun w => by
    have h := (iso_degree_eq e₂ (e.symm w)).symm
    have hew : e₂ (e.symm w) = w := e.apply_symm_apply w
    rw [hew] at h
    exact (degree_congr_fintype H₂ w _ _).trans (h.trans (degree_congr_fintype G₂ _ _ _))
  have hdeg3 : ∀ w : W, H₃.degree w = G₃.degree (e.symm w) := fun w => by
    have h := (iso_degree_eq e₃ (e.symm w)).symm
    have hew : e₃ (e.symm w) = w := e.apply_symm_apply w
    rw [hew] at h
    exact (degree_congr_fintype H₃ w _ _).trans (h.trans (degree_congr_fintype G₃ _ _ _))
  refine ⟨⟨hsupH, transportGraph_disjoint e.toEquiv h12,
    transportGraph_disjoint e.toEquiv h13, transportGraph_disjoint e.toEquiv h23, ?_, ?_, ?_⟩,
    fun w => (degree_congr_fintype H₃ w _ _).trans ((hdeg3 w).trans (degree_congr_fintype G₃ (e.symm w) _ _))⟩
  · intro w
    rw [degree_congr_fintype H₁ w, hdeg1 w, degree_congr_fintype G₁ (e.symm w)]
    exact hM (e.symm w)
  · constructor
    · intro w hw
      have hne : (G₂.neighborSet (e.symm w)).Nonempty := by
        obtain ⟨y, hy⟩ := hw
        exact ⟨e.symm y, hy⟩
      rw [ncard_neighborSet_eq_degree, hdeg2 w, ← ncard_neighborSet_eq_degree]
      exact hE.1 hne
    · intro c
      refine ConnectedComponent.ind (fun w hc => ?_) c
      have hsupp := connectedComponent_supp_transport (G := G₂) e.toEquiv w
      have hnc : (H₂.connectedComponentMk w).supp.ncard =
          (G₂.connectedComponentMk (e.symm w)).supp.ncard := by
        rw [hsupp, Set.ncard_image_of_injective _ e.toEquiv.injective]
        rfl
      rw [hnc] at hc ⊢
      exact hE.2 (G₂.connectedComponentMk (e.symm w)) hc
  · refine ⟨fun w => ?_, fun c => ?_, ?_⟩
    · rw [degree_congr_fintype H₃ w, hdeg3 w, degree_congr_fintype G₃ (e.symm w)]
      exact hD.1 (e.symm w)
    · refine ConnectedComponent.ind (fun w hc => ?_) c
      have hsupp := connectedComponent_supp_transport (G := G₃) e.toEquiv w
      let c' := G₃.connectedComponentMk (e.symm w)
      have hnc : (H₃.connectedComponentMk w).supp.ncard = c'.supp.ncard := by
        rw [hsupp, Set.ncard_image_of_injective _ e.toEquiv.injective]
        rfl
      rw [hnc] at hc
      obtain ⟨htree, h6, u, v, hu, hv, huv, hdu, hdv, hleaves⟩ := hD.2.1 c' hc
      have hmem_to : ∀ x : V, x ∈ c'.supp → e x ∈ (H₃.connectedComponentMk w).supp :=
        fun x hx => by rw [hsupp]; exact ⟨x, hx, rfl⟩
      have hmem_inv : ∀ y : W, y ∈ (H₃.connectedComponentMk w).supp → e.symm y ∈ c'.supp := by
        intro y hy
        rw [hsupp] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        have hxeq : e.symm (e.toEquiv x) = x := e.symm_apply_apply x
        rw [hxeq]
        exact hx
      have hcompIso : c'.toSimpleGraph ≃g (H₃.connectedComponentMk w).toSimpleGraph :=
        { toFun := fun x => ⟨e x.1, hmem_to x.1 x.2⟩
          invFun := fun y => ⟨e.symm y.1, hmem_inv y.1 y.2⟩
          left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
          map_rel_iff' := fun {x y} => by
            change G₃.Adj (e.symm (e x.1)) (e.symm (e y.1)) ↔ G₃.Adj x.1 y.1
            simp }
      refine ⟨(Iso.isTree_iff hcompIso).mp htree, by rw [hnc]; exact h6,
        e u, e v, hmem_to u hu, hmem_to v hv,
        by change G₃.Adj (e.symm (e u)) (e.symm (e v)); simpa using huv, ?_, ?_, ?_⟩
      · rw [degree_congr_fintype H₃ (e u), hdeg3 (e u), e.symm_apply_apply u,
          degree_congr_fintype G₃ u]
        exact hdu
      · rw [degree_congr_fintype H₃ (e v), hdeg3 (e v), e.symm_apply_apply v,
          degree_congr_fintype G₃ v]
        exact hdv
      · intro y hy hyu hyv
        have hx : e.symm y ∈ c'.supp := hmem_inv y hy
        have hxu : e.symm y ≠ u := fun h => hyu (by rw [← h, e.apply_symm_apply])
        have hxv : e.symm y ≠ v := fun h => hyv (by rw [← h, e.apply_symm_apply])
        rw [degree_congr_fintype H₃ y, hdeg3 y, degree_congr_fintype G₃ (e.symm y)]
        exact hleaves (e.symm y) hx hxu hxv
    · intro x hx y hy hxy hadj
      change _ = 1 at hx hy
      rw [degree_congr_fintype H₃ x, hdeg3 x] at hx
      rw [degree_congr_fintype H₃ y, hdeg3 y] at hy
      have hne : e.symm x ≠ e.symm y := fun h => hxy (e.symm.injective h)
      have hadj' : G.Adj (e.symm x) (e.symm y) := e.symm.map_rel_iff.mpr hadj
      exact hD.2.2 (by change _ = 1; rw [degree_congr_fintype G₃ (e.symm x)]; exact hx)
        (by change _ = 1; rw [degree_congr_fintype G₃ (e.symm y)]; exact hy) hne hadj'

lemma hasMED_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hG : HasMED G) : HasMED H := by
  classical
  rcases hG with ⟨G₁, G₂, G₃, hmed⟩
  exact ⟨transportGraph e.toEquiv G₁, transportGraph e.toEquiv G₂, transportGraph e.toEquiv G₃,
    (isMEDDecomp_transport e hmed).1⟩

lemma hasMED_iso_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    HasMED G ↔ HasMED H :=
  ⟨hasMED_of_iso e, hasMED_of_iso e.symm⟩

end CranstonWestMED
