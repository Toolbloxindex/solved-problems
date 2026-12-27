module

public import AlFranSimpsonTuffley.Basic
public import Mathlib.Combinatorics.Hall.Finite

@[expose] public section

/-!
# Upright spanning trees, Theorem 3.1, and Tuffley's Corollary 15

This module establishes:
- General finite graph edge-count characterizations (`connected_card_edgeSet_ge`,
  `acyclic_card_edgeSet_le`, `isTree_of_isAcyclic_and_card`).
- Upright spanning trees (`UprightSection`, `uprightTree`, `IsUpright`, `uprightTree_signature`,
  `uprightDownWalk` and subset-monotonicity).
- Reusable Hall matching builders (`exists_matching_of_hall`, `exists_option_matching_of_hall`).
- Al Fran, Simpson & Tuffley (2019), Theorem 3.1 (`isSignature_iff`), irreducibility
  characterization (`isIrreducible_iff`), and the reducible-chain lemmas
  (`reducible_comparable`, `exists_min_reducible`, `exists_max_reducible`, `reducible_gap_ge_two`).
- The Downward Slide Theorem (`downward_slide_face_tree`) and Tuffley (2012),
  Corollary 15 (`exists_upright_slideReachable` and `exists_upright_preserving_face`).
-/

namespace AlFranSimpsonTuffley

open Finset SimpleGraph

/-! ### Finite graph tree-cardinality lemmas -/

/-- `Walk.transfer` preserves edge lists and vertex supports. -/
theorem walk_edges_transfer {V : Type*} {G H : SimpleGraph V} {a b : V}
    (w : G.Walk a b) (hw : ∀ e ∈ w.edges, e ∈ H.edgeSet) :
    (w.transfer H hw).edges = w.edges := by
  induction w with
  | nil => rfl
  | @cons u v _ _ _ ih => exact congrArg (s(u, v) :: ·) (ih _)

theorem walk_support_transfer {V : Type*} {G H : SimpleGraph V} {a b : V}
    (w : G.Walk a b) (hw : ∀ e ∈ w.edges, e ∈ H.edgeSet) :
    (w.transfer H hw).support = w.support := by
  induction w with
  | nil => rfl
  | @cons u _ _ _ _ ih => exact congrArg (u :: ·) (ih _)

/-- Replacing an edge `s(u, v)` on a walk by an alternative path `p : G.Walk u v` avoids `s(u, v)`. -/
theorem reachable_deleteEdge_of_walk {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (hp : s(u, v) ∉ p.edges)
    {a b : V} (w : G.Walk a b) :
    (G.deleteEdges {s(u, v)}).Reachable a b := by
  have hp' : (G.deleteEdges {s(u, v)}).Reachable u v := by
    refine ⟨p.transfer (G.deleteEdges {s(u, v)}) ?_⟩
    intro e he
    rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨p.edges_subset_edgeSet he, fun hEq => hp (hEq ▸ he)⟩
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy _ ih =>
    by_cases he : s(x, y) = s(u, v)
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hp'.trans ih
      · exact hp'.symm.trans ih
    · have hadj : (G.deleteEdges {s(u, v)}).Adj x y := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨hxy, by simpa using he⟩
      exact hadj.reachable.trans ih

/-- Every connected graph on a finite type `V` has at least `|V| - 1` edges. -/
theorem connected_card_edgeSet_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) :
    Nat.card V ≤ Nat.card G.edgeSet + 1 := by
  classical
  have aux : ∀ m : ℕ, ∀ (H : SimpleGraph V), H.Connected → Nat.card H.edgeSet = m →
      Nat.card V ≤ m + 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro H hH hm
      by_cases hacyc : H.IsAcyclic
      · have htree : H.IsTree := ⟨hH, hacyc⟩
        have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp htree).2
        omega
      · unfold SimpleGraph.IsAcyclic at hacyc
        push Not at hacyc
        obtain ⟨u, c, hc⟩ := hacyc
        cases c with
        | nil => exact (hc.ne_nil rfl).elim
        | @cons _ v _ huv r =>
          have hnodup : (SimpleGraph.Walk.cons huv r).edges.Nodup := hc.edges_nodup
          simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
          have hnot : s(u, v) ∉ r.reverse.edges := by
            rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]
            exact hnodup.1
          let H' := H.deleteEdges {s(u, v)}
          have hconn' : H'.Connected := by
            have : Nonempty V := hH.nonempty
            refine SimpleGraph.Connected.mk fun a b => ?_
            obtain ⟨w⟩ := hH a b
            exact reachable_deleteEdge_of_walk r.reverse hnot w
          have hcard' : Nat.card H'.edgeSet + 1 = Nat.card H.edgeSet := by
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
              Fintype.card_subtype, Fintype.card_subtype]
            have hmem : s(u, v) ∈ Finset.univ.filter (· ∈ H.edgeSet) := by simp [huv]
            have heq : Finset.univ.filter (· ∈ H'.edgeSet) =
                (Finset.univ.filter (· ∈ H.edgeSet)).erase s(u, v) := by
              ext e; simp [H', SimpleGraph.edgeSet_deleteEdges, and_comm]
            rw [heq]
            exact Finset.card_erase_add_one hmem
          have hle := ih (Nat.card H'.edgeSet) (by omega) H' hconn' rfl
          omega
  exact aux (Nat.card G.edgeSet) G hconn rfl

/-- Adding an edge between two vertices in distinct components of an acyclic graph stays acyclic. -/
theorem isAcyclic_sup_single_of_not_reachable {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hacyc : G.IsAcyclic) {u v : V} (hnot : ¬ G.Reachable u v) :
    (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).IsAcyclic := by
  let G' := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  intro x c hc
  by_cases hmem : s(u, v) ∈ c.edges
  · have hsplit : ∀ {a b : V} (p : G'.Walk a b), p.edges.Nodup → s(u, v) ∈ p.edges →
        (G.Reachable a u ∧ G.Reachable v b) ∨ (G.Reachable a v ∧ G.Reachable u b) := by
      intro a b p hnd hm
      induction p with
      | nil => simp at hm
      | @cons x y z hxy r ih =>
        simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd hm
        rcases hm with hEq | hm'
        · have hnot_r : s(u, v) ∉ r.edges := fun hr => hnd.1 (hEq ▸ hr)
          have hrG : G.Reachable y z := by
            refine ⟨r.transfer G ?_⟩
            intro e he
            have heG' : e ∈ G'.edgeSet := r.edges_subset_edgeSet he
            simp only [G', SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_fromEdgeSet,
              Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff] at heG'
            rcases heG' with h | ⟨rfl, _⟩
            · exact h
            · exact (hnot_r he).elim
          rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨SimpleGraph.Reachable.refl _, hrG⟩
          · exact Or.inr ⟨SimpleGraph.Reachable.refl _, hrG⟩
        · have hne : s(x, y) ≠ s(u, v) := fun hEq => hnd.1 (hEq ▸ hm')
          have hxyG : G.Adj x y := by
            have heG' : s(x, y) ∈ G'.edgeSet := hxy
            simp only [G', SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_fromEdgeSet,
              Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff] at heG'
            rcases heG' with h | ⟨hEq, _⟩
            · exact h
            · exact (hne hEq).elim
          rcases ih hnd.2 hm' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨hxyG.reachable.trans h1, h2⟩
          · exact Or.inr ⟨hxyG.reachable.trans h1, h2⟩
    rcases hsplit c hc.edges_nodup hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hnot (h1.symm.trans h2.symm)
    · exact hnot (h2.trans h1)
  · let hcG : G.Walk x x := c.transfer G fun e he => by
      have heG' : e ∈ G'.edgeSet := c.edges_subset_edgeSet he
      simp only [G', SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_fromEdgeSet,
        Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff] at heG'
      rcases heG' with h | ⟨rfl, _⟩
      · exact h
      · exact (hmem he).elim
    have hcG_edges : hcG.edges = c.edges := walk_edges_transfer c _
    have hcG_sup : hcG.support = c.support := walk_support_transfer c _
    have hcG_ne : hcG ≠ .nil := by
      intro hnil
      have he0 : c.edges = [] := by rw [← hcG_edges, hnil]; rfl
      cases c with
      | nil => exact hc.ne_nil rfl
      | cons _ _ => simp at he0
    have hcG_cycle : hcG.IsCycle :=
      ⟨⟨⟨by rw [hcG_edges]; exact hc.edges_nodup⟩, hcG_ne⟩, by rw [hcG_sup]; exact hc.support_nodup⟩
    exact hacyc hcG hcG_cycle

/-- Every acyclic graph on a finite nonempty type `V` has at most `|V| - 1` edges,
with strict inequality unless it is connected. -/
theorem acyclic_card_edgeSet_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} (hacyc : G.IsAcyclic) :
    Nat.card G.edgeSet + 1 ≤ Nat.card V ∧
    (¬ G.Connected → Nat.card G.edgeSet + 1 < Nat.card V) := by
  classical
  have hle_all : ∀ H : SimpleGraph V, Nat.card H.edgeSet ≤ Fintype.card (Sym2 V) := by
    intro H
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact Finset.card_le_univ _
  have aux : ∀ k : ℕ, ∀ (H : SimpleGraph V), H.IsAcyclic →
      Fintype.card (Sym2 V) - Nat.card H.edgeSet = k →
      Nat.card H.edgeSet + 1 ≤ Nat.card V ∧
        (¬ H.Connected → Nat.card H.edgeSet + 1 < Nat.card V) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro H hH hk
      by_cases hconn : H.Connected
      · have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp ⟨hconn, hH⟩).2
        exact ⟨hcard.le, fun hn => (hn hconn).elim⟩
      · have hex : ∃ u v : V, ¬ H.Reachable u v := by
          by_contra! hall
          exact hconn (SimpleGraph.Connected.mk hall)
        obtain ⟨u, v, huv⟩ := hex
        have hne : u ≠ v := fun hEq => huv (hEq ▸ SimpleGraph.Reachable.refl _)
        let H' := H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
        have hH' : H'.IsAcyclic := isAcyclic_sup_single_of_not_reachable hH huv
        have hnotH : s(u, v) ∉ H.edgeSet := fun hm => huv (SimpleGraph.Adj.reachable hm)
        have hedge' : H'.edgeSet = insert s(u, v) H.edgeSet := by
          ext e
          simp only [H', SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_fromEdgeSet,
            Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
          constructor
          · rintro (h | ⟨rfl, _⟩)
            · exact Or.inr h
            · exact Or.inl rfl
          · rintro (rfl | h)
            · exact Or.inr ⟨rfl, by simp [hne]⟩
            · exact Or.inl h
        have hcard' : Nat.card H'.edgeSet = Nat.card H.edgeSet + 1 := by
          rw [hedge', Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
            Fintype.card_subtype, Fintype.card_subtype]
          have hEq : Finset.univ.filter (· ∈ insert s(u, v) H.edgeSet) =
              insert s(u, v) (Finset.univ.filter (· ∈ H.edgeSet)) := by ext x; simp
          rw [hEq, Finset.card_insert_of_notMem (by simp [hnotH])]
        have hbound := hle_all H'
        have hlt : Fintype.card (Sym2 V) - Nat.card H'.edgeSet < k := by omega
        have hrec := (ih _ hlt H' hH' rfl).1
        exact ⟨by omega, fun _ => by omega⟩
  exact aux (Fintype.card (Sym2 V) - Nat.card G.edgeSet) G hacyc rfl

/-- An acyclic graph on a finite nonempty type `V` with at least `|V| - 1` edges is a tree. -/
theorem isTree_of_isAcyclic_and_card {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} (hacyc : G.IsAcyclic) (hcard : Nat.card V ≤ Nat.card G.edgeSet + 1) :
    G.IsTree := by
  have hconn : G.Connected := by
    by_contra hnc
    have := (acyclic_card_edgeSet_le hacyc).2 hnc
    omega
  exact ⟨hconn, hacyc⟩

/-- A subgraph of an acyclic graph is acyclic. -/
theorem isAcyclic_mono {V : Type*} {G H : SimpleGraph V} (hGH : G ≤ H) (hH : H.IsAcyclic) :
    G.IsAcyclic := by
  intro u c hc
  exact hH (c.mapLe hGH) (hc.mapLe hGH)

/-! ### Upright spanning trees -/

/-- An upright section assigns to each nonempty subset `v ⊆ Fin n` an element `f v ∈ v`. -/
abbrev UprightSection (n : ℕ) := { f : { v : Vertex n // v.Nonempty } → Fin n // ∀ v, f v ∈ v.1 }

/-- The graph of an upright section: each nonempty `v` is joined to `v.erase (f v)`. -/
def uprightGraph {n : ℕ} (f : UprightSection n) : SimpleGraph (Vertex n) where
  Adj u v :=
    (∃ hu : u.Nonempty, v = u.erase (f.1 ⟨u, hu⟩)) ∨
    (∃ hv : v.Nonempty, u = v.erase (f.1 ⟨v, hv⟩))
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨hu, hEq⟩ | ⟨hu, hEq⟩ <;>
    · have hmem : f.1 ⟨u, hu⟩ ∈ u := f.2 ⟨u, hu⟩
      have hnot : f.1 ⟨u, hu⟩ ∉ u.erase (f.1 ⟨u, hu⟩) := Finset.notMem_erase _ _
      exact hnot (hEq ▸ hmem)⟩

theorem uprightGraph_le_hypercube {n : ℕ} (f : UprightSection n) :
    uprightGraph f ≤ hypercube n := by
  intro u v h
  rcases h with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
  · exact ⟨f.1 ⟨u, hu⟩, flip_eq_erase (f.2 ⟨u, hu⟩)⟩
  · refine ⟨f.1 ⟨v, hv⟩, ?_⟩
    rw [flip_eq_iff, flip_eq_erase (f.2 ⟨v, hv⟩)]

theorem uprightGraph_adj_erase {n : ℕ} (f : UprightSection n) {w : Vertex n} (hw : w.Nonempty) :
    (uprightGraph f).Adj w (w.erase (f.1 ⟨w, hw⟩)) :=
  Or.inl ⟨hw, rfl⟩

/-- Explicit descending walk from any vertex `w` to `∅` along upright parent edges. -/
def uprightDownWalk {n : ℕ} (f : UprightSection n) (w : Vertex n) :
    (uprightGraph f).Walk w ∅ :=
  if h : w.Nonempty then
    SimpleGraph.Walk.cons (uprightGraph_adj_erase f h) (uprightDownWalk f (w.erase (f.1 ⟨w, h⟩)))
  else
    (Finset.not_nonempty_iff_eq_empty.mp h) ▸ SimpleGraph.Walk.nil
termination_by w.card
decreasing_by exact Finset.card_erase_lt_of_mem (f.2 ⟨w, h⟩)

/-- Every vertex on `uprightDownWalk f w` is a subset of `w`. -/
theorem mem_support_uprightDownWalk_subset {n : ℕ} (f : UprightSection n) (w x : Vertex n)
    (hx : x ∈ (uprightDownWalk f w).support) : x ⊆ w := by
  rw [uprightDownWalk] at hx
  split_ifs at hx with h
  · simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact Finset.Subset.refl _
    · exact (mem_support_uprightDownWalk_subset f _ x hx').trans (Finset.erase_subset _ _)
  · have hw : w = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    subst hw
    simp at hx
    subst hx
    exact Finset.Subset.refl _
termination_by w.card
decreasing_by exact Finset.card_erase_lt_of_mem (f.2 ⟨w, h⟩)

/-- Every edge on `uprightDownWalk f w` has the form `s(u, u.erase (f u))` for some
nonempty `u ∈ (uprightDownWalk f w).support` (hence `u ⊆ w`). -/
theorem mem_edges_uprightDownWalk {n : ℕ} (f : UprightSection n) (w : Vertex n)
    (e : Sym2 (Vertex n)) (he : e ∈ (uprightDownWalk f w).edges) :
    ∃ (u : Vertex n) (hu : u.Nonempty), u ∈ (uprightDownWalk f w).support ∧
      e = s(u, u.erase (f.1 ⟨u, hu⟩)) := by
  rw [uprightDownWalk] at he ⊢
  split_ifs at he ⊢ with h
  · simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he'
    · exact ⟨w, h, by simp, rfl⟩
    · obtain ⟨u, hu, hsup, rfl⟩ := mem_edges_uprightDownWalk f _ e he'
      exact ⟨u, hu, by simp [hsup], rfl⟩
  · have hw : w = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    subst hw
    simp at he
termination_by w.card
decreasing_by exact Finset.card_erase_lt_of_mem (f.2 ⟨w, h⟩)

theorem uprightGraph_connected {n : ℕ} (f : UprightSection n) :
    (uprightGraph f).Connected :=
  (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    ⟨∅, fun v => SimpleGraph.Reachable.symm ⟨uprightDownWalk f v⟩⟩

theorem uprightGraph_card_edgeSet {n : ℕ} (f : UprightSection n) :
    Nat.card (uprightGraph f).edgeSet = 2 ^ n - 1 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcard_ne : (Finset.univ : Finset { v : Vertex n // v.Nonempty }).card = 2 ^ n - 1 := by
    rw [Finset.card_univ, Fintype.card_subtype]
    have hEq : (Finset.univ.filter fun v : Vertex n => v.Nonempty) = Finset.univ.erase ∅ := by
      ext v; simp
    rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_finset, Fintype.card_fin]
  rw [← hcard_ne]
  symm
  refine Finset.card_bij (fun v _ => s(v.1, v.1.erase (f.1 v))) ?_ ?_ ?_
  · intro v _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_edgeSet]
    exact Or.inl ⟨v.2, rfl⟩
  · intro v₁ _ v₂ _ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Subtype.ext h1
    · exfalso
      have hc1 : (v₁.1.erase (f.1 v₁)).card + 1 = v₁.1.card :=
        Finset.card_erase_add_one (f.2 v₁)
      have hc2 : (v₂.1.erase (f.1 v₂)).card + 1 = v₂.1.card :=
        Finset.card_erase_add_one (f.2 v₂)
      have := congrArg Finset.card h1
      have := congrArg Finset.card h2
      omega
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    induction e using Sym2.ind with
    | _ u v =>
      change (uprightGraph f).Adj u v at he
      rcases he with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
      · exact ⟨⟨u, hu⟩, Finset.mem_univ _, rfl⟩
      · exact ⟨⟨v, hv⟩, Finset.mem_univ _, Sym2.eq_swap⟩

/-- The upright spanning tree determined by an upright section `f`. -/
def uprightTree {n : ℕ} (f : UprightSection n) : SpanningTree n :=
  ⟨uprightGraph f, uprightGraph_le_hypercube f,
    SimpleGraph.isTree_iff_connected_and_card.mpr ⟨uprightGraph_connected f, by
      rw [uprightGraph_card_edgeSet, card_vertex]
      have : 0 < 2 ^ n := by positivity
      omega⟩⟩

theorem uprightTree_signature {n : ℕ} (f : UprightSection n) (d : Fin n) :
    signature (uprightTree f) d =
      (Finset.univ.filter fun v : { v : Vertex n // v.Nonempty } => f.1 v = d).card := by
  classical
  change dirCount (uprightGraph f) d = _
  unfold dirCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_bij (fun u hu => ⟨insert d u, Finset.insert_nonempty d u⟩) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rcases hu with ⟨hd, hadj⟩
    rw [flip_eq_insert hd] at hadj
    rcases hadj with ⟨_, hEq⟩ | ⟨hv_ne, hEq⟩
    · exfalso
      have hmem : d ∈ insert d u := Finset.mem_insert_self d u
      rw [hEq] at hmem
      exact hd (Finset.erase_subset _ _ hmem)
    · by_contra hne
      have hmem : d ∈ (insert d u).erase (f.1 ⟨insert d u, hv_ne⟩) :=
        Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_insert_self d u⟩
      exact hd (hEq ▸ hmem)
  · intro u₁ hu₁ u₂ hu₂ hEq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    have h1 : insert d u₁ = insert d u₂ := congrArg Subtype.val hEq
    have := congrArg (fun s => s.erase d) h1
    simpa [Finset.erase_insert hu₁.1, Finset.erase_insert hu₂.1] using this
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine ⟨v.1.erase d, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hdv : d ∈ v.1 := hv ▸ f.2 v
      refine ⟨Finset.notMem_erase d v.1, ?_⟩
      rw [flip_eq_insert (Finset.notMem_erase d v.1), Finset.insert_erase hdv]
      exact Or.inr ⟨v.2, by rw [hv]⟩
    · apply Subtype.ext
      exact Finset.insert_erase (hv ▸ f.2 v)

theorem uprightTree_injective {n : ℕ} : Function.Injective (@uprightTree n) := by
  intro f₁ f₂ hEq
  apply Subtype.ext
  funext v
  have hadj : (uprightGraph f₂).Adj v.1 (v.1.erase (f₁.1 v)) := by
    have h1 : (uprightGraph f₁).Adj v.1 (v.1.erase (f₁.1 v)) := Or.inl ⟨v.2, rfl⟩
    have hG : uprightGraph f₁ = uprightGraph f₂ := congrArg Subtype.val hEq
    rwa [← hG]
  rcases hadj with ⟨_, h1⟩ | ⟨hv2, h1⟩
  · by_contra hne
    have hmem : f₁.1 v ∈ v.1.erase (f₂.1 v) := Finset.mem_erase.mpr ⟨hne, f₁.2 v⟩
    exact Finset.notMem_erase (f₁.1 v) v.1 (h1 ▸ hmem)
  · exfalso
    have hc1 : (v.1.erase (f₁.1 v)).card + 1 = v.1.card := Finset.card_erase_add_one (f₁.2 v)
    have hc2 : ((v.1.erase (f₁.1 v)).erase (f₂.1 ⟨v.1.erase (f₁.1 v), hv2⟩)).card + 1 =
        (v.1.erase (f₁.1 v)).card := Finset.card_erase_add_one (f₂.2 _)
    have := congrArg Finset.card h1
    omega

/-- Predicate that a spanning tree is upright. -/
def IsUpright {n : ℕ} (T : SpanningTree n) : Prop :=
  ∃ f : UprightSection n, T = uprightTree f

/-- Every edge `s(v, v.erase (f v))` separates `v` from `∅`, and any vertex `w` on the
`v`-side of `T \ {s(v, v.erase (f v))}` must satisfy `v ⊆ w`. -/
theorem uprightTree_parent_subset {n : ℕ} (f : UprightSection n)
    {v w : Vertex n} (hv : v.Nonempty)
    (hreach : ((uprightTree f).1.deleteEdges {s(v, v.erase (f.1 ⟨v, hv⟩))}).Reachable w v) :
    v ⊆ w := by
  by_contra hnot_sub
  let e := s(v, v.erase (f.1 ⟨v, hv⟩))
  have hadj : (uprightTree f).1.Adj v (v.erase (f.1 ⟨v, hv⟩)) := Or.inl ⟨hv, rfl⟩
  -- `w`'s downward walk to `∅` avoids `e` because every vertex on it is `⊆ w`, hence `≠ v`.
  have hw_empty : ((uprightTree f).1.deleteEdges {e}).Reachable w ∅ := by
    refine ⟨(uprightDownWalk f w).transfer _ ?_⟩
    intro e' he'
    rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨(uprightDownWalk f w).edges_subset_edgeSet he', fun hEq => ?_⟩
    obtain ⟨u, hu, hsup, heu⟩ := mem_edges_uprightDownWalk f w e' he'
    have husub : u ⊆ w := mem_support_uprightDownWalk_subset f w u hsup
    rw [hEq] at heu
    rw [Sym2.eq_iff] at heu
    rcases heu with ⟨rfl, _⟩ | ⟨h1, h2⟩
    · exact hnot_sub husub
    · have hc1 : (v.erase (f.1 ⟨v, hv⟩)).card + 1 = v.card := Finset.card_erase_add_one (f.2 ⟨v, hv⟩)
      have hc2 : (u.erase (f.1 ⟨u, hu⟩)).card + 1 = u.card := Finset.card_erase_add_one (f.2 ⟨u, hu⟩)
      have := congrArg Finset.card h1
      have := congrArg Finset.card h2
      omega
  -- Similarly `v.erase (f v)`'s downward walk to `∅` avoids `e` because its vertices have card `< v.card`.
  have hv'_empty : ((uprightTree f).1.deleteEdges {e}).Reachable (v.erase (f.1 ⟨v, hv⟩)) ∅ := by
    refine ⟨(uprightDownWalk f (v.erase (f.1 ⟨v, hv⟩))).transfer _ ?_⟩
    intro e' he'
    rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨(uprightDownWalk f _).edges_subset_edgeSet he', fun hEq => ?_⟩
    obtain ⟨u, hu, hsup, heu⟩ := mem_edges_uprightDownWalk f _ e' he'
    have husub : u ⊆ v.erase (f.1 ⟨v, hv⟩) := mem_support_uprightDownWalk_subset f _ u hsup
    have hlt : u.card < v.card :=
      (Finset.card_le_card husub).trans_lt (Finset.card_erase_lt_of_mem (f.2 ⟨v, hv⟩))
    rw [hEq, Sym2.eq_iff] at heu
    rcases heu with ⟨rfl, _⟩ | ⟨h1, h2⟩
    · omega
    · have hc1 : (v.erase (f.1 ⟨v, hv⟩)).card + 1 = v.card := Finset.card_erase_add_one (f.2 ⟨v, hv⟩)
      have hc2 : (u.erase (f.1 ⟨u, hu⟩)).card + 1 = u.card := Finset.card_erase_add_one (f.2 ⟨u, hu⟩)
      have := congrArg Finset.card h1
      have := congrArg Finset.card h2
      omega
  exact deleteEdge_not_reachable (uprightTree f).2.2 hadj
    (hreach.symm.trans (hw_empty.trans hv'_empty.symm))

/-! ### Reusable Hall matching builders -/

/-- General Hall matching for assigning eligible colors `d ∈ v` to a family of cells `cells`
with exact color quotas `quota`. -/
theorem exists_matching_of_hall {n : ℕ} (cells : Finset (Vertex n))
    (quota : Fin n → ℕ) (hcard : cells.card = ∑ d, quota d)
    (hhall : ∀ F ⊆ cells, F.card ≤ ∑ d ∈ F.biUnion id, quota d) :
    ∃ f : { v : Vertex n // v ∈ cells } → Fin n, (∀ v, f v ∈ v.1) ∧
      ∀ d : Fin n, (Finset.univ.filter fun v => f v = d).card = quota d := by
  classical
  let α := Σ d : Fin n, Fin (quota d)
  let t : { v : Vertex n // v ∈ cells } → Finset α :=
    fun v => Finset.univ.filter fun p : α => p.1 ∈ v.1
  have hcond : ∀ s : Finset { v : Vertex n // v ∈ cells }, s.card ≤ (s.biUnion t).card := by
    intro s
    let F : Finset (Vertex n) := s.image Subtype.val
    have hFsub : F ⊆ cells := by
      intro x hx
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
      exact v.2
    have hFcard : F.card = s.card := Finset.card_image_of_injective s Subtype.coe_injective
    have hbiU : s.biUnion t = Finset.univ.filter fun p : α => p.1 ∈ F.biUnion id := by
      ext p
      simp only [t, F, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, id_eq]
      constructor
      · rintro ⟨v, hv, hp⟩; exact ⟨v.1, ⟨v, hv, rfl⟩, hp⟩
      · rintro ⟨_, ⟨v, hv, rfl⟩, hp⟩; exact ⟨v, hv, hp⟩
    rw [hbiU, ← hFcard]
    have hsum : (Finset.univ.filter fun p : α => p.1 ∈ F.biUnion id).card =
        ∑ d ∈ F.biUnion id, quota d := by
      have hpart : (Finset.univ.filter fun p : α => p.1 ∈ F.biUnion id) =
          (F.biUnion id).biUnion fun d =>
            (Finset.univ : Finset (Fin (quota d))).map
              ⟨fun k => ⟨d, k⟩, fun k₁ k₂ h =>
                eq_of_heq (Sigma.mk.inj_iff.mp (show (⟨d, k₁⟩ : α) = ⟨d, k₂⟩ from h)).2⟩ := by
        ext ⟨d, k⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, id_eq,
          Finset.mem_map]
        constructor
        · intro hd; exact ⟨d, hd, k, rfl⟩
        · rintro ⟨d', hd', _, hEq⟩
          have : d' = d := congrArg Sigma.fst hEq
          rwa [← this]
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
      · intro d₁ _ d₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ⟨d, k⟩ h1 h2
        simp only [Finset.mem_map, Finset.mem_univ, true_and] at h1 h2
        obtain ⟨_, h1'⟩ := h1
        obtain ⟨_, h2'⟩ := h2
        have e1 : d₁ = d := congrArg Sigma.fst h1'
        have e2 : d₂ = d := congrArg Sigma.fst h2'
        exact hne (e1.trans e2.symm)
    rw [hsum]
    exact hhall F hFsub
  obtain ⟨g, hginj, hgmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hcond
  have hcard_eq : Fintype.card { v : Vertex n // v ∈ cells } = Fintype.card α := by
    rw [Fintype.card_coe, Fintype.card_sigma]
    simp [hcard]
  have hgsurj : Function.Surjective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, hcard_eq⟩ |>.2
  let eEquiv := Equiv.ofBijective g ⟨hginj, hgsurj⟩
  refine ⟨fun v => (g v).1, fun v => ?_, fun d => ?_⟩
  · have := hgmem v
    simpa [t] using this
  · symm
    have hfin : (Finset.univ : Finset (Fin (quota d))).card = quota d := by
      rw [Finset.card_univ, Fintype.card_fin]
    rw [← hfin]
    refine Finset.card_bij (fun k _ => eEquiv.symm ⟨d, k⟩) ?_ ?_ ?_
    · intro k _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hge : g (eEquiv.symm ⟨d, k⟩) = ⟨d, k⟩ := eEquiv.apply_symm_apply ⟨d, k⟩
      rw [hge]
    · intro k₁ _ k₂ _ hEq
      have h1 : (⟨d, k₁⟩ : α) = ⟨d, k₂⟩ := eEquiv.symm.injective hEq
      exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine ⟨hv ▸ (g v).2, Finset.mem_univ _, ?_⟩
      apply eEquiv.injective
      rw [eEquiv.apply_symm_apply]
      symm
      change g v = ⟨d, hv ▸ (g v).2⟩
      have hsigma : ∀ (p : α) (hp : p.1 = d), p = ⟨d, hp ▸ p.2⟩ := by
        rintro ⟨d', k'⟩ rfl; rfl
      exact hsigma (g v) hv

/-- Hall matching with `h_vac` vacant (unmatched) cells returning `Option (Fin n)`. -/
theorem exists_partial_matching_of_hall {n : ℕ} (cells : Finset (Vertex n))
    (quota : Fin n → ℕ) (h_vac : ℕ)
    (hcard : cells.card = h_vac + ∑ d, quota d)
    (hhall : ∀ F ⊆ cells, F.Nonempty → F.card ≤ h_vac + ∑ d ∈ F.biUnion id, quota d) :
    ∃ f : { v : Vertex n // v ∈ cells } → Option (Fin n),
      (∀ v d, f v = some d → d ∈ v.1) ∧
      (∀ d : Fin n, (Finset.univ.filter fun v => f v = some d).card = quota d) ∧
      (Finset.univ.filter fun v => f v = none).card = h_vac := by
  classical
  let emb : Fin n ↪ Fin (n + 1) := ⟨Fin.castSucc, Fin.castSucc_injective n⟩
  let lift : Vertex n → Vertex (n + 1) := fun v => insert (Fin.last n) (v.map emb)
  have hlift_inj : Function.Injective lift := by
    intro v₁ v₂ hEq
    ext x
    have hx : emb x ∈ lift v₁ ↔ emb x ∈ lift v₂ := by rw [hEq]
    have hne : emb x ≠ Fin.last n := Fin.castSucc_ne_last x
    simpa [lift, hne] using hx
  let cells' : Finset (Vertex (n + 1)) := cells.image lift
  let quota' : Fin (n + 1) → ℕ := Fin.lastCases h_vac quota
  have hcard' : cells'.card = ∑ d : Fin (n + 1), quota' d := by
    rw [Finset.card_image_of_injective cells hlift_inj, hcard, Fin.sum_univ_castSucc]
    simp [quota', add_comm]
  have hhall' : ∀ F' ⊆ cells', F'.card ≤ ∑ d ∈ F'.biUnion id, quota' d := by
    intro F' hF'
    by_cases hne : F'.Nonempty
    · let F : Finset (Vertex n) := cells.filter fun v => lift v ∈ F'
      have hFsub : F ⊆ cells := Finset.filter_subset _ _
      have hFimg : F.image lift = F' := by
        ext w
        simp only [F, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨v, ⟨_, hv⟩, rfl⟩; exact hv
        · intro hw
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hF' hw)
          exact ⟨v, ⟨hv, hw⟩, rfl⟩
      have hFne : F.Nonempty := by
        obtain ⟨w, hw⟩ := hne
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hF' hw)
        exact ⟨v, Finset.mem_filter.mpr ⟨hv, hw⟩⟩
      have hFcard : F'.card = F.card := by
        rw [← hFimg, Finset.card_image_of_injective F hlift_inj]
      have hbiU : F'.biUnion id = insert (Fin.last n) ((F.biUnion id).map emb) := by
        ext x
        simp only [Finset.mem_biUnion, id_eq, Finset.mem_insert, Finset.mem_map]
        constructor
        · rintro ⟨w, hw, hx⟩
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hF' hw)
          simp only [lift, Finset.mem_insert, Finset.mem_map] at hx
          rcases hx with rfl | ⟨d, hd, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨d, ⟨v, Finset.mem_filter.mpr ⟨hv, hw⟩, hd⟩, rfl⟩
        · rintro (rfl | ⟨d, ⟨v, hv, hd⟩, rfl⟩)
          · obtain ⟨v, hv⟩ := hFne
            refine ⟨lift v, (Finset.mem_filter.mp hv).2, Finset.mem_insert_self _ _⟩
          · refine ⟨lift v, (Finset.mem_filter.mp hv).2, ?_⟩
            exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨d, hd, rfl⟩)
      rw [hFcard, hbiU, Finset.sum_insert]
      · rw [Finset.sum_map]
        have hq : quota' (Fin.last n) = h_vac := by simp [quota']
        rw [hq]
        have hsum_eq : ∑ d ∈ F.biUnion id, quota' (emb d) = ∑ d ∈ F.biUnion id, quota d := by
          refine Finset.sum_congr rfl fun d _ => ?_
          simp [quota', emb]
        rw [hsum_eq]
        exact hhall F hFsub hFne
      · simp only [Finset.mem_map, not_exists, not_and]
        intro d _ hEq
        exact Fin.castSucc_ne_last d hEq
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  obtain ⟨g, hgmem, hgcard⟩ := exists_matching_of_hall cells' quota' hcard' hhall'
  let toLift : { v : Vertex n // v ∈ cells } → { w : Vertex (n + 1) // w ∈ cells' } :=
    fun v => ⟨lift v.1, Finset.mem_image_of_mem lift v.2⟩
  have htoLift_bij : Function.Bijective toLift := by
    constructor
    · intro v₁ v₂ hEq
      exact Subtype.ext (hlift_inj (congrArg Subtype.val hEq))
    · intro ⟨w, hw⟩
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      exact ⟨⟨v, hv⟩, rfl⟩
  let eCells := Equiv.ofBijective toLift htoLift_bij
  let f : { v : Vertex n // v ∈ cells } → Option (Fin n) :=
    fun v => Fin.lastCases none some (g (toLift v))
  refine ⟨f, ?_, ?_, ?_⟩
  · intro v d hfd
    have hgv : g (toLift v) = Fin.castSucc d := by
      cases hg : g (toLift v) using Fin.lastCases with
      | last => simp [f, hg] at hfd
      | cast d' =>
        simp only [f, hg, Fin.lastCases_castSucc, Option.some.injEq] at hfd
        subst hfd
        rfl
    have hmem := hgmem (toLift v)
    rw [hgv] at hmem
    simp only [toLift, lift, Finset.mem_insert, Finset.mem_map] at hmem
    rcases hmem with hlast | ⟨x, hx, hEq⟩
    · exact (Fin.castSucc_ne_last d hlast).elim
    · have : x = d := Fin.castSucc_injective n hEq
      rwa [← this]
  · intro d
    have hcard_d := hgcard (Fin.castSucc d)
    simp only [quota', Fin.lastCases_castSucc] at hcard_d
    rw [← hcard_d]
    refine Finset.card_bij (fun v _ => toLift v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      cases hg : g (toLift v) using Fin.lastCases with
      | last => simp [f, hg] at hv
      | cast d' =>
        simp only [f, hg, Fin.lastCases_castSucc, Option.some.injEq] at hv
        rw [hv]
    · intro v₁ _ v₂ _ hEq
      exact htoLift_bij.1 hEq
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨eCells.symm w, ?_, eCells.apply_symm_apply w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
      have : toLift (eCells.symm w) = w := eCells.apply_symm_apply w
      rw [this, hw, Fin.lastCases_castSucc]
  · have hcard_l := hgcard (Fin.last n)
    simp only [quota', Fin.lastCases_last] at hcard_l
    rw [← hcard_l]
    refine Finset.card_bij (fun v _ => toLift v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      cases hg : g (toLift v) using Fin.lastCases with
      | last => rfl
      | cast d' => simp [f, hg] at hv
    · intro v₁ _ v₂ _ hEq
      exact htoLift_bij.1 hEq
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨eCells.symm w, ?_, eCells.apply_symm_apply w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
      have : toLift (eCells.symm w) = w := eCells.apply_symm_apply w
      rw [this, hw, Fin.lastCases_last]

/-! ### Al Fran, Simpson & Tuffley (2019), Theorem 3.1 -/

/-- Projection of a spanning tree of `Q_n` onto a subset of coordinates `A` is connected and
has at least `2^|A| - 1` edges, giving the necessary condition of AST19 Theorem 3.1. -/
theorem sum_signature_ge_pow_sub_one {n : ℕ} (T : SpanningTree n) (A : Finset (Fin n)) :
    2 ^ A.card - 1 ≤ ∑ d ∈ A, signature T d := by
  classical
  let V := { x : Vertex n // x ⊆ A }
  let Q : SimpleGraph V :=
    { Adj := fun x y => x ≠ y ∧ ∃ u v : Vertex n, u ∩ A = x.1 ∧ v ∩ A = y.1 ∧ T.1.Adj u v
      symm := ⟨fun _ _ ⟨hne, u, v, hu, hv, hadj⟩ => ⟨hne.symm, v, u, hv, hu, hadj.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  have hQ_conn : Q.Connected := by
    have : Nonempty V := ⟨⟨∅, Finset.empty_subset A⟩⟩
    refine SimpleGraph.Connected.mk fun x y => ?_
    obtain ⟨w⟩ := T.2.2.connected x.1 y.1
    have hwalk : ∀ {a b : Vertex n} (p : T.1.Walk a b),
        Q.Reachable ⟨a ∩ A, Finset.inter_subset_right⟩ ⟨b ∩ A, Finset.inter_subset_right⟩ := by
      intro a b p
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u v z huv _ ih =>
        by_cases hEq : (⟨u ∩ A, Finset.inter_subset_right⟩ : V) = ⟨v ∩ A, Finset.inter_subset_right⟩
        · rwa [hEq]
        · exact (SimpleGraph.Adj.reachable (show Q.Adj _ _ from ⟨hEq, u, v, rfl, rfl, huv⟩)).trans ih
    have h1 := hwalk w
    have hx : (⟨x.1 ∩ A, Finset.inter_subset_right⟩ : V) = x :=
      Subtype.ext (Finset.inter_eq_left.mpr x.2)
    have hy : (⟨y.1 ∩ A, Finset.inter_subset_right⟩ : V) = y :=
      Subtype.ext (Finset.inter_eq_left.mpr y.2)
    rwa [hx, hy] at h1
  have hcard_V : Nat.card V = 2 ^ A.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hEq : (Finset.univ.filter fun x : Vertex n => x ⊆ A) = A.powerset := by
      ext x; simp
    rw [hEq, Finset.card_powerset]
  have hQ_ge := connected_card_edgeSet_ge hQ_conn
  rw [hcard_V] at hQ_ge
  -- Map `A`-edges of `T` surjectively onto `Q.edgeSet`.
  let E_A : Finset (Sym2 (Vertex n)) :=
    Finset.univ.filter fun e => e ∈ T.1.edgeSet ∧ ∃ d ∈ A, ∃ u, e = s(u, flip u d)
  have hE_A_card : E_A.card = ∑ d ∈ A, signature T d := by
    have hpart : E_A = A.biUnion fun d =>
        Finset.univ.filter fun e : Sym2 (Vertex n) =>
          e ∈ T.1.edgeSet ∧ ∃ u, e = s(u, flip u d) := by
      ext e
      simp only [E_A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · rintro ⟨he, d, hd, u, rfl⟩; exact ⟨d, hd, he, u, rfl⟩
      · rintro ⟨d, hd, he, u, rfl⟩; exact ⟨he, d, hd, u, rfl⟩
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [signature, dirCount_eq_card_edgeSet_dir, Nat.card_eq_fintype_card, Fintype.card_subtype]
    · intro d₁ _ d₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
      obtain ⟨_, u₁, rfl⟩ := he₁
      obtain ⟨_, u₂, heq⟩ := he₂
      exact hne (dir_of_sym2_eq heq)
  let proj : Sym2 (Vertex n) → Sym2 V :=
    Sym2.map fun u => (⟨u ∩ A, Finset.inter_subset_right⟩ : V)
  have hsurj : (Finset.univ.filter fun e : Sym2 V => e ∈ Q.edgeSet) ⊆ E_A.image proj := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨hne, u, v, hu, hv, huv⟩ := he
      obtain ⟨d, hd⟩ := T.2.1 huv
      have hdA : d ∈ A := by
        by_contra hnot
        apply hne
        apply Subtype.ext
        rw [← hu, ← hv, ← hd]
        ext z
        by_cases hzd : z = d
        · subst hzd; simp [hnot]
        · simp [mem_flip_of_ne _ hzd]
      refine Finset.mem_image.mpr ⟨s(u, v), ?_, ?_⟩
      · simp only [E_A, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨huv, d, hdA, u, by rw [hd]⟩
      · simp only [proj, Sym2.map_mk]
        congr 1
        · exact Subtype.ext hu
        · exact Subtype.ext hv
  have hle : Nat.card Q.edgeSet ≤ ∑ d ∈ A, signature T d := by
    rw [← hE_A_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact (Finset.card_le_card hsurj).trans Finset.card_image_le
  omega

/-- Every sequence satisfying the inequalities of AST19 Theorem 3.1 is realized by an
upright spanning tree. -/
theorem exists_uprightTree_of_ineq {n : ℕ} {S : Fin n → ℕ}
    (hsum : ∑ d, S d = 2 ^ n - 1)
    (hineq : ∀ A : Finset (Fin n), 2 ^ A.card - 1 ≤ ∑ d ∈ A, S d) :
    ∃ f : UprightSection n, signature (uprightTree f) = S := by
  classical
  let cells : Finset (Vertex n) := Finset.univ.erase ∅
  have hcells_card : cells.card = ∑ d, S d := by
    rw [hsum, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_finset, Fintype.card_fin]
  have hhall : ∀ F ⊆ cells, F.card ≤ ∑ d ∈ F.biUnion id, S d := by
    intro F hF
    let A := F.biUnion id
    have hsub : F ⊆ A.powerset.erase ∅ := by
      intro v hv
      refine Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hF hv)).1, ?_⟩
      rw [Finset.mem_powerset]
      intro d hd
      exact Finset.mem_biUnion.mpr ⟨v, hv, hd⟩
    have hcardF : F.card ≤ 2 ^ A.card - 1 := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset A), Finset.card_powerset] at h1
      exact h1
    exact hcardF.trans (hineq A)
  obtain ⟨f0, hf0_mem, hf0_card⟩ := exists_matching_of_hall cells S hcells_card hhall
  let toCell : { v : Vertex n // v.Nonempty } → { v : Vertex n // v ∈ cells } :=
    fun v => ⟨v.1, Finset.mem_erase.mpr ⟨Finset.ne_empty_iff_nonempty.mpr v.2, Finset.mem_univ _⟩⟩
  let f : UprightSection n := ⟨fun v => f0 (toCell v), fun v => hf0_mem (toCell v)⟩
  refine ⟨f, ?_⟩
  funext d
  rw [uprightTree_signature, ← hf0_card d]
  refine Finset.card_bij (fun v _ => toCell v) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact hv
  · intro v₁ _ v₂ _ hEq
    have h1 : (toCell v₁).1 = (toCell v₂).1 := congrArg Subtype.val hEq
    exact Subtype.ext h1
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have hne : w.1.Nonempty := Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp w.2).1
    exact ⟨⟨w.1, hne⟩, by simp [f, toCell, hw], rfl⟩

/-- Al Fran, Simpson & Tuffley (2019), Theorem 3.1: `S` is a spanning-tree signature of `Q_n`
if and only if `∑ S = 2^n - 1` and `∑_{d ∈ A} S d ≥ 2^|A| - 1` for every `A ⊆ Fin n`. -/
theorem isSignature_iff {n : ℕ} (S : Fin n → ℕ) :
    IsSignature S ↔
      (∑ d, S d = 2 ^ n - 1) ∧ ∀ A : Finset (Fin n), 2 ^ A.card - 1 ≤ ∑ d ∈ A, S d := by
  constructor
  · rintro ⟨T, rfl⟩
    exact ⟨sum_signature T, sum_signature_ge_pow_sub_one T⟩
  · rintro ⟨hsum, hineq⟩
    obtain ⟨f, hf⟩ := exists_uprightTree_of_ineq hsum hineq
    exact ⟨uprightTree f, hf⟩

theorem exists_uprightTree_of_signature {n : ℕ} {S : Fin n → ℕ} (hS : IsSignature S) :
    ∃ f : UprightSection n, signature (uprightTree f) = S := by
  obtain ⟨hsum, hineq⟩ := (isSignature_iff S).mp hS
  exact exists_uprightTree_of_ineq hsum hineq

/-- Characterization of irreducible signatures via strict subset inequalities. -/
theorem isIrreducible_iff {n : ℕ} (S : Fin n → ℕ) :
    IsIrreducible S ↔
      (∑ d, S d = 2 ^ n - 1) ∧
        ∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ → 2 ^ A.card ≤ ∑ d ∈ A, S d := by
  constructor
  · rintro ⟨hS, hnot⟩
    obtain ⟨hsum, hineq⟩ := (isSignature_iff S).mp hS
    refine ⟨hsum, fun A hne hneU => ?_⟩
    have hge := hineq A
    have hneq : ∑ d ∈ A, S d ≠ 2 ^ A.card - 1 := fun hEq => hnot ⟨A, hne, hneU, hEq⟩
    have hpos : 1 ≤ 2 ^ A.card := Nat.one_le_two_pow
    omega
  · rintro ⟨hsum, hstrict⟩
    refine ⟨(isSignature_iff S).mpr ⟨hsum, fun A => ?_⟩, ?_⟩
    · by_cases hne : A.Nonempty
      · by_cases hU : A = Finset.univ
        · subst hU
          rw [Finset.card_univ, Fintype.card_fin, hsum]
        · have := hstrict A hne hU
          omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp
    · rintro ⟨A, hne, hneU, hEq⟩
      have := hstrict A hne hneU
      have hpos : 1 ≤ 2 ^ A.card := Nat.one_le_two_pow
      omega

/-- Permuting coordinates preserves `IsSignature`, `IsReducible`, and `IsIrreducible`. -/
theorem isSignature_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) {S : Fin n → ℕ} (hS : IsSignature S) :
    IsSignature (S ∘ σ.symm) := by
  obtain ⟨T, rfl⟩ := hS
  exact ⟨permTree σ T, permTree_signature_comp σ T⟩

theorem isReducible_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) {S : Fin n → ℕ} (h : IsReducible S) :
    IsReducible (S ∘ σ.symm) := by
  obtain ⟨A, hne, hneU, hEq⟩ := h
  refine ⟨A.map σ.toEmbedding, hne.map, ?_, ?_⟩
  · intro hU
    apply hneU
    ext x
    simp only [Finset.mem_univ, iff_true]
    have hmem : σ x ∈ A.map σ.toEmbedding := by rw [hU]; exact Finset.mem_univ _
    obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hmem
    rwa [σ.injective hyx] at hy
  · rw [Finset.card_map, Finset.sum_map]
    simpa [Function.comp_def] using hEq

theorem isIrreducible_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) {S : Fin n → ℕ}
    (h : IsIrreducible S) : IsIrreducible (S ∘ σ.symm) := by
  refine ⟨isSignature_perm σ h.1, fun hred => h.2 ?_⟩
  have h1 := isReducible_perm σ.symm hred
  have hEq : (S ∘ σ.symm) ∘ σ.symm.symm = S := by funext x; simp
  rwa [hEq] at h1

/-- For an ordered (monotone) signature `S`, checking the strict inequality on prefixes suffices
for irreducibility. -/
theorem isIrreducible_of_ordered {n : ℕ} {S : Fin n → ℕ}
    (hmono : Monotone S) (hsum : ∑ d, S d = 2 ^ n - 1)
    (hpref : ∀ k : ℕ, 1 ≤ k → k < n →
      2 ^ k ≤ ∑ i ∈ Finset.univ.filter (fun j : Fin n => j.1 < k), S i) :
    IsIrreducible S := by
  rw [isIrreducible_iff]
  refine ⟨hsum, fun A hne hneU => ?_⟩
  let k := A.card
  have hk1 : 1 ≤ k := Finset.card_pos.mpr hne
  have hkn : k < n := by
    have hlt : A.card < (Finset.univ : Finset (Fin n)).card :=
      Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hneU)
    simpa using hlt
  have hpref_k := hpref k hk1 hkn
  let P : Finset (Fin n) := Finset.univ.filter fun j : Fin n => j.1 < k
  have hPcard : P.card = k := by
    have h1 : P.card = (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_bij (fun j hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin k)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ hEq
        have h1 : j₁.1 = j₂.1 := congrArg (Fin.val : Fin k → ℕ) hEq
        exact Fin.ext h1
      · intro i _
        refine ⟨⟨i.1, i.2.trans hkn⟩, ?_, rfl⟩
        simp [P, i.2]
    simpa using h1
  have hle_sum : ∑ i ∈ P, S i ≤ ∑ i ∈ A, S i := by
    have hdisj1 : Disjoint (P ∩ A) (P \ A) :=
      Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hdisj2 : Disjoint (A ∩ P) (A \ P) :=
      Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have h1 : ∑ i ∈ P, S i = ∑ i ∈ P ∩ A, S i + ∑ i ∈ P \ A, S i := by
      rw [← Finset.sum_union hdisj1]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have h2 : ∑ i ∈ A, S i = ∑ i ∈ A ∩ P, S i + ∑ i ∈ A \ P, S i := by
      rw [← Finset.sum_union hdisj2]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [h1, h2, Finset.inter_comm A P]
    refine Nat.add_le_add_left ?_ _
    have hdiff_card : (P \ A).card = (A \ P).card := by
      have hp := Finset.card_inter_add_card_sdiff P A
      have ha := Finset.card_inter_add_card_sdiff A P
      rw [Finset.inter_comm A P] at ha
      omega
    calc ∑ i ∈ P \ A, S i
        ≤ ∑ _i ∈ P \ A, S ⟨k, hkn⟩ := by
          refine Finset.sum_le_sum fun i hi => hmono ?_
          have hip : i ∈ P := (Finset.mem_sdiff.mp hi).1
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hip
          exact Fin.mk_le_mk.mpr (Nat.le_of_lt hip)
      _ = (P \ A).card * S ⟨k, hkn⟩ := by simp
      _ = (A \ P).card * S ⟨k, hkn⟩ := by rw [hdiff_card]
      _ = ∑ _i ∈ A \ P, S ⟨k, hkn⟩ := by simp
      _ ≤ ∑ i ∈ A \ P, S i := by
          refine Finset.sum_le_sum fun i hi => hmono ?_
          have hnip : i ∉ P := (Finset.mem_sdiff.mp hi).2
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnip
          exact Fin.mk_le_mk.mpr hnip
  exact hpref_k.trans hle_sum

/-! ### Reducible-chain and fiber-decomposition lemmas -/

/-- Any two reducible subsets of a signature `S` are comparable by inclusion. -/
theorem reducible_comparable {n : ℕ} {S : Fin n → ℕ} (hS : IsSignature S)
    {A B : Finset (Fin n)}
    (hA : ∑ d ∈ A, S d = 2 ^ A.card - 1)
    (hB : ∑ d ∈ B, S d = 2 ^ B.card - 1) :
    A ⊆ B ∨ B ⊆ A := by
  obtain ⟨_, hineq⟩ := (isSignature_iff S).mp hS
  have hU := hineq (A ∪ B)
  have hI := hineq (A ∩ B)
  have hsum := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := S)
  rw [hA, hB] at hsum
  set c := (A ∩ B).card
  set a := (A \ B).card
  set b := (B \ A).card
  have hAc : A.card = c + a := by
    have := Finset.card_inter_add_card_sdiff A B
    omega
  have hBc : B.card = c + b := by
    have := Finset.card_inter_add_card_sdiff B A
    rw [Finset.inter_comm] at this
    omega
  have hUc : (A ∪ B).card = c + a + b := by
    have := Finset.card_union_add_card_inter A B
    omega
  have hposI : 1 ≤ 2 ^ c := Nat.one_le_two_pow
  have hposA : 1 ≤ 2 ^ A.card := Nat.one_le_two_pow
  have hposB : 1 ≤ 2 ^ B.card := Nat.one_le_two_pow
  have hposU : 1 ≤ 2 ^ (A ∪ B).card := Nat.one_le_two_pow
  have hineq1 : 2 ^ (c + a + b) + 2 ^ c ≤ 2 ^ (c + a) + 2 ^ (c + b) := by
    rw [hAc, hBc] at hsum
    rw [hUc] at hU hposU
    rw [hAc] at hposA
    rw [hBc] at hposB
    omega
  have hmul : 2 ^ c * (2 ^ a * 2 ^ b + 1) ≤ 2 ^ c * (2 ^ a + 2 ^ b) := by
    calc 2 ^ c * (2 ^ a * 2 ^ b + 1)
        = 2 ^ (c + a + b) + 2 ^ c := by rw [Nat.pow_add, Nat.pow_add]; ring
      _ ≤ 2 ^ (c + a) + 2 ^ (c + b) := hineq1
      _ = 2 ^ c * (2 ^ a + 2 ^ b) := by rw [Nat.pow_add, Nat.pow_add]; ring
  have hred : 2 ^ a * 2 ^ b + 1 ≤ 2 ^ a + 2 ^ b :=
    Nat.le_of_mul_le_mul_left hmul (by positivity)
  by_cases ha0 : a = 0
  · left
    exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp ha0)
  · by_cases hb0 : b = 0
    · right
      exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hb0)
    · exfalso
      have h2a : 2 ≤ 2 ^ a := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (Nat.pos_of_ne_zero ha0)
      have h2b : 2 ≤ 2 ^ b := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (Nat.pos_of_ne_zero hb0)
      nlinarith

/-- Every reducible signature has a unique inclusion-minimal proper nonempty reducible set. -/
theorem exists_min_reducible {n : ℕ} {S : Fin n → ℕ} (hS : IsSignature S) (hred : IsReducible S) :
    ∃ A : Finset (Fin n), A.Nonempty ∧ A ≠ Finset.univ ∧ ∑ d ∈ A, S d = 2 ^ A.card - 1 ∧
      ∀ B : Finset (Fin n), B.Nonempty → ∑ d ∈ B, S d = 2 ^ B.card - 1 → A ⊆ B := by
  classical
  let R : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun A => A.Nonempty ∧ A ≠ Finset.univ ∧ ∑ d ∈ A, S d = 2 ^ A.card - 1
  have hRne : R.Nonempty := by
    obtain ⟨A, h1, h2, h3⟩ := hred
    exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩⟩
  obtain ⟨A, hAR, hAmin⟩ := Finset.exists_min_image R Finset.card hRne
  obtain ⟨hAne, hAneU, hAsum⟩ := (Finset.mem_filter.mp hAR).2
  refine ⟨A, hAne, hAneU, hAsum, fun B hBne hBsum => ?_⟩
  by_cases hBU : B = Finset.univ
  · subst hBU; exact Finset.subset_univ A
  · have hBR : B ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBne, hBU, hBsum⟩
    have hcard : A.card ≤ B.card := hAmin B hBR
    rcases reducible_comparable hS hAsum hBsum with hAB | hBA
    · exact hAB
    · exact (Finset.eq_of_subset_of_card_le hBA hcard).symm.subset

/-- Every reducible signature has a unique inclusion-maximal proper nonempty reducible set. -/
theorem exists_max_reducible {n : ℕ} {S : Fin n → ℕ} (hS : IsSignature S) (hred : IsReducible S) :
    ∃ A : Finset (Fin n), A.Nonempty ∧ A ≠ Finset.univ ∧ ∑ d ∈ A, S d = 2 ^ A.card - 1 ∧
      ∀ B : Finset (Fin n), B ≠ Finset.univ → ∑ d ∈ B, S d = 2 ^ B.card - 1 → B ⊆ A := by
  classical
  let R : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun A => A.Nonempty ∧ A ≠ Finset.univ ∧ ∑ d ∈ A, S d = 2 ^ A.card - 1
  have hRne : R.Nonempty := by
    obtain ⟨A, h1, h2, h3⟩ := hred
    exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩⟩
  obtain ⟨A, hAR, hAmax⟩ := Finset.exists_max_image R Finset.card hRne
  obtain ⟨hAne, hAneU, hAsum⟩ := (Finset.mem_filter.mp hAR).2
  refine ⟨A, hAne, hAneU, hAsum, fun B hBneU hBsum => ?_⟩
  by_cases hBne : B.Nonempty
  · have hBR : B ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBne, hBneU, hBsum⟩
    have hcard : B.card ≤ A.card := hAmax B hBR
    rcases reducible_comparable hS hAsum hBsum with hAB | hBA
    · exact (Finset.eq_of_subset_of_card_le hAB hcard).symm.subset
    · exact hBA
  · rw [Finset.not_nonempty_iff_eq_empty.mp hBne]
    exact Finset.empty_subset A

/-- Upper bound inside a reducible set: every `a ∈ A` satisfies `S a ≤ 2^(|A| - 1)`. -/
theorem reducible_val_le {n : ℕ} {S : Fin n → ℕ} (hS : IsSignature S)
    {A : Finset (Fin n)} (hA : ∑ d ∈ A, S d = 2 ^ A.card - 1)
    {a : Fin n} (ha : a ∈ A) : S a ≤ 2 ^ (A.card - 1) := by
  obtain ⟨_, hineq⟩ := (isSignature_iff S).mp hS
  have herase := hineq (A.erase a)
  rw [Finset.card_erase_of_mem ha] at herase
  have hsplit : ∑ d ∈ A.erase a, S d + S a = ∑ d ∈ A, S d := Finset.sum_erase_add A S ha
  have hpow : 2 ^ A.card = 2 * 2 ^ (A.card - 1) := by
    have hpos : 1 ≤ A.card := Finset.card_pos.mpr ⟨a, ha⟩
    conv_lhs => rw [← Nat.sub_add_cancel hpos, Nat.pow_succ, mul_comm]
  have hpos1 : 1 ≤ 2 ^ (A.card - 1) := Nat.one_le_two_pow
  omega

/-- Lower bound outside a reducible set: every `b ∉ A` satisfies `2^|A| ≤ S b`. -/
theorem reducible_val_ge {n : ℕ} {S : Fin n → ℕ} (hS : IsSignature S)
    {A : Finset (Fin n)} (hA : ∑ d ∈ A, S d = 2 ^ A.card - 1)
    {b : Fin n} (hb : b ∉ A) : 2 ^ A.card ≤ S b := by
  obtain ⟨_, hineq⟩ := (isSignature_iff S).mp hS
  have hins := hineq (insert b A)
  rw [Finset.card_insert_of_notMem hb, Finset.sum_insert hb, hA, Nat.pow_succ] at hins
  have hpos : 1 ≤ 2 ^ A.card := Nat.one_le_two_pow
  omega

/-- If a reducible set `A` has `|A| ≥ 2`, then every outside coordinate exceeds every inside
coordinate by at least `2`. -/
theorem reducible_gap_ge_two {n : ℕ} {S : Fin n → ℕ} (hS : IsSignature S)
    {A : Finset (Fin n)} (hA : ∑ d ∈ A, S d = 2 ^ A.card - 1) (hcard : 2 ≤ A.card)
    {a b : Fin n} (ha : a ∈ A) (hb : b ∉ A) : S a + 2 ≤ S b := by
  have h1 := reducible_val_le hS hA ha
  have h2 := reducible_val_ge hS hA hb
  have hpow : 2 ^ A.card = 2 * 2 ^ (A.card - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ A.card), Nat.pow_succ, mul_comm]
  have hge2 : 2 ≤ 2 ^ (A.card - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (A.card - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- Reducible fiber decomposition: if `A` is a reducible subset of `signature T`, then for every
`x ⊆ A`, the induced subgraph of `T` on the `Aᶜ`-fiber `{ v | v ∩ A = x }` is a spanning tree
of that fiber (and has exactly `2^(n - |A|) - 1` edges). -/
theorem reducible_fiber_isTree {n : ℕ} (T : SpanningTree n)
    {A : Finset (Fin n)} (hA : ∑ d ∈ A, signature T d = 2 ^ A.card - 1)
    (x : Vertex n) (hx : x ⊆ A) :
    (T.1.induce { v : Vertex n | v ∩ A = x }).IsTree := by
  classical
  let V_A : Finset (Vertex n) := A.powerset
  let fiber (y : Vertex n) : Set (Vertex n) := { v : Vertex n | v ∩ A = y }
  let H (y : Vertex n) : SimpleGraph (fiber y) := T.1.induce (fiber y)
  have hcard_fiber : ∀ y ∈ V_A, Nat.card (fiber y) = 2 ^ (n - A.card) := by
    intro y hy
    have hyA : y ⊆ A := Finset.mem_powerset.mp hy
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hEq : (Finset.univ.filter fun v : Vertex n => v ∩ A = y).card =
        (Finset.univ \ A).powerset.card := by
      refine Finset.card_bij (fun v _ => v \ A) ?_ ?_ ?_
      · intro v _
        rw [Finset.mem_powerset]
        intro d hd
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hd).2⟩
      · intro v₁ hv₁ v₂ hv₂ hEq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
        ext d
        by_cases hd : d ∈ A
        · have h1 : d ∈ v₁ ∩ A ↔ d ∈ v₂ ∩ A := by rw [hv₁, hv₂]
          simpa [hd] using h1
        · have h1 : d ∈ v₁ \ A ↔ d ∈ v₂ \ A := by rw [hEq]
          simpa [hd] using h1
      · intro z hz
        have hzsub : z ⊆ Finset.univ \ A := Finset.mem_powerset.mp hz
        refine ⟨y ∪ z, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          ext d
          by_cases hd : d ∈ A
          · have hdz : d ∉ z := fun h => (Finset.mem_sdiff.mp (hzsub h)).2 hd
            simp [hd, hdz]
          · have hdy : d ∉ y := fun h => hd (hyA h)
            simp [hd, hdy]
        · ext d
          by_cases hd : d ∈ A
          · have hdz : d ∉ z := fun h => (Finset.mem_sdiff.mp (hzsub h)).2 hd
            simp [hd, hdz]
          · have hdy : d ∉ y := fun h => hd (hyA h)
            simp [hd, hdy]
    change (Finset.univ.filter fun v : Vertex n => v ∩ A = y).card = 2 ^ (n - A.card)
    rw [hEq, Finset.card_powerset, Finset.card_sdiff_of_subset (Finset.subset_univ A),
      Finset.card_univ, Fintype.card_fin]
  have hacyc : ∀ y : Vertex n, (H y).IsAcyclic := by
    intro y u c hc
    have hemb : H y ↪g T.1 := SimpleGraph.Embedding.induce (fiber y)
    exact T.2.2.isAcyclic (c.map hemb.toHom) (hc.map hemb.injective)
  have hne_fiber : ∀ y ∈ V_A, Nonempty (fiber y) := by
    intro y hy
    exact ⟨⟨y, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hy)⟩⟩
  have hle_each : ∀ y ∈ V_A, Nat.card (H y).edgeSet ≤ 2 ^ (n - A.card) - 1 := by
    intro y hy
    have := hne_fiber y hy
    have h1 := (acyclic_card_edgeSet_le (hacyc y)).1
    rw [hcard_fiber y hy] at h1
    omega
  -- Sum of edge counts across all `Aᶜ`-fibers equals `∑_{d ∉ A} signature T d`.
  have hsum_edges : ∑ y ∈ V_A, Nat.card (H y).edgeSet = ∑ d ∈ Finset.univ \ A, signature T d := by
    -- Bijection between disjoint union of fiber edge sets and non-`A` edges of `T`.
    let E_B : Finset (Sym2 (Vertex n)) :=
      Finset.univ.filter fun e => e ∈ T.1.edgeSet ∧ ∃ d ∈ Finset.univ \ A, ∃ u, e = s(u, flip u d)
    have hEB_card : E_B.card = ∑ d ∈ Finset.univ \ A, signature T d := by
      have hpart : E_B = (Finset.univ \ A).biUnion fun d =>
          Finset.univ.filter fun e : Sym2 (Vertex n) =>
            e ∈ T.1.edgeSet ∧ ∃ u, e = s(u, flip u d) := by
        ext e
        simp only [E_B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · rintro ⟨he, d, hd, u, rfl⟩; exact ⟨d, hd, he, u, rfl⟩
        · rintro ⟨d, hd, he, u, rfl⟩; exact ⟨he, d, hd, u, rfl⟩
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun d _ => ?_
        rw [signature, dirCount_eq_card_edgeSet_dir, Nat.card_eq_fintype_card, Fintype.card_subtype]
      · intro d₁ _ d₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro e he₁ he₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
        obtain ⟨_, u₁, rfl⟩ := he₁
        obtain ⟨_, u₂, heq⟩ := he₂
        exact hne (dir_of_sym2_eq heq)
    rw [← hEB_card]
    have hpart_fib : E_B = V_A.biUnion fun y =>
        Finset.univ.filter fun e : Sym2 (Vertex n) =>
          e ∈ T.1.edgeSet ∧ ∃ u v, e = s(u, v) ∧ u ∩ A = y ∧ v ∩ A = y := by
      ext e
      simp only [E_B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_sdiff]
      constructor
      · rintro ⟨he, d, hdA, u, rfl⟩
        refine ⟨u ∩ A, Finset.mem_powerset.mpr Finset.inter_subset_right, he, u, flip u d, rfl, rfl, ?_⟩
        ext z
        by_cases hzd : z = d
        · subst hzd; simp [hdA]
        · simp [mem_flip_of_ne _ hzd]
      · rintro ⟨y, _, he, u, v, rfl, hu, hv⟩
        obtain ⟨d, hd⟩ := T.2.1 (show T.1.Adj u v from he)
        have hdA : d ∉ A := by
          intro hmem
          have h1 : d ∈ u ∩ A ↔ d ∈ v ∩ A := by rw [hu, hv]
          rw [← hd] at h1
          simp [hmem] at h1
        exact ⟨he, d, hdA, u, by rw [hd]⟩
    rw [hpart_fib, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        induction e using Sym2.ind with
        | _ u v =>
          exact ⟨he, u.1, v.1, rfl, u.2, v.2⟩
      · intro e₁ _ e₂ _ hEq
        exact Sym2.map.injective Subtype.coe_injective hEq
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        obtain ⟨heT, u, v, rfl, hu, hv⟩ := he
        refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact heT
    · intro y₁ _ y₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      obtain ⟨_, u₁, v₁, rfl, hu₁, hv₁⟩ := h1
      obtain ⟨_, u₂, v₂, hEq, hu₂, hv₂⟩ := h2
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hne (hu₁.symm.trans hu₂)
      · exact hne (hu₁.symm.trans hv₂)
  -- Compare total edge count `2^|A| * (2^(n - |A|) - 1)` with the sum of upper bounds.
  have hsum_B : ∑ d ∈ Finset.univ \ A, signature T d = 2 ^ A.card * (2 ^ (n - A.card) - 1) := by
    have htot := sum_signature T
    have hsplit : ∑ d ∈ A, signature T d + ∑ d ∈ Finset.univ \ A, signature T d =
        ∑ d : Fin n, signature T d := by
      have := Finset.sum_sdiff (s₁ := A) (s₂ := Finset.univ) (f := signature T) (Finset.subset_univ A)
      linarith
    rw [hA, htot] at hsplit
    have hleA : A.card ≤ n := by
      simpa using Finset.card_le_univ A
    have hmul : 2 ^ A.card * 2 ^ (n - A.card) = 2 ^ n := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hleA]
    have hpos1 : 1 ≤ 2 ^ A.card := Nat.one_le_two_pow
    have hpos2 : 1 ≤ 2 ^ (n - A.card) := Nat.one_le_two_pow
    rw [Nat.mul_sub_left_distrib, mul_one, hmul]
    omega
  have hxV : x ∈ V_A := Finset.mem_powerset.mpr hx
  have hx_eq : Nat.card (H x).edgeSet = 2 ^ (n - A.card) - 1 := by
    by_contra hne_x
    have hlt : Nat.card (H x).edgeSet < 2 ^ (n - A.card) - 1 :=
      lt_of_le_of_ne (hle_each x hxV) hne_x
    have hsum_lt : ∑ y ∈ V_A, Nat.card (H y).edgeSet <
        ∑ _y ∈ V_A, (2 ^ (n - A.card) - 1) :=
      Finset.sum_lt_sum (fun y hy => hle_each y hy) ⟨x, hxV, hlt⟩
    rw [Finset.sum_const, Finset.card_powerset, smul_eq_mul, hsum_edges, hsum_B] at hsum_lt
    omega
  have := hne_fiber x hxV
  refine isTree_of_isAcyclic_and_card (hacyc x) ?_
  rw [hcard_fiber x hxV, hx_eq]
  have hpos : 1 ≤ 2 ^ (n - A.card) := Nat.one_le_two_pow
  omega

/-! ### Face subgraphs, the Downward Slide Theorem, and Tuffley's Corollary 15 -/

/-- The lower face `x_k = 0` subgraph of `G` on `{ v : Vertex n // k ∉ v }`. -/
def faceGraph {n : ℕ} (G : SimpleGraph (Vertex n)) (k : Fin n) :
    SimpleGraph { v : Vertex n // k ∉ v } :=
  G.induce { v : Vertex n | k ∉ v }

/-- Number of direction-`d` edges of `G` lying inside the lower face `x_k = 0`. -/
noncomputable def faceDirCount {n : ℕ} (G : SimpleGraph (Vertex n)) (k d : Fin n) : ℕ :=
  Nat.card { u : Vertex n // k ∉ u ∧ d ∉ u ∧ G.Adj u (flip u d) }

theorem card_lower_face_vertices {n : ℕ} (k : Fin n) :
    Nat.card { v : Vertex n // k ∉ v } = 2 ^ (n - 1) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hEq : (Finset.univ.filter fun v : Vertex n => k ∉ v) =
      (Finset.univ.erase k).powerset := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
      Finset.subset_iff, Finset.mem_erase]
    constructor
    · intro h x hx; exact ⟨fun hEq => h (hEq ▸ hx), trivial⟩
    · intro h hk; exact (h hk).1 rfl
  rw [hEq, Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ k),
    Finset.card_univ, Fintype.card_fin]

theorem faceGraph_isAcyclic {n : ℕ} (T : SpanningTree n) (k : Fin n) :
    (faceGraph T.1 k).IsAcyclic := by
  intro u c hc
  have hemb : faceGraph T.1 k ↪g T.1 := SimpleGraph.Embedding.induce { v : Vertex n | k ∉ v }
  exact T.2.2.isAcyclic (c.map hemb.toHom) (hc.map hemb.injective)

theorem faceGraph_isTree_iff_connected {n : ℕ} (T : SpanningTree n) (k : Fin n) :
    (faceGraph T.1 k).IsTree ↔ (faceGraph T.1 k).Connected :=
  ⟨fun h => h.connected, fun h => ⟨h, faceGraph_isAcyclic T k⟩⟩

theorem faceGraph_card_edgeSet_eq {n : ℕ} (G : SimpleGraph (Vertex n)) (k : Fin n) :
    Nat.card (faceGraph G k).edgeSet =
      Nat.card { e : Sym2 (Vertex n) // e ∈ G.edgeSet ∧ ∀ u ∈ e, k ∉ u } := by
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]
  refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    induction e using Sym2.ind with
    | _ u v =>
      refine ⟨he, fun w hw => ?_⟩
      simp only [Sym2.map_mk, Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · exact u.2
      · exact v.2
  · intro e₁ _ e₂ _ hEq
    exact Sym2.map.injective Subtype.coe_injective hEq
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨huv, hk⟩ := he
      have hu : k ∉ u := hk u (Sym2.mem_mk_left u v)
      have hv : k ∉ v := hk v (Sym2.mem_mk_right u v)
      refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact huv

/-- Downward Slide Step (Tuffley 2012, Lemma 13): if the lower face `x_k = 0` of a spanning tree
`T` is disconnected, some upper-face edge `s(u, flip u d)` (`d ≠ k`, `k ∈ u`) slides down in
direction `k` to `x_k = 0`, strictly increasing the number of edges in `faceGraph T.1 k`. -/
theorem downward_slide_step {n : ℕ} (T : SpanningTree n) (k : Fin n)
    (hdisc : ¬ (faceGraph T.1 k).Connected) :
    ∃ (T' : SpanningTree n) (u : Vertex n) (d : Fin n),
      d ≠ k ∧ k ∈ u ∧ s(u, flip u d) ∈ T.1.edgeSet ∧
      T'.1.edgeSet = insert s(flip u k, flip (flip u d) k) (T.1.edgeSet \ {s(u, flip u d)}) ∧
      EdgeSlide T T' ∧
      Nat.card (faceGraph T'.1 k).edgeSet = Nat.card (faceGraph T.1 k).edgeSet + 1 := by
  classical
  -- Project any vertex to the lower face `x_k = 0`.
  let proj : Vertex n → { v : Vertex n // k ∉ v } := fun v => ⟨v.erase k, Finset.notMem_erase k v⟩
  let sameComp : Vertex n → Vertex n → Prop :=
    fun x y => (faceGraph T.1 k).Reachable (proj x) (proj y)
  -- Monochromatic subgraph `M ≤ T.1`: edges of `T` whose endpoints have the same `faceGraph`-component.
  let M : SimpleGraph (Vertex n) :=
    { Adj := fun x y => T.1.Adj x y ∧ sameComp x y
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
      loopless := ⟨fun x ⟨h1, _⟩ => T.1.loopless.irrefl x h1⟩ }
  have hM_same : ∀ {x y : Vertex n}, M.Reachable x y → sameComp x y := by
    intro x y ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab _ ih => exact hab.2.trans ih
  have hface_to_M : ∀ {a b : { v : Vertex n // k ∉ v }},
      (faceGraph T.1 k).Reachable a b → M.Reachable a.1 b.1 := by
    intro a b ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy _ ih =>
      have hpx : proj x.1 = x := Subtype.ext (Finset.erase_eq_of_notMem x.2)
      have hpy : proj y.1 = y := Subtype.ext (Finset.erase_eq_of_notMem y.2)
      have hadj : M.Adj x.1 y.1 := ⟨hxy, by simp only [sameComp, hpx, hpy]; exact hxy.reachable⟩
      exact hadj.reachable.trans ih
  -- Distance to `∅` in the tree `T`.
  let pathToEmpty (v : Vertex n) : { p : T.1.Walk v ∅ // p.IsPath } :=
    ⟨(T.2.2.existsUnique_path v ∅).choose, (T.2.2.existsUnique_path v ∅).choose_spec.1⟩
  let dist (v : Vertex n) : ℕ := (pathToEmpty v).1.length
  have hdist_unique : ∀ {v : Vertex n} (p : T.1.Walk v ∅), p.IsPath → p.length = dist v := by
    intro v p hp
    have hEq := (T.2.2.existsUnique_path v ∅).choose_spec.2 p hp
    exact congrArg SimpleGraph.Walk.length hEq
  -- For each lower-face vertex `w`, pick a vertex in `M`-component of `w.1` minimizing `dist`.
  have hbase_ex : ∀ w : { v : Vertex n // k ∉ v },
      ∃ b : Vertex n, M.Reachable w.1 b ∧ ∀ z, M.Reachable w.1 z → dist b ≤ dist z := by
    intro w
    let S : Finset (Vertex n) := Finset.univ.filter fun z => M.Reachable w.1 z
    have hSne : S.Nonempty := ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩⟩
    obtain ⟨b, hbS, hbmin⟩ := Finset.exists_min_image S dist hSne
    exact ⟨b, (Finset.mem_filter.mp hbS).2, fun z hz =>
      hbmin z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)⟩
  let base (w : { v : Vertex n // k ∉ v }) : Vertex n := (hbase_ex w).choose
  have hbase_reach : ∀ w, M.Reachable w.1 (base w) := fun w => (hbase_ex w).choose_spec.1
  have hbase_min : ∀ w z, M.Reachable w.1 z → dist (base w) ≤ dist z :=
    fun w z hz => (hbase_ex w).choose_spec.2 z hz
  -- Helper: any walk between distinct vertices starts with a `cons`.
  have hwalk_cons : ∀ {x z : Vertex n} (p : T.1.Walk x z), x ≠ z →
      ∃ (v : Vertex n) (hxv : T.1.Adj x v) (pTail : T.1.Walk v z),
        p = SimpleGraph.Walk.cons hxv pTail := by
    intro x z p hne
    cases p with
    | nil => exact (hne rfl).elim
    | cons h r => exact ⟨_, h, r, rfl⟩
  -- Maximize `dist (base w)` over all `w : { v : Vertex n // k ∉ v }`.
  have hU_ne : (Finset.univ : Finset { v : Vertex n // k ∉ v }).Nonempty :=
    ⟨⟨∅, Finset.notMem_empty k⟩, Finset.mem_univ _⟩
  obtain ⟨wStar, _, hwStar_max⟩ := Finset.exists_max_image Finset.univ (fun w => dist (base w)) hU_ne
  let bStar := base wStar
  -- Show `bStar ≠ ∅` using disconnectedness of `faceGraph T.1 k`.
  have hbStar_ne : bStar ≠ ∅ := by
    have hex : ∃ w₁ : { v : Vertex n // k ∉ v },
        ¬ (faceGraph T.1 k).Reachable ⟨∅, Finset.notMem_empty k⟩ w₁ := by
      by_contra! hall
      exact hdisc ((SimpleGraph.connected_iff_exists_forall_reachable _).mpr
        ⟨⟨∅, Finset.notMem_empty k⟩, hall⟩)
    obtain ⟨w₁, hw₁⟩ := hex
    have hbase1_ne : base w₁ ≠ ∅ := by
      intro hEq
      have hr : M.Reachable w₁.1 ∅ := hEq ▸ hbase_reach w₁
      have hs := hM_same hr
      have hp1 : proj w₁.1 = w₁ := Subtype.ext (Finset.erase_eq_of_notMem w₁.2)
      have hp0 : proj (∅ : Vertex n) = ⟨∅, Finset.notMem_empty k⟩ := Subtype.ext (by simp [proj])
      simp only [sameComp, hp1, hp0] at hs
      exact hw₁ hs.symm
    have hpos1 : 0 < dist (base w₁) := by
      obtain ⟨_, _, _, hp⟩ := hwalk_cons (pathToEmpty (base w₁)).1 hbase1_ne
      simp [dist, hp]
    have hle : dist (base w₁) ≤ dist bStar := hwStar_max w₁ (Finset.mem_univ _)
    intro hEq
    have hzero : dist bStar = 0 := by
      have : (SimpleGraph.Walk.nil : T.1.Walk ∅ ∅).IsPath := SimpleGraph.Walk.IsPath.nil
      have h0 := hdist_unique SimpleGraph.Walk.nil this
      simpa [hEq] using h0.symm
    omega
  -- Take the first edge `e = s(bStar, v)` on the unique path from `bStar` to `∅`.
  obtain ⟨v, hbv, pTail, hp⟩ := hwalk_cons (pathToEmpty bStar).1 hbStar_ne
  have hp_path : (SimpleGraph.Walk.cons hbv pTail).IsPath := hp ▸ (pathToEmpty bStar).2
  have hpTail_path : pTail.IsPath := hp_path.of_cons
  have hdist_v : dist v + 1 = dist bStar := by
    have h1 := hdist_unique pTail hpTail_path
    have h2 : dist bStar = (SimpleGraph.Walk.cons hbv pTail).length := by simp [dist, hp]
    rw [h2, SimpleGraph.Walk.length_cons, h1]
  -- `¬ sameComp bStar v`, because otherwise `v` would be in `M`-component of `wStar` with smaller `dist`.
  have hnot_same : ¬ sameComp bStar v := by
    intro hsame
    have hMv : M.Reachable wStar.1 v := (hbase_reach wStar).trans (SimpleGraph.Adj.reachable ⟨hbv, hsame⟩)
    have hle : dist bStar ≤ dist v := hbase_min wStar v hMv
    omega
  -- Deduce `k ∈ bStar`, `k ∈ v`, and `v = flip bStar d` with `d ≠ k`.
  obtain ⟨d, hd⟩ := T.2.1 hbv
  have hdk : d ≠ k := by
    intro hEq
    apply hnot_same
    have heq : proj bStar = proj v := by
      apply Subtype.ext
      rw [← hd, hEq]
      ext x
      by_cases hxk : x = k
      · subst hxk; simp [proj]
      · simp [proj, mem_flip_of_ne _ hxk]
    show (faceGraph T.1 k).Reachable (proj bStar) (proj v)
    rw [heq]
  have hkb : k ∈ bStar := by
    by_contra hnb
    have hnv : k ∉ v := by
      rw [← hd]
      simp [mem_flip_of_ne _ hdk.symm, hnb]
    apply hnot_same
    have hpb : proj bStar = ⟨bStar, hnb⟩ := Subtype.ext (Finset.erase_eq_of_notMem hnb)
    have hpv : proj v = ⟨v, hnv⟩ := Subtype.ext (Finset.erase_eq_of_notMem hnv)
    simp only [sameComp, hpb, hpv]
    exact SimpleGraph.Adj.reachable hbv
  have hkv : k ∈ v := by
    rw [← hd]
    simp [mem_flip_of_ne _ hdk.symm, hkb]
  -- Helper: any `M`-walk avoids `s(bStar, v)`.
  have hM_del : ∀ {x y : Vertex n}, M.Reachable x y →
      (T.1.deleteEdges {s(bStar, v)}).Reachable x y := by
    intro x y ⟨q⟩
    refine ⟨q.transfer (T.1.deleteEdges {s(bStar, v)}) ?_⟩
    intro e he
    rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
    have hqM : e ∈ M.edgeSet := q.edges_subset_edgeSet he
    refine ⟨?_, ?_⟩
    · induction e using Sym2.ind with
      | _ a b => exact hqM.1
    · intro hEq
      rw [hEq] at hqM
      exact hnot_same hqM.2
  -- Show `flip bStar k` is on the `bStar`-side of `T \ {s(bStar, v)}`.
  have hfb_side : (T.1.deleteEdges {s(bStar, v)}).Reachable (flip bStar k) bStar := by
    have hpb : (proj bStar).1 = flip bStar k := (flip_eq_erase hkb).symm
    have hrw : (faceGraph T.1 k).Reachable (proj bStar) wStar := by
      have hs := hM_same (hbase_reach wStar)
      have hpw : proj wStar.1 = wStar := Subtype.ext (Finset.erase_eq_of_notMem wStar.2)
      simp only [sameComp, hpw] at hs
      exact hs.symm
    have hMfb : M.Reachable (flip bStar k) bStar := by
      have h1 := hface_to_M hrw
      rw [hpb] at h1
      exact h1.trans (hbase_reach wStar)
    exact hM_del hMfb
  -- Show `flip v k` is NOT on the `bStar`-side of `T \ {s(bStar, v)}`.
  have hfv_not_side : ¬ (T.1.deleteEdges {s(bStar, v)}).Reachable (flip v k) bStar := by
    intro hreach
    let w' : { x : Vertex n // k ∉ x } := proj v
    have hw'_val : w'.1 = flip v k := (flip_eq_erase hkv).symm
    let b' := base w'
    have hMb' : M.Reachable (flip v k) b' := hw'_val ▸ hbase_reach w'
    have hdel_b' : (T.1.deleteEdges {s(bStar, v)}).Reachable b' bStar :=
      (hM_del hMb').symm.trans hreach
    obtain ⟨q0⟩ := hdel_b'
    let q := q0.toPath
    have hq_sub : ∀ x ∈ q.1.support, (T.1.deleteEdges {s(bStar, v)}).Reachable x bStar := by
      intro x hx
      exact ⟨q.1.dropUntil x hx⟩
    have hpTail_sub : ∀ x ∈ pTail.support, (T.1.deleteEdges {s(bStar, v)}).Reachable x v := by
      intro x hx
      have hnot_in : s(bStar, v) ∉ pTail.edges := by
        have hnd := hp_path.edges_nodup
        simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
        exact hnd.1
      let htr : (T.1.deleteEdges {s(bStar, v)}).Walk v ∅ :=
        pTail.transfer (T.1.deleteEdges {s(bStar, v)}) fun e he => by
          rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨pTail.edges_subset_edgeSet he, fun hEq => hnot_in (hEq ▸ he)⟩
      have hx' : x ∈ htr.support := by
        rw [walk_support_transfer]
        exact hx
      exact ⟨(htr.takeUntil x hx').reverse⟩
    let qT : T.1.Walk b' bStar := q.1.mapLe (SimpleGraph.deleteEdges_le _)
    have hqT_path : qT.IsPath := q.2.mapLe (SimpleGraph.deleteEdges_le _)
    let full : T.1.Walk b' ∅ := qT.append (SimpleGraph.Walk.cons hbv pTail)
    have hfull_path : full.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
      have hnd1 : qT.support.Nodup := hqT_path.support_nodup
      have hnd2 : (SimpleGraph.Walk.cons hbv pTail).support.tail.Nodup :=
        hp_path.support_nodup.tail
      refine List.nodup_append.mpr ⟨hnd1, hnd2, ?_⟩
      intro x hx1 y hy2 hxy
      subst hxy
      have hx1' : x ∈ q.1.support := by simpa [qT] using hx1
      have hx2' : x ∈ pTail.support := by simpa using hy2
      exact deleteEdge_not_reachable T.2.2 hbv ((hq_sub x hx1').symm.trans (hpTail_sub x hx2'))
    have hlen_full := hdist_unique full hfull_path
    have hlen_eq : full.length = qT.length + dist bStar := by
      simp [full, SimpleGraph.Walk.length_append, dist, hp]
    have hb'_ne : b' ≠ bStar := by
      intro hEq
      have hsame1 : sameComp (flip v k) b' := hM_same hMb'
      have hpv : proj (flip v k) = proj v := by
        apply Subtype.ext
        simp only [proj]
        rw [flip_eq_erase hkv, Finset.erase_idem]
      simp only [hEq, sameComp, hpv] at hsame1
      exact hnot_same hsame1.symm
    have hq_pos : 0 < qT.length := by
      obtain ⟨_, _, _, hqT⟩ := hwalk_cons qT hb'_ne
      simp [hqT]
    have hmax := hwStar_max w' (Finset.mem_univ _)
    change dist b' ≤ dist bStar at hmax
    omega
  -- Therefore `flip bStar k` and `flip v k` are in opposite components of `T \ {s(bStar, v)}`!
  have hcut : ¬ (T.1.deleteEdges {s(bStar, v)}).Reachable (flip bStar k) (flip v k) :=
    fun h => hfv_not_side (h.symm.trans hfb_side)
  have hcut' : ¬ (T.1.deleteEdges {s(bStar, flip bStar d)}).Reachable
      (flip bStar k) (flip (flip bStar d) k) := by
    rwa [hd]
  have hadj_d : T.1.Adj bStar (flip bStar d) := by rwa [hd]
  obtain ⟨T', hT'slide, hT'set⟩ := edgeSlide_of_cut T hdk hadj_d hcut'
  refine ⟨T', bStar, d, hdk, hkb, hadj_d, hT'set, hT'slide, ?_⟩
  rw [faceGraph_card_edgeSet_eq, faceGraph_card_edgeSet_eq,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]
  have hnot_old : s(flip bStar k, flip (flip bStar d) k) ∉ T.1.edgeSet :=
    EdgeSlide.not_mem_old hdk hadj_d hT'set
  have hEq_set : (Finset.univ.filter fun e : Sym2 (Vertex n) =>
      e ∈ T'.1.edgeSet ∧ ∀ u ∈ e, k ∉ u) =
      insert s(flip bStar k, flip (flip bStar d) k)
        (Finset.univ.filter fun e : Sym2 (Vertex n) =>
          e ∈ T.1.edgeSet ∧ ∀ u ∈ e, k ∉ u) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      hT'set, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | ⟨heT, _⟩, hnk⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨heT, hnk⟩
    · rintro (rfl | ⟨heT, hnk⟩)
      · refine ⟨Or.inl rfl, fun w hw => ?_⟩
        simp only [Sym2.mem_iff] at hw
        rcases hw with rfl | rfl
        · simp [hkb]
        · rw [hd]; simp [hkv]
      · refine ⟨Or.inr ⟨heT, ?_⟩, hnk⟩
        intro hEq
        have : k ∉ bStar := hnk bStar (by rw [hEq]; exact Sym2.mem_mk_left _ _)
        exact this hkb
  rw [hEq_set, Finset.card_insert_of_notMem]
  simp [hnot_old]

/-- Sliding any edge in direction `s ≠ j` preserves `faceGraph` connectedness and every
face directional count of the face `x_j = 0`. -/
theorem edgeSlide_preserves_other_face {n : ℕ} {T₁ T₂ : SpanningTree n}
    {u : Vertex n} {d s j : Fin n} (hds : d ≠ s) (hsj : s ≠ j)
    (he : s(u, flip u d) ∈ T₁.1.edgeSet)
    (hset : T₂.1.edgeSet =
      insert s(flip u s, flip (flip u d) s) (T₁.1.edgeSet \ {s(u, flip u d)})) :
    Nat.card (faceGraph T₂.1 j).edgeSet = Nat.card (faceGraph T₁.1 j).edgeSet ∧
    ((faceGraph T₁.1 j).Connected → (faceGraph T₂.1 j).Connected) ∧
    ∀ c : Fin n, faceDirCount T₂.1 j c = faceDirCount T₁.1 j c := by
  classical
  have hnot : s(flip u s, flip (flip u d) s) ∉ T₁.1.edgeSet :=
    EdgeSlide.not_mem_old hds he hset
  have hne_e : s(flip u s, flip (flip u d) s) ≠ s(u, flip u d) :=
    sym2_flip_slide_ne u hds
  -- Note `k ∉ ·` on the old edge holds iff it holds on the new edge (since `s ≠ j`)!
  have hboth_iff : (∀ w ∈ (s(u, flip u d) : Sym2 (Vertex n)), j ∉ w) ↔
      (∀ w ∈ (s(flip u s, flip (flip u d) s) : Sym2 (Vertex n)), j ∉ w) := by
    simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]
    simp [mem_flip_of_ne _ hsj.symm]
  have hcard_eq : Nat.card (faceGraph T₂.1 j).edgeSet = Nat.card (faceGraph T₁.1 j).edgeSet := by
    rw [faceGraph_card_edgeSet_eq, faceGraph_card_edgeSet_eq,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype, Fintype.card_subtype]
    by_cases hj : ∀ w ∈ (s(u, flip u d) : Sym2 (Vertex n)), j ∉ w
    · have hj' : ∀ w ∈ (s(flip u s, flip (flip u d) s) : Sym2 (Vertex n)), j ∉ w :=
        hboth_iff.mp hj
      have hEq : (Finset.univ.filter fun e : Sym2 (Vertex n) =>
          e ∈ T₂.1.edgeSet ∧ ∀ w ∈ e, j ∉ w) =
          insert s(flip u s, flip (flip u d) s)
            ((Finset.univ.filter fun e : Sym2 (Vertex n) =>
              e ∈ T₁.1.edgeSet ∧ ∀ w ∈ e, j ∉ w).erase s(u, flip u d)) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase, hset, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | ⟨he1, hne1⟩, hnw⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hne1, he1, hnw⟩
        · rintro (rfl | ⟨hne1, he1, hnw⟩)
          · exact ⟨Or.inl rfl, hj'⟩
          · exact ⟨Or.inr ⟨he1, hne1⟩, hnw⟩
      rw [hEq, Finset.card_insert_of_notMem, Finset.card_erase_add_one]
      · simp [he, hj]
      · intro hm; exact hnot (Finset.mem_filter.mp (Finset.mem_of_mem_erase hm)).2.1
    · have hj' : ¬ ∀ w ∈ (s(flip u s, flip (flip u d) s) : Sym2 (Vertex n)), j ∉ w :=
        fun h => hj (hboth_iff.mpr h)
      congr 1
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hset,
        Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | ⟨he1, _⟩, hnw⟩
        · exact (hj' hnw).elim
        · exact ⟨he1, hnw⟩
      · rintro ⟨he1, hnw⟩
        refine ⟨Or.inr ⟨he1, fun hEq => hj (hEq ▸ hnw)⟩, hnw⟩
  refine ⟨hcard_eq, ?_, ?_⟩
  · intro hconn
    have htree1 : (faceGraph T₁.1 j).IsTree := ⟨hconn, faceGraph_isAcyclic T₁ j⟩
    have hcard1 := (SimpleGraph.isTree_iff_connected_and_card.mp htree1).2
    have : Nonempty { v : Vertex n // j ∉ v } := ⟨⟨∅, Finset.notMem_empty j⟩⟩
    exact (isTree_of_isAcyclic_and_card (faceGraph_isAcyclic T₂ j) (by omega)).connected
  · intro c
    by_cases hcj : c = j
    · subst hcj
      have hEq_dir : ∀ (G : SimpleGraph (Vertex n)), faceDirCount G c c = dirCount G c := by
        intro G
        unfold faceDirCount dirCount
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          Fintype.card_subtype, Fintype.card_subtype]
        congr 1; ext w; simp
      rw [hEq_dir, hEq_dir]
      have hslide : EdgeSlide T₁ T₂ := ⟨u, d, s, hds, he, hset⟩
      exact congrFun hslide.signature_eq.symm c
    · have hdir : ∀ (G : SimpleGraph (Vertex n)), faceDirCount G j c =
          (Finset.univ.filter fun e : Sym2 (Vertex n) =>
            e ∈ G.edgeSet ∧ (∀ w ∈ e, j ∉ w) ∧ ∃ w, e = s(w, flip w c)).card := by
        intro G
        unfold faceDirCount
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        refine Finset.card_bij (fun w _ => s(w, flip w c)) ?_ ?_ ?_
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          refine ⟨hw.2.2, fun z hz => ?_, w, rfl⟩
          simp only [Sym2.mem_iff] at hz
          rcases hz with rfl | rfl
          · exact hw.1
          · simp [mem_flip_of_ne _ (Ne.symm hcj), hw.1]
        · intro w₁ hw₁ w₂ hw₂ hEq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
          rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact h1
          · exfalso
            have : c ∈ w₂ := by rw [← h2]; simp [hw₁.2.1]
            exact hw₂.2.1 this
        · intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
          rcases he with ⟨heG, hnj, w, rfl⟩
          have hadj : G.Adj w (flip w c) := heG
          by_cases hcw : c ∈ w
          · refine ⟨flip w c, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨hnj (flip w c) (Sym2.mem_mk_right _ _), by simp [hcw], ?_⟩
              rw [flip_flip]; exact hadj.symm
            · rw [flip_flip, Sym2.eq_swap]
          · exact ⟨w, by simp [hnj w (Sym2.mem_mk_left _ _), hcw, hadj], rfl⟩
      rw [hdir T₂.1, hdir T₁.1]
      by_cases hcd : c = d
      · subst hcd
        by_cases hj : ∀ w ∈ (s(u, flip u c) : Sym2 (Vertex n)), j ∉ w
        · have hj' : ∀ w ∈ (s(flip u s, flip (flip u c) s) : Sym2 (Vertex n)), j ∉ w :=
            hboth_iff.mp hj
          have hEq : (Finset.univ.filter fun e : Sym2 (Vertex n) =>
              e ∈ T₂.1.edgeSet ∧ (∀ w ∈ e, j ∉ w) ∧ ∃ w, e = s(w, flip w c)) =
              insert s(flip u s, flip (flip u c) s)
                ((Finset.univ.filter fun e : Sym2 (Vertex n) =>
                  e ∈ T₁.1.edgeSet ∧ (∀ w ∈ e, j ∉ w) ∧ ∃ w, e = s(w, flip w c)).erase
                  s(u, flip u c)) := by
            ext e
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_erase, hset, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨rfl | ⟨he1, hne1⟩, hnw, hw⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hne1, he1, hnw, hw⟩
            · rintro (rfl | ⟨hne1, he1, hnw, hw⟩)
              · exact ⟨Or.inl rfl, hj', flip u s, by rw [flip_comm]⟩
              · exact ⟨Or.inr ⟨he1, hne1⟩, hnw, hw⟩
          rw [hEq, Finset.card_insert_of_notMem, Finset.card_erase_add_one]
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hj, u, rfl⟩
          · intro hm; exact hnot (Finset.mem_filter.mp (Finset.mem_of_mem_erase hm)).2.1
        · have hj' : ¬ ∀ w ∈ (s(flip u s, flip (flip u c) s) : Sym2 (Vertex n)), j ∉ w :=
            fun h => hj (hboth_iff.mpr h)
          congr 1
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hset,
            Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | ⟨he1, _⟩, hnw, hw⟩
            · exact (hj' hnw).elim
            · exact ⟨he1, hnw, hw⟩
          · rintro ⟨he1, hnw, hw⟩
            exact ⟨Or.inr ⟨he1, fun hEq => hj (hEq ▸ hnw)⟩, hnw, hw⟩
      · congr 1
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hset,
          Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | ⟨he1, _⟩, hnw, w, heq⟩
          · exfalso
            rw [flip_comm u d s] at heq
            exact hcd (dir_of_sym2_eq heq.symm)
          · exact ⟨he1, hnw, w, heq⟩
        · rintro ⟨he1, hnw, w, rfl⟩
          exact ⟨Or.inr ⟨he1, sym2_flip_ne_of_dir_ne w u hcd⟩, hnw, w, rfl⟩

/-- Downward Slide Theorem: sliding edges down in direction `k` reaches a tree whose
`x_k = 0` lower face is connected, while preserving connectedness and directional counts
of every other lower face `x_j = 0` (`j ≠ k`). -/
theorem downward_slide_face_tree {n : ℕ} (T : SpanningTree n) (k : Fin n) :
    ∃ T' : SpanningTree n, SlideReachable T T' ∧ (faceGraph T'.1 k).Connected ∧
      (∀ j : Fin n, j ≠ k → (faceGraph T.1 j).Connected → (faceGraph T'.1 j).Connected) ∧
      (∀ j : Fin n, j ≠ k → ∀ c : Fin n, faceDirCount T'.1 j c = faceDirCount T.1 j c) := by
  have aux : ∀ r : ℕ, ∀ T₀ : SpanningTree n,
      (2 ^ (n - 1) - 1) - Nat.card (faceGraph T₀.1 k).edgeSet = r →
      ∃ T' : SpanningTree n, SlideReachable T₀ T' ∧ (faceGraph T'.1 k).Connected ∧
        (∀ j : Fin n, j ≠ k → (faceGraph T₀.1 j).Connected → (faceGraph T'.1 j).Connected) ∧
        (∀ j : Fin n, j ≠ k → ∀ c : Fin n, faceDirCount T'.1 j c = faceDirCount T₀.1 j c) := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro T₀ hr
      by_cases hconn : (faceGraph T₀.1 k).Connected
      · exact ⟨T₀, .refl, hconn, fun _ _ h => h, fun _ _ _ => rfl⟩
      · obtain ⟨T₁, u, d, hdk, _, he, hset, hslide, hcard1⟩ := downward_slide_step T₀ k hconn
        have : Nonempty { v : Vertex n // k ∉ v } := ⟨⟨∅, Finset.notMem_empty k⟩⟩
        have hlt_bound := (acyclic_card_edgeSet_le (faceGraph_isAcyclic T₀ k)).2 hconn
        rw [card_lower_face_vertices k] at hlt_bound
        have hr1 : (2 ^ (n - 1) - 1) - Nat.card (faceGraph T₁.1 k).edgeSet < r := by omega
        obtain ⟨T', hreach, hconn', hpres', hdir'⟩ := ih _ hr1 T₁ rfl
        refine ⟨T', Relation.ReflTransGen.head hslide hreach, hconn', ?_, ?_⟩
        · intro j hjk hcj
          have hcj1 := (edgeSlide_preserves_other_face hdk hjk.symm he hset).2.1 hcj
          exact hpres' j hjk hcj1
        · intro j hjk c
          rw [hdir' j hjk c]
          exact (edgeSlide_preserves_other_face hdk hjk.symm he hset).2.2 c
  exact aux _ T rfl

/-- A spanning tree whose lower face `x_k = 0` is connected for EVERY coordinate `k : Fin n`
is upright. -/
theorem isUpright_of_all_lower_connected {n : ℕ} (T : SpanningTree n)
    (hall : ∀ k : Fin n, (faceGraph T.1 k).Connected) : IsUpright T := by
  classical
  -- For each nonempty `v`, every vertex on the unique path from `v` to `∅` is a subset of `v`.
  have hpath_sub : ∀ (v : Vertex n) (p : T.1.Walk v ∅), p.IsPath →
      ∀ x ∈ p.support, x ⊆ v := by
    intro v p hp x hx d hdx
    by_contra hdv
    have hv_mem : d ∉ v := hdv
    have he_mem : d ∉ (∅ : Vertex n) := Finset.notMem_empty d
    obtain ⟨q0⟩ := hall d ⟨v, hv_mem⟩ ⟨∅, he_mem⟩
    let q := q0.toPath
    let hemb : faceGraph T.1 d ↪g T.1 := SimpleGraph.Embedding.induce { w : Vertex n | d ∉ w }
    let qT : T.1.Walk v ∅ := q.1.map hemb.toHom
    have hqT_path : qT.IsPath := q.2.map hemb.injective
    have hEq : p = qT := (T.2.2.existsUnique_path v ∅).unique hp hqT_path
    rw [hEq] at hx
    have hx' : x ∈ List.map hemb.toHom q.1.support := by
      rw [← SimpleGraph.Walk.support_map]
      exact hx
    obtain ⟨y, _, hyx⟩ := List.mem_map.mp hx'
    have hyx' : y.1 = x := hyx
    exact y.2 (hyx' ▸ hdx)
  -- Define `f v` as the direction of the first edge on the unique path from `v` to `∅`.
  have hfirst : ∀ v : { v : Vertex n // v.Nonempty },
      ∃ d ∈ v.1, T.1.Adj v.1 (v.1.erase d) := by
    intro ⟨v, hv⟩
    obtain ⟨p, hp, _⟩ := T.2.2.existsUnique_path v ∅
    cases p with
    | nil => exact (Finset.ne_empty_iff_nonempty.mpr hv rfl).elim
    | @cons _ w _ hvw r =>
      have hw_sub : w ⊆ v := hpath_sub v (SimpleGraph.Walk.cons hvw r) hp w (by simp)
      obtain ⟨d, hd⟩ := T.2.1 hvw
      have hdv : d ∈ v := by
        by_contra hnd
        have hdw : d ∈ w := by rw [← hd]; simp [hnd]
        exact hnd (hw_sub hdw)
      refine ⟨d, hdv, ?_⟩
      rwa [← flip_eq_erase hdv, hd]
  let f : UprightSection n := ⟨fun v => (hfirst v).choose, fun v => (hfirst v).choose_spec.1⟩
  refine ⟨f, ?_⟩
  -- `uprightTree f` has the same cardinality as `T` and `uprightGraph f ≤ T.1`, hence equal!
  have hle : (uprightTree f).1 ≤ T.1 := by
    intro u v huv
    rcases huv with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · exact (hfirst ⟨u, hu⟩).choose_spec.2
    · exact (hfirst ⟨v, hv⟩).choose_spec.2.symm
  apply SpanningTree.ext_edgeSet
  have hsub : (Finset.univ.filter fun e : Sym2 (Vertex n) => e ∈ (uprightTree f).1.edgeSet) ⊆
      (Finset.univ.filter fun e : Sym2 (Vertex n) => e ∈ T.1.edgeSet) := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact SimpleGraph.edgeSet_mono hle he
  have hcard : (Finset.univ.filter fun e : Sym2 (Vertex n) => e ∈ (uprightTree f).1.edgeSet).card =
      (Finset.univ.filter fun e : Sym2 (Vertex n) => e ∈ T.1.edgeSet).card := by
    have h1 := (uprightTree f).card_edgeSet
    have h2 := T.card_edgeSet
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1 h2
    omega
  have hfinEq := Finset.eq_of_subset_of_card_le hsub hcard.ge
  ext e
  have := Finset.ext_iff.mp hfinEq e
  simpa using this.symm

/-- Tuffley (2012), Corollary 15 (face-preserving form): if `T` is a spanning tree whose
`x_k₀ = 0` face is already connected, then `T` is slide-reachable to an upright tree `T*`
with the EXACT same lower-face directional counts `faceDirCount T*.1 k₀ = faceDirCount T.1 k₀`. -/
theorem exists_upright_preserving_face {n : ℕ} (T : SpanningTree n) (k₀ : Fin n)
    (hk₀ : (faceGraph T.1 k₀).Connected) :
    ∃ f : UprightSection n, SlideReachable T (uprightTree f) ∧
      ∀ c : Fin n, faceDirCount (uprightTree f).1 k₀ c = faceDirCount T.1 k₀ c := by
  -- Inductively make `faceGraph` connected for all `j : Fin n` with `j.1 < m`.
  have hloop : ∀ m : ℕ, m ≤ n →
      ∃ T' : SpanningTree n, SlideReachable T T' ∧
        (faceGraph T'.1 k₀).Connected ∧
        (∀ j : Fin n, j.1 < m → (faceGraph T'.1 j).Connected) ∧
        (∀ c : Fin n, faceDirCount T'.1 k₀ c = faceDirCount T.1 k₀ c) := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨T, .refl, hk₀, fun j hj => by omega, fun _ => rfl⟩
    | succ m ih =>
      obtain ⟨T₁, hreach₁, hk₁, hall₁, hdir₁⟩ := ih (Nat.le_of_succ_le hm)
      let k : Fin n := ⟨m, hm⟩
      by_cases hkk : k = k₀
      · refine ⟨T₁, hreach₁, hk₁, fun j hj => ?_, hdir₁⟩
        by_cases hjm : j.1 < m
        · exact hall₁ j hjm
        · have hjk : j = k := Fin.ext (by change j.1 = m; omega)
          rwa [hjk, hkk]
      · obtain ⟨T₂, hreach₂, hk₂, hpres₂, hdir₂⟩ := downward_slide_face_tree T₁ k
        refine ⟨T₂, hreach₁.trans hreach₂, hpres₂ k₀ (Ne.symm hkk) hk₁, fun j hj => ?_, ?_⟩
        · by_cases hjm : j.1 < m
          · have hjk : j ≠ k := fun hEq => by
              have : j.1 = m := congrArg Fin.val hEq
              omega
            exact hpres₂ j hjk (hall₁ j hjm)
          · have hjk : j = k := Fin.ext (by change j.1 = m; omega)
            rwa [hjk]
        · intro c
          rw [hdir₂ k₀ (Ne.symm hkk) c, hdir₁ c]
  obtain ⟨Tstar, hreach, _, hall, hdir⟩ := hloop n le_rfl
  obtain ⟨f, rfl⟩ := isUpright_of_all_lower_connected Tstar (fun j => hall j j.2)
  exact ⟨f, hreach, hdir⟩

/-- Tuffley (2012), Corollary 15: every spanning tree of `Q_n` is slide-reachable to an
upright spanning tree. -/
theorem exists_upright_slideReachable {n : ℕ} (T : SpanningTree n) :
    ∃ f : UprightSection n, SlideReachable T (uprightTree f) := by
  cases n with
  | zero =>
    obtain ⟨f, hf⟩ := isUpright_of_all_lower_connected T (fun j => j.elim0)
    exact ⟨f, hf ▸ .refl⟩
  | succ m =>
    obtain ⟨T₁, hreach₁, hk₁, _, _⟩ := downward_slide_face_tree T (Fin.last m)
    obtain ⟨f, hreach₂, _⟩ := exists_upright_preserving_face T₁ (Fin.last m) hk₁
    exact ⟨f, hreach₁.trans hreach₂⟩

/-! ### Canonical `Q_m ↪ Q_{m+1}` lower/upper face embeddings -/

/-- Embed `Fin m` into `Fin (m + 1)` via `Fin.castSucc`. -/
def castSuccEmb (m : ℕ) : Fin m ↪ Fin (m + 1) :=
  ⟨Fin.castSucc, Fin.castSucc_injective m⟩

/-- Embed a vertex of `Q_m` into the lower face `x_m = 0` of `Q_{m+1}`. -/
def castLower {m : ℕ} (v : Vertex m) : Vertex (m + 1) :=
  v.map (castSuccEmb m)

/-- Embed a vertex of `Q_m` into the upper face `x_m = 1` of `Q_{m+1}`. -/
def castUpper {m : ℕ} (v : Vertex m) : Vertex (m + 1) :=
  insert (Fin.last m) (castLower v)

@[simp] theorem last_notMem_castLower {m : ℕ} (v : Vertex m) :
    Fin.last m ∉ castLower v := by
  simp only [castLower, castSuccEmb, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists,
    not_and]
  intro d _ hEq
  exact Fin.castSucc_ne_last d hEq

@[simp] theorem last_mem_castUpper {m : ℕ} (v : Vertex m) :
    Fin.last m ∈ castUpper v :=
  Finset.mem_insert_self _ _

theorem castLower_injective (m : ℕ) : Function.Injective (@castLower m) :=
  Finset.map_injective (castSuccEmb m)

theorem castUpper_injective (m : ℕ) : Function.Injective (@castUpper m) := by
  intro u v hEq
  have := congrArg (fun s => s.erase (Fin.last m)) hEq
  simp only [castUpper, Finset.erase_insert (last_notMem_castLower _)] at this
  exact castLower_injective m this

@[simp] theorem flip_castLower_last {m : ℕ} (v : Vertex m) :
    flip (castLower v) (Fin.last m) = castUpper v :=
  flip_eq_insert (last_notMem_castLower v)

@[simp] theorem flip_castUpper_last {m : ℕ} (v : Vertex m) :
    flip (castUpper v) (Fin.last m) = castLower v := by
  rw [← flip_castLower_last, flip_flip]

theorem castLower_flip {m : ℕ} (v : Vertex m) (d : Fin m) :
    castLower (flip v d) = flip (castLower v) d.castSucc := by
  ext x
  cases x using Fin.lastCases with
  | last =>
    have hne : Fin.last m ≠ d.castSucc := (Fin.castSucc_ne_last d).symm
    simp [mem_flip_of_ne _ hne]
  | cast y =>
    simp only [castLower, castSuccEmb, Finset.mem_map, Function.Embedding.coeFn_mk, mem_flip]
    constructor
    · rintro ⟨a, ha, hEq⟩
      have hya : a = y := Fin.castSucc_injective m hEq
      subst hya
      refine ⟨fun ⟨b, hb, hbEq⟩ hcd => ?_, fun hne => ?_⟩
      · have hba : b = a := Fin.castSucc_injective m hbEq
        subst hba
        exact ha.mp hb (Fin.castSucc_injective m hcd)
      · exact ⟨a, ha.mpr (fun h => hne (congrArg Fin.castSucc h)), rfl⟩
    · intro h
      refine ⟨y, ?_, rfl⟩
      constructor
      · intro hy hEq
        exact h.mp ⟨y, hy, rfl⟩ (congrArg Fin.castSucc hEq)
      · intro hne
        obtain ⟨b, hb, hbEq⟩ := h.mpr (fun hEq => hne (Fin.castSucc_injective m hEq))
        have : b = y := Fin.castSucc_injective m hbEq
        rwa [← this]

theorem castUpper_flip {m : ℕ} (v : Vertex m) (d : Fin m) :
    castUpper (flip v d) = flip (castUpper v) d.castSucc := by
  rw [← flip_castLower_last, castLower_flip, flip_comm, flip_castLower_last]

/-- Project a vertex of `Q_{m+1}` to `Q_m` by dropping coordinate `Fin.last m`. -/
def projLower {m : ℕ} (w : Vertex (m + 1)) : Vertex m :=
  Finset.univ.filter fun i : Fin m => i.castSucc ∈ w

@[simp] theorem mem_projLower {m : ℕ} (w : Vertex (m + 1)) (i : Fin m) :
    i ∈ projLower w ↔ i.castSucc ∈ w := by
  simp [projLower]

@[simp] theorem projLower_castLower {m : ℕ} (v : Vertex m) :
    projLower (castLower v) = v := by
  ext x
  simp [castLower, castSuccEmb]

theorem castLower_projLower {m : ℕ} {w : Vertex (m + 1)} (hw : Fin.last m ∉ w) :
    castLower (projLower w) = w := by
  ext x
  cases x using Fin.lastCases with
  | last => simp [hw]
  | cast y => simp [castLower, castSuccEmb]

/-- Extract the lower-face spanning tree `L : SpanningTree m` from `T : SpanningTree (m + 1)`
whenever `faceGraph T.1 (Fin.last m)` is connected. -/
def lowerFaceTree {m : ℕ} (T : SpanningTree (m + 1))
    (hconn : (faceGraph T.1 (Fin.last m)).Connected) : SpanningTree m :=
  let eqv : Vertex m ≃ { v : Vertex (m + 1) // Fin.last m ∉ v } :=
    { toFun := fun v => ⟨castLower v, last_notMem_castLower v⟩
      invFun := fun w => projLower w.1
      left_inv := projLower_castLower
      right_inv := fun ⟨w, hw⟩ => Subtype.ext (castLower_projLower hw) }
  let G : SimpleGraph (Vertex m) := (faceGraph T.1 (Fin.last m)).comap eqv
  ⟨G, by
    refine ⟨?_, ?_⟩
    · intro u v huv
      have huv' : T.1.Adj (castLower u) (castLower v) := huv
      obtain ⟨d, hd⟩ := T.2.1 huv'
      cases d using Fin.lastCases with
      | last =>
        exfalso
        have : Fin.last m ∈ castLower v := by
          rw [← hd]
          simp
        exact last_notMem_castLower v this
      | cast c =>
        refine ⟨c, ?_⟩
        apply castLower_injective m
        rw [castLower_flip]
        exact hd
    · exact isTree_of_iso (SimpleGraph.Iso.comap eqv (faceGraph T.1 (Fin.last m))).symm
        ⟨hconn, faceGraph_isAcyclic T (Fin.last m)⟩⟩

theorem lowerFaceTree_adj {m : ℕ} (T : SpanningTree (m + 1))
    (hconn : (faceGraph T.1 (Fin.last m)).Connected) (u v : Vertex m) :
    (lowerFaceTree T hconn).1.Adj u v ↔ T.1.Adj (castLower u) (castLower v) :=
  Iff.rfl

theorem lowerFaceTree_signature {m : ℕ} (T : SpanningTree (m + 1))
    (hconn : (faceGraph T.1 (Fin.last m)).Connected) (d : Fin m) :
    signature (lowerFaceTree T hconn) d = faceDirCount T.1 (Fin.last m) d.castSucc := by
  classical
  change dirCount (lowerFaceTree T hconn).1 d = faceDirCount T.1 (Fin.last m) d.castSucc
  unfold dirCount faceDirCount
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]
  refine Finset.card_bij (fun u _ => castLower u) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    refine ⟨last_notMem_castLower u, ?_, ?_⟩
    · simp only [castLower, castSuccEmb, Finset.mem_map, Function.Embedding.coeFn_mk,
        not_exists, not_and]
      intro a ha hEq
      exact hu.1 (Fin.castSucc_injective m hEq ▸ ha)
    · rw [← castLower_flip]
      exact hu.2
  · intro u₁ _ u₂ _ hEq
    exact castLower_injective m hEq
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    let u : Vertex m := projLower w
    have hcu : castLower u = w := castLower_projLower hw.1
    refine ⟨u, ?_, hcu⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by simpa [u] using hw.2.1, ?_⟩
    rw [lowerFaceTree_adj, castLower_flip, hcu]
    exact hw.2.2

theorem castUpper_projLower {m : ℕ} {w : Vertex (m + 1)} (hw : Fin.last m ∈ w) :
    castUpper (projLower w) = w := by
  ext x
  cases x using Fin.lastCases with
  | last => simp [hw]
  | cast y =>
    have hne : y.castSucc ≠ Fin.last m := Fin.castSucc_ne_last y
    simp [castUpper, castLower, castSuccEmb, hne]

@[simp] theorem projLower_castUpper {m : ℕ} (v : Vertex m) :
    projLower (castUpper v) = v := by
  ext x
  simp [projLower, castUpper, castLower, castSuccEmb]

theorem projLower_flip_last {m : ℕ} (w : Vertex (m + 1)) :
    projLower (flip w (Fin.last m)) = projLower w := by
  ext x
  simp [projLower]

theorem projLower_flip_castSucc {m : ℕ} (w : Vertex (m + 1)) (c : Fin m) :
    projLower (flip w c.castSucc) = flip (projLower w) c := by
  ext x
  by_cases hxc : x = c
  · subst hxc; simp [projLower]
  · simp [projLower, hxc]

end AlFranSimpsonTuffley
