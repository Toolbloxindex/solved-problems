module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Relation
public import Mathlib.Tactic

@[expose] public section

/-!
# Basic definitions for the hypercube edge-slide graph

This module defines the `n`-dimensional hypercube `Q_n`, its spanning trees,
directional edge-count signatures, single edge slides, the edge-slide graph
connectivity predicate `EdgeSlideGraphConnected`, and the signature classes
`IsSignature`, `IsReducible`, `IsIrreducible`, and `IsQuasiIrreducible`,
matching Al Fran, Simpson, and Tuffley (Australas. J. Combin. 75(3), 2019).

It also establishes coordinate-permutation and coordinate-flip (XOR)
automorphisms of `Q_n` and the fundamental cut characterization of legal
edge slides.
-/

namespace AlFranSimpsonTuffley

open Finset SimpleGraph

/-- Vertices of the `n`-dimensional hypercube `Q_n`, represented as subsets of `Fin n`. -/
abbrev Vertex (n : ℕ) := Finset (Fin n)

/-- Flip coordinate `d` of a hypercube vertex `v`. -/
def flip {n : ℕ} (v : Vertex n) (d : Fin n) : Vertex n := symmDiff v {d}

@[simp] theorem mem_flip {n : ℕ} (v : Vertex n) (d x : Fin n) :
    x ∈ flip v d ↔ (x ∈ v ↔ x ≠ d) := by
  simp only [flip, Finset.mem_symmDiff, Finset.mem_singleton]
  by_cases h : x = d
  · subst h; simp
  · simp [h]

@[simp] theorem mem_flip_self {n : ℕ} (v : Vertex n) (d : Fin n) :
    d ∈ flip v d ↔ d ∉ v := by
  simp [mem_flip]

theorem mem_flip_of_ne {n : ℕ} (v : Vertex n) {d x : Fin n} (h : x ≠ d) :
    x ∈ flip v d ↔ x ∈ v := by
  simp [mem_flip, h]

@[simp] theorem flip_flip {n : ℕ} (v : Vertex n) (d : Fin n) :
    flip (flip v d) d = v := by
  ext x
  by_cases h : x = d
  · subst h; simp
  · simp [h]

theorem flip_ne {n : ℕ} (v : Vertex n) (d : Fin n) : flip v d ≠ v := by
  intro h
  have := congrArg (fun s => d ∈ s) h
  simp at this

theorem flip_comm {n : ℕ} (v : Vertex n) (d₁ d₂ : Fin n) :
    flip (flip v d₁) d₂ = flip (flip v d₂) d₁ := by
  ext x
  simp only [flip, Finset.mem_symmDiff, Finset.mem_singleton]
  tauto

theorem flip_eq_insert {n : ℕ} {v : Vertex n} {d : Fin n} (h : d ∉ v) :
    flip v d = insert d v := by
  ext x
  by_cases hx : x = d
  · subst hx; simp [h]
  · simp [hx]

theorem flip_eq_erase {n : ℕ} {v : Vertex n} {d : Fin n} (h : d ∈ v) :
    flip v d = v.erase d := by
  ext x
  by_cases hx : x = d
  · subst hx; simp [h]
  · simp [hx]

theorem flip_injective {n : ℕ} (d : Fin n) : Function.Injective (fun v : Vertex n => flip v d) :=
  fun _ _ h => by simpa using congrArg (fun w => flip w d) h

theorem flip_eq_iff_dir_eq {n : ℕ} {v : Vertex n} {d₁ d₂ : Fin n}
    (h : flip v d₁ = flip v d₂) : d₁ = d₂ := by
  by_contra hne
  have := congrArg (fun s => d₁ ∈ s) h
  simp [mem_flip_of_ne _ hne] at this

theorem flip_eq_iff {n : ℕ} {u v : Vertex n} {d : Fin n} :
    flip u d = v ↔ u = flip v d := by
  constructor <;> rintro rfl <;> simp

/-- The `n`-dimensional hypercube graph `Q_n` on `Vertex n`. -/
def hypercube (n : ℕ) : SimpleGraph (Vertex n) where
  Adj u v := ∃ d : Fin n, flip u d = v
  symm := ⟨fun u _ ⟨d, h⟩ =>
    ⟨d, Eq.trans (congrArg (fun w => flip w d) h.symm) (symmDiff_symmDiff_cancel_right ({d} : Vertex n) u)⟩⟩
  loopless := ⟨fun v ⟨d, h⟩ =>
    if hd : d ∈ v then
      (Finset.mem_symmDiff.mp (Eq.mp (congrArg (d ∈ ·) h.symm) hd)).elim
        (fun h1 => h1.2 (Finset.mem_singleton_self d))
        (fun h2 => h2.2 hd)
    else
      hd (Eq.mp (congrArg (d ∈ ·) h)
        (Finset.mem_symmDiff.mpr (Or.inr ⟨Finset.mem_singleton_self d, hd⟩)))⟩

instance hypercubeDecidableRel (n : ℕ) : DecidableRel (hypercube n).Adj :=
  fun _ _ => Fintype.decidableExistsFintype

@[simp] theorem hypercube_adj_flip {n : ℕ} (u : Vertex n) (d : Fin n) :
    (hypercube n).Adj u (flip u d) := ⟨d, rfl⟩

/-- The unique coordinate direction of an edge of `Q_n` between `u` and `v`. -/
theorem hypercube_adj_unique_dir {n : ℕ} {u v : Vertex n} (h : (hypercube n).Adj u v) :
    ∃! d : Fin n, flip u d = v := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d, hd, fun d' hd' => flip_eq_iff_dir_eq (hd'.trans hd.symm)⟩

/-- Direction `d` of an edge `s(u, flip u d)` is uniquely determined by the unordered edge. -/
theorem dir_of_sym2_eq {n : ℕ} {u₁ u₂ : Vertex n} {d₁ d₂ : Fin n}
    (h : (s(u₁, flip u₁ d₁) : Sym2 (Vertex n)) = s(u₂, flip u₂ d₂)) : d₁ = d₂ := by
  rw [Sym2.eq_iff] at h
  rcases h with ⟨rfl, h2⟩ | ⟨h1, h2⟩
  · exact flip_eq_iff_dir_eq h2
  · rw [h1] at h2
    exact (flip_eq_iff_dir_eq (flip_eq_iff.mpr h2.symm).symm).symm

theorem sym2_flip_ne_of_dir_ne {n : ℕ} (u₁ u₂ : Vertex n) {d₁ d₂ : Fin n} (h : d₁ ≠ d₂) :
    (s(u₁, flip u₁ d₁) : Sym2 (Vertex n)) ≠ s(u₂, flip u₂ d₂) :=
  fun heq => h (dir_of_sym2_eq heq)

theorem sym2_flip_slide_ne {n : ℕ} (u : Vertex n) {d s : Fin n} (h : d ≠ s) :
    (s(flip u s, flip (flip u d) s) : Sym2 (Vertex n)) ≠ s(u, flip u d) := by
  intro heq
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact flip_ne u s h1
  · exact h (flip_eq_iff_dir_eq h1.symm)

/-- A spanning tree of the `n`-dimensional hypercube `Q_n`. -/
abbrev SpanningTree (n : ℕ) := { G : SimpleGraph (Vertex n) // G ≤ hypercube n ∧ G.IsTree }

theorem SpanningTree.ext {n : ℕ} {T₁ T₂ : SpanningTree n} (h : T₁.1 = T₂.1) : T₁ = T₂ :=
  Subtype.ext h

theorem SpanningTree.ext_edgeSet {n : ℕ} {T₁ T₂ : SpanningTree n}
    (h : T₁.1.edgeSet = T₂.1.edgeSet) : T₁ = T₂ :=
  Subtype.ext (SimpleGraph.edgeSet_inj.mp h)

/-- Number of edges of a subgraph `G ≤ Q_n` in coordinate direction `d`. -/
noncomputable def dirCount {n : ℕ} (G : SimpleGraph (Vertex n)) (d : Fin n) : ℕ :=
  Nat.card { u : Vertex n // d ∉ u ∧ G.Adj u (flip u d) }

/-- The directional edge-count signature of a spanning tree of `Q_n`. -/
noncomputable def signature {n : ℕ} (T : SpanningTree n) : Fin n → ℕ :=
  dirCount T.1

/-- Bijection between direction-`d` edges of `G` in `G.edgeSet` and lower endpoints `u` with `d ∉ u`. -/
theorem dirCount_eq_card_edgeSet_dir {n : ℕ} (G : SimpleGraph (Vertex n)) (d : Fin n) :
    dirCount G d = Nat.card { e : Sym2 (Vertex n) // e ∈ G.edgeSet ∧ ∃ u, e = s(u, flip u d) } := by
  classical
  unfold dirCount
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]
  refine Finset.card_bij (fun u _ => s(u, flip u d)) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨hu.2, u, rfl⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · exfalso
      have : d ∈ u₂ := by rw [← h2]; simp [hu₁.1]
      exact hu₂.1 this
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he with ⟨heG, u, rfl⟩
    have hadj : G.Adj u (flip u d) := heG
    by_cases hdu : d ∈ u
    · refine ⟨flip u d, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by simp [hdu], ?_⟩
        rw [flip_flip]
        exact hadj.symm
      · rw [flip_flip, Sym2.eq_swap]
    · exact ⟨u, by simp [hdu, hadj], rfl⟩

theorem sum_dirCount_eq_card_edgeSet {n : ℕ} {G : SimpleGraph (Vertex n)}
    (hG : G ≤ hypercube n) :
    ∑ d : Fin n, dirCount G d = Nat.card G.edgeSet := by
  classical
  have hcard : Nat.card G.edgeSet = (Finset.univ.filter fun e : Sym2 (Vertex n) => e ∈ G.edgeSet).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard]
  have hpart : (Finset.univ.filter fun e : Sym2 (Vertex n) => e ∈ G.edgeSet) =
      Finset.univ.biUnion (fun d : Fin n => Finset.univ.filter fun e : Sym2 (Vertex n) =>
        e ∈ G.edgeSet ∧ ∃ u, e = s(u, flip u d)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro he
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨d, hd⟩ := hG he
        exact ⟨d, he, u, by rw [hd]⟩
    · rintro ⟨_, he, _⟩; exact he
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [dirCount_eq_card_edgeSet_dir, Nat.card_eq_fintype_card, Fintype.card_subtype]
  · intro d₁ _ d₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    obtain ⟨_, u₁, rfl⟩ := he₁
    obtain ⟨_, u₂, heq⟩ := he₂
    exact hne (dir_of_sym2_eq heq)

theorem card_vertex (n : ℕ) : Nat.card (Vertex n) = 2 ^ n := by
  rw [Nat.card_eq_fintype_card]
  change Fintype.card (Finset (Fin n)) = 2 ^ n
  rw [Fintype.card_finset, Fintype.card_fin]

theorem SpanningTree.card_edgeSet {n : ℕ} (T : SpanningTree n) :
    Nat.card T.1.edgeSet = 2 ^ n - 1 := by
  have h := (SimpleGraph.isTree_iff_connected_and_card.mp T.2.2).2
  rw [card_vertex] at h
  omega

theorem sum_signature {n : ℕ} (T : SpanningTree n) :
    ∑ d : Fin n, signature T d = 2 ^ n - 1 := by
  rw [signature, sum_dirCount_eq_card_edgeSet T.2.1, T.card_edgeSet]

/-- Single edge slide between two spanning trees of `Q_n` (Al Fran, Simpson & Tuffley, Def. 2.5):
replace an edge `{u, flip u d}` of `T₁` by the opposite edge `{flip u s, flip (flip u d) s}`
across a 2-face in direction `s ≠ d`. -/
def EdgeSlide {n : ℕ} (T₁ T₂ : SpanningTree n) : Prop :=
  ∃ (u : Vertex n) (d s : Fin n), d ≠ s ∧
    s(u, flip u d) ∈ T₁.1.edgeSet ∧
    T₂.1.edgeSet = insert s(flip u s, flip (flip u d) s) (T₁.1.edgeSet \ {s(u, flip u d)})

/-- Reachability in the edge-slide graph. -/
abbrev SlideReachable {n : ℕ} : SpanningTree n → SpanningTree n → Prop :=
  Relation.ReflTransGen EdgeSlide

private theorem card_sdiff_singleton_add_one {α : Type*} [Fintype α] (S : Set α) {x : α}
    (hx : x ∈ S) : Nat.card (S \ {x} : Set α) + 1 = Nat.card S := by
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]
  have hmem : x ∈ Finset.univ.filter (· ∈ S) := by simp [hx]
  have heq : Finset.univ.filter (· ∈ S \ {x}) = (Finset.univ.filter (· ∈ S)).erase x := by
    ext y; simp [and_comm]
  rw [heq]
  exact Finset.card_erase_add_one hmem

private theorem card_insert_of_notMem_set {α : Type*} [Fintype α] (S : Set α) {x : α}
    (hx : x ∉ S) : Nat.card (insert x S : Set α) = Nat.card S + 1 := by
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]
  have hnot : x ∉ Finset.univ.filter (· ∈ S) := by simp [hx]
  have heq : Finset.univ.filter (· ∈ insert x S) = insert x (Finset.univ.filter (· ∈ S)) := by
    ext y; simp
  rw [heq]
  exact Finset.card_insert_of_notMem hnot

theorem EdgeSlide.not_mem_old {n : ℕ} {T₁ T₂ : SpanningTree n}
    {u : Vertex n} {d s : Fin n} (hds : d ≠ s)
    (he : s(u, flip u d) ∈ T₁.1.edgeSet)
    (hset : T₂.1.edgeSet =
      insert s(flip u s, flip (flip u d) s) (T₁.1.edgeSet \ {s(u, flip u d)})) :
    s(flip u s, flip (flip u d) s) ∉ T₁.1.edgeSet := by
  intro hmem
  have hne := sym2_flip_slide_ne u hds
  have hmem' : s(flip u s, flip (flip u d) s) ∈ T₁.1.edgeSet \ {s(u, flip u d)} :=
    ⟨hmem, hne⟩
  have hsub : T₂.1.edgeSet = T₁.1.edgeSet \ {s(u, flip u d)} := by
    rw [hset, Set.insert_eq_of_mem hmem']
  have h1 := T₁.card_edgeSet
  have h2 := T₂.card_edgeSet
  have hdiff := card_sdiff_singleton_add_one T₁.1.edgeSet he
  rw [← hsub] at hdiff
  omega

theorem EdgeSlide.symm {n : ℕ} {T₁ T₂ : SpanningTree n} (h : EdgeSlide T₁ T₂) :
    EdgeSlide T₂ T₁ := by
  obtain ⟨u, d, s, hds, he, hset⟩ := h
  have hnot : s(flip u s, flip (flip u d) s) ∉ T₁.1.edgeSet :=
    EdgeSlide.not_mem_old hds he hset
  have hne := sym2_flip_slide_ne u hds
  refine ⟨flip u s, d, s, hds, ?_, ?_⟩
  · rw [flip_comm u s d, hset]
    exact Set.mem_insert _ _
  · rw [flip_comm u s d, flip_flip, flip_flip, hset]
    ext x
    by_cases hx : x = s(u, flip u d)
    · subst hx; simp [he]
    · by_cases hx' : x = s(flip u s, flip (flip u d) s)
      · subst hx'; simp [hnot, hne]
      · simp [hx, hx']

theorem SlideReachable.symm {n : ℕ} {T₁ T₂ : SpanningTree n} (h : SlideReachable T₁ T₂) :
    SlideReachable T₂ T₁ := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact (Relation.ReflTransGen.single hstep.symm).trans ih

theorem EdgeSlide.signature_eq {n : ℕ} {T₁ T₂ : SpanningTree n} (h : EdgeSlide T₁ T₂) :
    signature T₁ = signature T₂ := by
  classical
  obtain ⟨u, d, s, hds, he, hset⟩ := h
  have hnot := EdgeSlide.not_mem_old hds he hset
  funext c
  change dirCount T₁.1 c = dirCount T₂.1 c
  rw [dirCount_eq_card_edgeSet_dir, dirCount_eq_card_edgeSet_dir,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]
  by_cases hcd : c = d
  · subst hcd
    have h1 : s(u, flip u c) ∈ Finset.univ.filter (fun e : Sym2 (Vertex n) =>
        e ∈ T₁.1.edgeSet ∧ ∃ w, e = s(w, flip w c)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨he, u, rfl⟩
    have h2 : s(flip u s, flip (flip u c) s) ∉ Finset.univ.filter (fun e : Sym2 (Vertex n) =>
        e ∈ T₁.1.edgeSet ∧ ∃ w, e = s(w, flip w c)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      exact fun hm _ => hnot hm
    have hEq : (Finset.univ.filter fun e : Sym2 (Vertex n) =>
        e ∈ T₂.1.edgeSet ∧ ∃ w, e = s(w, flip w c)) =
        insert s(flip u s, flip (flip u c) s)
          ((Finset.univ.filter fun e : Sym2 (Vertex n) =>
            e ∈ T₁.1.edgeSet ∧ ∃ w, e = s(w, flip w c)).erase s(u, flip u c)) := by
      ext e
      simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_filter,
        Finset.mem_univ, true_and, hset, Set.mem_insert_iff, Set.mem_sdiff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | ⟨he1, hneq⟩, hw⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hneq, he1, hw⟩
      · rintro (rfl | ⟨hneq, he1, hw⟩)
        · exact ⟨Or.inl rfl, flip u s, by rw [flip_comm]⟩
        · exact ⟨Or.inr ⟨he1, hneq⟩, hw⟩
    rw [hEq, Finset.card_insert_of_notMem, Finset.card_erase_add_one h1]
    intro hm
    exact h2 (Finset.mem_of_mem_erase hm)
  · congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hset,
      Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨he1, w, rfl⟩
      refine ⟨Or.inr ⟨he1, ?_⟩, w, rfl⟩
      exact sym2_flip_ne_of_dir_ne w u hcd
    · rintro ⟨rfl | ⟨he1, _⟩, w, heq⟩
      · exfalso
        rw [flip_comm u d s] at heq
        exact hcd (dir_of_sym2_eq heq.symm)
      · exact ⟨he1, w, heq⟩

theorem SlideReachable.signature_eq {n : ℕ} {T₁ T₂ : SpanningTree n} (h : SlideReachable T₁ T₂) :
    signature T₁ = signature T₂ := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans hstep.signature_eq

/-- Connectivity of the edge-slide graph `E(S)` for a signature `S`. -/
def EdgeSlideGraphConnected {n : ℕ} (S : Fin n → ℕ) : Prop :=
  ∀ T₁ T₂ : SpanningTree n, signature T₁ = S → signature T₂ = S → SlideReachable T₁ T₂

/-- `S` is a signature of `Q_n` if some spanning tree of `Q_n` has signature `S`. -/
def IsSignature {n : ℕ} (S : Fin n → ℕ) : Prop :=
  ∃ T : SpanningTree n, signature T = S

/-- `S` is reducible if some proper nonempty subset `A` of directions has sum `2^|A| - 1`
(Al Fran, Simpson & Tuffley, Def. 4.1). -/
def IsReducible {n : ℕ} (S : Fin n → ℕ) : Prop :=
  ∃ A : Finset (Fin n), A.Nonempty ∧ A ≠ Finset.univ ∧ ∑ d ∈ A, S d = 2 ^ A.card - 1

/-- `S` is irreducible if it is a signature and not reducible. -/
def IsIrreducible {n : ℕ} (S : Fin n → ℕ) : Prop :=
  IsSignature S ∧ ¬ IsReducible S

/-- `S` reduces to an irreducible signature by repeatedly deleting saturated coordinates
of count `2^(k-1)` in dimension `k ≥ 2` (Al Fran, Simpson & Tuffley, Defs. 4.6-4.8). -/
inductive IsUnsatIrreducible : ∀ {n : ℕ}, (Fin n → ℕ) → Prop
  | base {n : ℕ} {S : Fin n → ℕ} : IsIrreducible S → IsUnsatIrreducible S
  | sat {n : ℕ} {S : Fin (n + 1) → ℕ} (k : Fin (n + 1)) :
      1 ≤ n → S k = 2 ^ n →
      IsUnsatIrreducible (S ∘ k.succAbove) → IsUnsatIrreducible S

/-- `S` is quasi-irreducible if it is a reducible signature whose unsaturated part is irreducible. -/
def IsQuasiIrreducible {n : ℕ} (S : Fin n → ℕ) : Prop :=
  IsSignature S ∧ IsReducible S ∧ IsUnsatIrreducible S

theorem isIrreducible_or_quasi_iff {n : ℕ} {S : Fin n → ℕ} (hS : IsSignature S) :
    (IsIrreducible S ∨ IsQuasiIrreducible S) ↔ IsUnsatIrreducible S := by
  constructor
  · rintro (h | h)
    · exact .base h
    · exact h.2.2
  · intro h
    by_cases hred : IsReducible S
    · exact Or.inr ⟨hS, hred, h⟩
    · exact Or.inl ⟨hS, hred⟩

/-! ### Graph isomorphism preserves `IsTree` -/

theorem isTree_of_iso {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.IsTree) : H.IsTree := by
  have ⟨hconn, hcard⟩ := SimpleGraph.isTree_iff_connected_and_card.mp hG
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨?_, ?_⟩
  · have hne : Nonempty W := hconn.nonempty.map e
    refine SimpleGraph.Connected.mk fun u v => ?_
    obtain ⟨w⟩ := hconn (e.symm u) (e.symm v)
    exact ⟨by simpa using w.map e.toHom⟩
  · have hv : Nat.card V = Nat.card W := Nat.card_congr e.toEquiv
    have he : Nat.card G.edgeSet = Nat.card H.edgeSet := by
      refine Nat.card_congr ?_
      refine
        { toFun := fun x => ⟨Sym2.map e x.1, by
            rcases x with ⟨x, hx⟩
            induction x using Sym2.ind with
            | _ a b => exact e.map_rel_iff.mpr hx⟩
          invFun := fun y => ⟨Sym2.map e.symm y.1, by
            rcases y with ⟨y, hy⟩
            induction y using Sym2.ind with
            | _ a b => exact e.symm.map_rel_iff.mpr hy⟩
          left_inv := fun ⟨x, _⟩ => by
            ext; simp [Sym2.map_map]
          right_inv := fun ⟨y, _⟩ => by
            ext; simp [Sym2.map_map] }
    omega

/-! ### Automorphisms of `Q_n`: coordinate permutations and XOR translations -/

/-- Image of a vertex under a coordinate permutation `σ`. -/
def permVertex {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Vertex n) : Vertex n :=
  v.map σ.toEmbedding

/-- Coordinate permutation as an equivalence on `Vertex n`. -/
def permEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) : Vertex n ≃ Vertex n where
  toFun := permVertex σ
  invFun := permVertex σ.symm
  left_inv v := by ext x; simp [permVertex]
  right_inv v := by ext x; simp [permVertex]

theorem permVertex_flip {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Vertex n) (d : Fin n) :
    permVertex σ (flip v d) = flip (permVertex σ v) (σ d) := by
  ext x
  simp only [permVertex, Finset.mem_map, Equiv.toEmbedding_apply, mem_flip]
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨?_, ?_⟩
    · intro ⟨b, hb, hba⟩
      have := σ.injective hba
      subst this
      exact fun h => ha.mp hb (σ.injective h)
    · intro hne
      exact ⟨a, ha.mpr (fun h => hne (congrArg σ h)), rfl⟩
  · intro h
    refine ⟨σ.symm x, ?_, σ.apply_symm_apply x⟩
    constructor
    · intro hm hEq
      have h1 : x = σ d := by rw [← hEq, σ.apply_symm_apply]
      exact h.mp ⟨σ.symm x, hm, σ.apply_symm_apply x⟩ h1
    · intro hne
      have h1 : x ≠ σ d := fun hEq => hne (by rw [hEq, σ.symm_apply_apply])
      obtain ⟨b, hb, hbx⟩ := h.mpr h1
      have : b = σ.symm x := by rw [← hbx, σ.symm_apply_apply]
      rwa [← this]

/-- Action of a coordinate permutation on a spanning tree of `Q_n`. -/
def permTree {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : SpanningTree n) : SpanningTree n :=
  ⟨T.1.map (permEquiv σ).toEmbedding, by
    refine ⟨?_, ?_⟩
    · intro u v huv
      obtain ⟨_, a, b, hab, rfl, rfl⟩ := huv
      obtain ⟨d, hd⟩ := T.2.1 hab
      exact ⟨σ d, by change flip (permVertex σ a) (σ d) = permVertex σ b; rw [← permVertex_flip, hd]⟩
    · exact isTree_of_iso (SimpleGraph.Iso.map (permEquiv σ) T.1) T.2.2⟩

theorem permTree_adj {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : SpanningTree n) (u v : Vertex n) :
    (permTree σ T).1.Adj (permVertex σ u) (permVertex σ v) ↔ T.1.Adj u v := by
  change (T.1.map (permEquiv σ).toEmbedding).Adj (permEquiv σ u) (permEquiv σ v) ↔ T.1.Adj u v
  exact SimpleGraph.map_adj_apply

theorem permTree_signature {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : SpanningTree n) (d : Fin n) :
    signature (permTree σ T) (σ d) = signature T d := by
  classical
  change dirCount (permTree σ T).1 (σ d) = dirCount T.1 d
  unfold dirCount
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]
  refine Finset.card_bij (fun u _ => permVertex σ.symm u) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    refine ⟨?_, ?_⟩
    · intro hmem
      simp only [permVertex, Finset.mem_map, Equiv.toEmbedding_apply] at hmem
      obtain ⟨a, ha, hEq⟩ := hmem
      have : a = σ d := by rw [← hEq, σ.apply_symm_apply]
      exact hu.1 (this ▸ ha)
    · have h1 := permTree_adj σ T (permVertex σ.symm u) (flip (permVertex σ.symm u) d)
      rw [← h1]
      have hleft : permVertex σ (permVertex σ.symm u) = u := (permEquiv σ).apply_symm_apply u
      rw [permVertex_flip, hleft]
      exact hu.2
  · intro u₁ _ u₂ _ h
    exact (permEquiv σ).symm.injective h
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine ⟨permVertex σ v, ?_, (permEquiv σ).symm_apply_apply v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · intro hmem
      simp only [permVertex, Finset.mem_map, Equiv.toEmbedding_apply] at hmem
      obtain ⟨a, ha, hEq⟩ := hmem
      exact hv.1 (σ.injective hEq ▸ ha)
    · rw [← permVertex_flip, permTree_adj]
      exact hv.2

theorem permTree_signature_comp {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : SpanningTree n) :
    signature (permTree σ T) = signature T ∘ σ.symm := by
  funext d
  have := permTree_signature σ T (σ.symm d)
  simpa using this

theorem permTree_edgeSlide {n : ℕ} (σ : Equiv.Perm (Fin n)) {T₁ T₂ : SpanningTree n}
    (h : EdgeSlide T₁ T₂) : EdgeSlide (permTree σ T₁) (permTree σ T₂) := by
  obtain ⟨u, d, s, hds, he, hset⟩ := h
  refine ⟨permVertex σ u, σ d, σ s, fun hEq => hds (σ.injective hEq), ?_, ?_⟩
  · rw [← permVertex_flip]
    change (permTree σ T₁).1.Adj _ _
    rwa [permTree_adj]
  · ext e
    induction e using Sym2.ind with
    | _ a b =>
      have ha : a = permVertex σ (permVertex σ.symm a) := ((permEquiv σ).apply_symm_apply a).symm
      have hb : b = permVertex σ (permVertex σ.symm b) := ((permEquiv σ).apply_symm_apply b).symm
      rw [ha, hb]
      simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
        SimpleGraph.mem_edgeSet, permTree_adj]
      have hsym : ∀ x y : Vertex n,
          (s(permVertex σ x, permVertex σ y) : Sym2 (Vertex n)) =
            s(permVertex σ u, flip (permVertex σ u) (σ d)) ↔ s(x, y) = s(u, flip u d) := by
        intro x y
        rw [← permVertex_flip, Sym2.eq_iff, Sym2.eq_iff]
        have hinj : ∀ p q, permVertex σ p = permVertex σ q ↔ p = q :=
          fun _ _ => (permEquiv σ).injective.eq_iff
        simp only [hinj]
      have hsym' : ∀ x y : Vertex n,
          (s(permVertex σ x, permVertex σ y) : Sym2 (Vertex n)) =
            s(flip (permVertex σ u) (σ s), flip (flip (permVertex σ u) (σ d)) (σ s)) ↔
            s(x, y) = s(flip u s, flip (flip u d) s) := by
        intro x y
        rw [← permVertex_flip, ← permVertex_flip, ← permVertex_flip, Sym2.eq_iff, Sym2.eq_iff]
        have hinj : ∀ p q, permVertex σ p = permVertex σ q ↔ p = q :=
          fun _ _ => (permEquiv σ).injective.eq_iff
        simp only [hinj]
      rw [hsym, hsym']
      have hmem : s(permVertex σ.symm a, permVertex σ.symm b) ∈ T₂.1.edgeSet ↔
          s(permVertex σ.symm a, permVertex σ.symm b) ∈
            insert s(flip u s, flip (flip u d) s) (T₁.1.edgeSet \ {s(u, flip u d)}) := by
        rw [hset]
      simpa [SimpleGraph.mem_edgeSet] using hmem

theorem permTree_slideReachable {n : ℕ} (σ : Equiv.Perm (Fin n)) {T₁ T₂ : SpanningTree n}
    (h : SlideReachable T₁ T₂) : SlideReachable (permTree σ T₁) (permTree σ T₂) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (permTree_edgeSlide σ hstep)

theorem permTree_symm_self {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : SpanningTree n) :
    permTree σ.symm (permTree σ T) = T := by
  apply SpanningTree.ext
  ext u v
  have hu : u = permVertex σ.symm (permVertex σ u) := ((permEquiv σ).symm_apply_apply u).symm
  have hv : v = permVertex σ.symm (permVertex σ v) := ((permEquiv σ).symm_apply_apply v).symm
  conv_lhs => rw [hu, hv]
  rw [permTree_adj, permTree_adj]

theorem permTree_self_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : SpanningTree n) :
    permTree σ (permTree σ.symm T) = T := by
  simpa using permTree_symm_self σ.symm T

theorem edgeSlideGraphConnected_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) {S : Fin n → ℕ}
    (h : EdgeSlideGraphConnected S) : EdgeSlideGraphConnected (S ∘ σ.symm) := by
  intro T₁ T₂ h₁ h₂
  have hs₁ : signature (permTree σ.symm T₁) = S := by
    rw [permTree_signature_comp, h₁]; funext d; simp
  have hs₂ : signature (permTree σ.symm T₂) = S := by
    rw [permTree_signature_comp, h₂]; funext d; simp
  have hreach := permTree_slideReachable σ (h _ _ hs₁ hs₂)
  simpa [permTree_self_symm] using hreach

/-- Coordinate flip (XOR translation) by a mask `y : Vertex n`. -/
def xorEquiv {n : ℕ} (y : Vertex n) : Vertex n ≃ Vertex n where
  toFun := fun v => symmDiff v y
  invFun := fun v => symmDiff v y
  left_inv := fun v => by simp
  right_inv := fun v => by simp

theorem xor_flip {n : ℕ} (y v : Vertex n) (d : Fin n) :
    symmDiff (flip v d) y = flip (symmDiff v y) d := by
  simp only [flip]
  rw [symmDiff_assoc, symmDiff_comm {d} y, ← symmDiff_assoc]

/-- Action of XOR translation `v ↦ v ⊕ y` on a spanning tree of `Q_n`. -/
def xorTree {n : ℕ} (y : Vertex n) (T : SpanningTree n) : SpanningTree n :=
  ⟨T.1.map (xorEquiv y).toEmbedding, by
    refine ⟨?_, ?_⟩
    · intro u v huv
      obtain ⟨_, a, b, hab, rfl, rfl⟩ := huv
      obtain ⟨d, hd⟩ := T.2.1 hab
      exact ⟨d, by change flip (symmDiff a y) d = symmDiff b y; rw [← xor_flip, hd]⟩
    · exact isTree_of_iso (SimpleGraph.Iso.map (xorEquiv y) T.1) T.2.2⟩

theorem xorTree_adj {n : ℕ} (y : Vertex n) (T : SpanningTree n) (u v : Vertex n) :
    (xorTree y T).1.Adj (symmDiff u y) (symmDiff v y) ↔ T.1.Adj u v := by
  change (T.1.map (xorEquiv y).toEmbedding).Adj (xorEquiv y u) (xorEquiv y v) ↔ T.1.Adj u v
  exact SimpleGraph.map_adj_apply

theorem xorTree_adj_iff {n : ℕ} (y : Vertex n) (T : SpanningTree n) (u v : Vertex n) :
    (xorTree y T).1.Adj u v ↔ T.1.Adj (symmDiff u y) (symmDiff v y) := by
  have h := xorTree_adj y T (symmDiff u y) (symmDiff v y)
  simpa using h

theorem xorTree_signature {n : ℕ} (y : Vertex n) (T : SpanningTree n) :
    signature (xorTree y T) = signature T := by
  classical
  funext d
  change dirCount (xorTree y T).1 d = dirCount T.1 d
  rw [dirCount_eq_card_edgeSet_dir, dirCount_eq_card_edgeSet_dir,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]
  refine Finset.card_bij (fun e _ => Sym2.map (xorEquiv y) e) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    obtain ⟨heG, u, rfl⟩ := he
    refine ⟨?_, symmDiff u y, ?_⟩
    · change T.1.Adj (symmDiff u y) (symmDiff (flip u d) y)
      rwa [← xorTree_adj_iff]
    · simp [xorEquiv, xor_flip]
  · intro e₁ _ e₂ _ h
    have := congrArg (Sym2.map (xorEquiv y)) h
    simpa [Sym2.map_map, Function.comp_def, xorEquiv] using this
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨heG, u, rfl⟩ := he
    refine ⟨s(symmDiff u y, symmDiff (flip u d) y), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, symmDiff u y, ?_⟩
      · change (xorTree y T).1.Adj (symmDiff u y) (symmDiff (flip u d) y)
        rwa [xorTree_adj]
      · rw [xor_flip]
    · simp [xorEquiv]

theorem xorTree_edgeSlide {n : ℕ} (y : Vertex n) {T₁ T₂ : SpanningTree n}
    (h : EdgeSlide T₁ T₂) : EdgeSlide (xorTree y T₁) (xorTree y T₂) := by
  obtain ⟨u, d, s, hds, he, hset⟩ := h
  refine ⟨symmDiff u y, d, s, hds, ?_, ?_⟩
  · rw [← xor_flip]
    change (xorTree y T₁).1.Adj _ _
    rwa [xorTree_adj]
  · ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
        SimpleGraph.mem_edgeSet, xorTree_adj_iff]
      have hsym : ∀ w₁ w₂ : Vertex n,
          (s(a, b) : Sym2 (Vertex n)) = s(symmDiff w₁ y, symmDiff w₂ y) ↔
            s(symmDiff a y, symmDiff b y) = s(w₁, w₂) := by
        intro w₁ w₂
        rw [Sym2.eq_iff, Sym2.eq_iff]
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · left; exact ⟨by rw [← h1]; simp, by rw [← h2]; simp⟩
          · right; exact ⟨by rw [← h1]; simp, by rw [← h2]; simp⟩
      rw [← xor_flip, ← xor_flip, ← xor_flip, hsym, hsym]
      have hmem : s(symmDiff a y, symmDiff b y) ∈ T₂.1.edgeSet ↔
          s(symmDiff a y, symmDiff b y) ∈
            insert s(flip u s, flip (flip u d) s) (T₁.1.edgeSet \ {s(u, flip u d)}) := by
        rw [hset]
      simpa [SimpleGraph.mem_edgeSet] using hmem

theorem xorTree_slideReachable {n : ℕ} (y : Vertex n) {T₁ T₂ : SpanningTree n}
    (h : SlideReachable T₁ T₂) : SlideReachable (xorTree y T₁) (xorTree y T₂) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (xorTree_edgeSlide y hstep)

theorem xorTree_xorTree {n : ℕ} (y : Vertex n) (T : SpanningTree n) :
    xorTree y (xorTree y T) = T := by
  apply SpanningTree.ext
  ext u v
  rw [xorTree_adj_iff, xorTree_adj_iff]
  simp

/-! ### Cut characterization of legal single edge slides -/

/-- Deleting a single edge `e = s(u, v)` from a tree leaves every vertex reachable from
either `u` or `v`, and `u` is not reachable from `v`. -/
theorem deleteEdge_reachable_or {V : Type*} [DecidableEq V] {G : SimpleGraph V} (hT : G.IsTree)
    {u v : V} (huv : G.Adj u v) (w : V) :
    (G.deleteEdges {s(u, v)}).Reachable w u ∨ (G.deleteEdges {s(u, v)}).Reachable w v := by
  obtain ⟨q, hq, _⟩ := hT.existsUnique_path w u
  by_cases hmem : s(u, v) ∈ q.edges
  · have hv_mem : v ∈ q.support :=
      SimpleGraph.Walk.fst_mem_support_of_mem_edges q (by rwa [Sym2.eq_swap])
    let q₁ := q.takeUntil v hv_mem
    have hnot : s(u, v) ∉ q₁.edges := by
      intro hbad
      have hu_in : u ∈ q₁.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges q₁ hbad
      have hq_spec := SimpleGraph.Walk.take_spec q hv_mem
      have hne : v ≠ u := huv.ne.symm
      have hnodup : q.support.Nodup := hq.support_nodup
      rw [← hq_spec, SimpleGraph.Walk.support_append] at hnodup
      have hu_tail : u ∈ (q.dropUntil v hv_mem).support.tail := by
        cases hdrop : q.dropUntil v hv_mem with
        | nil => exact (hne rfl).elim
        | cons _ r => exact SimpleGraph.Walk.end_mem_support r
      exact List.disjoint_of_nodup_append hnodup hu_in hu_tail
    refine Or.inr ⟨q₁.transfer (G.deleteEdges {s(u, v)}) ?_⟩
    intro e he
    rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨q₁.edges_subset_edgeSet he, fun hEq => hnot (hEq ▸ he)⟩
  · refine Or.inl ⟨q.transfer (G.deleteEdges {s(u, v)}) ?_⟩
    intro e he
    rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨q.edges_subset_edgeSet he, fun hEq => hmem (hEq ▸ he)⟩

theorem deleteEdge_not_reachable {V : Type*} [DecidableEq V] {G : SimpleGraph V} (hT : G.IsTree)
    {u v : V} (huv : G.Adj u v) :
    ¬ (G.deleteEdges {s(u, v)}).Reachable u v := by
  intro ⟨p⟩
  let q := p.toPath
  have hq_edges : ∀ e ∈ q.1.edges, e ∈ G.edgeSet ∧ e ≠ s(u, v) := by
    intro e he
    have := q.1.edges_subset_edgeSet he
    simpa [SimpleGraph.edgeSet_deleteEdges] using this
  let qG : G.Walk u v := q.1.mapLe (SimpleGraph.deleteEdges_le _)
  have hqG_path : qG.IsPath := q.2.mapLe (SimpleGraph.deleteEdges_le _)
  have hsingle : (SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil).IsPath := by
    simp [huv.ne]
  have hEq : qG = SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil :=
    (hT.existsUnique_path u v).unique hqG_path hsingle
  have hedges : qG.edges = [s(u, v)] := congrArg SimpleGraph.Walk.edges hEq
  have hmem : s(u, v) ∈ q.1.edges := by
    have : s(u, v) ∈ qG.edges := by rw [hedges]; simp
    simpa [qG] using this
  exact (hq_edges s(u, v) hmem).2 rfl

/-- Replacing an edge `e = s(u, v)` of a spanning tree `T` by a hypercube edge `e' = s(a, b)`
gives a spanning tree if `a` and `b` lie in different components of `T \ {e}`. -/
theorem tree_replace_edge_of_cut {n : ℕ} (T : SpanningTree n)
    {u v a b : Vertex n} (huv : T.1.Adj u v) (hab : (hypercube n).Adj a b)
    (hcut : ¬ (T.1.deleteEdges {s(u, v)}).Reachable a b) :
    ∃ T' : SpanningTree n, T'.1.edgeSet = insert s(a, b) (T.1.edgeSet \ {s(u, v)}) := by
  classical
  let H := T.1.deleteEdges {s(u, v)}
  have hne : a ≠ b := hab.ne
  have hnot_H : ¬ H.Adj a b := fun hadj => hcut hadj.reachable
  have hnot_T : s(a, b) ∉ T.1.edgeSet \ {s(u, v)} := by
    intro hm
    exact hnot_H (by simpa [H, SimpleGraph.deleteEdges_adj] using hm)
  let G' : SimpleGraph (Vertex n) := H ⊔ SimpleGraph.fromEdgeSet {s(a, b)}
  have hedge : G'.edgeSet = insert s(a, b) (T.1.edgeSet \ {s(u, v)}) := by
    ext e
    simp only [G', H, SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_deleteEdges,
      SimpleGraph.edgeSet_fromEdgeSet, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
      Set.mem_insert_iff]
    constructor
    · rintro (h | ⟨rfl, _⟩)
      · exact Or.inr h
      · exact Or.inl rfl
    · rintro (rfl | h)
      · exact Or.inr ⟨rfl, by simp [hne]⟩
      · exact Or.inl h
  have hle : G' ≤ hypercube n := by
    intro x y hxy
    have hmem : s(x, y) ∈ G'.edgeSet := hxy
    rw [hedge] at hmem
    rcases hmem with hEq | ⟨hT, _⟩
    · rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab
      · exact hab.symm
    · exact T.2.1 hT
  have hH_le : H ≤ G' := le_sup_left
  have hab_G' : G'.Adj a b := by
    change s(a, b) ∈ G'.edgeSet
    rw [hedge]; exact Set.mem_insert _ _
  have huv_G' : G'.Reachable u v := by
    rcases deleteEdge_reachable_or T.2.2 huv a with ha | ha <;>
    rcases deleteEdge_reachable_or T.2.2 huv b with hb | hb
    · exact (hcut (ha.trans hb.symm)).elim
    · exact (ha.symm.mono hH_le).trans (hab_G'.reachable.trans (hb.mono hH_le))
    · exact (hb.symm.mono hH_le).trans (hab_G'.symm.reachable.trans (ha.mono hH_le))
    · exact (hcut (ha.trans hb.symm)).elim
  have hconn : G'.Connected := by
    refine (SimpleGraph.connected_iff_exists_forall_reachable G').mpr ⟨u, fun w => ?_⟩
    rcases deleteEdge_reachable_or T.2.2 huv w with hw | hw
    · exact (hw.mono hH_le).symm
    · exact huv_G'.trans (hw.mono hH_le).symm
  have hcard : Nat.card G'.edgeSet + 1 = Nat.card (Vertex n) := by
    have hTcard := T.card_edgeSet
    rw [card_vertex]
    have hdiff := card_sdiff_singleton_add_one T.1.edgeSet (show s(u, v) ∈ T.1.edgeSet from huv)
    have hins : Nat.card G'.edgeSet = Nat.card (T.1.edgeSet \ {s(u, v)} : Set _) + 1 := by
      rw [hedge]
      exact card_insert_of_notMem_set (T.1.edgeSet \ {s(u, v)}) hnot_T
    have hpos : 0 < 2 ^ n := by positivity
    omega
  exact ⟨⟨G', hle, SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩⟩, hedge⟩

/-- Fundamental criterion for a legal single edge slide: an edge `{u, flip u d}` of `T` can slide
in direction `s ≠ d` if and only if the two translated endpoints lie in different components
of `T \ {e}`. -/
theorem edgeSlide_of_cut {n : ℕ} (T : SpanningTree n) {u : Vertex n} {d s : Fin n}
    (hds : d ≠ s) (he : T.1.Adj u (flip u d))
    (hcut : ¬ (T.1.deleteEdges {s(u, flip u d)}).Reachable (flip u s) (flip (flip u d) s)) :
    ∃ T' : SpanningTree n, EdgeSlide T T' ∧
      T'.1.edgeSet = insert s(flip u s, flip (flip u d) s) (T.1.edgeSet \ {s(u, flip u d)}) := by
  have hab : (hypercube n).Adj (flip u s) (flip (flip u d) s) := by
    rw [flip_comm u d s]; exact hypercube_adj_flip (flip u s) d
  obtain ⟨T', hset⟩ := tree_replace_edge_of_cut T he hab hcut
  exact ⟨T', ⟨u, d, s, hds, he, hset⟩, hset⟩

end AlFranSimpsonTuffley
