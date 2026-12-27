module

public import WoodallStrictQuarter.Defs
public import Mathlib.Logic.Relation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.Nodup

@[expose] public section

namespace WoodallStrictQuarter

namespace Digraph

variable {V E : Type*}

/-! ### Undirected adjacency and weak reachability -/

/-- Two vertices are adjacent in an arc subset `H` (ignoring arc direction). -/
def AdjIn (D : Digraph V E) (H : Finset E) (u v : V) : Prop :=
  ∃ e ∈ H, (D.tail e = u ∧ D.head e = v) ∨ (D.tail e = v ∧ D.head e = u)

lemma adjIn_symm {D : Digraph V E} {H : Finset E} {u v : V}
    (h : D.AdjIn H u v) : D.AdjIn H v u := by
  rcases h with ⟨e, he, h1 | h2⟩
  · exact ⟨e, he, Or.inr h1⟩
  · exact ⟨e, he, Or.inl h2⟩

lemma adjIn_mono {D : Digraph V E} {H₁ H₂ : Finset E} (hsub : H₁ ⊆ H₂) {u v : V}
    (h : D.AdjIn H₁ u v) : D.AdjIn H₂ u v := by
  rcases h with ⟨e, he, h1⟩
  exact ⟨e, hsub he, h1⟩

/-- Weak reachability in an arc subset `H`. -/
def WeakReach (D : Digraph V E) (H : Finset E) (u v : V) : Prop :=
  Relation.ReflTransGen (D.AdjIn H) u v

lemma weakReach_refl (D : Digraph V E) (H : Finset E) (v : V) : D.WeakReach H v v :=
  Relation.ReflTransGen.refl

lemma weakReach_trans {D : Digraph V E} {H : Finset E} {u v w : V}
    (h1 : D.WeakReach H u v) (h2 : D.WeakReach H v w) : D.WeakReach H u w :=
  Relation.ReflTransGen.trans h1 h2

lemma weakReach_symm {D : Digraph V E} {H : Finset E} {u v : V}
    (h : D.WeakReach H u v) : D.WeakReach H v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (adjIn_symm hstep) ih

lemma weakReach_mono {D : Digraph V E} {H₁ H₂ : Finset E} (hsub : H₁ ⊆ H₂) {u v : V}
    (h : D.WeakReach H₁ u v) : D.WeakReach H₂ u v := by
  induction h with
  | refl => exact weakReach_refl D H₂ u
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (adjIn_mono hsub hstep)

lemma weakReach_of_mem {D : Digraph V E} {H : Finset E} {e : E} (he : e ∈ H) :
    D.WeakReach H (D.tail e) (D.head e) :=
  Relation.ReflTransGen.single ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩

/-- Weak connectivity using arc subset `H`. -/
def IsWeaklyConnected (D : Digraph V E) (H : Finset E) : Prop :=
  ∀ u v : V, D.WeakReach H u v

/-- `D` is weakly connected (using all arcs). -/
def IsWeaklyConnectedGraph [Fintype E] (D : Digraph V E) : Prop :=
  D.IsWeaklyConnected Finset.univ

section FiniteConnectivity

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [Fintype V] in
lemma exists_cut_arc_of_weakReach {D : Digraph V E} {H : Finset E} {S : Finset V} {u v : V}
    (h : D.WeakReach H u v) (hu : u ∈ S) (hv : v ∉ S) :
    (D.cut S ∩ H).Nonempty := by
  induction h with
  | refl => exact absurd hu hv
  | @tail b c _ hbc ih =>
    by_cases hb : b ∈ S
    · rcases hbc with ⟨e, he, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩
      · refine ⟨e, Finset.mem_inter.mpr ⟨?_, he⟩⟩
        rw [mem_cut]
        exact Or.inl ⟨ht ▸ hb, hh ▸ hv⟩
      · refine ⟨e, Finset.mem_inter.mpr ⟨?_, he⟩⟩
        rw [mem_cut]
        exact Or.inr ⟨ht ▸ hv, hh ▸ hb⟩
    · exact ih hb

lemma isWeaklyConnected_iff_cut_inter_nonempty (D : Digraph V E) (H : Finset E) :
    D.IsWeaklyConnected H ↔ ∀ S : Finset V, IsShore S → (D.cut S ∩ H).Nonempty := by
  constructor
  · intro hconn S hS
    rw [isShore_iff] at hS
    rcases hS with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    exact D.exists_cut_arc_of_weakReach (hconn u v) hu (Finset.mem_compl.mp hv)
  · intro hcut u v
    classical
    let R : Finset V := Finset.univ.filter (fun w => D.WeakReach H u w)
    have huR : u ∈ R := by simp [R, weakReach_refl]
    by_contra hnuv
    have hvR : v ∉ R := by simp [R, hnuv]
    have hShore : IsShore R := by
      rw [isShore_iff]
      exact ⟨⟨u, huR⟩, ⟨v, Finset.mem_compl.mpr hvR⟩⟩
    rcases hcut R hShore with ⟨e, he⟩
    rw [Finset.mem_inter, mem_cut] at he
    rcases he with ⟨⟨ht, hh⟩ | ⟨ht, hh⟩, heH⟩
    · have h1 : D.WeakReach H u (D.tail e) := (Finset.mem_filter.mp ht).2
      have h2 : D.WeakReach H u (D.head e) := weakReach_trans h1 (weakReach_of_mem heH)
      exact hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    · have h1 : D.WeakReach H u (D.head e) := (Finset.mem_filter.mp hh).2
      have h2 : D.WeakReach H u (D.tail e) :=
        weakReach_trans h1 (weakReach_symm (weakReach_of_mem heH))
      exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)

lemma isWeaklyConnectedGraph_iff_edgeConnected_one (D : Digraph V E) :
    D.IsWeaklyConnectedGraph ↔ D.IsEdgeConnected 1 := by
  unfold IsWeaklyConnectedGraph IsEdgeConnected
  rw [isWeaklyConnected_iff_cut_inter_nonempty]
  constructor
  · intro h S hS
    have hne := h S hS
    rw [Finset.inter_univ] at hne
    exact Finset.card_pos.mpr hne
  · intro h S hS
    rw [Finset.inter_univ]
    exact Finset.card_pos.mp (h S hS)

lemma isWeaklyConnected_of_edgeConnected {D : Digraph V E} {d : ℕ} (hd : 1 ≤ d)
    (hec : D.IsEdgeConnected d) : D.IsWeaklyConnectedGraph :=
  (D.isWeaklyConnectedGraph_iff_edgeConnected_one).mpr (isEdgeConnected_mono hd hec)

/-- Connected component of `v` in `(V, H)`. -/
noncomputable def compOf (D : Digraph V E) (H : Finset E) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun w => D.WeakReach H v w)

/-- The set of connected components of `(V, H)`. -/
noncomputable def comps (D : Digraph V E) (H : Finset E) : Finset (Finset V) :=
  Finset.univ.image (D.compOf H)

/-- Number of connected components of `(V, H)`. -/
noncomputable def numComps (D : Digraph V E) (H : Finset E) : ℕ :=
  (D.comps H).card

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
lemma mem_compOf_iff {D : Digraph V E} {H : Finset E} {u v : V} :
    v ∈ D.compOf H u ↔ D.WeakReach H u v := by
  classical
  simp [compOf]

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
lemma self_mem_compOf (D : Digraph V E) (H : Finset E) (v : V) :
    v ∈ D.compOf H v :=
  mem_compOf_iff.mpr (weakReach_refl D H v)

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
lemma compOf_nonempty (D : Digraph V E) (H : Finset E) (v : V) :
    (D.compOf H v).Nonempty :=
  ⟨v, D.self_mem_compOf H v⟩

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
lemma compOf_eq_iff {D : Digraph V E} {H : Finset E} {u v : V} :
    D.compOf H u = D.compOf H v ↔ D.WeakReach H u v := by
  constructor
  · intro h
    have : v ∈ D.compOf H u := h ▸ D.self_mem_compOf H v
    exact mem_compOf_iff.mp this
  · intro h
    ext w
    rw [mem_compOf_iff, mem_compOf_iff]
    exact ⟨fun hw => weakReach_trans (weakReach_symm h) hw, fun hw => weakReach_trans h hw⟩

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
lemma compOf_disjoint_of_not_reach {D : Digraph V E} {H : Finset E} {u v : V}
    (h : ¬ D.WeakReach H u v) : Disjoint (D.compOf H u) (D.compOf H v) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  exact h (weakReach_trans (mem_compOf_iff.mp hwu) (weakReach_symm (mem_compOf_iff.mp hwv)))

omit [Fintype E] [DecidableEq E] in
lemma comps_pairwiseDisjoint (D : Digraph V E) (H : Finset E) :
    Set.PairwiseDisjoint (D.comps H : Set (Finset V)) id := by
  intro C₁ hC₁ C₂ hC₂ hne
  rcases Finset.mem_image.mp hC₁ with ⟨u, _, rfl⟩
  rcases Finset.mem_image.mp hC₂ with ⟨v, _, rfl⟩
  apply compOf_disjoint_of_not_reach
  intro hr
  exact hne (compOf_eq_iff.mpr hr)

omit [Fintype E] [DecidableEq E] in
lemma comps_biUnion_eq_univ (D : Digraph V E) (H : Finset E) :
    (D.comps H).biUnion id = Finset.univ := by
  ext v
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨D.compOf H v, Finset.mem_image_of_mem _ (Finset.mem_univ v), D.self_mem_compOf H v⟩

omit [Fintype E] [DecidableEq E] in
lemma sum_card_comps (D : Digraph V E) (H : Finset E) :
    ∑ C ∈ D.comps H, C.card = Fintype.card V := by
  have h := Finset.card_biUnion (D.comps_pairwiseDisjoint H)
  rw [D.comps_biUnion_eq_univ, Finset.card_univ] at h
  simpa using h.symm

lemma cut_inter_empty_of_mem_comps {D : Digraph V E} {H : Finset E} {C : Finset V}
    (hC : C ∈ D.comps H) : D.cut C ∩ H = ∅ := by
  rcases Finset.mem_image.mp hC with ⟨u, _, rfl⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  rw [Finset.mem_inter, mem_cut] at he
  rcases he with ⟨⟨ht, hh⟩ | ⟨ht, hh⟩, heH⟩
  · exact hh (mem_compOf_iff.mpr (weakReach_trans (mem_compOf_iff.mp ht) (weakReach_of_mem heH)))
  · exact ht (mem_compOf_iff.mpr (weakReach_trans (mem_compOf_iff.mp hh)
      (weakReach_symm (weakReach_of_mem heH))))

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
lemma compOf_empty (D : Digraph V E) (v : V) : D.compOf ∅ v = {v} := by
  ext w
  rw [mem_compOf_iff, Finset.mem_singleton]
  constructor
  · intro h
    cases h with
    | refl => rfl
    | tail _ hstep =>
      rcases hstep with ⟨e, he, _⟩
      exact absurd he (Finset.notMem_empty e)
  · rintro rfl
    exact weakReach_refl D ∅ w

omit [Fintype E] [DecidableEq E] in
lemma numComps_empty (D : Digraph V E) : D.numComps ∅ = Fintype.card V := by
  unfold numComps comps
  have hEq : Finset.univ.image (D.compOf ∅) = Finset.univ.image (fun v : V => ({v} : Finset V)) := by
    apply Finset.image_congr
    intro v _
    exact D.compOf_empty v
  rw [hEq, Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]

omit [Fintype E] [DecidableEq E] in
lemma numComps_pos [Nonempty V] (D : Digraph V E) (H : Finset E) : 0 < D.numComps H := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact Finset.card_pos.mpr ⟨D.compOf H v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩

omit [Fintype E] [DecidableEq E] in
lemma isWeaklyConnected_iff_numComps_eq_one [Nonempty V] (D : Digraph V E) (H : Finset E) :
    D.IsWeaklyConnected H ↔ D.numComps H = 1 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  constructor
  · intro hconn
    have hEq : D.comps H = {D.compOf H v₀} := by
      ext C
      simp only [comps, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨u, rfl⟩
        exact compOf_eq_iff.mpr (hconn u v₀)
      · rintro rfl
        exact ⟨v₀, rfl⟩
    simp [numComps, hEq]
  · intro h1 u v
    have hcard : (D.comps H).card = 1 := h1
    rcases Finset.card_eq_one.mp hcard with ⟨C, hC⟩
    have hu : D.compOf H u = C := by
      have : D.compOf H u ∈ D.comps H := Finset.mem_image_of_mem _ (Finset.mem_univ u)
      rw [hC, Finset.mem_singleton] at this
      exact this
    have hv : D.compOf H v = C := by
      have : D.compOf H v ∈ D.comps H := Finset.mem_image_of_mem _ (Finset.mem_univ v)
      rw [hC, Finset.mem_singleton] at this
      exact this
    exact compOf_eq_iff.mp (hu.trans hv.symm)

/-! ### Merging components upon inserting an arc -/

omit [Fintype V] [DecidableEq V] [Fintype E] in
lemma weakReach_insert_of_reach {D : Digraph V E} {H : Finset E} {e : E}
    (hr : D.WeakReach H (D.tail e) (D.head e)) (u v : V) :
    D.WeakReach (insert e H) u v ↔ D.WeakReach H u v := by
  constructor
  · intro h
    induction h with
    | refl => exact weakReach_refl D H u
    | tail _ hstep ih =>
      rcases hstep with ⟨a, ha, hdir⟩
      rcases Finset.mem_insert.mp ha with rfl | haH
      · rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact weakReach_trans ih hr
        · exact weakReach_trans ih (weakReach_symm hr)
      · exact weakReach_trans ih (Relation.ReflTransGen.single ⟨a, haH, hdir⟩)
  · exact weakReach_mono (Finset.subset_insert e H)

omit [Fintype E] in
lemma numComps_insert_of_reach {D : Digraph V E} {H : Finset E} {e : E}
    (hr : D.WeakReach H (D.tail e) (D.head e)) :
    D.numComps (insert e H) = D.numComps H := by
  have hcomp : D.compOf (insert e H) = D.compOf H := by
    funext u
    ext w
    rw [mem_compOf_iff, mem_compOf_iff, weakReach_insert_of_reach hr]
  simp [numComps, comps, hcomp]

omit [Fintype V] [DecidableEq V] [Fintype E] in
lemma weakReach_insert_iff {D : Digraph V E} {H : Finset E} {e : E} (u v : V) :
    D.WeakReach (insert e H) u v ↔
      D.WeakReach H u v ∨
      (D.WeakReach H u (D.tail e) ∧ D.WeakReach H (D.head e) v) ∨
      (D.WeakReach H u (D.head e) ∧ D.WeakReach H (D.tail e) v) := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl (weakReach_refl D H u)
    | @tail b c _ hbc ih =>
      rcases hbc with ⟨a, ha, hdir⟩
      rcases Finset.mem_insert.mp ha with rfl | haH
      · rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inl ⟨h1, weakReach_refl D H _⟩)
          · exact Or.inr (Or.inl ⟨h1, weakReach_refl D H _⟩)
          · exact Or.inl h1
        · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inr ⟨h1, weakReach_refl D H _⟩)
          · exact Or.inl h1
          · exact Or.inr (Or.inr ⟨h1, weakReach_refl D H _⟩)
      · have hstep : D.WeakReach H b c := Relation.ReflTransGen.single ⟨a, haH, hdir⟩
        rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (weakReach_trans h1 hstep)
        · exact Or.inr (Or.inl ⟨h1, weakReach_trans h2 hstep⟩)
        · exact Or.inr (Or.inr ⟨h1, weakReach_trans h2 hstep⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact weakReach_mono (Finset.subset_insert e H) h
    · exact weakReach_trans (weakReach_mono (Finset.subset_insert e H) h1)
        (weakReach_trans (weakReach_of_mem (Finset.mem_insert_self e H))
          (weakReach_mono (Finset.subset_insert e H) h2))
    · exact weakReach_trans (weakReach_mono (Finset.subset_insert e H) h1)
        (weakReach_trans (weakReach_symm (weakReach_of_mem (Finset.mem_insert_self e H)))
          (weakReach_mono (Finset.subset_insert e H) h2))

omit [Fintype E] in
lemma numComps_insert_of_not_reach {D : Digraph V E} {H : Finset E} {e : E}
    (hnr : ¬ D.WeakReach H (D.tail e) (D.head e)) :
    D.numComps (insert e H) + 1 = D.numComps H := by
  let A := D.compOf H (D.tail e)
  let B := D.compOf H (D.head e)
  have hAB : A ≠ B := fun h => hnr (compOf_eq_iff.mp h)
  have hA_mem : A ∈ D.comps H := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hB_mem : B ∈ D.comps H := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hcomp_eq : ∀ u : V, D.compOf (insert e H) u =
      if u ∈ A ∨ u ∈ B then A ∪ B else D.compOf H u := by
    intro u
    ext w
    rw [mem_compOf_iff, weakReach_insert_iff]
    by_cases huA : u ∈ A
    · have hu_t : D.WeakReach H u (D.tail e) := weakReach_symm (mem_compOf_iff.mp huA)
      simp only [huA, true_or, ↓reduceIte, Finset.mem_union, A, B, mem_compOf_iff]
      constructor
      · rintro (h | ⟨_, h2⟩ | ⟨h1, _⟩)
        · exact Or.inl (weakReach_trans (weakReach_symm hu_t) h)
        · exact Or.inr h2
        · exact absurd (weakReach_trans (weakReach_symm hu_t) h1) hnr
      · rintro (h | h)
        · exact Or.inl (weakReach_trans hu_t h)
        · exact Or.inr (Or.inl ⟨hu_t, h⟩)
    · by_cases huB : u ∈ B
      · have hu_h : D.WeakReach H u (D.head e) := weakReach_symm (mem_compOf_iff.mp huB)
        simp only [huB, or_true, ↓reduceIte, Finset.mem_union, A, B, mem_compOf_iff]
        constructor
        · rintro (h | ⟨h1, _⟩ | ⟨_, h2⟩)
          · exact Or.inr (weakReach_trans (weakReach_symm hu_h) h)
          · exact absurd (weakReach_symm (weakReach_trans (weakReach_symm hu_h) h1)) hnr
          · exact Or.inl h2
        · rintro (h | h)
          · exact Or.inr (Or.inr ⟨hu_h, h⟩)
          · exact Or.inl (weakReach_trans hu_h h)
      · simp only [huA, huB, or_self, ↓reduceIte, mem_compOf_iff]
        constructor
        · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
          · exact h
          · exact absurd (mem_compOf_iff.mpr (weakReach_symm h1)) huA
          · exact absurd (mem_compOf_iff.mpr (weakReach_symm h1)) huB
        · exact Or.inl
  have hcomps_eq : D.comps (insert e H) = insert (A ∪ B) (((D.comps H).erase A).erase B) := by
    ext C
    simp only [comps, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase]
    constructor
    · rintro ⟨u, rfl⟩
      rw [hcomp_eq u]
      split_ifs with hu
      · exact Or.inl rfl
      · push Not at hu
        refine Or.inr ⟨?_, ?_, u, rfl⟩
        · intro hB'
          exact hu.2 (hB' ▸ D.self_mem_compOf H u)
        · intro hA'
          exact hu.1 (hA' ▸ D.self_mem_compOf H u)
    · rintro (rfl | ⟨hCB, hCA, u, rfl⟩)
      · refine ⟨D.tail e, ?_⟩
        rw [hcomp_eq (D.tail e)]
        have htA : D.tail e ∈ A := D.self_mem_compOf H (D.tail e)
        simp [htA]
      · refine ⟨u, ?_⟩
        rw [hcomp_eq u]
        have huA : u ∉ A := fun h => hCA (compOf_eq_iff.mpr (weakReach_symm (mem_compOf_iff.mp h)))
        have huB : u ∉ B := fun h => hCB (compOf_eq_iff.mpr (weakReach_symm (mem_compOf_iff.mp h)))
        simp [huA, huB]
  have hnotmem : A ∪ B ∉ ((D.comps H).erase A).erase B := by
    intro h
    simp only [Finset.mem_erase, comps, Finset.mem_image, Finset.mem_univ, true_and] at h
    rcases h with ⟨_, hneA, u, hu⟩
    have ht : D.tail e ∈ D.compOf H u := hu ▸ Finset.mem_union_left B (D.self_mem_compOf H (D.tail e))
    have hEq : D.compOf H u = A := compOf_eq_iff.mpr (mem_compOf_iff.mp ht)
    exact hneA (hu.symm.trans hEq)
  have hB_in_eraseA : B ∈ (D.comps H).erase A := Finset.mem_erase.mpr ⟨hAB.symm, hB_mem⟩
  unfold numComps
  rw [hcomps_eq, Finset.card_insert_of_notMem hnotmem,
      Finset.card_erase_of_mem hB_in_eraseA, Finset.card_erase_of_mem hA_mem]
  have hcard_ge : 2 ≤ (D.comps H).card := by
    have hsub : ({A, B} : Finset (Finset V)) ⊆ D.comps H := by
      intro X hX
      rcases Finset.mem_insert.mp hX with rfl | hX'
      · exact hA_mem
      · rw [Finset.mem_singleton.mp hX']; exact hB_mem
    have h2 : ({A, B} : Finset (Finset V)).card = 2 := Finset.card_pair hAB
    exact h2 ▸ Finset.card_le_card hsub
  omega

omit [Fintype E] in
lemma numComps_le_insert_add_one (D : Digraph V E) (H : Finset E) (e : E) :
    D.numComps H ≤ D.numComps (insert e H) + 1 := by
  by_cases hr : D.WeakReach H (D.tail e) (D.head e)
  · rw [numComps_insert_of_reach hr]; omega
  · rw [numComps_insert_of_not_reach hr]

omit [Fintype E] in
lemma numComps_insert_le (D : Digraph V E) (H : Finset E) (e : E) :
    D.numComps (insert e H) ≤ D.numComps H := by
  by_cases hr : D.WeakReach H (D.tail e) (D.head e)
  · rw [numComps_insert_of_reach hr]
  · have := numComps_insert_of_not_reach hr; omega

omit [Fintype E] in
lemma numComps_antitone {D : Digraph V E} {H₁ H₂ : Finset E} (hsub : H₁ ⊆ H₂) :
    D.numComps H₂ ≤ D.numComps H₁ := by
  have hEq : H₁ ∪ (H₂ \ H₁) = H₂ := Finset.union_sdiff_of_subset hsub
  rw [← hEq]
  induction (H₂ \ H₁) using Finset.induction with
  | empty => simp
  | @insert e S _ ih =>
    rw [Finset.union_insert]
    exact le_trans (D.numComps_insert_le _ e) ih

omit [Fintype E] in
lemma numComps_le_add_sdiff {D : Digraph V E} {H₁ H₂ : Finset E} (hsub : H₁ ⊆ H₂) :
    D.numComps H₁ ≤ D.numComps H₂ + (H₂ \ H₁).card := by
  have haux : ∀ T : Finset E, D.numComps H₁ ≤ D.numComps (H₁ ∪ T) + T.card := by
    intro T
    induction T using Finset.induction with
    | empty => simp
    | @insert e S heS ih =>
      rw [Finset.union_insert, Finset.card_insert_of_notMem heS]
      have hstep := D.numComps_le_insert_add_one (H₁ ∪ S) e
      omega
  simpa [Finset.union_sdiff_of_subset hsub] using haux (H₂ \ H₁)

omit [Fintype E] in
lemma card_le_numComps_add_card (D : Digraph V E) (H : Finset E) :
    Fintype.card V ≤ D.numComps H + H.card := by
  have h := D.numComps_le_add_sdiff (Finset.empty_subset H)
  rw [numComps_empty, Finset.sdiff_empty] at h
  exact h

omit [Fintype E] in
/-- Every arc set `H` contains a spanning forest `F ⊆ H` with the same reachability and
`F.card + numComps F = |V|`. -/
lemma exists_spanning_forest_subset (D : Digraph V E) (H : Finset E) :
    ∃ F ⊆ H, (∀ u v, D.WeakReach F u v ↔ D.WeakReach H u v) ∧
      F.card + D.numComps F = Fintype.card V := by
  induction H using Finset.induction with
  | empty =>
    refine ⟨∅, Finset.Subset.refl _, fun _ _ => Iff.rfl, ?_⟩
    simp [numComps_empty]
  | @insert e S heS ih =>
    rcases ih with ⟨F, hFS, hreach, hcard⟩
    by_cases hr : D.WeakReach F (D.tail e) (D.head e)
    · refine ⟨F, Finset.Subset.trans hFS (Finset.subset_insert e S), ?_, hcard⟩
      intro u v
      have hrS : D.WeakReach S (D.tail e) (D.head e) := (hreach _ _).mp hr
      rw [weakReach_insert_of_reach hrS]
      exact hreach u v
    · refine ⟨insert e F, Finset.insert_subset_insert e hFS, ?_, ?_⟩
      · intro u v
        rw [weakReach_insert_iff, weakReach_insert_iff]
        simp only [hreach]
      · have heF : e ∉ F := fun h => heS (hFS h)
        rw [Finset.card_insert_of_notMem heF]
        have hdrop := numComps_insert_of_not_reach hr
        omega

/-! ### Spanning trees -/

/-- A spanning tree of `D` is a weakly connected arc set of size `|V| - 1`. -/
def IsSpanningTree (D : Digraph V E) (T : Finset E) : Prop :=
  D.IsWeaklyConnected T ∧ T.card + 1 = Fintype.card V

omit [Fintype E] in
lemma exists_spanningTree_of_weaklyConnected [Nonempty V] {D : Digraph V E} {H : Finset E}
    (hconn : D.IsWeaklyConnected H) : ∃ T ⊆ H, D.IsSpanningTree T := by
  rcases D.exists_spanning_forest_subset H with ⟨F, hFH, hreach, hcard⟩
  have hFconn : D.IsWeaklyConnected F := fun u v => (hreach u v).mpr (hconn u v)
  have h1 : D.numComps F = 1 := (D.isWeaklyConnected_iff_numComps_eq_one F).mp hFconn
  exact ⟨F, hFH, hFconn, by omega⟩

omit [Fintype E] in
lemma IsSpanningTree.not_reach_erase [Nonempty V] {D : Digraph V E} {T : Finset E}
    (hT : D.IsSpanningTree T) {e : E} (he : e ∈ T) :
    ¬ D.WeakReach (T.erase e) (D.tail e) (D.head e) := by
  intro hr
  have h1 := numComps_insert_of_reach hr
  rw [Finset.insert_erase he] at h1
  have hconn : D.numComps T = 1 := (D.isWeaklyConnected_iff_numComps_eq_one T).mp hT.1
  have hle := D.card_le_numComps_add_card (T.erase e)
  have hcard : (T.erase e).card + 1 = T.card := Finset.card_erase_add_one he
  have hTcard := hT.2
  omega

omit [Fintype E] in
lemma IsSpanningTree.loopless [Nonempty V] {D : Digraph V E} {T : Finset E}
    (hT : D.IsSpanningTree T) {e : E} (he : e ∈ T) : D.tail e ≠ D.head e := by
  intro hEq
  exact hT.not_reach_erase he (hEq ▸ weakReach_refl D (T.erase e) (D.tail e))

lemma IsSpanningTree.cut_inter_nonempty {D : Digraph V E} {T : Finset E}
    (hT : D.IsSpanningTree T) {S : Finset V} (hS : IsShore S) :
    (D.cut S ∩ T).Nonempty :=
  (D.isWeaklyConnected_iff_cut_inter_nonempty T).mp hT.1 S hS

/-- Incident arcs of `v` in `H` (for loopless `H`). -/
def incArcsIn (D : Digraph V E) (H : Finset E) (v : V) : Finset E :=
  H.filter (fun e => D.tail e = v ∨ D.head e = v)

omit [Fintype E] in
lemma sum_card_incArcsIn_of_loopless {D : Digraph V E} {H : Finset E}
    (hL : ∀ e ∈ H, D.tail e ≠ D.head e) :
    ∑ v : V, (D.incArcsIn H v).card = 2 * H.card := by
  have h1 : ∀ v : V, (D.incArcsIn H v).card =
      (H.filter (fun e => D.tail e = v)).card + (H.filter (fun e => D.head e = v)).card := by
    intro v
    have hdisj : Disjoint (H.filter (fun e => D.tail e = v))
        (H.filter (fun e => D.head e = v)) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hL e h1.1 (h1.2.trans h2.2.symm)
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext e
    simp [incArcsIn, and_or_left]
  simp_rw [h1, Finset.sum_add_distrib]
  have htail : ∑ v : V, (H.filter (fun e => D.tail e = v)).card = H.card := by
    exact (Finset.sum_card_fiberwise_eq_card_filter (s := H) (t := Finset.univ) (g := D.tail)).trans
      (by simp)
  have hhead : ∑ v : V, (H.filter (fun e => D.head e = v)).card = H.card := by
    exact (Finset.sum_card_fiberwise_eq_card_filter (s := H) (t := Finset.univ) (g := D.head)).trans
      (by simp)
  omega

/-- Every spanning tree on `|V| ≥ 2` vertices has a leaf distinct from any prescribed root `r`. -/
lemma IsSpanningTree.exists_leaf_ne {D : Digraph V E} {T : Finset E}
    (hT : D.IsSpanningTree T) (hV : 2 ≤ Fintype.card V) (r : V) :
    ∃ u : V, u ≠ r ∧ (D.incArcsIn T u).card = 1 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hdeg_pos : ∀ v : V, 1 ≤ (D.incArcsIn T v).card := by
    intro v
    have hShore : IsShore ({v} : Finset V) := by
      refine ⟨Finset.singleton_nonempty v, ?_⟩
      intro hEq
      have := congrArg Finset.card hEq
      simp at this
      omega
    rcases hT.cut_inter_nonempty hShore with ⟨e, he⟩
    rw [Finset.mem_inter, mem_cut] at he
    refine Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he.2, ?_⟩⟩
    rcases he.1 with ⟨ht, _⟩ | ⟨_, hh⟩
    · exact Or.inl (Finset.mem_singleton.mp ht)
    · exact Or.inr (Finset.mem_singleton.mp hh)
  by_contra hno
  push Not at hno
  have hdeg_ge2 : ∀ v : V, v ≠ r → 2 ≤ (D.incArcsIn T v).card := by
    intro v hv
    have h1 := hdeg_pos v
    have hne := hno v hv
    omega
  have hsum_lo : 2 * Fintype.card V - 1 ≤ ∑ v : V, (D.incArcsIn T v).card := by
    have hsplit : ∑ v : V, (D.incArcsIn T v).card =
        (D.incArcsIn T r).card + ∑ v ∈ Finset.univ.erase r, (D.incArcsIn T v).card :=
      (Finset.add_sum_erase Finset.univ (fun v => (D.incArcsIn T v).card) (Finset.mem_univ r)).symm
    rw [hsplit]
    have hrest : ∑ v ∈ Finset.univ.erase r, 2 ≤
        ∑ v ∈ Finset.univ.erase r, (D.incArcsIn T v).card :=
      Finset.sum_le_sum (fun v hv => hdeg_ge2 v (Finset.ne_of_mem_erase hv))
    have hcard_erase : (Finset.univ.erase r).card = Fintype.card V - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
    rw [Finset.sum_const, smul_eq_mul, hcard_erase] at hrest
    have hr1 := hdeg_pos r
    omega
  have hsum_eq : ∑ v : V, (D.incArcsIn T v).card = 2 * T.card :=
    D.sum_card_incArcsIn_of_loopless (fun e he => hT.loopless he)
  have hTcard := hT.2
  omega

/-- Deleting a leaf `u` and its unique incident tree edge yields a spanning tree on `{v // v ≠ u}`. -/
lemma IsSpanningTree.erase_leaf {D : Digraph V E} {T : Finset E}
    (hT : D.IsSpanningTree T) {u : V} {e : E} (hleaf : D.incArcsIn T u = {e}) :
    let V' := {v : V // v ≠ u}
    let E' := {a : E // a ∈ T.erase e}
    have hsub : ∀ a : E', D.tail a.1 ≠ u ∧ D.head a.1 ≠ u := by
      intro a
      have haT : a.1 ∈ T := Finset.mem_of_mem_erase a.2
      have hane : a.1 ≠ e := Finset.ne_of_mem_erase a.2
      constructor <;> intro h
      · have : a.1 ∈ D.incArcsIn T u := Finset.mem_filter.mpr ⟨haT, Or.inl h⟩
        rw [hleaf, Finset.mem_singleton] at this
        exact hane this
      · have : a.1 ∈ D.incArcsIn T u := Finset.mem_filter.mpr ⟨haT, Or.inr h⟩
        rw [hleaf, Finset.mem_singleton] at this
        exact hane this
    let D' : Digraph V' E' :=
      ⟨fun a => ⟨D.tail a.1, (hsub a).1⟩, fun a => ⟨D.head a.1, (hsub a).2⟩⟩
    D'.IsSpanningTree Finset.univ := by
  intro V' E' hsub D'
  have heT : e ∈ T := by
    have : e ∈ D.incArcsIn T u := by rw [hleaf]; exact Finset.mem_singleton_self e
    exact (Finset.mem_filter.mp this).1
  have hcardV' : Fintype.card V' + 1 = Fintype.card V := by
    have h1 : Fintype.card V' = Fintype.card V - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
    omega
  have hcardE' : (Finset.univ : Finset E').card + 1 = Fintype.card V' := by
    rw [Finset.card_univ, Fintype.card_coe]
    have := Finset.card_erase_add_one heT
    have := hT.2
    omega
  refine ⟨?_, hcardE'⟩
  rw [D'.isWeaklyConnected_iff_cut_inter_nonempty]
  intro S hS
  rw [Finset.inter_univ]
  let S₀ : Finset V := S.image Subtype.val
  have huS₀ : u ∉ S₀ := by
    intro hu
    rcases Finset.mem_image.mp hu with ⟨x, _, hx⟩
    exact x.2 hx
  have hShore : IsShore S₀ := by
    rw [isShore_iff] at hS ⊢
    rcases hS with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    refine ⟨⟨x.1, Finset.mem_image_of_mem _ hx⟩, ⟨y.1, Finset.mem_compl.mpr ?_⟩⟩
    intro hy'
    rcases Finset.mem_image.mp hy' with ⟨z, hz, hzy⟩
    have : z = y := Subtype.ext hzy
    exact Finset.mem_compl.mp hy (this ▸ hz)
  -- Either `S₀` or `insert u S₀` avoids `e` as a boundary edge!
  have he_inc : D.tail e = u ∨ D.head e = u := by
    have : e ∈ D.incArcsIn T u := by rw [hleaf]; exact Finset.mem_singleton_self e
    exact (Finset.mem_filter.mp this).2
  have hother : ∃ w : V, w ≠ u ∧ ((D.tail e = u ∧ D.head e = w) ∨ (D.tail e = w ∧ D.head e = u)) := by
    have : Nonempty V := ⟨u⟩
    have hne : D.tail e ≠ D.head e := hT.loopless heT
    rcases he_inc with ht | hh
    · exact ⟨D.head e, fun h => hne (ht.trans h.symm), Or.inl ⟨ht, rfl⟩⟩
    · exact ⟨D.tail e, fun h => hne (h.trans hh.symm), Or.inr ⟨rfl, hh⟩⟩
  rcases hother with ⟨w, hwu, hdir⟩
  by_cases hwS : w ∈ S₀
  · -- Consider `insert u S₀`: both endpoints of `e` are inside `insert u S₀`, so `e ∉ cut`.
    have hShore' : IsShore (insert u S₀) := by
      rw [isShore_iff] at hS ⊢
      rcases hS with ⟨_, ⟨y, hy⟩⟩
      refine ⟨⟨u, Finset.mem_insert_self u S₀⟩, ⟨y.1, Finset.mem_compl.mpr ?_⟩⟩
      intro hy'
      rcases Finset.mem_insert.mp hy' with hyu | hyS
      · exact y.2 hyu
      · rcases Finset.mem_image.mp hyS with ⟨z, hz, hzy⟩
        exact Finset.mem_compl.mp hy (Subtype.ext hzy ▸ hz)
    rcases hT.cut_inter_nonempty hShore' with ⟨a, ha⟩
    rw [Finset.mem_inter] at ha
    have hane : a ≠ e := by
      intro hEq
      subst hEq
      rw [mem_cut] at ha
      rcases hdir with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · rcases ha.1 with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2 (hh ▸ Finset.mem_insert_of_mem hwS)
        · exact h1 (ht ▸ Finset.mem_insert_self u S₀)
      · rcases ha.1 with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2 (hh ▸ Finset.mem_insert_self u S₀)
        · exact h1 (ht ▸ Finset.mem_insert_of_mem hwS)
    have ha' : a ∈ T.erase e := Finset.mem_erase.mpr ⟨hane, ha.2⟩
    refine ⟨⟨a, ha'⟩, ?_⟩
    rw [mem_cut] at ha ⊢
    have hne_u := hsub ⟨a, ha'⟩
    have hmem_iff : ∀ x : V', x ∈ S ↔ x.1 ∈ insert u S₀ := by
      intro x
      simp only [Finset.mem_insert, x.2, false_or, S₀, Finset.mem_image]
      exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨z, hz, hzx⟩ => Subtype.ext hzx ▸ hz⟩
    simpa [D', hmem_iff] using ha.1
  · -- `w ∉ S₀` and `u ∉ S₀`, so neither endpoint of `e` is in `S₀`, so `e ∉ cut S₀`.
    rcases hT.cut_inter_nonempty hShore with ⟨a, ha⟩
    rw [Finset.mem_inter] at ha
    have hane : a ≠ e := by
      intro hEq
      subst hEq
      rw [mem_cut] at ha
      rcases hdir with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · rcases ha.1 with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact huS₀ (ht ▸ h1)
        · exact hwS (hh ▸ h2)
      · rcases ha.1 with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hwS (ht ▸ h1)
        · exact huS₀ (hh ▸ h2)
    have ha' : a ∈ T.erase e := Finset.mem_erase.mpr ⟨hane, ha.2⟩
    refine ⟨⟨a, ha'⟩, ?_⟩
    rw [mem_cut] at ha ⊢
    have hmem_iff : ∀ x : V', x ∈ S ↔ x.1 ∈ S₀ := by
      intro x
      simp only [S₀, Finset.mem_image]
      exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨z, hz, hzx⟩ => Subtype.ext hzx ▸ hz⟩
    simpa [D', hmem_iff] using ha.1

/-! ### Divergence summation and bottom-up tree transshipment -/

/-- Signed divergence `(N z)_v = ∑_{tail e = v} z e - ∑_{head e = v} z e`. -/
def divergence {R : Type*} [AddCommGroup R] (D : Digraph V E) (z : E → R) (v : V) : R :=
  (∑ e ∈ Finset.univ.filter (fun e => D.tail e = v), z e) -
  (∑ e ∈ Finset.univ.filter (fun e => D.head e = v), z e)

omit [Fintype V] in
/-- Cut summation identity: `∑_{v ∈ S} (N z)_v = ∑_{e ∈ outArcs S} z e - ∑_{e ∈ inArcs S} z e`. -/
lemma sum_divergence_eq_cut {R : Type*} [AddCommGroup R] (D : Digraph V E) (z : E → R)
    (S : Finset V) :
    ∑ v ∈ S, D.divergence z v =
      (∑ e ∈ D.outArcs S, z e) - (∑ e ∈ D.inArcs S, z e) := by
  unfold divergence
  rw [Finset.sum_sub_distrib]
  have htail : ∑ v ∈ S, ∑ e ∈ Finset.univ.filter (fun e => D.tail e = v), z e =
      ∑ e ∈ Finset.univ.filter (fun e => D.tail e ∈ S), z e := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun e => D.tail e ∈ S))
      (t := S) (g := D.tail) (fun e he => (Finset.mem_filter.mp he).2)]
    apply Finset.sum_congr rfl
    intro v hv
    congr 1; ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h ▸ hv, h⟩, fun h => h.2⟩
  have hhead : ∑ v ∈ S, ∑ e ∈ Finset.univ.filter (fun e => D.head e = v), z e =
      ∑ e ∈ Finset.univ.filter (fun e => D.head e ∈ S), z e := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun e => D.head e ∈ S))
      (t := S) (g := D.head) (fun e he => (Finset.mem_filter.mp he).2)]
    apply Finset.sum_congr rfl
    intro v hv
    congr 1; ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h ▸ hv, h⟩, fun h => h.2⟩
  rw [htail, hhead]
  let both : Finset E := Finset.univ.filter (fun e => D.tail e ∈ S ∧ D.head e ∈ S)
  have ht_split : Finset.univ.filter (fun e => D.tail e ∈ S) = D.outArcs S ∪ both := by
    ext e; simp [outArcs, both]; tauto
  have hh_split : Finset.univ.filter (fun e => D.head e ∈ S) = D.inArcs S ∪ both := by
    ext e; simp [inArcs, both]; tauto
  have ht_disj : Disjoint (D.outArcs S) both := by
    rw [Finset.disjoint_left]; intro e h1 h2; simp [outArcs, both] at h1 h2; exact h1.2 h2.2
  have hh_disj : Disjoint (D.inArcs S) both := by
    rw [Finset.disjoint_left]; intro e h1 h2; simp [inArcs, both] at h1 h2; exact h1.1 h2.1
  rw [ht_split, hh_split, Finset.sum_union ht_disj, Finset.sum_union hh_disj]
  abel

lemma sum_divergence_univ {R : Type*} [AddCommGroup R] (D : Digraph V E) (z : E → R) :
    ∑ v : V, D.divergence z v = 0 := by
  have := D.sum_divergence_eq_cut z Finset.univ
  simp at this
  exact this

/-- Bottom-up subtree summation on a spanning tree: every zero-sum `x : V → ℤ` is realized
by an integral transshipment `z : E → ℤ` supported on `T`. -/
lemma exists_tree_transshipment_aux :
    ∀ n : ℕ, ∀ {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (D : Digraph V E) (T : Finset E),
      Fintype.card V = n → D.IsSpanningTree T →
      ∀ x : V → ℤ, (∑ v : V, x v = 0) →
      ∃ z : E → ℤ, (∀ e ∉ T, z e = 0) ∧ ∀ v : V, D.divergence z v = x v := by
  intro n
  induction n with
  | zero =>
    intro V E _ _ _ _ D T hV hT
    have := hT.2
    omega
  | succ m ih =>
    intro V E _ _ _ _ D T hV hT x hx
    cases m with
    | zero =>
      -- `|V| = 1`: `x = 0`, `z = 0` works.
      refine ⟨0, fun _ _ => rfl, ?_⟩
      intro v
      have huniq : Finset.univ = ({v} : Finset V) := by
        ext w
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        exact Subsingleton.elim w v
      rw [huniq, Finset.sum_singleton] at hx
      simp [divergence, hx]
    | succ k =>
      have hV2 : 2 ≤ Fintype.card V := by omega
      have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨r⟩ := ‹Nonempty V›
      rcases hT.exists_leaf_ne hV2 r with ⟨u, _, hcard1⟩
      rcases Finset.card_eq_one.mp hcard1 with ⟨e, hleaf⟩
      have he_mem_leaf : e ∈ D.incArcsIn T u := by rw [hleaf]; exact Finset.mem_singleton_self e
      have heT : e ∈ T := (Finset.mem_filter.mp he_mem_leaf).1
      have he_inc : D.tail e = u ∨ D.head e = u := (Finset.mem_filter.mp he_mem_leaf).2
      have he_ne : D.tail e ≠ D.head e := hT.loopless heT
      let V' := {v : V // v ≠ u}
      let E' := {a : E // a ∈ T.erase e}
      have hsub : ∀ a : E', D.tail a.1 ≠ u ∧ D.head a.1 ≠ u := by
        intro a
        have haT : a.1 ∈ T := Finset.mem_of_mem_erase a.2
        have hane : a.1 ≠ e := Finset.ne_of_mem_erase a.2
        constructor <;> intro h
        · have : a.1 ∈ D.incArcsIn T u := Finset.mem_filter.mpr ⟨haT, Or.inl h⟩
          rw [hleaf, Finset.mem_singleton] at this; exact hane this
        · have : a.1 ∈ D.incArcsIn T u := Finset.mem_filter.mpr ⟨haT, Or.inr h⟩
          rw [hleaf, Finset.mem_singleton] at this; exact hane this
      let D' : Digraph V' E' :=
        ⟨fun a => ⟨D.tail a.1, (hsub a).1⟩, fun a => ⟨D.head a.1, (hsub a).2⟩⟩
      have hT' : D'.IsSpanningTree Finset.univ := hT.erase_leaf hleaf
      have hcardV' : Fintype.card V' = k + 1 := by
        have h1 : Fintype.card V' = Fintype.card V - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        omega
      -- Identify the unique neighbor `w` of `u` along `e`.
      let w : V' := if h : D.tail e = u then ⟨D.head e, fun hh => he_ne (h.trans hh.symm)⟩
                    else ⟨D.tail e, h⟩
      let x' : V' → ℤ := fun v => if v = w then x v.1 + x u else x v.1
      have hx' : ∑ v : V', x' v = 0 := by
        have h1 : ∑ v : V', x' v = (∑ v : V', x v.1) + x u := by
          have hite : ∀ v : V', x' v = x v.1 + if v = w then x u else 0 := by
            intro v; simp only [x']; split_ifs <;> ring
          simp_rw [hite, Finset.sum_add_distrib]
          simp [Finset.sum_ite_eq']
        rw [h1]
        have h2 : (∑ v : V', x v.1) + x u = ∑ v : V, x v := by
          rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ u), add_comm]
          congr 1
          refine Finset.sum_bij (fun v _ => v.1) ?_ ?_ ?_ ?_
          · intro v _; exact Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩
          · intro v₁ _ v₂ _ h; exact Subtype.ext h
          · intro v hv; exact ⟨⟨v, Finset.ne_of_mem_erase hv⟩, Finset.mem_univ _, rfl⟩
          · intro _ _; rfl
        rw [h2, hx]
      rcases ih D' Finset.univ hcardV' hT' x' hx' with ⟨z', _, hz'⟩
      let ze : ℤ := if D.tail e = u then x u else -x u
      let z : E → ℤ := fun a =>
        if ha : a ∈ T.erase e then z' ⟨a, ha⟩ else if a = e then ze else 0
      refine ⟨z, ?_, ?_⟩
      · intro a haT
        have h1 : a ∉ T.erase e := fun h => haT (Finset.mem_of_mem_erase h)
        have h2 : a ≠ e := fun h => haT (h ▸ heT)
        dsimp only [z]
        simp [h1, h2]
      · intro v
        have hz_eq : ∀ a : E, a ∉ T.erase e → a ≠ e → z a = 0 := by
          intro a h1 h2; dsimp only [z]; simp [h1, h2]
        have hz_e : z e = ze := by
          dsimp only [z]; simp
        have hz_mem : ∀ (a : E) (ha : a ∈ T.erase e), z a = z' ⟨a, ha⟩ := by
          intro a ha; dsimp only [z]; simp [ha]
        have htail_eq : ∑ a ∈ Finset.univ.filter (fun a => D.tail a = v), z a =
            (∑ a ∈ (T.erase e).filter (fun a => D.tail a = v), z a) +
            (if D.tail e = v then ze else 0) := by
          have hsubT : Finset.univ.filter (fun a => D.tail a = v) =
              ((T.erase e).filter (fun a => D.tail a = v)) ∪
              ((Finset.univ.filter (fun a => D.tail a = v)) \ (T.erase e)) := by
            ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_sdiff]; tauto
          rw [hsubT, Finset.sum_union]
          · congr 1
            by_cases hte : D.tail e = v
            · simp only [hte, ↓reduceIte]
              have he_in : e ∈ (Finset.univ.filter (fun a => D.tail a = v)) \ (T.erase e) := by
                simp [hte]
              rw [← Finset.add_sum_erase _ _ he_in]
              have hrest : ∑ a ∈ ((Finset.univ.filter (fun a => D.tail a = v)) \ (T.erase e)).erase e, z a = 0 := by
                apply Finset.sum_eq_zero
                intro a ha
                exact hz_eq a (Finset.mem_sdiff.mp (Finset.mem_erase.mp ha).2).2
                  (Finset.mem_erase.mp ha).1
              rw [hrest, add_zero, hz_e]
            · simp only [hte, ↓reduceIte]
              apply Finset.sum_eq_zero
              intro a ha
              simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at ha
              have hane : a ≠ e := fun h => hte (h ▸ ha.1)
              exact hz_eq a ha.2 hane
          · rw [Finset.disjoint_left]; intro a h1 h2
            simp only [Finset.mem_filter, Finset.mem_sdiff] at h1 h2
            exact h2.2 h1.1
        have hhead_eq : ∑ a ∈ Finset.univ.filter (fun a => D.head a = v), z a =
            (∑ a ∈ (T.erase e).filter (fun a => D.head a = v), z a) +
            (if D.head e = v then ze else 0) := by
          have hsubT : Finset.univ.filter (fun a => D.head a = v) =
              ((T.erase e).filter (fun a => D.head a = v)) ∪
              ((Finset.univ.filter (fun a => D.head a = v)) \ (T.erase e)) := by
            ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_sdiff]; tauto
          rw [hsubT, Finset.sum_union]
          · congr 1
            by_cases hhe : D.head e = v
            · simp only [hhe, ↓reduceIte]
              have he_in : e ∈ (Finset.univ.filter (fun a => D.head a = v)) \ (T.erase e) := by
                simp [hhe]
              rw [← Finset.add_sum_erase _ _ he_in]
              have hrest : ∑ a ∈ ((Finset.univ.filter (fun a => D.head a = v)) \ (T.erase e)).erase e, z a = 0 := by
                apply Finset.sum_eq_zero
                intro a ha
                exact hz_eq a (Finset.mem_sdiff.mp (Finset.mem_erase.mp ha).2).2
                  (Finset.mem_erase.mp ha).1
              rw [hrest, add_zero, hz_e]
            · simp only [hhe, ↓reduceIte]
              apply Finset.sum_eq_zero
              intro a ha
              simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at ha
              have hane : a ≠ e := fun h => hhe (h ▸ ha.1)
              exact hz_eq a ha.2 hane
          · rw [Finset.disjoint_left]; intro a h1 h2
            simp only [Finset.mem_filter, Finset.mem_sdiff] at h1 h2
            exact h2.2 h1.1
        unfold divergence
        rw [htail_eq, hhead_eq]
        by_cases hvu : v = u
        · subst hvu
          have h1 : (T.erase e).filter (fun a => D.tail a = v) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro a ha
            rw [Finset.mem_filter] at ha
            exact (hsub ⟨a, ha.1⟩).1 ha.2
          have h2 : (T.erase e).filter (fun a => D.head a = v) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro a ha
            rw [Finset.mem_filter] at ha
            exact (hsub ⟨a, ha.1⟩).2 ha.2
          simp only [h1, h2, Finset.sum_empty, zero_add]
          rcases he_inc with ht | hh
          · have hhn : D.head e ≠ v := fun h => he_ne (ht.trans h.symm)
            simp [ze, ht, hhn]
          · have htn : D.tail e ≠ v := fun h => he_ne (h.trans hh.symm)
            simp [ze, hh, htn]
        · let v' : V' := ⟨v, hvu⟩
          have ht' : ∑ a ∈ (T.erase e).filter (fun a => D.tail a = v), z a =
              ∑ a ∈ Finset.univ.filter (fun a : E' => D'.tail a = v'), z' a := by
            refine Finset.sum_bij (fun a ha => ⟨a, (Finset.mem_filter.mp ha).1⟩) ?_ ?_ ?_ ?_
            · intro a ha
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, D', v']
              exact Subtype.ext (Finset.mem_filter.mp ha).2
            · intro a₁ _ a₂ _ h; exact congrArg Subtype.val h
            · intro a ha
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, D', v'] at ha
              exact ⟨a.1, Finset.mem_filter.mpr ⟨a.2, congrArg Subtype.val ha⟩, rfl⟩
            · intro a ha
              exact hz_mem a (Finset.mem_filter.mp ha).1
          have hh' : ∑ a ∈ (T.erase e).filter (fun a => D.head a = v), z a =
              ∑ a ∈ Finset.univ.filter (fun a : E' => D'.head a = v'), z' a := by
            refine Finset.sum_bij (fun a ha => ⟨a, (Finset.mem_filter.mp ha).1⟩) ?_ ?_ ?_ ?_
            · intro a ha
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, D', v']
              exact Subtype.ext (Finset.mem_filter.mp ha).2
            · intro a₁ _ a₂ _ h; exact congrArg Subtype.val h
            · intro a ha
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, D', v'] at ha
              exact ⟨a.1, Finset.mem_filter.mpr ⟨a.2, congrArg Subtype.val ha⟩, rfl⟩
            · intro a ha
              exact hz_mem a (Finset.mem_filter.mp ha).1
          rw [ht', hh']
          have hdiv' := hz' v'
          unfold divergence at hdiv'
          by_cases hvw : v' = w
          · have hx'v : x' v' = x v + x u := by dsimp only [x']; simp [hvw, v']
            rw [hx'v] at hdiv'
            rcases he_inc with ht | hh
            · have hw_eq : w.1 = D.head e := by dsimp only [w]; simp [ht]
              have hv_eq : D.head e = v := ((congrArg Subtype.val hvw).trans hw_eq).symm
              have htn : D.tail e ≠ v := by rw [ht]; exact Ne.symm hvu
              have hze : ze = x u := by dsimp only [ze]; simp [ht]
              simp only [htn, hv_eq, ↓reduceIte, hze]
              linarith
            · have htn_u : D.tail e ≠ u := fun h => he_ne (h.trans hh.symm)
              have hw_eq : w.1 = D.tail e := by dsimp only [w]; simp [htn_u]
              have hv_eq : D.tail e = v := ((congrArg Subtype.val hvw).trans hw_eq).symm
              have hhn : D.head e ≠ v := by rw [hh]; exact Ne.symm hvu
              have hze : ze = -x u := by dsimp only [ze]; simp [htn_u]
              simp only [hv_eq, hhn, ↓reduceIte, hze]
              linarith
          · have hx'v : x' v' = x v := by dsimp only [x']; simp [hvw, v']
            rw [hx'v] at hdiv'
            have htn : D.tail e ≠ v := by
              intro hEq
              rcases he_inc with ht | hh
              · exact hvu (hEq.symm.trans ht)
              · have htn_u : D.tail e ≠ u := fun h => he_ne (h.trans hh.symm)
                apply hvw
                apply Subtype.ext
                dsimp only [v', w]
                simp [htn_u, hEq.symm]
            have hhn : D.head e ≠ v := by
              intro hEq
              rcases he_inc with ht | hh
              · apply hvw
                apply Subtype.ext
                dsimp only [v', w]
                simp [ht, hEq]
              · exact hvu (hEq.symm.trans hh)
            simp only [htn, hhn, ↓reduceIte]
            linarith

lemma exists_tree_transshipment {D : Digraph V E} {T : Finset E}
    (hT : D.IsSpanningTree T) (x : V → ℤ) (hx : ∑ v : V, x v = 0) :
    ∃ z : E → ℤ, (∀ e ∉ T, z e = 0) ∧ ∀ v : V, D.divergence z v = x v :=
  exists_tree_transshipment_aux (Fintype.card V) D T rfl hT x hx

/-! ### Kruskal layer decomposition -/

/-- Light edges of weight strictly less than `l`. -/
def lightEdges (w : E → ℕ) (l : ℕ) : Finset E :=
  Finset.univ.filter (fun e => w e < l)

/-- Heavy edges of weight at least `l`. -/
def heavyEdges (w : E → ℕ) (l : ℕ) : Finset E :=
  Finset.univ.filter (fun e => l ≤ w e)

omit [Fintype E] [DecidableEq E] in
/-- Layer-cake sum identity for `ℕ`-valued weights on a finite set. -/
lemma sum_eq_sum_heavy (S : Finset E) (w : E → ℕ) (M : ℕ) (hM : ∀ e ∈ S, w e ≤ M) :
    ∑ e ∈ S, w e = ∑ l ∈ Finset.Icc 1 M, (S.filter (fun e => l ≤ w e)).card := by
  have h1 : ∀ e ∈ S, w e = ∑ l ∈ Finset.Icc 1 M, if l ≤ w e then 1 else 0 := by
    intro e he
    rw [← Finset.card_filter]
    have hEq : (Finset.Icc 1 M).filter (fun l => l ≤ w e) = Finset.Icc 1 (w e) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have hle := hM e he
      omega
    rw [hEq, Nat.card_Icc]
    omega
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.card_filter]

/-- Lower bound: every spanning tree has weight at least `∑_{l=1}^M (n_l - 1)`. -/
lemma kruskal_tree_weight_ge [Nonempty V] (D : Digraph V E) (w : E → ℕ) (M : ℕ)
    (hM : ∀ e : E, w e ≤ M) {T : Finset E} (hT : D.IsSpanningTree T) :
    ∑ l ∈ Finset.Icc 1 M, (D.numComps (lightEdges w l) - 1) ≤ ∑ e ∈ T, w e := by
  rw [sum_eq_sum_heavy T w M (fun e _ => hM e)]
  apply Finset.sum_le_sum
  intro l _
  let L := lightEdges w l
  let H := T.filter (fun e => l ≤ w e)
  have hT_sub : T ⊆ L ∪ H := by
    intro e heT
    by_cases hlt : w e < l
    · exact Finset.mem_union_left H (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hlt⟩)
    · exact Finset.mem_union_right L (Finset.mem_filter.mpr ⟨heT, by omega⟩)
  have hconn : D.numComps (L ∪ H) = 1 := by
    have h1 := D.numComps_antitone hT_sub
    have h2 := (D.isWeaklyConnected_iff_numComps_eq_one T).mp hT.1
    have h3 := D.numComps_pos (L ∪ H)
    omega
  have hdrop := D.numComps_le_add_sdiff (Finset.subset_union_left (s₁ := L) (s₂ := H))
  have hsdiff : ((L ∪ H) \ L).card ≤ H.card := Finset.card_le_card (by
    intro e he
    rw [Finset.mem_sdiff, Finset.mem_union] at he
    rcases he.1 with hL | hH
    · exact absurd hL he.2
    · exact hH)
  dsimp only [L, H] at hconn hdrop hsdiff
  omega

/-- Upper bound: Kruskal's algorithm constructs a spanning tree achieving exact weight
`∑_{l=1}^M (n_l - 1)`. -/
lemma exists_kruskal_spanningTree [Nonempty V] (D : Digraph V E) (hconn : D.IsWeaklyConnectedGraph)
    (w : E → ℕ) (M : ℕ) (hM : ∀ e : E, w e ≤ M) :
    ∃ T : Finset E, D.IsSpanningTree T ∧
      ∑ e ∈ T, w e = ∑ l ∈ Finset.Icc 1 M, (D.numComps (lightEdges w l) - 1) := by
  -- Build acyclic forests `F_k ⊆ lightEdges w k` having the same components as `lightEdges w k`
  -- and exact weight `∑_{l=1}^{k-1} (n_l - n_k)`.
  have hbuild : ∀ k : ℕ, ∃ F ⊆ lightEdges w k,
      (∀ u v, D.WeakReach F u v ↔ D.WeakReach (lightEdges w k) u v) ∧
      F.card + D.numComps (lightEdges w k) = Fintype.card V ∧
      ∑ e ∈ F, w e + (k - 1) * D.numComps (lightEdges w k) =
        ∑ l ∈ Finset.Icc 1 (k - 1), D.numComps (lightEdges w l) := by
    intro k
    induction k with
    | zero =>
      have h0 : lightEdges w 0 = ∅ := by ext e; simp [lightEdges]
      refine ⟨∅, by simp, fun _ _ => by simp [h0], ?_, ?_⟩
      · simp [h0, numComps_empty]
      · simp
    | succ j ih =>
      rcases ih with ⟨F₀, hF₀sub, hF₀reach, hF₀card, hF₀wt⟩
      let S_j : Finset E := Finset.univ.filter (fun e => w e = j)
      have hL_eq : lightEdges w (j + 1) = lightEdges w j ∪ S_j := by
        ext e; simp only [lightEdges, S_j, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union]; omega
      -- Extend `F₀` greedily using edges from `S_j`.
      have hext : ∀ A ⊆ S_j, ∃ F, F₀ ⊆ F ∧ F ⊆ F₀ ∪ A ∧
          (∀ u v, D.WeakReach F u v ↔ D.WeakReach (lightEdges w j ∪ A) u v) ∧
          F.card + D.numComps F = Fintype.card V ∧
          (F \ F₀).card = D.numComps F₀ - D.numComps F := by
        intro A hA
        induction A using Finset.induction with
        | empty =>
          have hnc : D.numComps F₀ = D.numComps (lightEdges w j) := by
            have : D.compOf F₀ = D.compOf (lightEdges w j) := by
              funext u; ext v; simp [mem_compOf_iff, hF₀reach]
            simp [numComps, comps, this]
          refine ⟨F₀, Finset.Subset.refl _, by simp, by simpa using hF₀reach,
            by rw [hnc]; exact hF₀card, by simp⟩
        | @insert e B heB ihB =>
          rcases ihB (Finset.Subset.trans (Finset.subset_insert e B) hA) with
            ⟨F, hF0F, hFsub, hreach, hcard, hsdiff⟩
          by_cases hr : D.WeakReach F (D.tail e) (D.head e)
          · refine ⟨F, hF0F, Finset.Subset.trans hFsub (Finset.union_subset_union_right
              (Finset.subset_insert e B)), ?_, hcard, hsdiff⟩
            intro u v
            have hr' : D.WeakReach (lightEdges w j ∪ B) (D.tail e) (D.head e) :=
              (hreach _ _).mp hr
            rw [Finset.union_insert, weakReach_insert_of_reach hr']
            exact hreach u v
          · have heF : e ∉ F := fun h => hr (weakReach_of_mem h)
            have heF₀ : e ∉ F₀ := fun h => heF (hF0F h)
            have hdrop := numComps_insert_of_not_reach hr
            have hnc_le : D.numComps (insert e F) ≤ D.numComps F₀ :=
              le_trans (D.numComps_insert_le F e) (D.numComps_antitone hF0F)
            have hnc_le0 : D.numComps F ≤ D.numComps F₀ := D.numComps_antitone hF0F
            refine ⟨insert e F, Finset.Subset.trans hF0F (Finset.subset_insert e F),
              ?_, ?_, ?_, ?_⟩
            · intro a ha
              rcases Finset.mem_insert.mp ha with rfl | haF
              · exact Finset.mem_union_right F₀ (Finset.mem_insert_self a B)
              · exact Finset.union_subset_union_right (Finset.subset_insert e B) (hFsub haF)
            · intro u v
              rw [Finset.union_insert, weakReach_insert_iff, weakReach_insert_iff]
              simp only [hreach]
            · rw [Finset.card_insert_of_notMem heF]; omega
            · have hsdiff_eq : insert e F \ F₀ = insert e (F \ F₀) := by
                ext a; simp only [Finset.mem_sdiff, Finset.mem_insert]
                constructor
                · rintro ⟨rfl | haF, ha0⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨haF, ha0⟩
                · rintro (rfl | ⟨haF, ha0⟩)
                  · exact ⟨Or.inl rfl, heF₀⟩
                  · exact ⟨Or.inr haF, ha0⟩
              rw [hsdiff_eq, Finset.card_insert_of_notMem (fun h => heF (Finset.mem_sdiff.mp h).1)]
              omega
      rcases hext S_j (Finset.Subset.refl _) with ⟨F, hF0F, hFsub, hreach, hcard, hsdiff⟩
      have hreach' : ∀ u v, D.WeakReach F u v ↔ D.WeakReach (lightEdges w (j + 1)) u v := by
        rw [hL_eq]; exact hreach
      have hncF : D.numComps F = D.numComps (lightEdges w (j + 1)) := by
        have : D.compOf F = D.compOf (lightEdges w (j + 1)) := by
          funext u; ext v; simp [mem_compOf_iff, hreach']
        simp [numComps, comps, this]
      have hncF₀ : D.numComps F₀ = D.numComps (lightEdges w j) := by
        have : D.compOf F₀ = D.compOf (lightEdges w j) := by
          funext u; ext v; simp [mem_compOf_iff, hF₀reach]
        simp [numComps, comps, this]
      have hFsubL : F ⊆ lightEdges w (j + 1) := by
        rw [hL_eq]
        exact Finset.Subset.trans hFsub (Finset.union_subset_union_left hF₀sub)
      have hwt_add : ∑ e ∈ F, w e = ∑ e ∈ F₀, w e + j * (F \ F₀).card := by
        have hsplit : F = F₀ ∪ (F \ F₀) := (Finset.union_sdiff_of_subset hF0F).symm
        conv_lhs => rw [hsplit]
        rw [Finset.sum_union Finset.disjoint_sdiff]
        congr 1
        have hall : ∀ e ∈ F \ F₀, w e = j := by
          intro e he
          have he' := hFsub (Finset.mem_sdiff.mp he).1
          rcases Finset.mem_union.mp he' with he0 | heS
          · exact absurd he0 (Finset.mem_sdiff.mp he).2
          · exact (Finset.mem_filter.mp heS).2
        rw [Finset.sum_congr rfl hall, Finset.sum_const, smul_eq_mul, mul_comm]
      refine ⟨F, hFsubL, hreach', by rw [← hncF]; exact hcard, ?_⟩
      rw [hwt_add, hsdiff, hncF, hncF₀]
      have hle : D.numComps (lightEdges w (j + 1)) ≤ D.numComps (lightEdges w j) :=
        D.numComps_antitone (by rw [hL_eq]; exact Finset.subset_union_left)
      cases j with
      | zero =>
        have hF0_empty : F₀ = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro a ha
          have := hF₀sub ha
          simp [lightEdges] at this
        simp [hF0_empty]
      | succ m =>
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
        simp only [Nat.add_sub_cancel] at hF₀wt ⊢
        rw [hIcc, Finset.sum_insert hnotmem]
        zify [hle] at hF₀wt ⊢
        linarith
  rcases hbuild (M + 1) with ⟨T, _, hreach, hcard, hwt⟩
  have hL_univ : lightEdges w (M + 1) = Finset.univ := by
    ext e; simp only [lightEdges, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have := hM e; omega
  have hTconn : D.IsWeaklyConnected T := by
    intro u v
    rw [hreach, hL_univ]
    exact hconn u v
  have hnc1 : D.numComps (lightEdges w (M + 1)) = 1 := by
    rw [hL_univ]
    exact (D.isWeaklyConnected_iff_numComps_eq_one Finset.univ).mp hconn
  rw [hnc1] at hcard hwt
  refine ⟨T, ⟨hTconn, hcard⟩, ?_⟩
  simp only [Nat.add_sub_cancel, mul_one] at hwt
  have hsum_sub : ∑ l ∈ Finset.Icc 1 M, (D.numComps (lightEdges w l) - 1) + M =
      ∑ l ∈ Finset.Icc 1 M, D.numComps (lightEdges w l) := by
    have h1 : ∀ l ∈ Finset.Icc 1 M,
        (D.numComps (lightEdges w l) - 1) + 1 = D.numComps (lightEdges w l) := by
      intro l _
      have := D.numComps_pos (lightEdges w l)
      omega
    have h2 : ∑ l ∈ Finset.Icc 1 M, ((D.numComps (lightEdges w l) - 1) + 1) =
        ∑ l ∈ Finset.Icc 1 M, D.numComps (lightEdges w l) :=
      Finset.sum_congr rfl h1
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc] at h2
    simpa using h2
  omega

/-! ### Reduction of dijoin colorings to weak components -/

lemma induce_dicut_lift {D : Digraph V E} {C : Finset V} (hC : C ∈ D.comps Finset.univ)
    {I : Finset {v : V // v ∈ C}} (hI : (D.induce C).IsDicutShore I) :
    D.IsDicutShore (I.image Subtype.val) ∧
      D.cutDeg (I.image Subtype.val) = (D.induce C).cutDeg I := by
  let I₀ : Finset V := I.image Subtype.val
  have hI₀_sub : I₀ ⊆ C := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩
    exact x.2
  have hno_cross : ∀ e : E, e ∉ D.cut C := by
    intro e he
    have := D.cut_inter_empty_of_mem_comps hC
    have hmem : e ∈ D.cut C ∩ Finset.univ := Finset.mem_inter.mpr ⟨he, Finset.mem_univ e⟩
    rw [this] at hmem
    exact Finset.notMem_empty e hmem
  have hI_mem : ∀ x : {v : V // v ∈ C}, x.1 ∈ I₀ ↔ x ∈ I := by
    intro x
    simp only [I₀, Finset.mem_image]
    exact ⟨fun ⟨y, hy, hyx⟩ => Subtype.ext hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  have hin : D.inDeg I₀ = 0 := by
    rw [inDeg, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    rw [mem_inArcs] at he
    have hhC : D.head e ∈ C := hI₀_sub he.2
    have htC : D.tail e ∈ C := by
      by_contra htC
      exact hno_cross e (mem_cut.mpr (Or.inr ⟨htC, hhC⟩))
    have he_in : (⟨e, ⟨htC, hhC⟩⟩ : {a : E // D.tail a ∈ C ∧ D.head a ∈ C}) ∈
        (D.induce C).inArcs I := by
      rw [mem_inArcs]
      simp only [induce]
      exact ⟨fun h => he.1 ((hI_mem _).mpr h), (hI_mem _).mp he.2⟩
    have hpos : 0 < (D.induce C).inDeg I := Finset.card_pos.mpr ⟨_, he_in⟩
    have hzero := hI.1.2
    omega
  have hout : D.outDeg I₀ = (D.induce C).outDeg I := by
    unfold outDeg
    refine Finset.card_bij (fun e he => ⟨e, ?_⟩) ?_ ?_ ?_
    · rw [mem_outArcs] at he
      have htC : D.tail e ∈ C := hI₀_sub he.1
      have hhC : D.head e ∈ C := by
        by_contra hhC
        exact hno_cross e (mem_cut.mpr (Or.inl ⟨htC, hhC⟩))
      exact ⟨htC, hhC⟩
    · intro e he
      rw [mem_outArcs] at he ⊢
      simp only [induce]
      exact ⟨(hI_mem _).mp he.1, fun h => he.2 ((hI_mem _).mpr h)⟩
    · intro e₁ _ e₂ _ h
      exact congrArg Subtype.val h
    · intro a ha
      rw [mem_outArcs] at ha
      simp only [induce] at ha
      refine ⟨a.1, ?_, Subtype.ext rfl⟩
      rw [mem_outArcs]
      exact ⟨(hI_mem _).mpr ha.1, fun h => ha.2 ((hI_mem _).mp h)⟩
  have hShore : IsShore I₀ := by
    have hSI := hI.1.1
    rw [isShore_iff] at hSI ⊢
    rcases hSI with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    refine ⟨⟨x.1, (hI_mem x).mpr hx⟩, ⟨y.1, Finset.mem_compl.mpr ?_⟩⟩
    intro hy'
    exact Finset.mem_compl.mp hy ((hI_mem y).mp hy')
  refine ⟨⟨⟨hShore, hin⟩, by rw [hout]; exact hI.2⟩, ?_⟩
  rw [cutDeg_eq_outDeg_of_inDeg_zero hin, cutDeg_eq_outDeg_of_inDeg_zero hI.1.2, hout]

omit [DecidableEq E] in
lemma isWeaklyConnectedGraph_induce_comp (D : Digraph V E) {C : Finset V}
    (hC : C ∈ D.comps Finset.univ) : (D.induce C).IsWeaklyConnectedGraph := by
  rcases Finset.mem_image.mp hC with ⟨u₀, _, rfl⟩
  intro x y
  have hxy : D.WeakReach Finset.univ x.1 y.1 :=
    weakReach_trans (weakReach_symm (mem_compOf_iff.mp x.2)) (mem_compOf_iff.mp y.2)
  have hlift : ∀ a b : V, D.WeakReach Finset.univ a b →
      ∀ (ha : a ∈ D.compOf Finset.univ u₀) (hb : b ∈ D.compOf Finset.univ u₀),
      (D.induce (D.compOf Finset.univ u₀)).WeakReach Finset.univ ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b hab
    induction hab with
    | refl => intro ha hb; exact weakReach_refl _ _ _
    | @tail c d hac hcd ih =>
      intro ha hd
      have hc : c ∈ D.compOf Finset.univ u₀ :=
        mem_compOf_iff.mpr (weakReach_trans (mem_compOf_iff.mp ha) hac)
      refine weakReach_trans (ih ha hc) ?_
      rcases hcd with ⟨e, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Relation.ReflTransGen.single ⟨⟨e, hc, hd⟩, Finset.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
      · exact Relation.ReflTransGen.single ⟨⟨e, hd, hc⟩, Finset.mem_univ _, Or.inr ⟨rfl, rfl⟩⟩
  exact hlift x.1 y.1 hxy x.2 y.2

/-- If every weak component of `D` admits a `k`-dijoin coloring, then so does `D`. -/
lemma exists_dijoinColoring_of_comps {D : Digraph V E} {k : ℕ} (hk : 1 ≤ k)
    (hcomps : ∀ C ∈ D.comps Finset.univ, ∃ c, (D.induce C).IsDijoinColoring k c) :
    ∃ c : E → Fin k, D.IsDijoinColoring k c := by
  classical
  have hchoose : ∀ C : Finset V, C ∈ D.comps Finset.univ →
      (D.induce C).IsDijoinColoring k (if h : C ∈ D.comps Finset.univ then (hcomps C h).choose
        else fun _ => ⟨0, hk⟩) := by
    intro C hC
    simp only [hC, ↓reduceDIte]
    exact (hcomps C hC).choose_spec
  let colC : ∀ C : Finset V, {e : E // D.tail e ∈ C ∧ D.head e ∈ C} → Fin k :=
    fun C => if h : C ∈ D.comps Finset.univ then (hcomps C h).choose else fun _ => ⟨0, hk⟩
  let c : E → Fin k := fun e =>
    let C := D.compOf Finset.univ (D.tail e)
    colC C ⟨e, D.self_mem_compOf Finset.univ (D.tail e),
      mem_compOf_iff.mpr (weakReach_of_mem (Finset.mem_univ e))⟩
  refine ⟨c, ?_⟩
  intro I hI i
  -- Pick an arc `e₀` leaving `I`; its weak component `C` is split by `I`.
  rcases Finset.card_pos.mp hI.2 with ⟨e₀, he₀⟩
  rw [mem_outArcs] at he₀
  let C := D.compOf Finset.univ (D.tail e₀)
  have hC : C ∈ D.comps Finset.univ := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  let I_C : Finset {v : V // v ∈ C} := Finset.univ.filter (fun v => v.1 ∈ I)
  have htC : D.tail e₀ ∈ C := D.self_mem_compOf Finset.univ (D.tail e₀)
  have hhC : D.head e₀ ∈ C := mem_compOf_iff.mpr (weakReach_of_mem (Finset.mem_univ e₀))
  have hIC_dicut : (D.induce C).IsDicutShore I_C := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [isShore_iff]
      refine ⟨⟨⟨D.tail e₀, htC⟩, by simp [I_C, he₀.1]⟩,
              ⟨⟨D.head e₀, hhC⟩, by simp [I_C, he₀.2]⟩⟩
    · rw [inDeg, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro a ha
      rw [mem_inArcs] at ha
      simp only [induce, I_C, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have ha_in : a.1 ∈ D.inArcs I := mem_inArcs.mpr ha
      have hpos : 0 < D.inDeg I := Finset.card_pos.mpr ⟨a.1, ha_in⟩
      have hzero := hI.1.2
      omega
    · refine Finset.card_pos.mpr ⟨⟨e₀, htC, hhC⟩, ?_⟩
      rw [mem_outArcs]
      simp [induce, I_C, he₀.1, he₀.2]
  rcases hchoose C hC I_C hIC_dicut i with ⟨a, haC, hac⟩
  refine ⟨a.1, ?_, ?_⟩
  · rw [mem_cut] at haC ⊢
    simpa [induce, I_C] using haC
  · have hEqC : D.compOf Finset.univ (D.tail a.1) = C :=
      compOf_eq_iff.mpr (weakReach_symm (mem_compOf_iff.mp a.2.1))
    dsimp only [c]
    have : ∀ (C' : Finset V) (hEq : C' = C) (ha' : D.tail a.1 ∈ C' ∧ D.head a.1 ∈ C'),
        colC C' ⟨a.1, ha'⟩ = colC C a := by
      intro C' hEq ha'
      subst hEq
      rfl
    rw [this _ hEqC]
    exact hac

/-! ### Robbins' strong orientation theorem and Lemma 2.1 (`τ ≥ 2 → ν ≥ 2`) -/

/-- Reorient arcs of `D` according to `flip : E → Bool` (`true` reverses the arc). -/
def reorient (D : Digraph V E) (flip : E → Bool) : Digraph V E where
  tail e := if flip e then D.head e else D.tail e
  head e := if flip e then D.tail e else D.head e

/-- An orientation is strong if every shore has at least one leaving arc. -/
def IsStrongOrientation (D : Digraph V E) (flip : E → Bool) : Prop :=
  ∀ S : Finset V, IsShore S → 0 < (D.reorient flip).outDeg S

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- Extracting a simple path (distinct vertices and distinct edges) from `WeakReach H u v`. -/
lemma exists_simple_path_of_weakReach {D : Digraph V E} {H : Finset E} {u v : V}
    (h : D.WeakReach H u v) :
    ∃ (vs : List V) (es : List E),
      vs.Nodup ∧ es.Nodup ∧
      vs.head? = some u ∧ vs.getLast? = some v ∧
      vs.length = es.length + 1 ∧
      (∀ e ∈ es, e ∈ H) ∧
      (∀ (i : ℕ) (hi : i < es.length) (h1 : i < vs.length) (h2 : i + 1 < vs.length),
        let e := es[i]
        let a := vs[i]
        let b := vs[i + 1]
        (D.tail e = a ∧ D.head e = b) ∨ (D.tail e = b ∧ D.head e = a)) := by
  -- Induct on the length of a walk, taking the shortest walk (which automatically has Nodup vertices).
  have hwalk : ∃ n : ℕ, ∃ (vs : List V) (es : List E),
      vs.length = n + 1 ∧ es.length = n ∧
      vs.head? = some u ∧ vs.getLast? = some v ∧
      (∀ e ∈ es, e ∈ H) ∧
      (∀ (i : ℕ) (hi : i < es.length) (h1 : i < vs.length) (h2 : i + 1 < vs.length),
        let e := es[i]
        let a := vs[i]
        let b := vs[i + 1]
        (D.tail e = a ∧ D.head e = b) ∨ (D.tail e = b ∧ D.head e = a)) := by
    induction h with
    | refl =>
      refine ⟨0, [u], [], rfl, rfl, rfl, rfl, fun _ h => absurd h (by simp),
        fun i hi _ _ => by simp at hi⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨n, vs, es, hvlen, helen, hhd, hlast, hH, hstep⟩
      rcases hbc with ⟨e, heH, hdir⟩
      refine ⟨n + 1, vs ++ [c], es ++ [e], by simp [hvlen], by simp [helen], ?_, ?_, ?_, ?_⟩
      · cases vs with
        | nil => simp at hvlen
        | cons x xs => simpa using hhd
      · simp
      · intro a ha
        rcases List.mem_append.mp ha with ha1 | ha2
        · exact hH a ha1
        · rw [List.mem_singleton.mp ha2]; exact heH
      · intro i hi h1 h2
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hilt : i < es.length
        · have h1' : (es ++ [e])[i] = es[i] := List.getElem_append_left hilt
          have h2' : (vs ++ [c])[i] = vs[i]'(by omega) := List.getElem_append_left (by omega)
          have h3' : (vs ++ [c])[i + 1] = vs[i + 1]'(by omega) := List.getElem_append_left (by omega)
          simpa only [h1', h2', h3'] using hstep i hilt (by omega) (by omega)
        · have hieq : i = es.length := by omega
          subst hieq
          have h1' : (es ++ [e])[es.length] = e := by simp
          have hne_vs : vs ≠ [] := by intro h; simp [h] at hvlen
          have h2' : (vs ++ [c])[es.length] = b := by
            rw [List.getElem_append_left (by omega)]
            have hgl : vs.getLast hne_vs = b := by
              rw [List.getLast?_eq_some_getLast hne_vs] at hlast
              exact Option.some.inj hlast
            rw [List.getLast_eq_getElem] at hgl
            simpa [hvlen, helen] using hgl
          have h3' : (vs ++ [c])[es.length + 1] = c := by
            have : es.length + 1 = vs.length := by omega
            simp [this]
          simpa only [h1', h2', h3'] using hdir
  classical
  let P : ℕ → Prop := fun n => ∃ (vs : List V) (es : List E),
      vs.length = n + 1 ∧ es.length = n ∧
      vs.head? = some u ∧ vs.getLast? = some v ∧
      (∀ e ∈ es, e ∈ H) ∧
      (∀ (i : ℕ) (hi : i < es.length) (h1 : i < vs.length) (h2 : i + 1 < vs.length),
        let e := es[i]
        let a := vs[i]
        let b := vs[i + 1]
        (D.tail e = a ∧ D.head e = b) ∨ (D.tail e = b ∧ D.head e = a))
  let n₀ := Nat.find hwalk
  have hn₀ : P n₀ := Nat.find_spec hwalk
  have hmin : ∀ m < n₀, ¬ P m := fun m hm => Nat.find_min hwalk hm
  rcases hn₀ with ⟨vs, es, hvlen, helen, hhd, hlast, hH, hstep⟩
  have hvs_nodup : vs.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    have haux : ∀ i j : Fin vs.length, vs[i.1] = vs[j.1] → i.1 < j.1 → False := by
      intro i j hEq hlt
      let vs' := vs.take (i.1 + 1) ++ vs.drop (j.1 + 1)
      let es' := es.take i.1 ++ es.drop j.1
      have hlt_n : es'.length < n₀ := by
        simp only [es', List.length_append, List.length_take, List.length_drop, helen]
        have hi_le : i.1 ≤ n₀ := by omega
        have hj_le : j.1 ≤ n₀ := by omega
        omega
      apply hmin es'.length hlt_n
      refine ⟨vs', es', ?_, rfl, ?_, ?_, ?_, ?_⟩
      · simp only [vs', es', List.length_append, List.length_take, List.length_drop, hvlen, helen]
        omega
      · cases vs with
        | nil => simp at hvlen
        | cons x xs =>
          simp only [vs', List.take_succ_cons, List.cons_append, List.head?_cons]
          simpa using hhd
      · by_cases hjend : j.1 + 1 = vs.length
        · have hdrop_nil : vs.drop (j.1 + 1) = [] := List.drop_eq_nil_of_le (by omega)
          simp only [vs', hdrop_nil, List.append_nil]
          have hgl_take : (vs.take (i.1 + 1)).getLast? = some vs[i.1] := by
            have hne_take : vs.take (i.1 + 1) ≠ [] := by
              intro h; have := congrArg List.length h; simp at this
            rw [List.getLast?_eq_some_getLast hne_take, List.getLast_eq_getElem]
            have hlen_t : (vs.take (i.1 + 1)).length = i.1 + 1 :=
              List.length_take_of_le (by omega)
            simp [hlen_t]
          rw [hgl_take, hEq]
          have hne_vs : vs ≠ [] := by intro h; simp [h] at hvlen
          rw [List.getLast?_eq_some_getLast hne_vs, List.getLast_eq_getElem] at hlast
          have : j.1 = vs.length - 1 := by omega
          simpa [this] using hlast
        · have hne_drop : vs.drop (j.1 + 1) ≠ [] := by
            intro h; have := congrArg List.length h; simp at this; omega
          rw [List.getLast?_append_of_ne_nil _ hne_drop, List.getLast?_drop]
          rw [ite_eq_right (by omega)]
          exact hlast
      · intro a ha
        rcases List.mem_append.mp ha with ha1 | ha2
        · exact hH a (List.mem_of_mem_take ha1)
        · exact hH a (List.mem_of_mem_drop ha2)
      · intro k hk h1' h2'
        have hlen_take_e : (es.take i.1).length = i.1 := List.length_take_of_le (by omega)
        have hlen_take_v : (vs.take (i.1 + 1)).length = i.1 + 1 := List.length_take_of_le (by omega)
        by_cases hki : k < i.1
        · have he_k : es'[k] = es[k]'(by omega) := by
            simp only [es']
            rw [List.getElem_append_left (by omega), List.getElem_take]
          have hv_k : vs'[k] = vs[k]'(by omega) := by
            simp only [vs']
            rw [List.getElem_append_left (by omega), List.getElem_take]
          have hv_k1 : vs'[k + 1] = vs[k + 1]'(by omega) := by
            simp only [vs']
            rw [List.getElem_append_left (by omega), List.getElem_take]
          simpa only [he_k, hv_k, hv_k1] using hstep k (by omega) (by omega) (by omega)
        · have hk_bound : j.1 + (k - i.1) < es.length := by
            simp only [es', List.length_append, List.length_take, List.length_drop, helen] at hk
            omega
          have he_k : es'[k] = es[j.1 + (k - i.1)] := by
            simp only [es']
            rw [List.getElem_append_right (by omega), List.getElem_drop]
            congr 1; omega
          have hv_k1 : vs'[k + 1] = vs[j.1 + (k - i.1) + 1]'(by omega) := by
            simp only [vs']
            rw [List.getElem_append_right (by omega), List.getElem_drop]
            congr 1; omega
          have hv_k : vs'[k] = vs[j.1 + (k - i.1)]'(by omega) := by
            by_cases hkeq : k = i.1
            · subst hkeq
              simp only [vs']
              rw [List.getElem_append_left (by omega), List.getElem_take]
              simpa using hEq
            · simp only [vs']
              rw [List.getElem_append_right (by omega), List.getElem_drop]
              congr 1; omega
          simpa only [he_k, hv_k, hv_k1] using hstep (j.1 + (k - i.1)) hk_bound (by omega) (by omega)
    intro i j hEq
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact haux i j hEq hlt
    · exact haux j i hEq.symm hgt
  have hes_nodup : es.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hEq
    by_contra hne
    have hsi := hstep i.1 i.2 (by omega) (by omega)
    have hsj := hstep j.1 j.2 (by omega) (by omega)
    dsimp only at hEq
    rw [hEq] at hsi
    have hinj := List.nodup_iff_injective_getElem.mp hvs_nodup
    rcases hsi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hsj with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have hfin : (⟨i.1, by omega⟩ : Fin vs.length) = ⟨j.1, by omega⟩ := hinj (h1.symm.trans h3)
      have hval : i.1 = j.1 := congrArg (Fin.val (n := vs.length)) hfin
      exact hne (Fin.ext hval)
    · have ha : (⟨i.1, by omega⟩ : Fin vs.length) = ⟨j.1 + 1, by omega⟩ := hinj (h1.symm.trans h3)
      have hb : (⟨i.1 + 1, by omega⟩ : Fin vs.length) = ⟨j.1, by omega⟩ := hinj (h2.symm.trans h4)
      have h1' : i.1 = j.1 + 1 := congrArg (Fin.val (n := vs.length)) ha
      have h2' : i.1 + 1 = j.1 := congrArg (Fin.val (n := vs.length)) hb
      omega
    · have ha : (⟨i.1 + 1, by omega⟩ : Fin vs.length) = ⟨j.1, by omega⟩ := hinj (h1.symm.trans h3)
      have hb : (⟨i.1, by omega⟩ : Fin vs.length) = ⟨j.1 + 1, by omega⟩ := hinj (h2.symm.trans h4)
      have h1' : i.1 + 1 = j.1 := congrArg (Fin.val (n := vs.length)) ha
      have h2' : i.1 = j.1 + 1 := congrArg (Fin.val (n := vs.length)) hb
      omega
    · have hfin : (⟨i.1, by omega⟩ : Fin vs.length) = ⟨j.1, by omega⟩ := hinj (h2.symm.trans h4)
      have hval : i.1 = j.1 := congrArg (Fin.val (n := vs.length)) hfin
      exact hne (Fin.ext hval)
  exact ⟨vs, es, hvs_nodup, hes_nodup, hhd, hlast, by omega, hH, hstep⟩

/-- Robbins' strong orientation theorem: every 2-edge-connected finite multigraph admits a
strong orientation (proved by cycle contraction). -/
lemma exists_strong_orientation_of_two_ec_aux :
    ∀ n : ℕ, ∀ {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (D : Digraph V E), Fintype.card V ≤ n → D.IsEdgeConnected 2 →
      ∃ flip : E → Bool, D.IsStrongOrientation flip := by
  intro n
  induction n with
  | zero =>
    intro V E _ _ _ _ D hV _
    refine ⟨fun _ => false, fun S hS => ?_⟩
    rcases hS.1 with ⟨v, _⟩
    have := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  | succ m ih =>
    intro V E _ _ _ _ D hV h2ec
    by_cases hV1 : Fintype.card V ≤ 1
    · refine ⟨fun _ => false, fun S hS => ?_⟩
      rw [isShore_iff] at hS
      rcases hS with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
      have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hV1
      exact absurd (Subsingleton.elim u v ▸ hu) (Finset.mem_compl.mp hv)
    · have hV2 : 2 ≤ Fintype.card V := by omega
      have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨v₀⟩ := ‹Nonempty V›
      have hShore0 : IsShore ({v₀} : Finset V) := by
        refine ⟨Finset.singleton_nonempty v₀, ?_⟩
        intro hEq
        have := congrArg Finset.card hEq
        simp at this
        omega
      have hdeg0 : 2 ≤ (D.cut {v₀}).card := h2ec {v₀} hShore0
      rcases Finset.card_pos.mp (by omega : 0 < (D.cut {v₀}).card) with ⟨e₀, he₀⟩
      have he₀_ne : D.tail e₀ ≠ D.head e₀ := D.tail_ne_head_of_mem_cut he₀
      -- Since `D` is 2-edge-connected, `Finset.univ.erase e₀` is still weakly connected.
      have hconn_erase : D.IsWeaklyConnected (Finset.univ.erase e₀) := by
        rw [D.isWeaklyConnected_iff_cut_inter_nonempty]
        intro S hS
        have h2 : 2 ≤ (D.cut S).card := h2ec S hS
        have hsub : (D.cut S).erase e₀ ⊆ D.cut S ∩ Finset.univ.erase e₀ := by
          intro a ha
          rw [Finset.mem_erase] at ha
          exact Finset.mem_inter.mpr ⟨ha.2, Finset.mem_erase.mpr ⟨ha.1, Finset.mem_univ a⟩⟩
        have hcard : 1 ≤ ((D.cut S).erase e₀).card := by
          have := Finset.card_erase_le (s := D.cut S) (a := e₀)
          by_cases hmem : e₀ ∈ D.cut S
          · have := Finset.card_erase_add_one hmem; omega
          · rw [Finset.erase_eq_of_notMem hmem]; omega
        exact Finset.card_pos.mp (lt_of_lt_of_le (by omega) (Finset.card_le_card hsub))
      -- Get a simple path from `head e₀` to `tail e₀` avoiding `e₀`.
      rcases D.exists_simple_path_of_weakReach (hconn_erase (D.head e₀) (D.tail e₀)) with
        ⟨vs, es, hvs_nodup, hes_nodup, hhd, hlast, hlen, hH, hstep⟩
      let Q : Finset V := vs.toFinset
      have htQ : D.tail e₀ ∈ Q := by
        rw [List.mem_toFinset]
        exact List.mem_of_getLast? hlast
      have hhQ : D.head e₀ ∈ Q := by
        rw [List.mem_toFinset]
        exact List.mem_of_head? hhd
      have hQ2 : 2 ≤ Q.card := by
        have hsub : ({D.tail e₀, D.head e₀} : Finset V) ⊆ Q := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact htQ
          · rw [Finset.mem_singleton.mp hx']; exact hhQ
        exact Finset.card_pair he₀_ne ▸ Finset.card_le_card hsub
      -- Contract `Q` to `none` in `W := Option {v : V // v ∉ Q}`.
      let W := Option {v : V // v ∉ Q}
      let qMap : V → W := fun v => if hv : v ∈ Q then none else some ⟨v, hv⟩
      have hqSurj : Function.Surjective qMap := by
        intro w
        cases w with
        | none => exact ⟨D.tail e₀, by simp [qMap, htQ]⟩
        | some x => exact ⟨x.1, by simp [qMap, x.2]⟩
      have hWcard : Fintype.card W ≤ m := by
        have hcardW : Fintype.card W = Fintype.card {v : V // v ∉ Q} + 1 :=
          Fintype.card_option
        have hcardC : Fintype.card {v : V // v ∉ Q} + Q.card = Fintype.card V := by
          rw [Fintype.card_subtype_compl, Fintype.card_coe]
          have := Finset.card_le_univ Q
          omega
        omega
      let D' := D.contractMap qMap
      have hD'2ec : D'.IsEdgeConnected 2 := D.contractMap_edgeConnected hqSurj h2ec
      rcases ih D' hWcard hD'2ec with ⟨flip', hstrong'⟩
      -- Orient the cycle `e₀, es[0], ..., es[es.length - 1]` cyclically, keeping `flip'` outside `Q`.
      classical
      let flip : E → Bool := fun a =>
        if a = e₀ then false
        else if h : ∃ i : Fin es.length, es[i.1] = a then
          let i := h.choose
          let u := vs[i.1]'(by omega)
          if D.tail a = u then false else true
        else flip' a
      refine ⟨flip, ?_⟩
      intro S hS
      by_cases hQ_in : Q ⊆ S
      · -- `Q ⊆ S`, so `S` descends to a shore `S'` of `D'`.
        let S' : Finset W := Finset.univ.filter (fun w => ∀ v, qMap v = w → v ∈ S)
        have hpre : preimageFinset qMap S' = S := by
          ext v
          simp only [mem_preimageFinset, S', Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h; exact h v rfl
          · intro hv v' hv'
            by_cases hvQ : v ∈ Q
            · have hv'Q : v' ∈ Q := by
                by_contra hv'nQ
                simp [qMap, hvQ, hv'nQ] at hv'
              exact hQ_in hv'Q
            · have hv'nQ : v' ∉ Q := by
                intro hv'Q
                simp [qMap, hvQ, hv'Q] at hv'
              simp only [qMap, hvQ, hv'nQ, ↓reduceDIte] at hv'
              have hv_eq : v' = v := congrArg Subtype.val (Option.some.inj hv')
              exact hv_eq ▸ hv
        have hS' : IsShore S' := by
          rw [isShore_iff] at hS ⊢
          rcases hS with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
          refine ⟨⟨qMap u, by rw [← mem_preimageFinset, hpre]; exact hu⟩,
                  ⟨qMap v, Finset.mem_compl.mpr ?_⟩⟩
          rw [← mem_preimageFinset, hpre]
          exact Finset.mem_compl.mp hv
        rcases Finset.card_pos.mp (hstrong' S' hS') with ⟨a, ha⟩
        rw [mem_outArcs] at ha
        have ha_not_Q : ¬ (D.tail a ∈ Q ∧ D.head a ∈ Q) := by
          rintro ⟨h1, h2⟩
          have hq1 : qMap (D.tail a) = none := by simp [qMap, h1]
          have hq2 : qMap (D.head a) = none := by simp [qMap, h2]
          simp only [reorient] at ha
          dsimp only [D', contractMap] at ha
          rw [hq1, hq2] at ha
          split_ifs at ha with hf
          · exact ha.2 ha.1
          · exact ha.2 ha.1
        have ha_ne0 : a ≠ e₀ := by
          intro hEq; subst hEq; exact ha_not_Q ⟨htQ, hhQ⟩
        have ha_no_es : ¬ ∃ i : Fin es.length, es[i.1] = a := by
          rintro ⟨i, hi⟩
          have hs := hstep i.1 i.2 (by omega) (by omega)
          rw [hi] at hs
          have h1 : vs[i.1]'(by omega) ∈ Q := List.mem_toFinset.mpr (List.getElem_mem _)
          have h2 : vs[i.1 + 1]'(by omega) ∈ Q := List.mem_toFinset.mpr (List.getElem_mem _)
          rcases hs with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact ha_not_Q ⟨h1' ▸ h1, h2' ▸ h2⟩
          · exact ha_not_Q ⟨h1' ▸ h2, h2' ▸ h1⟩
        have hflip_eq : flip a = flip' a := by simp [flip, ha_ne0, ha_no_es]
        refine Finset.card_pos.mpr ⟨a, ?_⟩
        rw [mem_outArcs]
        simp only [reorient, hflip_eq]
        simp only [reorient] at ha
        dsimp only [D', contractMap] at ha
        split_ifs at ha ⊢ with hf
        · exact ⟨by rw [← hpre, mem_preimageFinset]; exact ha.1,
                 by rw [← hpre, mem_preimageFinset]; exact ha.2⟩
        · exact ⟨by rw [← hpre, mem_preimageFinset]; exact ha.1,
                 by rw [← hpre, mem_preimageFinset]; exact ha.2⟩
      · by_cases hQ_disj : Disjoint Q S
        · -- `Q ∩ S = ∅`, so `S` again descends to a shore `S'` of `D'`.
          let S' : Finset W := Finset.univ.filter (fun w => ∀ v, qMap v = w → v ∈ S)
          have hpre : preimageFinset qMap S' = S := by
            ext v
            simp only [mem_preimageFinset, S', Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro h; exact h v rfl
            · intro hv v' hv'
              have hvQ : v ∉ Q := fun h => Finset.disjoint_left.mp hQ_disj h hv
              have hv'nQ : v' ∉ Q := by
                intro hv'Q
                simp [qMap, hvQ, hv'Q] at hv'
              simp only [qMap, hvQ, hv'nQ, ↓reduceDIte] at hv'
              have hv_eq : v' = v := congrArg Subtype.val (Option.some.inj hv')
              exact hv_eq ▸ hv
          have hS' : IsShore S' := by
            rw [isShore_iff] at hS ⊢
            rcases hS with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
            refine ⟨⟨qMap u, by rw [← mem_preimageFinset, hpre]; exact hu⟩,
                    ⟨qMap v, Finset.mem_compl.mpr ?_⟩⟩
            rw [← mem_preimageFinset, hpre]
            exact Finset.mem_compl.mp hv
          rcases Finset.card_pos.mp (hstrong' S' hS') with ⟨a, ha⟩
          rw [mem_outArcs] at ha
          have ha_not_Q : ¬ (D.tail a ∈ Q ∧ D.head a ∈ Q) := by
            rintro ⟨h1, h2⟩
            have hq1 : qMap (D.tail a) = none := by simp [qMap, h1]
            have hq2 : qMap (D.head a) = none := by simp [qMap, h2]
            simp only [reorient] at ha
            dsimp only [D', contractMap] at ha
            rw [hq1, hq2] at ha
            split_ifs at ha with hf
            · exact ha.2 ha.1
            · exact ha.2 ha.1
          have ha_ne0 : a ≠ e₀ := by
            intro hEq; subst hEq; exact ha_not_Q ⟨htQ, hhQ⟩
          have ha_no_es : ¬ ∃ i : Fin es.length, es[i.1] = a := by
            rintro ⟨i, hi⟩
            have hs := hstep i.1 i.2 (by omega) (by omega)
            rw [hi] at hs
            have h1 : vs[i.1]'(by omega) ∈ Q := List.mem_toFinset.mpr (List.getElem_mem _)
            have h2 : vs[i.1 + 1]'(by omega) ∈ Q := List.mem_toFinset.mpr (List.getElem_mem _)
            rcases hs with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · exact ha_not_Q ⟨h1' ▸ h1, h2' ▸ h2⟩
            · exact ha_not_Q ⟨h1' ▸ h2, h2' ▸ h1⟩
          have hflip_eq : flip a = flip' a := by simp [flip, ha_ne0, ha_no_es]
          refine Finset.card_pos.mpr ⟨a, ?_⟩
          rw [mem_outArcs]
          simp only [reorient, hflip_eq]
          simp only [reorient] at ha
          dsimp only [D', contractMap] at ha
          split_ifs at ha ⊢ with hf
          · exact ⟨by rw [← hpre, mem_preimageFinset]; exact ha.1,
                   by rw [← hpre, mem_preimageFinset]; exact ha.2⟩
          · exact ⟨by rw [← hpre, mem_preimageFinset]; exact ha.1,
                   by rw [← hpre, mem_preimageFinset]; exact ha.2⟩
        · -- `S` splits `Q`, so the directed cycle `e₀, es[0], ..., es[es.length - 1]` leaves `S`!
          have hcycle_step : ∀ (i : ℕ) (hi : i < es.length),
              (D.reorient flip).tail es[i] = vs[i]'(by omega) ∧
              (D.reorient flip).head es[i] = vs[i + 1]'(by omega) := by
            intro i hi
            have ha_ne0 : es[i] ≠ e₀ := Finset.ne_of_mem_erase (hH es[i] (List.getElem_mem hi))
            have hex : ∃ j : Fin es.length, es[j.1] = es[i] := ⟨⟨i, hi⟩, rfl⟩
            have hj_eq : hex.choose = ⟨i, hi⟩ :=
              List.nodup_iff_injective_getElem.mp hes_nodup hex.choose_spec
            have hs := hstep i hi (by omega) (by omega)
            have hne_v : vs[i]'(by omega) ≠ vs[i + 1]'(by omega) := by
              intro hEq
              have hinj := List.nodup_iff_injective_getElem.mp hvs_nodup
              have hfin : (⟨i, by omega⟩ : Fin vs.length) = ⟨i + 1, by omega⟩ := hinj hEq
              have hval : i = i + 1 := congrArg Fin.val hfin
              omega
            have hflip_val : flip es[i] =
                if D.tail es[i] = vs[i]'(by omega) then false else true := by
              simp only [flip, ha_ne0, ↓reduceIte, hex, ↓reduceDIte, hj_eq]
            simp only [reorient, hflip_val]
            rcases hs with ⟨ht, hh⟩ | ⟨ht, hh⟩
            · simp [ht, hh]
            · rw [ht, hh]
              simp [hne_v.symm]
          have hstep_e0 : (D.reorient flip).tail e₀ = D.tail e₀ ∧
              (D.reorient flip).head e₀ = D.head e₀ := by
            simp [reorient, flip]
          -- Either some `es[i]` leaves `S` or `e₀` leaves `S`.
          by_contra hzero
          have hno : ∀ a : E, ¬ ((D.reorient flip).tail a ∈ S ∧ (D.reorient flip).head a ∉ S) := by
            intro a ha
            have ha_mem : a ∈ (D.reorient flip).outArcs S := mem_outArcs.mpr ha
            have hpos : 0 < (D.reorient flip).outDeg S := Finset.card_pos.mpr ⟨a, ha_mem⟩
            omega
          -- Propagation along `es`: `vs[0] ∈ S → ∀ k < vs.length, vs[k] ∈ S`, and reverse via `e₀`.
          have hprop : ∀ k : ℕ, (hk : k < vs.length) →
              vs[k] ∈ S → ∀ j : ℕ, (hj : j < vs.length) → k ≤ j → vs[j] ∈ S := by
            intro k hk hvk j hj hkj
            induction j with
            | zero =>
              have hkeq : k = 0 := by omega
              subst hkeq; exact hvk
            | succ j' ih =>
              by_cases hkj' : k ≤ j'
              · have hvj' : vs[j']'(by omega) ∈ S := ih (by omega) hkj'
                have hst := hcycle_step j' (by omega)
                by_contra hnot
                exact hno es[j'] ⟨hst.1.symm ▸ hvj', hst.2.symm ▸ hnot⟩
              · have hkeq : k = j' + 1 := by omega
                subst hkeq; exact hvk
          have hv0_eq : vs[0]'(by omega) = D.head e₀ := by
            cases vs with
            | nil => simp at hlen
            | cons x xs => simpa using hhd
          have hvlast_eq : vs[es.length]'(by omega) = D.tail e₀ := by
            have hne_vs : vs ≠ [] := by intro h; simp [h] at hlen
            rw [List.getLast?_eq_some_getLast hne_vs, List.getLast_eq_getElem] at hlast
            have := Option.some.inj hlast
            simpa [hlen] using this
          -- Since `¬ Disjoint Q S`, some `vs[k] ∈ S`.
          rw [Finset.not_disjoint_iff] at hQ_disj
          rcases hQ_disj with ⟨u, huQ, huS⟩
          rcases List.getElem_of_mem (List.mem_toFinset.mp huQ) with ⟨k, hk, rfl⟩
          have hlast_in : D.tail e₀ ∈ S := by
            rw [← hvlast_eq]
            exact hprop k hk huS es.length (by omega) (by omega)
          have hhead_in : D.head e₀ ∈ S := by
            by_contra hnot
            exact hno e₀ ⟨hstep_e0.1.symm ▸ hlast_in, hstep_e0.2.symm ▸ hnot⟩
          have hall_in : Q ⊆ S := by
            intro w hw
            rcases List.getElem_of_mem (List.mem_toFinset.mp hw) with ⟨j, hj, rfl⟩
            exact hprop 0 (by omega) (hv0_eq.symm ▸ hhead_in) j hj (Nat.zero_le j)
          exact hQ_in hall_in

/-- Robbins' strong orientation theorem for 2-edge-connected finite digraphs. -/
theorem exists_strong_orientation_of_two_ec {D : Digraph V E} (h2ec : D.IsEdgeConnected 2) :
    ∃ flip : E → Bool, D.IsStrongOrientation flip :=
  exists_strong_orientation_of_two_ec_aux (Fintype.card V) D le_rfl h2ec

/-- Base case `k = 2` (Lemma 2.1): if every dicut of `D` has size at least 2, then `D` packs
2 arc-disjoint dijoins. -/
theorem packsDijoins_two_of_dicut_ge_two {D : Digraph V E}
    (h2 : ∀ I : Finset V, D.IsDicutShore I → 2 ≤ D.cutDeg I) :
    D.PacksDijoins 2 := by
  rw [D.packsDijoins_iff_exists_coloring (by decide)]
  apply D.exists_dijoinColoring_of_comps (by decide)
  intro C hC
  have hconn : (D.induce C).IsWeaklyConnectedGraph := D.isWeaklyConnectedGraph_induce_comp hC
  have h2ec : (D.induce C).IsEdgeConnected 2 := by
    intro S hS
    have h1 : 1 ≤ (D.induce C).cutDeg S :=
      ((D.induce C).isWeaklyConnectedGraph_iff_edgeConnected_one).mp hconn S hS
    by_contra hlt
    have hEq1 : (D.induce C).cutDeg S = 1 := by omega
    rw [cutDeg_eq_outDeg_add_inDeg] at hEq1
    by_cases hin0 : (D.induce C).inDeg S = 0
    · have hdic : (D.induce C).IsDicutShore S := ⟨⟨hS, hin0⟩, by omega⟩
      have hlift := D.induce_dicut_lift hC hdic
      have := h2 _ hlift.1
      rw [hlift.2, cutDeg_eq_outDeg_add_inDeg] at this
      omega
    · have hout0 : (D.induce C).outDeg S = 0 := by omega
      have hdic : (D.induce C).IsDicutShore Sᶜ := by
        refine ⟨⟨isShore_compl.mpr hS, ?_⟩, ?_⟩
        · simpa using hout0
        · rw [outDeg_compl]; omega
      have hlift := D.induce_dicut_lift hC hdic
      have := h2 _ hlift.1
      rw [hlift.2, cutDeg_compl, cutDeg_eq_outDeg_add_inDeg] at this
      omega
  rcases exists_strong_orientation_of_two_ec h2ec with ⟨flip, hstrong⟩
  refine ⟨fun e => if flip e then ⟨1, by decide⟩ else ⟨0, by decide⟩, ?_⟩
  intro I hI i
  have hS : IsShore I := hI.1.1
  fin_cases i
  · -- Color 0: an arc of `(D.induce C).reorient flip` leaving `I` must have `flip e = false`
    -- (since `I` has no entering arcs in `D.induce C`).
    rcases Finset.card_pos.mp (hstrong I hS) with ⟨e, he⟩
    rw [mem_outArcs] at he
    have hflip : flip e = false := by
      by_contra htrue
      have hf : flip e = true := by cases h : flip e <;> simp_all
      simp only [reorient, hf, ↓reduceIte] at he
      have he_in : e ∈ (D.induce C).inArcs I := mem_inArcs.mpr ⟨he.2, he.1⟩
      have hpos : 0 < (D.induce C).inDeg I := Finset.card_pos.mpr ⟨e, he_in⟩
      have hzero := hI.1.2
      omega
    simp only [reorient, hflip, Bool.false_eq_true, ↓reduceIte] at he
    refine ⟨e, mem_cut.mpr (Or.inl he), ?_⟩
    simp [hflip]
  · -- Color 1: an arc of `(D.induce C).reorient flip` leaving `Iᶜ` must have `flip e = true`.
    rcases Finset.card_pos.mp (hstrong Iᶜ (isShore_compl.mpr hS)) with ⟨e, he⟩
    rw [mem_outArcs] at he
    simp only [Finset.mem_compl, not_not] at he
    have hflip : flip e = true := by
      by_contra hfalse
      have hf : flip e = false := by cases h : flip e <;> simp_all
      simp only [reorient, hf, Bool.false_eq_true, ↓reduceIte] at he
      have he_in : e ∈ (D.induce C).inArcs I := mem_inArcs.mpr he
      have hpos : 0 < (D.induce C).inDeg I := Finset.card_pos.mpr ⟨e, he_in⟩
      have hzero := hI.1.2
      omega
    simp only [reorient, hflip, ↓reduceIte] at he
    refine ⟨e, mem_cut.mpr (Or.inl ⟨he.2, he.1⟩), ?_⟩
    simp [hflip]

/-- Lemma 2.1 (Base case `k = 2`): every finite digraph with `τ(D) ≥ 2` satisfies `ν(D) ≥ 2`. -/
theorem lem_base_two {D : Digraph V E} (hD : D.HasDicut) (htau : 2 ≤ D.tau) : 2 ≤ D.nu := by
  rw [D.le_nu_iff hD]
  exact D.packsDijoins_two_of_dicut_ge_two ((D.le_tau_iff hD).mp htau)

end FiniteConnectivity

end Digraph

end WoodallStrictQuarter
