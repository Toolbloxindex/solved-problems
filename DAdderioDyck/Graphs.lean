module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Basic

/-!
# Labelled Graphs: Co-Comparability, Interval, Dyck, and Hessenberg Functions

This module defines the labelled simple graph hierarchy of Section 2.1 of the manuscript:
- naturally labelled co-comparability graphs (`IsCoComp`),
- naturally labelled interval graphs (`IsIntervalGraph`),
- Dyck / unit-interval graphs (`IsDyckGraph`) and graph reversal (`graphFlip`),
- Hessenberg functions (`HessenbergFn`) and their bijection with Dyck graphs,
- ordered disjoint unions of contiguous cliques (`IsCliqueUnion`, `cliqueUnionGraph`),
- standardized induced subgraphs (`inducedGraph`).
-/

@[expose] public section

namespace DAdderioDyck

/-- A labelled simple graph on `Fin n` (corresponding to `[n] = {1, ..., n}` with 0-indexing). -/
abbrev LabelledGraph (n : ℕ) := SimpleGraph (Fin n)

/-- The induced poset strict order `u <_P v ↔ u < v ∧ ¬ G.Adj u v`. -/
def ltP {n : ℕ} (G : LabelledGraph n) (u v : Fin n) : Prop :=
  u < v ∧ ¬ G.Adj u v

instance ltP.decidableRel {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] :
    DecidableRel (ltP G) :=
  fun u v => inferInstanceAs (Decidable (u < v ∧ ¬ G.Adj u v))

/-- A labelled simple graph is a naturally labelled co-comparability graph if `<_P` is transitive. -/
def IsCoComp {n : ℕ} (G : LabelledGraph n) : Prop :=
  ∀ i j k : Fin n, i < j → j < k → ¬ G.Adj i j → ¬ G.Adj j k → ¬ G.Adj i k

/-- A labelled simple graph is an interval graph (`G ∈ IG_n`) if edges close leftward at their
right endpoint: `i < k ≤ j` and `G.Adj i j` imply `G.Adj i k`. -/
def IsIntervalGraph {n : ℕ} (G : LabelledGraph n) : Prop :=
  ∀ i k j : Fin n, i < k → k ≤ j → G.Adj i j → G.Adj i k

/-- The vertex-order reversal `G^{flip}` of a labelled graph on `Fin n`. -/
def graphFlip {n : ℕ} (G : LabelledGraph n) : LabelledGraph n where
  Adj u v := G.Adj (Fin.rev u) (Fin.rev v)
  symm := ⟨fun _ _ h => G.symm.symm _ _ h⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩

instance graphFlip.decidableRel {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] :
    DecidableRel (graphFlip G).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj (Fin.rev u) (Fin.rev v)))

@[simp]
lemma graphFlip_adj {n : ℕ} (G : LabelledGraph n) (u v : Fin n) :
    (graphFlip G).Adj u v ↔ G.Adj (Fin.rev u) (Fin.rev v) := Iff.rfl

@[simp]
lemma graphFlip_flip {n : ℕ} (G : LabelledGraph n) :
    graphFlip (graphFlip G) = G := by
  ext u v
  simp [graphFlip]

/-- A Dyck graph (`G ∈ DG_n`) is an interval graph whose flip is also an interval graph. -/
def IsDyckGraph {n : ℕ} (G : LabelledGraph n) : Prop :=
  IsIntervalGraph G ∧ IsIntervalGraph (graphFlip G)

lemma ltP_irrefl {n : ℕ} (G : LabelledGraph n) (u : Fin n) : ¬ ltP G u u :=
  fun h => lt_irrefl u h.1

lemma ltP_asymm {n : ℕ} (G : LabelledGraph n) {u v : Fin n} (h : ltP G u v) : ¬ ltP G v u :=
  fun h' => lt_asymm h.1 h'.1

lemma ltP_trans {n : ℕ} {G : LabelledGraph n} (hG : IsCoComp G) {u v w : Fin n}
    (h1 : ltP G u v) (h2 : ltP G v w) : ltP G u w :=
  ⟨lt_trans h1.1 h2.1, hG u v w h1.1 h2.1 h1.2 h2.2⟩

lemma ltP_iff_of_cocomp_trans {n : ℕ} (G : LabelledGraph n) :
    IsCoComp G ↔ ∀ u v w : Fin n, ltP G u v → ltP G v w → ltP G u w := by
  constructor
  · intro hG u v w h1 h2
    exact ltP_trans hG h1 h2
  · intro h i j k hij hjk h1 h2
    exact (h i j k ⟨hij, h1⟩ ⟨hjk, h2⟩).2

lemma IsIntervalGraph.toCoComp {n : ℕ} {G : LabelledGraph n} (hG : IsIntervalGraph G) :
    IsCoComp G := by
  intro i j k hij hjk h1 _ h3
  exact h1 (hG i j k hij (le_of_lt hjk) h3)

lemma IsDyckGraph.toInterval {n : ℕ} {G : LabelledGraph n} (hG : IsDyckGraph G) :
    IsIntervalGraph G := hG.1

lemma IsDyckGraph.toCoComp {n : ℕ} {G : LabelledGraph n} (hG : IsDyckGraph G) :
    IsCoComp G := hG.1.toCoComp

lemma IsDyckGraph.flip {n : ℕ} {G : LabelledGraph n} (hG : IsDyckGraph G) :
    IsDyckGraph (graphFlip G) := by
  refine ⟨hG.2, ?_⟩
  rw [graphFlip_flip]
  exact hG.1

lemma isDyckGraph_iff_between {n : ℕ} (G : LabelledGraph n) :
    IsDyckGraph G ↔ ∀ i k j : Fin n, i < k → k < j → G.Adj i j → G.Adj i k ∧ G.Adj k j := by
  constructor
  · intro ⟨h1, h2⟩ i k j hik hkj hij
    refine ⟨h1 i k j hik (le_of_lt hkj) hij, ?_⟩
    have hjk_rev : Fin.rev j < Fin.rev k := Fin.rev_lt_rev.mpr hkj
    have hki_rev : Fin.rev k ≤ Fin.rev i := Fin.rev_le_rev.mpr (le_of_lt hik)
    have hji_flip : (graphFlip G).Adj (Fin.rev j) (Fin.rev i) := by
      simpa [graphFlip] using G.symm.symm _ _ hij
    have hjk_flip := h2 (Fin.rev j) (Fin.rev k) (Fin.rev i) hjk_rev hki_rev hji_flip
    simpa [graphFlip] using G.symm.symm _ _ hjk_flip
  · intro h
    constructor
    · intro i k j hik hkj hij
      rcases eq_or_lt_of_le hkj with rfl | hlt
      · exact hij
      · exact (h i k j hik hlt hij).1
    · intro i k j hik hkj hij
      rcases eq_or_lt_of_le hkj with rfl | hlt
      · exact hij
      · have hj' : Fin.rev j < Fin.rev k := Fin.rev_lt_rev.mpr hlt
        have hk' : Fin.rev k < Fin.rev i := Fin.rev_lt_rev.mpr hik
        have hij' : G.Adj (Fin.rev j) (Fin.rev i) := G.symm.symm _ _ hij
        have hki := (h (Fin.rev j) (Fin.rev k) (Fin.rev i) hj' hk' hij').2
        exact G.symm.symm _ _ hki

lemma isDyckGraph_of_lt_lt {n : ℕ} {G : LabelledGraph n} (hG : IsDyckGraph G)
    {i k j : Fin n} (hik : i < k) (hkj : k < j) (hij : G.Adj i j) :
    G.Adj i k ∧ G.Adj k j :=
  (isDyckGraph_iff_between G).mp hG i k j hik hkj hij

/-! ## Hessenberg Functions and Bijection with Dyck Graphs -/

/-- A Hessenberg function `h : Fin n → Fin n` is monotone with `i ≤ h i` for all `i`. -/
@[ext]
structure HessenbergFn (n : ℕ) where
  toFun : Fin n → Fin n
  monotone : Monotone toFun
  ge_self : ∀ i : Fin n, i ≤ toFun i

instance {n : ℕ} : CoeFun (HessenbergFn n) (fun _ => Fin n → Fin n) where
  coe := HessenbergFn.toFun

instance {n : ℕ} : DecidableEq (HessenbergFn n) :=
  fun a b => decidable_of_iff (a.toFun = b.toFun) ⟨fun h => HessenbergFn.ext h, congrArg _⟩

/-- The Dyck graph associated to a Hessenberg function `h`. -/
def dyckGraphOfHessenberg {n : ℕ} (h : HessenbergFn n) : LabelledGraph n where
  Adj u v := (u < v ∧ v ≤ h u) ∨ (v < u ∧ u ≤ h v)
  symm := ⟨fun _ _ h' => h'.symm⟩
  loopless := ⟨fun _ h' => by
    rcases h' with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> exact lt_irrefl _ hlt⟩

instance dyckGraphOfHessenberg.decidableRel {n : ℕ} (h : HessenbergFn n) :
    DecidableRel (dyckGraphOfHessenberg h).Adj :=
  fun u v => inferInstanceAs (Decidable ((u < v ∧ v ≤ h u) ∨ (v < u ∧ u ≤ h v)))

lemma dyckGraphOfHessenberg_adj_of_lt {n : ℕ} (h : HessenbergFn n) {u v : Fin n} (huv : u < v) :
    (dyckGraphOfHessenberg h).Adj u v ↔ v ≤ h u := by
  simp only [dyckGraphOfHessenberg, huv, true_and, not_lt_of_gt huv, false_and, or_false]

lemma isDyckGraph_ofHessenberg {n : ℕ} (h : HessenbergFn n) :
    IsDyckGraph (dyckGraphOfHessenberg h) := by
  rw [isDyckGraph_iff_between]
  intro i k j hik hkj hij
  rw [dyckGraphOfHessenberg_adj_of_lt h (lt_trans hik hkj)] at hij
  rw [dyckGraphOfHessenberg_adj_of_lt h hik, dyckGraphOfHessenberg_adj_of_lt h hkj]
  exact ⟨le_trans (le_of_lt hkj) hij, le_trans hij (h.monotone (le_of_lt hik))⟩

/-- Extract the Hessenberg function of a Dyck graph. -/
def hessenbergOfDyck {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] (hG : IsDyckGraph G) :
    HessenbergFn n where
  toFun i :=
    (Finset.univ.filter (fun j : Fin n => i = j ∨ (i < j ∧ G.Adj i j))).max'
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl rfl⟩⟩
  monotone := by
    intro a b hab
    apply Finset.max'_le
    intro j hj
    rw [Finset.mem_filter] at hj
    rcases le_or_gt j b with hjb | hbj
    · exact le_trans hjb
        (Finset.le_max' _ b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, Or.inl rfl⟩))
    · rcases hj.2 with rfl | ⟨_, haj⟩
      · exact absurd hbj (not_lt_of_ge hab)
      · by_cases heq : a = b
        · subst heq
          exact Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inr ⟨hbj, haj⟩⟩)
        · have hab' : a < b := lt_of_le_of_ne hab heq
          have hbj_adj : G.Adj b j := (isDyckGraph_of_lt_lt hG hab' hbj haj).2
          exact Finset.le_max' _ j
            (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inr ⟨hbj, hbj_adj⟩⟩)
  ge_self := by
    intro i
    exact Finset.le_max' _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl rfl⟩)

lemma dyckGraphOfHessenberg_hessenbergOfDyck {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    (hG : IsDyckGraph G) :
    dyckGraphOfHessenberg (hessenbergOfDyck G hG) = G := by
  ext u v
  rcases lt_trichotomy u v with huv | rfl | hvu
  · rw [dyckGraphOfHessenberg_adj_of_lt _ huv]
    constructor
    · intro hle
      set S := Finset.univ.filter (fun j : Fin n => u = j ∨ (u < j ∧ G.Adj u j))
      have hne : S.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inl rfl⟩⟩
      have hmem : S.max' hne ∈ S := Finset.max'_mem S hne
      rw [Finset.mem_filter] at hmem
      rcases hmem.2 with hu_eq | ⟨_, hadj⟩
      · have : v ≤ u := by simpa [hessenbergOfDyck, S, ← hu_eq] using hle
        exact absurd this (not_le_of_gt huv)
      · exact hG.1 u v (S.max' hne) huv hle hadj
    · intro hadj
      exact Finset.le_max' _ v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, Or.inr ⟨huv, hadj⟩⟩)
  · simp [dyckGraphOfHessenberg]
  · rw [SimpleGraph.adj_comm, dyckGraphOfHessenberg_adj_of_lt _ hvu, SimpleGraph.adj_comm]
    constructor
    · intro hle
      set S := Finset.univ.filter (fun j : Fin n => v = j ∨ (v < j ∧ G.Adj v j))
      have hne : S.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, Or.inl rfl⟩⟩
      have hmem : S.max' hne ∈ S := Finset.max'_mem S hne
      rw [Finset.mem_filter] at hmem
      rcases hmem.2 with hv_eq | ⟨_, hadj⟩
      · have : u ≤ v := by simpa [hessenbergOfDyck, S, ← hv_eq] using hle
        exact absurd this (not_le_of_gt hvu)
      · exact hG.1 v u (S.max' hne) hvu hle hadj
    · intro hadj
      exact Finset.le_max' _ u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inr ⟨hvu, hadj⟩⟩)

lemma hessenbergOfDyck_dyckGraphOfHessenberg {n : ℕ} (h : HessenbergFn n) :
    hessenbergOfDyck (dyckGraphOfHessenberg h) (isDyckGraph_ofHessenberg h) = h := by
  refine HessenbergFn.ext (funext fun i => ?_)
  apply le_antisymm
  · unfold hessenbergOfDyck
    dsimp only
    apply Finset.max'_le
    intro j hj
    rw [Finset.mem_filter] at hj
    rcases hj.2 with rfl | ⟨hij, hadj⟩
    · exact h.ge_self i
    · exact (dyckGraphOfHessenberg_adj_of_lt h hij).mp hadj
  · rcases eq_or_lt_of_le (h.ge_self i) with heq | hlt
    · exact Finset.le_max' _ (h i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl heq⟩)
    · exact Finset.le_max' _ (h i)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Or.inr ⟨hlt, (dyckGraphOfHessenberg_adj_of_lt h hlt).mpr le_rfl⟩⟩)

lemma dyckGraphOfHessenberg_injective {n : ℕ} :
    Function.Injective (dyckGraphOfHessenberg (n := n)) := by
  intro h1 h2 heq
  rw [← hessenbergOfDyck_dyckGraphOfHessenberg h1, ← hessenbergOfDyck_dyckGraphOfHessenberg h2]
  ext i
  simp only [hessenbergOfDyck, heq]

/-- Bijection between Hessenberg functions on `Fin n` and Dyck graphs on `Fin n`. -/
noncomputable def hessenbergEquivDyck (n : ℕ) :
    HessenbergFn n ≃ { G : LabelledGraph n // IsDyckGraph G } where
  toFun h := ⟨dyckGraphOfHessenberg h, isDyckGraph_ofHessenberg h⟩
  invFun G :=
    letI := Classical.decRel G.1.Adj
    hessenbergOfDyck G.1 G.2
  left_inv h := by
    dsimp only
    apply dyckGraphOfHessenberg_injective
    let _ := Classical.decRel (dyckGraphOfHessenberg h).Adj
    exact dyckGraphOfHessenberg_hessenbergOfDyck (dyckGraphOfHessenberg h)
      (isDyckGraph_ofHessenberg h)
  right_inv G := by
    apply Subtype.ext
    dsimp only
    let _ := Classical.decRel G.1.Adj
    exact dyckGraphOfHessenberg_hessenbergOfDyck G.1 G.2

/-- The flip of a Hessenberg function, corresponding to `graphFlip` on its Dyck graph. -/
def hessenbergFlip {n : ℕ} (h : HessenbergFn n) : HessenbergFn n :=
  hessenbergOfDyck (graphFlip (dyckGraphOfHessenberg h)) (isDyckGraph_ofHessenberg h).flip

lemma dyckGraphOfHessenberg_flip {n : ℕ} (h : HessenbergFn n) :
    dyckGraphOfHessenberg (hessenbergFlip h) = graphFlip (dyckGraphOfHessenberg h) :=
  dyckGraphOfHessenberg_hessenbergOfDyck _ _

@[simp]
lemma hessenbergFlip_flip {n : ℕ} (h : HessenbergFn n) :
    hessenbergFlip (hessenbergFlip h) = h := by
  apply dyckGraphOfHessenberg_injective
  rw [dyckGraphOfHessenberg_flip, dyckGraphOfHessenberg_flip, graphFlip_flip]

/-! ## Disjoint Unions of Contiguous Cliques -/

/-- A Hessenberg function represents a disjoint union of contiguous cliques iff `h ∘ h = h`. -/
def IsCliqueUnion {n : ℕ} (h : HessenbergFn n) : Prop :=
  ∀ i : Fin n, h (h i) = h i

/-- Clique index of `v : ℕ` given a list of positive clique sizes:
the smallest `c` such that `v < m_0 + ... + m_c`. -/
def cliqueIndexOf (m : List ℕ) (v : ℕ) : ℕ :=
  match m with
  | [] => 0
  | a :: rest => if v < a then 0 else 1 + cliqueIndexOf rest (v - a)

lemma cliqueIndexOf_lt {m : List ℕ} {v : ℕ} (hv : v < m.sum) :
    cliqueIndexOf m v < m.length := by
  induction m generalizing v with
  | nil => simp at hv
  | cons a rest ih =>
    simp only [cliqueIndexOf, List.length_cons]
    split_ifs with h
    · exact Nat.zero_lt_succ _
    · have hv' : v - a < rest.sum := by
        simp only [List.sum_cons] at hv
        omega
      have := ih hv'
      omega

lemma cliqueIndexOf_mono (m : List ℕ) {u v : ℕ} (huv : u ≤ v) :
    cliqueIndexOf m u ≤ cliqueIndexOf m v := by
  induction m generalizing u v with
  | nil => simp [cliqueIndexOf]
  | cons a rest ih =>
    simp only [cliqueIndexOf]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact Nat.zero_le _
    · omega
    · have := ih (Nat.sub_le_sub_right huv a)
      omega

/-- The ordered disjoint union of contiguous cliques `K_{m_1} ⊔ ... ⊔ K_{m_r}` on `Fin n`. -/
def cliqueUnionGraph {n : ℕ} (m : List ℕ) : LabelledGraph n where
  Adj u v := u ≠ v ∧ cliqueIndexOf m u.val = cliqueIndexOf m v.val
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance cliqueUnionGraph.decidableRel {n : ℕ} (m : List ℕ) :
    DecidableRel (cliqueUnionGraph (n := n) m).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ cliqueIndexOf m u.val = cliqueIndexOf m v.val))

lemma isDyckGraph_cliqueUnionGraph {n : ℕ} (m : List ℕ) :
    IsDyckGraph (cliqueUnionGraph (n := n) m) := by
  rw [isDyckGraph_iff_between]
  intro i k j hik hkj ⟨_, hij⟩
  have h1 : cliqueIndexOf m i.val ≤ cliqueIndexOf m k.val := cliqueIndexOf_mono m (le_of_lt hik)
  have h2 : cliqueIndexOf m k.val ≤ cliqueIndexOf m j.val := cliqueIndexOf_mono m (le_of_lt hkj)
  have heq1 : cliqueIndexOf m i.val = cliqueIndexOf m k.val := le_antisymm h1 (hij ▸ h2)
  have heq2 : cliqueIndexOf m k.val = cliqueIndexOf m j.val := heq1.symm.trans hij
  exact ⟨⟨ne_of_lt hik, heq1⟩, ⟨ne_of_lt hkj, heq2⟩⟩

lemma isCliqueUnion_hessenbergOfDyck_cliqueUnion {n : ℕ} (m : List ℕ) :
    IsCliqueUnion (hessenbergOfDyck (cliqueUnionGraph (n := n) m) (isDyckGraph_cliqueUnionGraph m)) := by
  set G := cliqueUnionGraph (n := n) m
  set h := hessenbergOfDyck G (isDyckGraph_cliqueUnionGraph m)
  intro i
  apply le_antisymm
  · have h_hi : cliqueIndexOf m i.val = cliqueIndexOf m (h i).val := by
      rcases eq_or_lt_of_le (h.ge_self i) with heq | hlt
      · rw [← heq]
      · have hadj : (dyckGraphOfHessenberg h).Adj i (h i) :=
          (dyckGraphOfHessenberg_adj_of_lt h hlt).mpr le_rfl
        rw [dyckGraphOfHessenberg_hessenbergOfDyck] at hadj
        exact hadj.2
    have h_hhi : cliqueIndexOf m (h i).val = cliqueIndexOf m (h (h i)).val := by
      rcases eq_or_lt_of_le (h.ge_self (h i)) with heq | hlt
      · rw [← heq]
      · have hadj : (dyckGraphOfHessenberg h).Adj (h i) (h (h i)) :=
          (dyckGraphOfHessenberg_adj_of_lt h hlt).mpr le_rfl
        rw [dyckGraphOfHessenberg_hessenbergOfDyck] at hadj
        exact hadj.2
    rcases eq_or_lt_of_le (le_trans (h.ge_self i) (h.ge_self (h i))) with heq | hlt
    · rw [← heq]
      exact h.ge_self i
    · have hadj : G.Adj i (h (h i)) := ⟨ne_of_lt hlt, h_hi.trans h_hhi⟩
      rw [← dyckGraphOfHessenberg_hessenbergOfDyck G (isDyckGraph_cliqueUnionGraph m)] at hadj
      exact (dyckGraphOfHessenberg_adj_of_lt h hlt).mp hadj
  · exact h.ge_self (h i)

/-- Every idempotent Hessenberg function (`IsCliqueUnion h`) has `dyckGraphOfHessenberg h` equal to
`cliqueUnionGraph m` for an explicit list `m` of positive integers summing to `n`. -/
lemma exists_cliqueUnionGraph_of_isCliqueUnion {n : ℕ} (h : HessenbergFn n)
    (hh : IsCliqueUnion h) :
    ∃ (m : List ℕ), (∀ x ∈ m, 0 < x) ∧ m.sum = n ∧
      dyckGraphOfHessenberg h = cliqueUnionGraph m := by
  suffices aux : ∀ (k : ℕ) (hk : k ≤ n),
      (∀ (i : Fin n), i.val < k → (h i).val < k) →
      ∃ (m : List ℕ), (∀ x ∈ m, 0 < x) ∧ m.sum = n - k ∧
        ∀ (u v : Fin n), k ≤ u.val → k ≤ v.val →
          (cliqueIndexOf m (u.val - k) = cliqueIndexOf m (v.val - k) ↔ h u = h v) by
    obtain ⟨m, hpos, hsum, hiff⟩ := aux 0 (Nat.zero_le n) (fun _ hi => absurd hi (Nat.not_lt_zero _))
    refine ⟨m, hpos, by simpa using hsum, ?_⟩
    ext u v
    simp only [cliqueUnionGraph]
    have hiff_uv := hiff u v (Nat.zero_le _) (Nat.zero_le _)
    simp only [Nat.sub_zero] at hiff_uv
    rw [hiff_uv]
    rcases lt_trichotomy u v with huv | rfl | hvu
    · rw [dyckGraphOfHessenberg_adj_of_lt h huv]
      constructor
      · intro hle
        refine ⟨ne_of_lt huv, le_antisymm (h.monotone (le_of_lt huv)) ?_⟩
        calc h v ≤ h (h u) := h.monotone hle
          _ = h u := hh u
      · intro ⟨_, heq⟩
        rw [heq]
        exact h.ge_self v
    · simp [dyckGraphOfHessenberg]
    · rw [SimpleGraph.adj_comm, dyckGraphOfHessenberg_adj_of_lt h hvu]
      constructor
      · intro hle
        refine ⟨ne_of_gt hvu, le_antisymm ?_ (h.monotone (le_of_lt hvu))⟩
        calc h u ≤ h (h v) := h.monotone hle
          _ = h v := hh v
      · intro ⟨_, heq⟩
        rw [← heq]
        exact h.ge_self u
  intro k
  induction hn : n - k using Nat.strong_induction_on generalizing k with
  | _ d ih =>
    intro hk hclosed
    by_cases hkn : k = n
    · refine ⟨[], by simp, by simp only [List.sum_nil]; omega, ?_⟩
      intro u _ hu _
      omega
    · have hklt : k < n := lt_of_le_of_ne hk hkn
      let fk : Fin n := ⟨k, hklt⟩
      let r : ℕ := (h fk).val
      have hr_ge : k ≤ r := h.ge_self fk
      have hr_lt : r < n := (h fk).isLt
      let a : ℕ := r - k + 1
      have ha_pos : 0 < a := Nat.succ_pos _
      have hk'_le : r + 1 ≤ n := hr_lt
      have hclosed' : ∀ i : Fin n, i.val < r + 1 → (h i).val < r + 1 := by
        intro i hi
        by_cases hik : i.val < k
        · exact lt_of_lt_of_le (hclosed i hik) (by omega)
        · have hfk_le : fk ≤ i := by show k ≤ i.val; omega
          have hi_le : i ≤ h fk := by show i.val ≤ r; omega
          have : h i ≤ h (h fk) := h.monotone hi_le
          rw [hh fk] at this
          exact Nat.lt_succ_of_le this
      have hd' : n - (r + 1) < d := by omega
      obtain ⟨rest, hrest_pos, hrest_sum, hrest_iff⟩ :=
        ih (n - (r + 1)) hd' (r + 1) rfl hk'_le hclosed'
      refine ⟨a :: rest, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact ha_pos
        · exact hrest_pos x hmem
      · simp only [List.sum_cons, hrest_sum]
        omega
      · intro u v hu hv
        have hblock : ∀ w : Fin n, k ≤ w.val → w.val ≤ r → h w = h fk := by
          intro w hkw hwr
          have h1 : h fk ≤ h w := h.monotone (show fk ≤ w from hkw)
          have h2 : h w ≤ h (h fk) := h.monotone (show w ≤ h fk from hwr)
          rw [hh fk] at h2
          exact le_antisymm h2 h1
        have hout : ∀ w : Fin n, r < w.val → h fk < h w := by
          intro w hwr
          exact lt_of_lt_of_le (show h fk < w from hwr) (h.ge_self w)
        simp only [cliqueIndexOf]
        split_ifs with hu_in hv_in hv_in
        · have hur : u.val ≤ r := by omega
          have hvr : v.val ≤ r := by omega
          simp [hblock u hu hur, hblock v hv hvr]
        · have hur : u.val ≤ r := by omega
          have hvr : r < v.val := by omega
          rw [hblock u hu hur]
          constructor
          · intro h0; omega
          · intro heq; exact absurd heq (ne_of_lt (hout v hvr))
        · have hur : r < u.val := by omega
          have hvr : v.val ≤ r := by omega
          rw [hblock v hv hvr]
          constructor
          · intro h0; omega
          · intro heq; exact absurd heq.symm (ne_of_lt (hout u hur))
        · have hur : r + 1 ≤ u.val := by omega
          have hvr : r + 1 ≤ v.val := by omega
          have hsub_u : u.val - k - a = u.val - (r + 1) := by omega
          have hsub_v : v.val - k - a = v.val - (r + 1) := by omega
          rw [hsub_u, hsub_v]
          constructor
          · intro h1
            exact (hrest_iff u v hur hvr).mp (Nat.add_left_cancel h1)
          · intro h1
            exact congrArg (1 + ·) ((hrest_iff u v hur hvr).mpr h1)

/-! ## Standardized Induced Subgraphs -/

/-- The induced subgraph of `G` on `S : Finset (Fin n)`, standardized onto `Fin m`
given `hm : S.card = m` in strictly increasing order of vertices. -/
def inducedGraph {n m : ℕ} (G : LabelledGraph n) (S : Finset (Fin n)) (hm : S.card = m) :
    LabelledGraph m where
  Adj i j := G.Adj (S.orderEmbOfFin hm i) (S.orderEmbOfFin hm j)
  symm := ⟨fun _ _ h => G.symm.symm _ _ h⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩

instance inducedGraph.decidableRel {n m : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (hm : S.card = m) : DecidableRel (inducedGraph G S hm).Adj :=
  fun i j => inferInstanceAs (Decidable (G.Adj (S.orderEmbOfFin hm i) (S.orderEmbOfFin hm j)))

lemma isDyckGraph_induced {n m : ℕ} {G : LabelledGraph n} (hG : IsDyckGraph G)
    (S : Finset (Fin n)) (hm : S.card = m) : IsDyckGraph (inducedGraph G S hm) := by
  rw [isDyckGraph_iff_between]
  intro i k j hik hkj hij
  let e := S.orderEmbOfFin hm
  exact isDyckGraph_of_lt_lt hG (e.strictMono hik) (e.strictMono hkj) hij

/-- The vertex-reversal of a finset `S ⊆ Fin n`. -/
def revFinset {n : ℕ} (S : Finset (Fin n)) : Finset (Fin n) :=
  S.map ⟨Fin.rev, Fin.rev_injective⟩

@[simp]
lemma revFinset_card {n : ℕ} (S : Finset (Fin n)) : (revFinset S).card = S.card :=
  Finset.card_map _

@[simp]
lemma mem_revFinset {n : ℕ} {S : Finset (Fin n)} {x : Fin n} :
    x ∈ revFinset S ↔ Fin.rev x ∈ S := by
  simp only [revFinset, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa using hy
  · intro hx; exact ⟨Fin.rev x, hx, Fin.rev_rev x⟩

lemma orderEmbOfFin_revFinset {n m : ℕ} (S : Finset (Fin n)) (hm : S.card = m) (i : Fin m) :
    (revFinset S).orderEmbOfFin ((revFinset_card S).trans hm) i =
      Fin.rev (S.orderEmbOfFin hm (Fin.rev i)) := by
  let g : Fin m → Fin n := fun j => Fin.rev (S.orderEmbOfFin hm (Fin.rev j))
  have hg_mono : StrictMono g := fun a b hab =>
    Fin.rev_lt_rev.mpr ((S.orderEmbOfFin hm).strictMono (Fin.rev_lt_rev.mpr hab))
  have hg_mem : ∀ j : Fin m, g j ∈ revFinset S := by
    intro j
    rw [mem_revFinset]
    simp only [g, Fin.rev_rev]
    exact Finset.orderEmbOfFin_mem S hm (Fin.rev j)
  have heq : g = (revFinset S).orderEmbOfFin ((revFinset_card S).trans hm) :=
    Finset.orderEmbOfFin_unique ((revFinset_card S).trans hm) hg_mem hg_mono
  exact (congrFun heq i).symm

lemma inducedGraph_graphFlip {n m : ℕ} (G : LabelledGraph n) (S : Finset (Fin n))
    (hm : S.card = m) :
    inducedGraph (graphFlip G) S hm =
      graphFlip (inducedGraph G (revFinset S) ((revFinset_card S).trans hm)) := by
  ext i j
  simp only [inducedGraph, graphFlip]
  rw [orderEmbOfFin_revFinset S hm (Fin.rev i), orderEmbOfFin_revFinset S hm (Fin.rev j),
      Fin.rev_rev, Fin.rev_rev]

end DAdderioDyck
