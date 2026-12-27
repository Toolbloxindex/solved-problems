module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity

/-!
# Rooted Topological Trees, Leaf-Induced Subtrees, and Copy Counts

This module defines finite rooted topological (series-reduced) trees where every
internal vertex has outdegree at least `2`, unordered rooted tree isomorphism `Iso`,
arity predicates (`IsDAry`, `IsStrictlyDAry`, `IsBinary`, `IsStar`), leaf-induced
subtrees `restrictOpt` (LCA descent + outdegree-1 vertex suppression), copy counts
`copyCount`, and densities `density`.
-/

@[expose] public section

namespace CzabarkaDaryTree

/-- A finite rooted topological (series-reduced) tree: every internal vertex has
outdegree at least `2`. -/
inductive TopoTree : Type where
  | leaf : TopoTree
  | node (m : ℕ) (hm : 2 ≤ m) (ch : Fin m → TopoTree) : TopoTree

namespace TopoTree

/-- Canonical finite type of leaves of a rooted topological tree (root-to-leaf addresses). -/
@[reducible]
def Leaf : TopoTree → Type
  | .leaf => Unit
  | .node m _ ch => Σ i : Fin m, (ch i).Leaf

instance instFintypeLeaf : (T : TopoTree) → Fintype T.Leaf
  | .leaf => inferInstanceAs (Fintype Unit)
  | .node _ _ ch =>
    letI : ∀ i, Fintype (ch i).Leaf := fun i => instFintypeLeaf (ch i)
    inferInstanceAs (Fintype (Σ i, (ch i).Leaf))

instance instDecidableEqLeaf : (T : TopoTree) → DecidableEq T.Leaf
  | .leaf => inferInstanceAs (DecidableEq Unit)
  | .node _ _ ch =>
    letI : ∀ i, DecidableEq (ch i).Leaf := fun i => instDecidableEqLeaf (ch i)
    inferInstanceAs (DecidableEq (Σ i, (ch i).Leaf))

/-- Number of leaves `|T|`. -/
def leafCount : TopoTree → ℕ
  | .leaf => 1
  | .node _ _ ch => ∑ i, (ch i).leafCount

theorem card_leaf : (T : TopoTree) → Fintype.card T.Leaf = T.leafCount
  | .leaf => rfl
  | .node _ _ ch => by
    change Fintype.card (Σ i, (ch i).Leaf) = ∑ i, (ch i).leafCount
    rw [Fintype.card_sigma]
    exact Finset.sum_congr rfl (fun i _ => card_leaf (ch i))

theorem leafCount_pos : (T : TopoTree) → 1 ≤ T.leafCount
  | .leaf => le_rfl
  | .node m hm ch => by
    have h0 : 0 < m := by omega
    have hle : (ch ⟨0, h0⟩).leafCount ≤ ∑ i : Fin m, (ch i).leafCount :=
      Finset.single_le_sum (f := fun i : Fin m => (ch i).leafCount)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, h0⟩ : Fin m))
    exact le_trans (leafCount_pos (ch ⟨0, h0⟩)) hle

theorem leafCount_ge_outdeg {m : ℕ} (hm : 2 ≤ m) (ch : Fin m → TopoTree) :
    m ≤ (node m hm ch).leafCount := by
  calc
    m = ∑ _i : Fin m, 1 := by simp
    _ ≤ ∑ i : Fin m, (ch i).leafCount := Finset.sum_le_sum (fun i _ => leafCount_pos (ch i))

theorem leafCount_child_lt {m : ℕ} (hm : 2 ≤ m) (ch : Fin m → TopoTree) (i : Fin m) :
    (ch i).leafCount < (node m hm ch).leafCount := by
  have hex : ∃ j : Fin m, j ≠ i := by
    by_cases hi : i.val = 0
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro h
      have hv : (1 : ℕ) = i.val := congrArg Fin.val h
      omega
    · refine ⟨⟨0, by omega⟩, ?_⟩
      intro h
      have hv : (0 : ℕ) = i.val := congrArg Fin.val h
      omega
  rcases hex with ⟨j, hji⟩
  have hsub : ({i, j} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
  have hsum : ∑ k ∈ ({i, j} : Finset (Fin m)), (ch k).leafCount ≤
      ∑ k : Fin m, (ch k).leafCount :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair hji.symm] at hsum
  have hj := leafCount_pos (ch j)
  change (ch i).leafCount < ∑ k : Fin m, (ch k).leafCount
  omega

/-- A `d`-ary tree has every internal vertex of outdegree in `{2, ..., d}`. -/
def IsDAry (d : ℕ) : TopoTree → Prop
  | .leaf => True
  | .node m _ ch => m ≤ d ∧ ∀ i, (ch i).IsDAry d

/-- A strictly `d`-ary tree has every internal vertex of outdegree exactly `d`. -/
def IsStrictlyDAry (d : ℕ) : TopoTree → Prop
  | .leaf => True
  | .node m _ ch => m = d ∧ ∀ i, (ch i).IsStrictlyDAry d

/-- A binary tree is a `2`-ary rooted topological tree. -/
def IsBinary (T : TopoTree) : Prop := T.IsDAry 2

/-- A star is either the single leaf `C_1` or a root with `k >= 2` leaf children `C_k`. -/
def IsStar : TopoTree → Prop
  | .leaf => True
  | .node _ _ ch => ∀ i, ch i = .leaf

theorem IsStrictlyDAry.isDAry {d : ℕ} : {T : TopoTree} → T.IsStrictlyDAry d → T.IsDAry d
  | .leaf, _ => trivial
  | .node _ _ _, ⟨hm, hch⟩ => ⟨le_of_eq hm, fun i => (hch i).isDAry⟩

theorem IsDAry.mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) : {T : TopoTree} → T.IsDAry d₁ → T.IsDAry d₂
  | .leaf, _ => trivial
  | .node _ _ _, ⟨hm, hch⟩ => ⟨le_trans hm hd, fun i => (hch i).mono hd⟩

theorem isBinary_iff_isStrictlyDAry_two : (T : TopoTree) → (T.IsBinary ↔ T.IsStrictlyDAry 2)
  | .leaf => Iff.rfl
  | .node m hm ch => by
    constructor
    · rintro ⟨hle, hch⟩
      exact ⟨by omega, fun i => (isBinary_iff_isStrictlyDAry_two (ch i)).mp (hch i)⟩
    · intro h
      exact h.isDAry

theorem two_le_two : 2 ≤ 2 := Nat.le_refl 2

theorem two_le_three : 2 ≤ 3 := Nat.le_succ 2

/-- The cherry `C_2`: unique 2-leaf rooted topological tree. -/
def C2 : TopoTree := .node 2 two_le_two (fun _ => .leaf)

/-- The `k`-leaf star `C_k` for `k >= 2`. -/
def star (k : ℕ) (hk : 2 ≤ k) : TopoTree := .node k hk (fun _ => .leaf)

/-- The 6-leaf even ternary tree `E_6^3 = (C_2, C_2, C_2)`. -/
def E63 : TopoTree := .node 3 two_le_three (fun _ => .C2)

theorem C2_leafCount : C2.leafCount = 2 := by
  simp [C2, leafCount]

theorem star_leafCount (k : ℕ) (hk : 2 ≤ k) : (star k hk).leafCount = k := by
  simp [star, leafCount]

theorem E63_leafCount : E63.leafCount = 6 := by
  simp [E63, C2, leafCount]

theorem E63_isDAry {d : ℕ} (hd : 3 ≤ d) : E63.IsDAry d := by
  refine ⟨hd, fun _ => ?_⟩
  exact ⟨by omega, fun _ => trivial⟩

theorem E63_not_isBinary : ¬ E63.IsBinary := by
  intro h
  have : 3 ≤ 2 := h.1
  omega

theorem E63_not_isStar : ¬ E63.IsStar := by
  intro h
  have h0 := h ⟨0, by omega⟩
  cases h0

theorem leafCount_eq_one_iff : (T : TopoTree) → (T.leafCount = 1 ↔ T = .leaf)
  | .leaf => ⟨fun _ => rfl, fun _ => rfl⟩
  | .node m hm ch => by
    constructor
    · intro h
      have hge := leafCount_ge_outdeg hm ch
      omega
    · intro h
      cases h

theorem leafCount_eq_two_iff : (T : TopoTree) → (T.leafCount = 2 ↔ T = .C2)
  | .leaf => ⟨fun h => by simp [leafCount] at h, fun h => by cases h⟩
  | .node m hm ch => by
    constructor
    · intro h
      have hge := leafCount_ge_outdeg hm ch
      have hm2 : m = 2 := by omega
      subst hm2
      have hch : ∀ i : Fin 2, ch i = .leaf := by
        intro i
        have hsum : (ch 0).leafCount + (ch 1).leafCount = 2 := by
          simpa [leafCount, Fin.sum_univ_two] using h
        have h0 := leafCount_pos (ch 0)
        have h1 := leafCount_pos (ch 1)
        fin_cases i
        · exact (leafCount_eq_one_iff (ch 0)).mp (by omega)
        · exact (leafCount_eq_one_iff (ch 1)).mp (by omega)
      have hfun : ch = fun _ => .leaf := funext hch
      subst hfun
      rfl
    · intro h
      rw [h]
      exact C2_leafCount

/-- Unordered rooted tree isomorphism: allows arbitrary permutation of children at
every internal vertex. -/
inductive Iso : TopoTree → TopoTree → Prop where
  | leaf : Iso .leaf .leaf
  | node {m₁ m₂ : ℕ} {h₁ : 2 ≤ m₁} {h₂ : 2 ≤ m₂}
      {ch₁ : Fin m₁ → TopoTree} {ch₂ : Fin m₂ → TopoTree}
      (e : Fin m₁ ≃ Fin m₂)
      (hch : ∀ i : Fin m₁, Iso (ch₁ i) (ch₂ (e i))) :
      Iso (.node m₁ h₁ ch₁) (.node m₂ h₂ ch₂)

theorem Iso.refl : (T : TopoTree) → T.Iso T
  | .leaf => .leaf
  | .node _ _ ch => .node (Equiv.refl _) (fun i => Iso.refl (ch i))

theorem Iso.symm {T₁ T₂ : TopoTree} (h : T₁.Iso T₂) : T₂.Iso T₁ := by
  induction h with
  | leaf => exact .leaf
  | node e _ ih =>
    refine .node e.symm (fun j => ?_)
    have h0 := ih (e.symm j)
    simpa [Equiv.apply_symm_apply] using h0

theorem Iso.trans {T₁ T₂ T₃ : TopoTree} (h₁₂ : T₁.Iso T₂) (h₂₃ : T₂.Iso T₃) : T₁.Iso T₃ := by
  induction h₁₂ generalizing T₃ with
  | leaf =>
    cases h₂₃
    exact .leaf
  | node e₁ _ ih =>
    cases h₂₃ with
    | node e₂ hch₂ =>
      exact .node (e₁.trans e₂) (fun i => ih i (hch₂ (e₁ i)))

theorem Iso.leafCount_eq {T₁ T₂ : TopoTree} (h : T₁.Iso T₂) : T₁.leafCount = T₂.leafCount := by
  induction h with
  | leaf => rfl
  | @node _ _ _ _ ch₁ ch₂ e _ ih =>
    simp only [leafCount]
    calc
      ∑ i, (ch₁ i).leafCount = ∑ i, (ch₂ (e i)).leafCount :=
        Finset.sum_congr rfl (fun i _ => ih i)
      _ = ∑ j, (ch₂ j).leafCount :=
        Equiv.sum_comp e (fun j => (ch₂ j).leafCount)

theorem iso_leaf_iff {T : TopoTree} : T.Iso .leaf ↔ T = .leaf := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact Iso.refl .leaf

theorem iso_C2_iff {T : TopoTree} : T.Iso .C2 ↔ T.leafCount = 2 := by
  constructor
  · intro h
    rw [h.leafCount_eq, C2_leafCount]
  · intro h
    rw [(leafCount_eq_two_iff T).mp h]
    exact Iso.refl .C2

theorem iso_E63_iff_eq {T : TopoTree} : T.Iso .E63 ↔ T = .E63 := by
  constructor
  · intro h
    cases h with
    | @node m₁ _ _ _ ch₁ _ e hch =>
      have hm : m₁ = 3 := by simpa using Fintype.card_congr e
      subst hm
      have hch' : ∀ i : Fin 3, ch₁ i = C2 := fun i =>
        (leafCount_eq_two_iff (ch₁ i)).mp (iso_C2_iff.mp (hch i))
      have hfun : ch₁ = fun _ : Fin 3 => C2 := funext hch'
      subst hfun
      rfl
  · rintro rfl
    exact Iso.refl .E63

theorem iso_E63_iff {T : TopoTree} :
    T.Iso .E63 ↔ ∃ (hm : 2 ≤ 3) (ch : Fin 3 → TopoTree),
      T = .node 3 hm ch ∧ ∀ i, (ch i).leafCount = 2 := by
  rw [iso_E63_iff_eq]
  constructor
  · rintro rfl
    exact ⟨by omega, fun _ => .C2, rfl, fun _ => C2_leafCount⟩
  · rintro ⟨hm, ch, rfl, hch⟩
    have hfun : ch = fun _ => .C2 := funext (fun i => (leafCount_eq_two_iff (ch i)).mp (hch i))
    subst hfun
    rfl

/-! ### Child projections and leaf-induced subtrees -/

/-- Projection of a leaf subset `S` of a node into its `i`-th root branch. -/
def proj {m : ℕ} {ch : Fin m → TopoTree}
    (S : Finset (Σ i : Fin m, (ch i).Leaf)) (i : Fin m) : Finset (ch i).Leaf :=
  Finset.univ.filter (fun x => ⟨i, x⟩ ∈ S)

/-- Set of root-branch indices that contain at least one leaf of `S`. -/
def active {m : ℕ} {ch : Fin m → TopoTree}
    (S : Finset (Σ i : Fin m, (ch i).Leaf)) : Finset (Fin m) :=
  Finset.univ.filter (fun i => (proj S i).Nonempty)

theorem mem_proj {m : ℕ} {ch : Fin m → TopoTree}
    {S : Finset (Σ i : Fin m, (ch i).Leaf)} {i : Fin m} {x : (ch i).Leaf} :
    x ∈ proj S i ↔ (⟨i, x⟩ : Σ j : Fin m, (ch j).Leaf) ∈ S := by
  simp [proj]

theorem mem_active {m : ℕ} {ch : Fin m → TopoTree}
    {S : Finset (Σ i : Fin m, (ch i).Leaf)} {i : Fin m} :
    i ∈ active S ↔ (proj S i).Nonempty := by
  simp [active]

theorem proj_univ {m : ℕ} {ch : Fin m → TopoTree} (i : Fin m) :
    proj (ch := ch) Finset.univ i = Finset.univ := by
  ext x
  simp [mem_proj]

theorem active_univ {m : ℕ} {ch : Fin m → TopoTree} :
    active (ch := ch) Finset.univ = Finset.univ := by
  ext i
  simp only [mem_active, proj_univ, Finset.mem_univ, iff_true]
  have hpos : 0 < Fintype.card (ch i).Leaf := by
    rw [card_leaf]
    have := leafCount_pos (ch i)
    omega
  have : Nonempty (ch i).Leaf := Fintype.card_pos_iff.mp hpos
  exact Finset.univ_nonempty

theorem active_nonempty_iff {m : ℕ} {ch : Fin m → TopoTree}
    {S : Finset (Σ i : Fin m, (ch i).Leaf)} :
    (active S).Nonempty ↔ S.Nonempty := by
  constructor
  · rintro ⟨i, hi⟩
    rcases mem_active.mp hi with ⟨x, hx⟩
    exact ⟨⟨i, x⟩, mem_proj.mp hx⟩
  · rintro ⟨⟨i, x⟩, hx⟩
    exact ⟨i, mem_active.mpr ⟨x, mem_proj.mpr hx⟩⟩

/-- Canonical embedding of the leaves of child `i` into the leaves of the parent node. -/
def sigmaMkEmb {m : ℕ} {ch : Fin m → TopoTree} (i : Fin m) :
    (ch i).Leaf ↪ Σ j : Fin m, (ch j).Leaf :=
  ⟨fun x => ⟨i, x⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩

theorem card_eq_sum_proj {m : ℕ} {ch : Fin m → TopoTree}
    (S : Finset (Σ i : Fin m, (ch i).Leaf)) :
    S.card = ∑ i : Fin m, (proj S i).card := by
  have hEq : S = Finset.univ.biUnion (fun i : Fin m => (proj S i).map (sigmaMkEmb i)) := by
    ext ⟨i, x⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map, sigmaMkEmb, mem_proj]
    constructor
    · intro h
      exact ⟨i, x, h, rfl⟩
    · rintro ⟨j, y, hjy, hEq⟩
      cases hEq
      exact hjy
  conv_lhs => rw [hEq]
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun i _ => Finset.card_map _)
  · intro i _ j _ hij
    change Disjoint ((proj S i).map (sigmaMkEmb i)) ((proj S j).map (sigmaMkEmb j))
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_map, sigmaMkEmb] at ha hb
    rcases ha with ⟨x, _, rfl⟩
    rcases hb with ⟨y, _, hxy⟩
    have : j = i := congrArg Sigma.fst hxy
    exact hij this.symm

theorem card_eq_sum_active_proj {m : ℕ} {ch : Fin m → TopoTree}
    (S : Finset (Σ i : Fin m, (ch i).Leaf)) :
    S.card = ∑ i ∈ active S, (proj S i).card := by
  rw [card_eq_sum_proj]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
  rw [mem_active, Finset.not_nonempty_iff_eq_empty] at hi
  simp [hi]

theorem active_eq_singleton_of_card_one {m : ℕ} {ch : Fin m → TopoTree}
    {S : Finset (Σ i : Fin m, (ch i).Leaf)} (h1 : (active S).card = 1) :
    active S = {(active S).orderEmbOfFin h1 ⟨0, by omega⟩} := by
  set i0 := (active S).orderEmbOfFin h1 ⟨0, by omega⟩
  have hmem : i0 ∈ active S := Finset.orderEmbOfFin_mem (active S) h1 ⟨0, by omega⟩
  exact Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hmem, fun j hj => by
      rcases Finset.card_eq_one.mp h1 with ⟨a, ha⟩
      rw [ha, Finset.mem_singleton] at hmem hj
      rw [hj, hmem]⟩

/-- Leaf-induced subtree `T[S]` (returning `none` when `S = ∅`), obtained by
descending to `lca_T(S)` and suppressing all outdegree-1 vertices. -/
def restrictOpt : (T : TopoTree) → Finset T.Leaf → Option TopoTree
  | .leaf, S => if S.Nonempty then some .leaf else none
  | .node _ _ ch, S =>
    let A := active S
    if h0 : A.card = 0 then none
    else if h1 : A.card = 1 then
      let i := (A.orderEmbOfFin h1) ⟨0, Nat.zero_lt_one⟩
      restrictOpt (ch i) (proj S i)
    else
      let e := A.orderEmbOfFin rfl
      some (.node A.card
        (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero h0) (Ne.symm h1)))
        (fun j => (restrictOpt (ch (e j)) (proj S (e j))).getD .leaf))

theorem restrictOpt_isSome_iff :
    (T : TopoTree) → ∀ (S : Finset T.Leaf), (T.restrictOpt S).isSome ↔ S.Nonempty
  | .leaf, S => by
    unfold restrictOpt
    split_ifs with h <;> simp [h]
  | .node m hm ch, S => by
    unfold restrictOpt
    dsimp only
    split_ifs with h0 h1
    · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      intro hne
      have := (active_nonempty_iff.mpr hne).card_pos
      omega
    · have hmem : (active S).orderEmbOfFin h1 ⟨0, by omega⟩ ∈ active S :=
        Finset.orderEmbOfFin_mem (active S) h1 ⟨0, by omega⟩
      rw [restrictOpt_isSome_iff (ch _)]
      constructor
      · intro hproj
        exact active_nonempty_iff.mp ⟨_, mem_active.mpr hproj⟩
      · intro _
        exact mem_active.mp hmem
    · simp only [Option.isSome_some, true_iff]
      apply active_nonempty_iff.mp
      exact Finset.card_pos.mp (by omega)

theorem restrictOpt_eq_none_iff {T : TopoTree} {S : Finset T.Leaf} :
    T.restrictOpt S = none ↔ S = ∅ := by
  have h := restrictOpt_isSome_iff T S
  cases hopt : T.restrictOpt S with
  | none =>
    simp only [hopt, Option.isSome_none, Bool.false_eq_true, false_iff,
      Finset.not_nonempty_iff_eq_empty] at h
    simp [h]
  | some t =>
    simp only [hopt, Option.isSome_some, true_iff] at h
    simp [h.ne_empty]

theorem restrictOpt_node_of_active_card_one {m : ℕ} {hm : 2 ≤ m} {ch : Fin m → TopoTree}
    {S : Finset (node m hm ch).Leaf} {i : Fin m}
    (hA : active S = {i}) :
    (node m hm ch).restrictOpt S = (ch i).restrictOpt (proj S i) := by
  have h1 : (active S).card = 1 := by simp [hA]
  have hi : (active S).orderEmbOfFin h1 ⟨0, by omega⟩ = i := by
    set i0 := (active S).orderEmbOfFin h1 ⟨0, by omega⟩
    have hmem : i0 ∈ active S := Finset.orderEmbOfFin_mem (active S) h1 ⟨0, by omega⟩
    rw [hA, Finset.mem_singleton] at hmem
    exact hmem
  change (if _h0 : (active S).card = 0 then none
    else if h1' : (active S).card = 1 then
      (ch ((active S).orderEmbOfFin h1' ⟨0, by omega⟩)).restrictOpt
        (proj S ((active S).orderEmbOfFin h1' ⟨0, by omega⟩))
    else
      some (.node (active S).card (by omega) (fun j =>
        ((ch ((active S).orderEmbOfFin rfl j)).restrictOpt
          (proj S ((active S).orderEmbOfFin rfl j))).getD .leaf))) =
    (ch i).restrictOpt (proj S i)
  rw [dite_eq_right (by omega), dite_eq_left h1, hi]

theorem restrictOpt_node_of_active_two_le {m : ℕ} {hm : 2 ≤ m} {ch : Fin m → TopoTree}
    {S : Finset (node m hm ch).Leaf} (h2 : 2 ≤ (active S).card) :
    (node m hm ch).restrictOpt S =
      some (.node (active S).card h2 (fun j =>
        ((ch ((active S).orderEmbOfFin rfl j)).restrictOpt
          (proj S ((active S).orderEmbOfFin rfl j))).getD .leaf)) := by
  change (if _h0 : (active S).card = 0 then none
    else if h1' : (active S).card = 1 then
      (ch ((active S).orderEmbOfFin h1' ⟨0, by omega⟩)).restrictOpt
        (proj S ((active S).orderEmbOfFin h1' ⟨0, by omega⟩))
    else
      some (.node (active S).card (by omega) (fun j =>
        ((ch ((active S).orderEmbOfFin rfl j)).restrictOpt
          (proj S ((active S).orderEmbOfFin rfl j))).getD .leaf))) = _
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]

theorem restrictOpt_leafCount :
    (T : TopoTree) → ∀ {S : Finset T.Leaf} {t : TopoTree},
      T.restrictOpt S = some t → t.leafCount = S.card
  | .leaf, S, t, h => by
    unfold restrictOpt at h
    split_ifs at h with hne
    injection h with ht
    subst ht
    have hS : S = Finset.univ := by
      ext x
      rcases hne with ⟨y, hy⟩
      cases x
      cases y
      simp only [Finset.mem_univ, iff_true]
      exact hy
    rw [hS, Finset.card_univ, card_leaf]
  | .node m hm ch, S, t, h => by
    by_cases h0 : (active S).card = 0
    · change (if _h0 : (active S).card = 0 then none else _) = some t at h
      rw [dite_eq_left h0] at h
      cases h
    · by_cases h1 : (active S).card = 1
      · set i := (active S).orderEmbOfFin h1 ⟨0, by omega⟩
        have hA : active S = {i} := active_eq_singleton_of_card_one h1
        rw [restrictOpt_node_of_active_card_one hA] at h
        have hih := restrictOpt_leafCount (ch i) h
        rw [hih, card_eq_sum_active_proj, hA, Finset.sum_singleton]
      · have h2 : 2 ≤ (active S).card := by omega
        rw [restrictOpt_node_of_active_two_le h2] at h
        injection h with ht
        subst ht
        simp only [leafCount]
        set e := (active S).orderEmbOfFin rfl
        have hterm : ∀ j : Fin (active S).card,
            (((ch (e j)).restrictOpt (proj S (e j))).getD .leaf).leafCount =
              (proj S (e j)).card := by
          intro j
          have hjmem : e j ∈ active S := Finset.orderEmbOfFin_mem (active S) rfl j
          have hjne : (proj S (e j)).Nonempty := mem_active.mp hjmem
          have his : ((ch (e j)).restrictOpt (proj S (e j))).isSome :=
            (restrictOpt_isSome_iff (ch (e j)) (proj S (e j))).mpr hjne
          cases hopt : (ch (e j)).restrictOpt (proj S (e j)) with
          | none => simp [hopt] at his
          | some u =>
            simp only [Option.getD_some]
            exact restrictOpt_leafCount (ch (e j)) hopt
        rw [Finset.sum_congr rfl (fun j _ => hterm j), card_eq_sum_active_proj]
        refine Finset.sum_bij (fun j _ => e j)
          (fun j _ => Finset.orderEmbOfFin_mem (active S) rfl j)
          (fun _ _ _ _ hEq => e.injective hEq)
          (fun i hi => ?_)
          (fun _ _ => rfl)
        have hrange : Set.range e = (active S : Set (Fin m)) :=
          Finset.range_orderEmbOfFin (active S) rfl
        have : i ∈ Set.range e := by
          rw [hrange]
          exact hi
        rcases this with ⟨j, rfl⟩
        exact ⟨j, Finset.mem_univ j, rfl⟩

private theorem strictMono_fin_eq_id {m : ℕ} (f : Fin m → Fin m) (hf : StrictMono f) :
    ∀ j : Fin m, f j = j := by
  have hge : ∀ k : ℕ, (hk : k < m) → k ≤ (f ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro _; omega
    | succ k ih =>
      intro hk
      have hlt : f ⟨k, by omega⟩ < f ⟨k + 1, hk⟩ := hf (by show k < k + 1; omega)
      have := ih (by omega)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt this hlt)
  have hle : ∀ d : ℕ, (hd : d < m) → (f ⟨m - 1 - d, by omega⟩).val ≤ m - 1 - d := by
    intro d
    induction d with
    | zero =>
      intro hd
      have := (f ⟨m - 1 - 0, by omega⟩).isLt
      omega
    | succ d ih =>
      intro hd
      have hlt : f ⟨m - 1 - (d + 1), by omega⟩ < f ⟨m - 1 - d, by omega⟩ :=
        hf (by show m - 1 - (d + 1) < m - 1 - d; omega)
      have hprev := ih (by omega)
      have hlt' : (f ⟨m - 1 - (d + 1), by omega⟩).val < (f ⟨m - 1 - d, by omega⟩).val := hlt
      omega
  intro j
  apply Fin.ext
  have h1 : j.val ≤ (f j).val := by
    simpa using hge j.val j.isLt
  have h2 := hle (m - 1 - j.val) (by omega)
  have hsub : m - 1 - (m - 1 - j.val) = j.val := by omega
  have h2' : (f j).val ≤ j.val := by
    have hfin : (⟨m - 1 - (m - 1 - j.val), by omega⟩ : Fin m) = j := Fin.ext hsub
    rw [hfin] at h2
    omega
  omega

private theorem orderEmbOfFin_univ_eq {m : ℕ} (j : Fin m) :
    (Finset.univ : Finset (Fin m)).orderEmbOfFin (Finset.card_fin m) j = j :=
  strictMono_fin_eq_id _ ((Finset.univ : Finset (Fin m)).orderEmbOfFin (Finset.card_fin m)).strictMono j

private theorem node_eq_of_card_eq {k m : ℕ} (hk : k = m) (h2 : 2 ≤ k) (hm : 2 ≤ m)
    (ch : Fin m → TopoTree) (f : Fin k → Fin m) (hf : ∀ j : Fin k, (f j).val = j.val) :
    TopoTree.node k h2 (fun j => ch (f j)) = TopoTree.node m hm ch := by
  subst hk
  congr 1
  funext j
  congr 1
  exact Fin.ext (hf j)

theorem restrictOpt_univ : (T : TopoTree) → T.restrictOpt Finset.univ = some T
  | .leaf => by
    unfold restrictOpt
    simp
  | .node m hm ch => by
    have hact : active (ch := ch) Finset.univ = Finset.univ := active_univ
    have hcard : (active (ch := ch) Finset.univ).card = m := by
      rw [hact, Finset.card_fin]
    have h2 : 2 ≤ (active (ch := ch) Finset.univ).card := by omega
    rw [restrictOpt_node_of_active_two_le h2]
    congr 1
    have hch_eq : ∀ j : Fin (active (ch := ch) Finset.univ).card,
        ((ch ((active (ch := ch) Finset.univ).orderEmbOfFin rfl j)).restrictOpt
          (proj Finset.univ ((active (ch := ch) Finset.univ).orderEmbOfFin rfl j))).getD .leaf =
        ch ((active (ch := ch) Finset.univ).orderEmbOfFin rfl j) := by
      intro j
      rw [proj_univ, restrictOpt_univ (ch _)]
      rfl
    have he_eq : ∀ (j : Fin (active (ch := ch) Finset.univ).card),
        ((active (ch := ch) Finset.univ).orderEmbOfFin rfl j).val = j.val := by
      intro j
      have hcast :
          (active (ch := ch) Finset.univ).orderEmbOfFin rfl j =
            (Finset.univ : Finset (Fin m)).orderEmbOfFin (Finset.card_fin m) (Fin.cast hcard j) := by
        have h1 : ∀ (A B : Finset (Fin m)) (hAB : A = B) (n : ℕ) (hn : A.card = n) (k : Fin n),
            A.orderEmbOfFin hn k = B.orderEmbOfFin (hAB ▸ hn) k := by
          rintro A _ rfl _ _ _
          rfl
        have h2' : ∀ (A : Finset (Fin m)) (n₁ n₂ : ℕ) (h1 : A.card = n₁) (h2 : A.card = n₂)
            (hn : n₁ = n₂) (k : Fin n₁),
            A.orderEmbOfFin h1 k = A.orderEmbOfFin h2 (Fin.cast hn k) := by
          rintro A n₁ _ h1 h2 rfl k
          rfl
        rw [h2' (active (ch := ch) Finset.univ) _ m rfl hcard hcard j]
        exact h1 _ _ hact m hcard (Fin.cast hcard j)
      rw [hcast, orderEmbOfFin_univ_eq]
      rfl
    have hfn :
        (fun j => ((ch ((active (ch := ch) Finset.univ).orderEmbOfFin rfl j)).restrictOpt
          (proj Finset.univ ((active (ch := ch) Finset.univ).orderEmbOfFin rfl j))).getD .leaf) =
        (fun j => ch ((active (ch := ch) Finset.univ).orderEmbOfFin rfl j)) :=
      funext hch_eq
    rw [hfn]
    exact node_eq_of_card_eq hcard h2 hm ch (fun j => (active (ch := ch) Finset.univ).orderEmbOfFin rfl j) he_eq

/-! ### Invariance of `restrictOpt` and `copyCount` under `Iso` -/

theorem Iso.exists_leafEquiv {T₁ T₂ : TopoTree} (h : T₁.Iso T₂) :
    ∃ e : T₁.Leaf ≃ T₂.Leaf,
      ∀ S : Finset T₁.Leaf,
        (∀ t₁, T₁.restrictOpt S = some t₁ →
          ∃ t₂, T₂.restrictOpt (S.map e.toEmbedding) = some t₂ ∧ t₁.Iso t₂) ∧
        (T₁.restrictOpt S = none → T₂.restrictOpt (S.map e.toEmbedding) = none) := by
  induction h with
  | leaf =>
    refine ⟨Equiv.refl Unit, fun S => ?_⟩
    have hmap : S.map (Equiv.refl Unit).toEmbedding = S := by
      ext x
      simp
    rw [hmap]
    exact ⟨fun t₁ ht₁ => ⟨t₁, ht₁, Iso.refl t₁⟩, fun h => h⟩
  | @node m₁ m₂ h₁ h₂ ch₁ ch₂ eIdx hch ih =>
    choose eCh heCh using ih
    let e : (TopoTree.node m₁ h₁ ch₁).Leaf ≃ (TopoTree.node m₂ h₂ ch₂).Leaf :=
      Equiv.sigmaCongr (α₁ := Fin m₁) (α₂ := Fin m₂)
        (β₁ := fun i => (ch₁ i).Leaf) (β₂ := fun j => (ch₂ j).Leaf) eIdx eCh
    refine ⟨e, fun S => ?_⟩
    let S₂ : Finset (TopoTree.node m₂ h₂ ch₂).Leaf := S.map e.toEmbedding
    have hproj : ∀ i : Fin m₁,
        proj S₂ (eIdx i) = (proj S i).map (eCh i).toEmbedding := by
      intro i
      ext y
      simp only [S₂, mem_proj, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨⟨i', x⟩, hxS, hEq⟩
        have hEq' : (⟨eIdx i', eCh i' x⟩ : Σ j, (ch₂ j).Leaf) = ⟨eIdx i, y⟩ := hEq
        have hi : eIdx i' = eIdx i := congrArg Sigma.fst hEq'
        have hi' : i' = i := eIdx.injective hi
        cases hi'
        have hy' : eCh i x = y := eq_of_heq (Sigma.mk.inj_iff.mp hEq').2
        exact ⟨x, hxS, hy'⟩
      · rintro ⟨x, hxS, rfl⟩
        exact ⟨⟨i, x⟩, hxS, rfl⟩
    have hact : active S₂ = (active S).map eIdx.toEmbedding := by
      ext j
      simp only [mem_active, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · intro hj
        refine ⟨eIdx.symm j, ?_, eIdx.apply_symm_apply j⟩
        have hEq : proj S₂ (eIdx (eIdx.symm j)) =
            (proj S (eIdx.symm j)).map (eCh (eIdx.symm j)).toEmbedding := hproj (eIdx.symm j)
        have hEq' : (proj S₂ (eIdx (eIdx.symm j))).Nonempty := by
          rw [eIdx.apply_symm_apply]
          exact hj
        rw [hEq] at hEq'
        exact Finset.map_nonempty.mp hEq'
      · rintro ⟨i, hi, rfl⟩
        rw [hproj i]
        exact Finset.map_nonempty.mpr hi
    have hcard : (active S₂).card = (active S).card := by
      rw [hact, Finset.card_map]
    constructor
    · intro t₁ ht₁
      by_cases h0 : (active S).card = 0
      · change (if _h0 : (active S).card = 0 then none else _) = some t₁ at ht₁
        rw [dite_eq_left h0] at ht₁
        cases ht₁
      · by_cases h1 : (active S).card = 1
        · set i := (active S).orderEmbOfFin h1 ⟨0, by omega⟩
          have hA1 : active S = {i} := active_eq_singleton_of_card_one h1
          have hA2 : active S₂ = {eIdx i} := by rw [hact, hA1, Finset.map_singleton]; rfl
          rw [restrictOpt_node_of_active_card_one hA1] at ht₁
          change ∃ t₂, (TopoTree.node m₂ h₂ ch₂).restrictOpt S₂ = some t₂ ∧ t₁.Iso t₂
          rw [restrictOpt_node_of_active_card_one hA2, hproj i]
          exact (heCh i (proj S i)).1 t₁ ht₁
        · have h2₁ : 2 ≤ (active S).card := by omega
          have h2₂ : 2 ≤ (active S₂).card := by omega
          rw [restrictOpt_node_of_active_two_le h2₁] at ht₁
          injection ht₁ with ht₁'
          subst ht₁'
          change ∃ t₂, (TopoTree.node m₂ h₂ ch₂).restrictOpt S₂ = some t₂ ∧ _
          refine ⟨_, restrictOpt_node_of_active_two_le h2₂, ?_⟩
          set f₁ := (active S).orderEmbOfFin rfl
          set f₂ := (active S₂).orderEmbOfFin rfl
          have hf₂_range : ∀ i ∈ active S, ∃ k : Fin (active S₂).card, f₂ k = eIdx i := by
            intro i hi
            have hmem2 : eIdx i ∈ active S₂ := by
              rw [hact]
              exact Finset.mem_map.mpr ⟨i, hi, rfl⟩
            have hrange := Finset.range_orderEmbOfFin (active S₂) rfl
            have : eIdx i ∈ Set.range f₂ := by rw [hrange]; exact hmem2
            exact this
          have hf₁_range : ∀ j ∈ active S₂, ∃ k : Fin (active S).card, eIdx (f₁ k) = j := by
            intro j hj
            rw [hact] at hj
            rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
            have hrange := Finset.range_orderEmbOfFin (active S) rfl
            have : i ∈ Set.range f₁ := by rw [hrange]; exact hi
            rcases this with ⟨k, rfl⟩
            exact ⟨k, rfl⟩
          choose toFun htoFun using fun k : Fin (active S).card =>
            hf₂_range (f₁ k) (Finset.orderEmbOfFin_mem (active S) rfl k)
          choose invFun hinvFun using fun k : Fin (active S₂).card =>
            hf₁_range (f₂ k) (Finset.orderEmbOfFin_mem (active S₂) rfl k)
          let σ : Fin (active S).card ≃ Fin (active S₂).card :=
            { toFun := toFun
              invFun := invFun
              left_inv := fun k => by
                apply f₁.injective
                apply eIdx.injective
                rw [hinvFun (toFun k), htoFun k]
              right_inv := fun k => by
                apply f₂.injective
                rw [htoFun (invFun k), hinvFun k] }
          refine Iso.node σ (fun k => ?_)
          have hmem1 : f₁ k ∈ active S := Finset.orderEmbOfFin_mem (active S) rfl k
          have hne1 : (proj S (f₁ k)).Nonempty := mem_active.mp hmem1
          have his1 : ((ch₁ (f₁ k)).restrictOpt (proj S (f₁ k))).isSome :=
            (restrictOpt_isSome_iff _ _).mpr hne1
          cases hopt1 : (ch₁ (f₁ k)).restrictOpt (proj S (f₁ k)) with
          | none => simp [hopt1] at his1
          | some u₁ =>
            obtain ⟨u₂, hopt2, hiso⟩ := (heCh (f₁ k) (proj S (f₁ k))).1 u₁ hopt1
            have hσ : f₂ (σ k) = eIdx (f₁ k) := htoFun k
            have hopt2' : (ch₂ (f₂ (σ k))).restrictOpt (proj S₂ (f₂ (σ k))) = some u₂ := by
              rw [hσ, hproj (f₁ k)]
              exact hopt2
            simp only [hopt2', Option.getD_some]
            exact hiso
    · intro hnone
      rw [restrictOpt_eq_none_iff] at hnone ⊢
      simp [hnone]

/-! ### Copy count and density -/

open scoped Classical in
/-- Number of `|D|`-element leaf subsets of `T` whose leaf-induced subtree is
isomorphic to `D`. -/
noncomputable def copyCount (D T : TopoTree) : ℕ :=
  ((Finset.univ : Finset T.Leaf).powersetCard D.leafCount |>.filter
    (fun S => ∃ t, T.restrictOpt S = some t ∧ t.Iso D)).card

/-- Induced subtree density `gamma(D, T) = c(D, T) / choose(|T|, |D|)`. -/
noncomputable def density (D T : TopoTree) : ℝ :=
  (copyCount D T : ℝ) / (Nat.choose T.leafCount D.leafCount : ℝ)

theorem copyCount_le_choose (D T : TopoTree) :
    copyCount D T ≤ Nat.choose T.leafCount D.leafCount := by
  classical
  unfold copyCount
  calc
    _ ≤ ((Finset.univ : Finset T.Leaf).powersetCard D.leafCount).card :=
      Finset.card_filter_le _ _
    _ = (Finset.univ : Finset T.Leaf).card.choose D.leafCount :=
      Finset.card_powersetCard _ _
    _ = T.leafCount.choose D.leafCount := by
      rw [Finset.card_univ, card_leaf]

theorem copyCount_eq_zero_of_lt {D T : TopoTree} (h : T.leafCount < D.leafCount) :
    copyCount D T = 0 := by
  have hle := copyCount_le_choose D T
  rw [Nat.choose_eq_zero_of_lt h] at hle
  omega

theorem density_nonneg (D T : TopoTree) : 0 ≤ density D T := by
  unfold density
  positivity

theorem density_le_one (D T : TopoTree) : density D T ≤ 1 := by
  unfold density
  by_cases h0 : Nat.choose T.leafCount D.leafCount = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < (Nat.choose T.leafCount D.leafCount : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [div_le_one hpos]
    exact_mod_cast copyCount_le_choose D T

theorem Iso.copyCount_eq {D T₁ T₂ : TopoTree} (h : T₁.Iso T₂) :
    copyCount D T₁ = copyCount D T₂ := by
  classical
  obtain ⟨e, he⟩ := h.exists_leafEquiv
  unfold copyCount
  refine Finset.card_bij
    (fun S _ => S.map e.toEmbedding)
    (fun S hS => ?_)
    (fun S₁ _ S₂ _ hEq => ?_)
    (fun S₂ hS₂ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS ⊢
    rcases hS with ⟨hcard, t₁, ht₁, hiso₁⟩
    obtain ⟨t₂, ht₂, hiso₁₂⟩ := (he S).1 t₁ ht₁
    exact ⟨by rw [Finset.card_map, hcard], t₂, ht₂, hiso₁₂.symm.trans hiso₁⟩
  · ext x
    have : e x ∈ S₁.map e.toEmbedding ↔ e x ∈ S₂.map e.toEmbedding := by rw [hEq]
    simpa [Finset.mem_map] using this
  · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS₂
    rcases hS₂ with ⟨hcard₂, t₂, ht₂, hiso₂⟩
    let S₁ := S₂.map e.symm.toEmbedding
    have hmap : S₁.map e.toEmbedding = S₂ := by
      ext y
      simp only [S₁, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨x, ⟨y', hy', rfl⟩, rfl⟩
        simpa using hy'
      · intro hy
        exact ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩
    have hcard₁ : S₁.card = D.leafCount := by rw [Finset.card_map, hcard₂]
    have hne₁ : S₁.Nonempty := by
      have hDpos := leafCount_pos D
      exact Finset.card_pos.mp (by omega)
    have his₁ : (T₁.restrictOpt S₁).isSome := (restrictOpt_isSome_iff T₁ S₁).mpr hne₁
    cases hopt₁ : T₁.restrictOpt S₁ with
    | none => simp [hopt₁] at his₁
    | some t₁ =>
      obtain ⟨t₂', ht₂', hiso₁₂⟩ := (he S₁).1 t₁ hopt₁
      rw [hmap, ht₂] at ht₂'
      injection ht₂' with ht₂''
      subst ht₂''
      refine ⟨S₁, ?_, hmap⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨hcard₁, t₁, hopt₁, hiso₁₂.trans hiso₂⟩

theorem Iso.density_eq {D T₁ T₂ : TopoTree} (h : T₁.Iso T₂) :
    density D T₁ = density D T₂ := by
  unfold density
  rw [h.copyCount_eq, h.leafCount_eq]

end TopoTree

end CzabarkaDaryTree
