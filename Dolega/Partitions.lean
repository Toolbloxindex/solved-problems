module

public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Integer Partitions, Set-Partition Lattice `Π_r`, Möbius Function, and Hall's Chain Formula

This module formalizes the foundational combinatorics for Maciej Dołęga's Conjecture 1.6
(`paper.tex`, Section 1 & Section 5):

1. `IntPartition`: integer partitions backed by Mathlib's `YoungDiagram`, equipped with
   entrywise addition (`AddCommMonoid IntPartition`), size `sizeHom : IntPartition →+ ℕ`,
   and the partition statistic `nStat (α) = ∑_{j ≥ 0} j · α_{j+1}` as `nStatHom : IntPartition →+ ℕ`.
2. `PartOf n := {λ : IntPartition // λ.size = n}`: partitions of size `n`, equipped with
   `Fintype` and an explicit bijection with `Nat.Partition n`.
3. `SetPart r := Finpartition (Finset.univ : Finset (Fin r))`: the set-partition lattice `Π_r`
   under refinement order, proper part `ProperSetPart r = Π_r \ {⊤}`, Möbius function
   `mobiusTop π = (-1)^{|π|-1} (|π|-1)!`, upper interval order isomorphism
   `[π, ⊤] ≃o SetPart |π|`, the Möbius recurrence `sum_mobiusTop_ge`, **Hall's chain formula**
   `hall_chain_formula`, and **empty-partition cumulant vanishing** `cumulant_eq_zero_of_empty`.
-/

namespace Dolega

open scoped BigOperators

/-! ### 1. Integer Partitions with Entrywise Addition -/

/-- An integer partition `λ = (λ_1 ≥ λ_2 ≥ ⋯ ≥ 0)`, backed by its Young diagram. -/
structure IntPartition where
  diag : YoungDiagram

@[ext]
lemma IntPartition.ext {a b : IntPartition} (h : a.diag = b.diag) : a = b :=
  IntPartition.casesOn a (fun _ => IntPartition.casesOn b (fun _ h => congrArg IntPartition.mk h)) h

instance : DecidableEq IntPartition := fun a b =>
  decidable_of_iff (a.diag.cells = b.diag.cells)
    ⟨fun h => IntPartition.ext (YoungDiagram.ext h), fun h => congrArg (fun x => x.diag.cells) h⟩

namespace IntPartition

/-- The `(j + 1)`-st part `λ_{j+1}` (0-indexed: `j = 0` is the first part `λ_1`). -/
def part (α : IntPartition) (j : ℕ) : ℕ := α.diag.rowLen j

/-- Number of nonzero parts (length `ℓ(α)`). -/
def length (α : IntPartition) : ℕ := α.diag.colLen 0

/-- Size `|α| = ∑_{j ≥ 0} α_{j+1}` of a partition. -/
def size (α : IntPartition) : ℕ := α.diag.card

/-- Partition statistic `n(α) = ∑_{j ≥ 0} j · α_{j+1}`. -/
def nStat (α : IntPartition) : ℕ := ∑ c ∈ α.diag.cells, c.1

lemma part_anti (α : IntPartition) : Antitone α.part :=
  fun _ _ h => α.diag.rowLen_anti _ _ h

lemma mem_diag_iff (α : IntPartition) {i j : ℕ} : (i, j) ∈ α.diag ↔ j < α.part i :=
  YoungDiagram.mem_iff_lt_rowLen

lemma part_eq_zero_of_le_length (α : IntPartition) {j : ℕ} (hj : α.length ≤ j) :
    α.part j = 0 :=
  Nat.eq_zero_of_not_pos fun hpos =>
    Nat.not_lt_of_ge hj (YoungDiagram.mem_iff_lt_colLen.mp (α.mem_diag_iff.mpr hpos))

lemma ext_part {α β : IntPartition} (h : ∀ j, α.part j = β.part j) : α = β :=
  IntPartition.ext (YoungDiagram.ext (Finset.ext fun c =>
    (YoungDiagram.mem_cells c).trans (YoungDiagram.mem_iff_lt_rowLen.trans
      ((congrArg (c.2 < ·) (h c.1)).to_iff.trans
        (YoungDiagram.mem_iff_lt_rowLen.symm.trans (YoungDiagram.mem_cells c).symm)))))

/-- Construct an `IntPartition` from a sorted `List ℕ` of row lengths. -/
def ofList (w : List ℕ) (hw : w.SortedGE) : IntPartition :=
  ⟨YoungDiagram.ofRowLens w hw⟩

lemma part_ofList {w : List ℕ} {hw : w.SortedGE} (j : ℕ) :
    (ofList w hw).part j = w.getD j 0 := by
  unfold part ofList
  by_cases hj : j < w.length
  · rw [YoungDiagram.rowLen_ofRowLens ⟨j, hj⟩]
    simp [List.getD_eq_getElem?_getD, hj]
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
      Option.getD_none]
    by_contra hne
    have hmem : (j, 0) ∈ YoungDiagram.ofRowLens w hw :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
    rw [YoungDiagram.mem_ofRowLens] at hmem
    exact hj hmem.1

/-- The empty partition `∅`. -/
def empty : IntPartition := ⟨⊥⟩

/-- The single-row partition `(k)`. -/
def singleRow (k : ℕ) : IntPartition :=
  ofList [k] (List.pairwise_singleton _ _ |>.sortedGE)

lemma add_sortedGE (α β : IntPartition) :
    ((List.range (max α.length β.length)).map fun j => α.part j + β.part j).SortedGE := by
  refine (List.pairwise_le_range.map _ ?_).sortedGE
  intro _ _ h
  exact Nat.add_le_add (α.part_anti h) (β.part_anti h)

/-- Entrywise addition of two partitions `(α + β)_{j+1} = α_{j+1} + β_{j+1}`. -/
def add (α β : IntPartition) : IntPartition :=
  ofList ((List.range (max α.length β.length)).map fun j => α.part j + β.part j)
    (add_sortedGE α β)

lemma part_empty (j : ℕ) : empty.part j = 0 := by
  unfold empty part
  by_contra hne
  have hmem : (j, 0) ∈ (⊥ : YoungDiagram) :=
    YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
  exact YoungDiagram.notMem_bot _ hmem

lemma part_add (α β : IntPartition) (j : ℕ) : (add α β).part j = α.part j + β.part j := by
  unfold add
  rw [part_ofList]
  by_cases hj : j < max α.length β.length
  · simp [List.getD_eq_getElem?_getD, hj]
  · have hjlen : ((List.range (max α.length β.length)).map fun j => α.part j + β.part j).length ≤ j := by
      simp only [List.length_map, List.length_range]; exact Nat.le_of_not_lt hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hjlen, Option.getD_none]
    have h1 : α.length ≤ j := (le_max_left _ _).trans (Nat.le_of_not_lt hj)
    have h2 : β.length ≤ j := (le_max_right _ _).trans (Nat.le_of_not_lt hj)
    rw [α.part_eq_zero_of_le_length h1, β.part_eq_zero_of_le_length h2]

lemma add_assoc' (α β γ : IntPartition) : add (add α β) γ = add α (add β γ) :=
  ext_part fun j => by simp [part_add, Nat.add_assoc]

lemma zero_add' (α : IntPartition) : add empty α = α :=
  ext_part fun j => by simp [part_add, part_empty]

lemma add_zero' (α : IntPartition) : add α empty = α :=
  ext_part fun j => by simp [part_add, part_empty]

lemma add_comm' (α β : IntPartition) : add α β = add β α :=
  ext_part fun j => by simp [part_add, Nat.add_comm]

instance : Zero IntPartition := ⟨empty⟩
instance : Add IntPartition := ⟨add⟩

instance : AddCommMonoid IntPartition where
  zero := empty
  add := add
  add_assoc := add_assoc'
  zero_add := zero_add'
  add_zero := add_zero'
  add_comm := add_comm'
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl

@[simp] lemma part_zero (j : ℕ) : (0 : IntPartition).part j = 0 := part_empty j
@[simp] lemma part_add_apply (α β : IntPartition) (j : ℕ) :
    (α + β).part j = α.part j + β.part j := part_add α β j

@[simp] lemma size_zero : (0 : IntPartition).size = 0 := rfl
@[simp] lemma nStat_zero : (0 : IntPartition).nStat = 0 := rfl

lemma size_eq_sum_part (α : IntPartition) {M : ℕ} (hM : α.length ≤ M) :
    α.size = ∑ j ∈ Finset.range M, α.part j := by
  have hcells : α.diag.cells =
      (Finset.range M).biUnion (fun j => ({j} : Finset ℕ) ×ˢ Finset.range (α.part j)) := by
    refine Finset.ext fun c => ?_
    rw [YoungDiagram.mem_cells, α.mem_diag_iff, Finset.mem_biUnion]
    refine ⟨fun hk => ⟨c.1, Finset.mem_range.mpr ((YoungDiagram.mem_iff_lt_colLen.mp
        (α.mem_diag_iff.mpr (Nat.lt_of_le_of_lt (Nat.zero_le c.2) hk))).trans_le hM),
        Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr rfl, Finset.mem_range.mpr hk⟩⟩,
      fun h => Exists.elim h fun j hj =>
        (Finset.mem_singleton.mp (Finset.mem_product.mp hj.2).1).symm ▸
          Finset.mem_range.mp (Finset.mem_product.mp hj.2).2⟩
  unfold size YoungDiagram.card
  rw [hcells, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.card_product, Finset.card_singleton, one_mul, Finset.card_range]
  · intro i _ j _ hij
    change Disjoint ({i} ×ˢ Finset.range (α.part i)) ({j} ×ˢ Finset.range (α.part j))
    rw [Finset.disjoint_left]
    intro c h1 h2
    exact hij ((Finset.mem_singleton.mp (Finset.mem_product.mp h1).1).symm.trans
      (Finset.mem_singleton.mp (Finset.mem_product.mp h2).1))

lemma nStat_eq_sum_part (α : IntPartition) {M : ℕ} (hM : α.length ≤ M) :
    α.nStat = ∑ j ∈ Finset.range M, j * α.part j := by
  have hcells : α.diag.cells =
      (Finset.range M).biUnion (fun j => ({j} : Finset ℕ) ×ˢ Finset.range (α.part j)) := by
    ext ⟨i, k⟩
    simp only [YoungDiagram.mem_cells, Finset.mem_biUnion, Finset.mem_range, Finset.mem_product,
      Finset.mem_singleton, α.mem_diag_iff]
    constructor
    · intro hk
      have h0 : 0 < α.part i := Nat.lt_of_le_of_lt (Nat.zero_le k) hk
      have hi : i < α.length := YoungDiagram.mem_iff_lt_colLen.mp (α.mem_diag_iff.mpr h0)
      exact ⟨i, hi.trans_le hM, rfl, hk⟩
    · rintro ⟨j, _, rfl, hk⟩; exact hk
  unfold nStat
  rw [hcells, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_product, Finset.sum_singleton, Finset.sum_const, Finset.card_range, smul_eq_mul,
      Nat.mul_comm]
  · intro i _ j _ hij
    change Disjoint ({i} ×ˢ Finset.range (α.part i)) ({j} ×ˢ Finset.range (α.part j))
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
    exact hij (h1.1.symm.trans h2.1)

lemma length_add_le (α β : IntPartition) : (α + β).length ≤ max α.length β.length := by
  by_contra hlt
  have hgt : max α.length β.length < (α + β).length := Nat.lt_of_not_ge hlt
  have hmem : (max α.length β.length, 0) ∈ (α + β).diag :=
    YoungDiagram.mem_iff_lt_colLen.mpr hgt
  have hpos : 0 < (α + β).part (max α.length β.length) := (α + β).mem_diag_iff.mp hmem
  rw [part_add_apply, α.part_eq_zero_of_le_length (le_max_left _ _),
    β.part_eq_zero_of_le_length (le_max_right _ _)] at hpos
  omega

lemma size_add (α β : IntPartition) : (α + β).size = α.size + β.size := by
  rw [size_eq_sum_part (α + β) (length_add_le α β),
    size_eq_sum_part α (le_max_left _ _),
    size_eq_sum_part β (le_max_right _ _), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => part_add_apply α β j

lemma nStat_add (α β : IntPartition) : (α + β).nStat = α.nStat + β.nStat := by
  rw [nStat_eq_sum_part (α + β) (length_add_le α β),
    nStat_eq_sum_part α (le_max_left _ _),
    nStat_eq_sum_part β (le_max_right _ _), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [part_add_apply, Nat.mul_add]

/-- Size as an additive monoid homomorphism `IntPartition →+ ℕ`. -/
def sizeHom : IntPartition →+ ℕ where
  toFun := size
  map_zero' := size_zero
  map_add' := size_add

/-- Statistic `n(α) = ∑_{j ≥ 0} j · α_{j+1}` as an additive monoid homomorphism. -/
def nStatHom : IntPartition →+ ℕ where
  toFun := nStat
  map_zero' := nStat_zero
  map_add' := nStat_add

@[simp] lemma size_sum {ι : Type*} (s : Finset ι) (f : ι → IntPartition) :
    (∑ i ∈ s, f i).size = ∑ i ∈ s, (f i).size :=
  map_sum sizeHom f s

@[simp] lemma nStat_sum {ι : Type*} (s : Finset ι) (f : ι → IntPartition) :
    (∑ i ∈ s, f i).nStat = ∑ i ∈ s, (f i).nStat :=
  map_sum nStatHom f s

lemma part_sum {ι : Type*} (s : Finset ι) (f : ι → IntPartition) (j : ℕ) :
    (∑ i ∈ s, f i).part j = ∑ i ∈ s, (f i).part j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, part_add_apply, ih]

lemma size_eq_zero_iff {α : IntPartition} : α.size = 0 ↔ α = 0 := by
  constructor
  · intro h
    apply IntPartition.ext
    ext c
    have hempty : α.diag.cells = ∅ := Finset.card_eq_zero.mp h
    simp [hempty, show (0 : IntPartition).diag = ⊥ from rfl]
  · rintro rfl; rfl

lemma size_pos_iff {α : IntPartition} : 0 < α.size ↔ α ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, size_eq_zero_iff]

lemma diag_subset_range_prod (α : IntPartition) :
    α.diag.cells ⊆ Finset.range α.size ×ˢ Finset.range α.size := by
  intro ⟨i, j⟩ h
  have h0 : (i, 0) ∈ α.diag := α.diag.up_left_mem le_rfl (Nat.zero_le j) h
  have h1 : i < α.length := YoungDiagram.mem_iff_lt_colLen.mp h0
  have h2 : j < α.part 0 := (α.mem_diag_iff.mp h).trans_le (α.part_anti (Nat.zero_le i))
  have hlen : α.length ≤ α.size := by
    have : α.diag.col 0 ⊆ α.diag.cells := Finset.filter_subset _ _
    have hc := Finset.card_le_card this
    rwa [← YoungDiagram.colLen_eq_card] at hc
  have hrow : α.part 0 ≤ α.size := by
    have : α.diag.row 0 ⊆ α.diag.cells := Finset.filter_subset _ _
    have hc := Finset.card_le_card this
    rwa [← YoungDiagram.rowLen_eq_card] at hc
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (h1.trans_le hlen),
    Finset.mem_range.mpr (h2.trans_le hrow)⟩

end IntPartition

/-- The finite type of integer partitions of a fixed size `n`. -/
abbrev PartOf (n : ℕ) := {α : IntPartition // α.size = n}

lemma list_sum_map_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

lemma partOf_rowLens_sum {n : ℕ} (α : PartOf n) :
    (Multiset.ofList α.1.diag.rowLens).sum = n := by
  rw [Multiset.sum_coe]
  have hsum : α.1.diag.rowLens.sum = ∑ j ∈ Finset.range α.1.length, α.1.part j :=
    list_sum_map_range α.1.length α.1.part
  rw [hsum, ← α.1.size_eq_sum_part le_rfl, α.2]

def sortDesc (s : Multiset ℕ) : List ℕ :=
  @Multiset.sort ℕ s (fun a b => a ≥ b) (fun a b => Nat.decLe b a)
    ⟨fun _ _ _ h1 h2 => Nat.le_trans h2 h1⟩
    ⟨fun _ _ h1 h2 => Nat.le_antisymm h2 h1⟩
    ⟨fun a b => Nat.le_total b a⟩

lemma sortDesc_pairwise (s : Multiset ℕ) : (sortDesc s).Pairwise (fun a b => a ≥ b) :=
  @Multiset.pairwise_sort ℕ s (fun a b => a ≥ b) (fun a b => Nat.decLe b a)
    ⟨fun _ _ _ h1 h2 => Nat.le_trans h2 h1⟩
    ⟨fun _ _ h1 h2 => Nat.le_antisymm h2 h1⟩
    ⟨fun a b => Nat.le_total b a⟩

lemma sortDesc_sortedGE (s : Multiset ℕ) : (sortDesc s).SortedGE :=
  (sortDesc_pairwise s).sortedGE

lemma sortDesc_eq (s : Multiset ℕ) : (sortDesc s : Multiset ℕ) = s :=
  @Multiset.sort_eq ℕ s (fun a b => a ≥ b) (fun a b => Nat.decLe b a)
    ⟨fun _ _ _ h1 h2 => Nat.le_trans h2 h1⟩
    ⟨fun _ _ h1 h2 => Nat.le_antisymm h2 h1⟩
    ⟨fun a b => Nat.le_total b a⟩

lemma mem_sortDesc {s : Multiset ℕ} {a : ℕ} : a ∈ sortDesc s ↔ a ∈ s :=
  @Multiset.mem_sort ℕ a s (fun a b => a ≥ b) (fun a b => Nat.decLe b a)
    ⟨fun _ _ _ h1 h2 => Nat.le_trans h2 h1⟩
    ⟨fun _ _ h1 h2 => Nat.le_antisymm h2 h1⟩
    ⟨fun a b => Nat.le_total b a⟩

lemma natPartition_ofList_size {n : ℕ} (p : Nat.Partition n) :
    (IntPartition.ofList (sortDesc p.parts) (sortDesc_sortedGE p.parts)).size = n := by
  let w := sortDesc p.parts
  have hw : w.SortedGE := sortDesc_sortedGE p.parts
  have hpos : ∀ x ∈ w, 0 < x := fun x hx => p.parts_pos (mem_sortDesc.mp hx)
  have hlen : (IntPartition.ofList w hw).length = w.length := by
    unfold IntPartition.length IntPartition.ofList
    rw [← YoungDiagram.length_rowLens, YoungDiagram.rowLens_length_ofRowLens hpos]
  rw [IntPartition.size_eq_sum_part _ (le_of_eq hlen)]
  have hsum : (∑ j ∈ Finset.range w.length, (IntPartition.ofList w hw).part j) = w.sum := by
    rw [← list_sum_map_range]
    congr 1
    refine List.ext_getElem (by rw [List.length_map, List.length_range]) fun i h₁ h₂ => ?_
    rw [List.getElem_map, List.getElem_range, IntPartition.part_ofList, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h₂, Option.getD_some]
  rw [hsum]
  change (Multiset.ofList (sortDesc p.parts)).sum = n
  rw [sortDesc_eq, p.parts_sum]

def partOfToNatPartition {n : ℕ} (α : PartOf n) : Nat.Partition n where
  parts := Multiset.ofList α.1.diag.rowLens
  parts_pos := fun {x} hx => α.1.diag.pos_of_mem_rowLens x (Multiset.mem_coe.mp hx)
  parts_sum := partOf_rowLens_sum α

def natPartitionToPartOf {n : ℕ} (p : Nat.Partition n) : PartOf n :=
  ⟨IntPartition.ofList (sortDesc p.parts) (sortDesc_sortedGE p.parts),
    natPartition_ofList_size p⟩

lemma partOfToNatPartition_left_inv {n : ℕ} (α : PartOf n) :
    natPartitionToPartOf (partOfToNatPartition α) = α := by
  apply Subtype.ext
  apply IntPartition.ext
  dsimp only [natPartitionToPartOf, partOfToNatPartition, IntPartition.ofList]
  have hsort : sortDesc (Multiset.ofList α.1.diag.rowLens) = α.1.diag.rowLens := by
    have h1 : (sortDesc (Multiset.ofList α.1.diag.rowLens)).Perm α.1.diag.rowLens :=
      Quotient.exact (sortDesc_eq (Multiset.ofList α.1.diag.rowLens))
    have h2 := sortDesc_pairwise (Multiset.ofList α.1.diag.rowLens)
    have h3 := α.1.diag.rowLens_sorted.pairwise
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ ha hb => le_antisymm hb ha) h2 h3 h1
  have hdiag : YoungDiagram.ofRowLens (sortDesc (Multiset.ofList α.1.diag.rowLens))
      (sortDesc_sortedGE (Multiset.ofList α.1.diag.rowLens)) =
      YoungDiagram.ofRowLens α.1.diag.rowLens α.1.diag.rowLens_sorted := by
    congr 1
  rw [hdiag]
  exact YoungDiagram.ofRowLens_to_rowLens_eq_self

lemma partOfToNatPartition_right_inv {n : ℕ} (p : Nat.Partition n) :
    partOfToNatPartition (natPartitionToPartOf p) = p := by
  apply Nat.Partition.ext
  dsimp only [partOfToNatPartition, natPartitionToPartOf, IntPartition.ofList]
  have hpos : ∀ x ∈ sortDesc p.parts, 0 < x := fun x hx =>
    p.parts_pos (mem_sortDesc.mp hx)
  rw [YoungDiagram.rowLens_ofRowLens_eq_self hpos]
  exact sortDesc_eq p.parts

/-- Explicit equivalence between `PartOf n` and Mathlib's `Nat.Partition n`. -/
def partOfEquivNatPartition (n : ℕ) : PartOf n ≃ Nat.Partition n where
  toFun := partOfToNatPartition
  invFun := natPartitionToPartOf
  left_inv := partOfToNatPartition_left_inv
  right_inv := partOfToNatPartition_right_inv

noncomputable instance instFintypePartOf (n : ℕ) : Fintype (PartOf n) :=
  Fintype.ofEquiv (Nat.Partition n) (partOfEquivNatPartition n).symm

/-! ### 2. Set-Partition Lattice `Π_r`, Möbius Function, and Hall's Chain Formula -/

section SetPartitions

open scoped Classical

/-- The lattice `Π_r` of set partitions of `Fin r`, ordered by refinement (`π ≤ τ`). -/
abbrev SetPart (r : ℕ) := Finpartition (Finset.univ : Finset (Fin r))

/-- The proper part `Q = Π_r \ {⊤}` of the set-partition lattice. -/
abbrev ProperSetPart (r : ℕ) := {π : SetPart r // π ≠ ⊤}

/-- Number of blocks `|π|` of a set partition `π ∈ Π_r`. -/
def blockCount {r : ℕ} (π : SetPart r) : ℕ := π.parts.card

/-- The Möbius function `μ(π, ⊤) = (-1)^{|π| - 1} (|π| - 1)!` on `Π_r`. -/
def mobiusTop {r : ℕ} (π : SetPart r) : ℤ :=
  (-1 : ℤ) ^ (π.parts.card - 1) * ((π.parts.card - 1).factorial : ℤ)

/-- Entrywise block sum `λ_B = ∑_{i ∈ B} λ_i`. -/
def blockSum {r : ℕ} (lam : Fin r → IntPartition) (B : Finset (Fin r)) : IntPartition :=
  ∑ i ∈ B, lam i

lemma sum_blockSum_parts {r : ℕ} (lam : Fin r → IntPartition) (π : SetPart r) :
    ∑ B ∈ π.parts, blockSum lam B = ∑ i : Fin r, lam i := by
  have h1 : ∑ B ∈ π.parts, blockSum lam B = ∑ B ∈ π.parts, ∑ i ∈ id B, lam i := rfl
  rw [h1, ← Finset.sum_biUnion (fun B hB C hC hBC => π.disjoint hB hC hBC)]
  congr 1
  rw [← Finset.sup_eq_biUnion]
  exact π.sup_parts

lemma sum_nStat_blockSum {r : ℕ} (lam : Fin r → IntPartition) (π : SetPart r) :
    ∑ B ∈ π.parts, (blockSum lam B).nStat = ∑ i : Fin r, (lam i).nStat := by
  rw [← IntPartition.nStat_sum, sum_blockSum_parts, IntPartition.nStat_sum]

lemma sum_size_blockSum {r : ℕ} (lam : Fin r → IntPartition) (π : SetPart r) :
    ∑ B ∈ π.parts, (blockSum lam B).size = ∑ i : Fin r, (lam i).size := by
  rw [← IntPartition.size_sum, sum_blockSum_parts, IntPartition.size_sum]

lemma univ_fin_ne_bot {r : ℕ} (hr : 1 ≤ r) : (Finset.univ : Finset (Fin r)) ≠ ⊥ := by
  intro h
  have : (⟨0, hr⟩ : Fin r) ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ _
  rw [h] at this
  exact Finset.notMem_empty _ this

lemma parts_top {r : ℕ} (hr : 1 ≤ r) :
    ((⊤ : SetPart r).parts) = {Finset.univ} := by
  have hne : (Finset.univ : Finset (Fin r)) ≠ ⊥ := univ_fin_ne_bot hr
  change (if h : (Finset.univ : Finset (Fin r)) = ⊥
    then (Finpartition.empty _).copy h.symm else Finpartition.indiscrete h).parts = {Finset.univ}
  rw [dite_eq_right hne]
  rfl

lemma parts_card_top {r : ℕ} (hr : 1 ≤ r) : ((⊤ : SetPart r).parts).card = 1 := by
  rw [parts_top hr, Finset.card_singleton]

lemma parts_card_pos {r : ℕ} (hr : 1 ≤ r) (π : SetPart r) : 1 ≤ π.parts.card := by
  have h := Finpartition.card_mono (le_top : π ≤ ⊤)
  rwa [parts_card_top hr] at h

lemma parts_card_le {r : ℕ} (π : SetPart r) : π.parts.card ≤ r := by
  have hsum : ∑ B ∈ π.parts, (id B).card = r := by
    rw [← Finset.card_biUnion (fun B hB C hC hBC => π.disjoint hB hC hBC)]
    have hsup : π.parts.biUnion id = (Finset.univ : Finset (Fin r)) := by
      rw [← Finset.sup_eq_biUnion]; exact π.sup_parts
    rw [hsup, Finset.card_univ, Fintype.card_fin]
  have h1 : ∀ B ∈ π.parts, 1 ≤ (id B).card := fun B hB =>
    Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp (π.ne_bot hB))
  calc π.parts.card = ∑ _B ∈ π.parts, 1 := by simp
    _ ≤ ∑ B ∈ π.parts, (id B).card := Finset.sum_le_sum h1
    _ = r := hsum

lemma eq_top_iff_parts_card_eq_one {r : ℕ} (hr : 1 ≤ r) (π : SetPart r) :
    π = ⊤ ↔ π.parts.card = 1 := by
  constructor
  · rintro rfl; exact parts_card_top hr
  · intro hcard
    obtain ⟨B, hB⟩ := Finset.card_eq_one.mp hcard
    have hBuniv : B = Finset.univ := by
      have := π.sup_parts
      rw [hB, Finset.sup_singleton, id_eq] at this
      exact this
    apply Finpartition.ext
    rw [hB, hBuniv, parts_top hr]

lemma lt_implies_card_lt {r : ℕ} {π τ : SetPart r} (h : π < τ) :
    τ.parts.card < π.parts.card := by
  have hle := Finpartition.card_mono h.le
  refine lt_of_le_of_ne hle fun heq => h.ne ?_
  have huniq : ∀ B : π.parts, ∃ C : τ.parts, B.1 ⊆ C.1 := fun B => by
    obtain ⟨C, hC, hBC⟩ := h.le B.2
    exact ⟨⟨C, hC⟩, hBC⟩
  choose f hsub using huniq
  have hsurj : Function.Surjective f := by
    intro C
    obtain ⟨B, hB, hBC⟩ := Finpartition.exists_le_of_le h.le C.2
    refine ⟨⟨B, hB⟩, ?_⟩
    by_contra hne
    have hdisj := τ.disjoint (f ⟨B, hB⟩).2 C.2 (fun hEq => hne (Subtype.ext hEq))
    exact π.ne_bot hB (disjoint_self.mp (hdisj.mono (hsub ⟨B, hB⟩) hBC))
  have hcard : Fintype.card π.parts = Fintype.card τ.parts := by simp [heq]
  have hinj : Function.Injective f :=
    ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard⟩).1
  apply Finpartition.ext
  ext C
  constructor
  · intro hC
    have hCeq : C = (f ⟨C, hC⟩).1 := by
      refine Finset.Subset.antisymm (hsub ⟨C, hC⟩) fun x hx => ?_
      have hxuniv : x ∈ π.parts.sup id := by rw [π.sup_parts]; exact Finset.mem_univ x
      rw [Finset.sup_eq_biUnion, Finset.mem_biUnion] at hxuniv
      obtain ⟨B, hB, hxB⟩ := hxuniv
      have hxf : x ∈ (f ⟨B, hB⟩).1 := hsub ⟨B, hB⟩ hxB
      have hfeq : f ⟨B, hB⟩ = f ⟨C, hC⟩ := by
        apply Subtype.ext
        by_contra hne
        exact Finset.disjoint_left.mp (τ.disjoint (f ⟨B, hB⟩).2 (f ⟨C, hC⟩).2 hne) hxf hx
      have hBC : B = C := congrArg Subtype.val (hinj hfeq)
      rwa [← hBC]
    rw [hCeq]; exact (f ⟨C, hC⟩).2
  · intro hC
    obtain ⟨B, hBC⟩ := hsurj ⟨C, hC⟩
    have hBCval : (f B).1 = C := congrArg Subtype.val hBC
    have hBeq : B.1 = C := by
      refine Finset.Subset.antisymm (hBCval ▸ hsub B) fun x hx => ?_
      have hxuniv : x ∈ π.parts.sup id := by rw [π.sup_parts]; exact Finset.mem_univ x
      rw [Finset.sup_eq_biUnion, Finset.mem_biUnion] at hxuniv
      obtain ⟨B', hB', hxB'⟩ := hxuniv
      have hxf : x ∈ (f ⟨B', hB'⟩).1 := hsub ⟨B', hB'⟩ hxB'
      have hfeq : f ⟨B', hB'⟩ = ⟨C, hC⟩ := by
        apply Subtype.ext
        by_contra hne
        exact Finset.disjoint_left.mp (τ.disjoint (f ⟨B', hB'⟩).2 hC hne) hxf hx
      have hB'B : B' = B.1 := congrArg Subtype.val (hinj (hfeq.trans hBC.symm))
      rwa [← hB'B]
    rw [← hBeq]; exact B.2

@[simp] lemma mobiusTop_top {r : ℕ} (hr : 1 ≤ r) : mobiusTop (⊤ : SetPart r) = 1 := by
  simp [mobiusTop, parts_card_top hr]

/-- Every element `i : Fin r` belongs to a unique block of `π : SetPart r`. -/
lemma existsUnique_mem_parts {r : ℕ} (π : SetPart r) (i : Fin r) :
    ∃! B, B ∈ π.parts ∧ i ∈ B := by
  have hi : i ∈ π.parts.biUnion id := by
    rw [← Finset.sup_eq_biUnion, π.sup_parts]; exact Finset.mem_univ i
  rw [Finset.mem_biUnion] at hi
  obtain ⟨B, hB, hiB⟩ := hi
  refine ⟨B, ⟨hB, hiB⟩, ?_⟩
  rintro C ⟨hC, hiC⟩
  by_contra hne
  exact Finset.disjoint_left.mp (π.disjoint hC hB hne) hiC hiB

/-- The unique block of `π` containing `i`. -/
noncomputable def blockOf {r : ℕ} (π : SetPart r) (i : Fin r) : Finset (Fin r) :=
  Classical.choose (existsUnique_mem_parts π i)

lemma blockOf_mem {r : ℕ} (π : SetPart r) (i : Fin r) : blockOf π i ∈ π.parts :=
  (Classical.choose_spec (existsUnique_mem_parts π i)).1.1

lemma mem_blockOf {r : ℕ} (π : SetPart r) (i : Fin r) : i ∈ blockOf π i :=
  (Classical.choose_spec (existsUnique_mem_parts π i)).1.2

lemma eq_blockOf {r : ℕ} (π : SetPart r) {i : Fin r} {B : Finset (Fin r)}
    (hB : B ∈ π.parts) (hi : i ∈ B) : B = blockOf π i :=
  (Classical.choose_spec (existsUnique_mem_parts π i)).2 B ⟨hB, hi⟩

/-! ### 2.1 Empty-Partition Cumulant Vanishing & Sum of `mobiusTop` -/

/-- Removing the last element `Fin.last n` from a set partition of `Fin (n + 1)`
yields a set partition of `Fin n`. -/
def eraseLast {n : ℕ} (π : SetPart (n + 1)) : SetPart n where
  parts := (π.parts.image (fun B =>
    Finset.univ.filter (fun i : Fin n => i.castSucc ∈ B))).erase ∅
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_image] at hA hB
    obtain ⟨_, A', hA', rfl⟩ := hA
    obtain ⟨_, B', hB', rfl⟩ := hB
    have hne : A' ≠ B' := fun h => hAB (by rw [h])
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro i hiA hiB
    simp only [id_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hiA hiB
    exact Finset.disjoint_left.mp (π.disjoint hA' hB' hne) hiA hiB
  sup_parts := by
    ext i
    simp only [Finset.mem_univ, iff_true, Finset.sup_eq_biUnion, Finset.mem_biUnion,
      Finset.mem_erase, Finset.mem_image, id_eq]
    refine ⟨Finset.univ.filter (fun j : Fin n => j.castSucc ∈ blockOf π i.castSucc),
      ⟨?_, blockOf π i.castSucc, blockOf_mem π i.castSucc, rfl⟩, ?_⟩
    · exact Finset.Nonempty.ne_empty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_blockOf π i.castSucc⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, mem_blockOf π i.castSucc⟩
  bot_notMem := Finset.notMem_erase ∅ _

/-- Insert `Fin.last n` as a new singleton block into `π' : SetPart n`. -/
def insertSingleton {n : ℕ} (π' : SetPart n) : SetPart (n + 1) where
  parts := insert {Fin.last n} (π'.parts.image (Finset.map Fin.castSuccEmb))
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hA hB
    change Disjoint A B
    rcases hA with rfl | ⟨A', hA', rfl⟩ <;> rcases hB with rfl | ⟨B', hB', rfl⟩
    · exact absurd rfl hAB
    · rw [Finset.disjoint_singleton_left]; simp
    · rw [Finset.disjoint_singleton_right]; simp
    · have hne : A' ≠ B' := fun h => hAB (by rw [h])
      rw [Finset.disjoint_left]
      intro x hxA hxB
      simp only [Finset.mem_map, Fin.coe_castSuccEmb] at hxA hxB
      obtain ⟨a, ha, rfl⟩ := hxA
      obtain ⟨b, hb, hba⟩ := hxB
      have hab : b = a := Fin.castSucc_injective n hba
      exact Finset.disjoint_left.mp (π'.disjoint hA' hB' hne) ha (hab ▸ hb)
  sup_parts := by
    ext x
    simp only [Finset.mem_univ, iff_true, Finset.sup_eq_biUnion, Finset.mem_biUnion,
      Finset.mem_insert, Finset.mem_image, id_eq]
    refine Fin.lastCases ?_ ?_ x
    · exact ⟨{Fin.last n}, Or.inl rfl, Finset.mem_singleton_self _⟩
    · intro i
      exact ⟨(blockOf π' i).map Fin.castSuccEmb,
        Or.inr ⟨blockOf π' i, blockOf_mem π' i, rfl⟩,
        Finset.mem_map.mpr ⟨i, mem_blockOf π' i, rfl⟩⟩
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_image]
    rintro (h1 | ⟨B, hB, hmap⟩)
    · exact (Finset.singleton_nonempty (Fin.last n)).ne_empty h1.symm
    · exact π'.ne_bot hB (Finset.map_eq_empty.mp hmap)

/-- Insert `Fin.last n` into an existing block `C ∈ π'.parts`. -/
def insertIntoBlock {n : ℕ} (π' : SetPart n) (C : π'.parts) : SetPart (n + 1) where
  parts := π'.parts.image (fun B =>
    if B = C.1 then insert (Fin.last n) (B.map Fin.castSuccEmb) else B.map Fin.castSuccEmb)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    simp only [Finset.mem_coe, Finset.mem_image] at hA hB
    obtain ⟨A', hA', rfl⟩ := hA
    obtain ⟨B', hB', rfl⟩ := hB
    have hne : A' ≠ B' := fun h => hAB (by rw [h])
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [id_eq] at hxA hxB
    split_ifs at hxA hxB with h1 h2 h2
    · exact hne (h1.trans h2.symm)
    · simp only [Finset.mem_insert, Finset.mem_map, Fin.coe_castSuccEmb] at hxA hxB
      obtain ⟨b, hb, rfl⟩ := hxB
      rcases hxA with hlast | ⟨a, ha, hab⟩
      · exact Fin.castSucc_ne_last b hlast
      · exact Finset.disjoint_left.mp (π'.disjoint hA' hB' hne) ha
          ((Fin.castSucc_injective n hab) ▸ hb)
    · simp only [Finset.mem_insert, Finset.mem_map, Fin.coe_castSuccEmb] at hxA hxB
      obtain ⟨a, ha, rfl⟩ := hxA
      rcases hxB with hlast | ⟨b, hb, hba⟩
      · exact Fin.castSucc_ne_last a hlast
      · exact Finset.disjoint_left.mp (π'.disjoint hA' hB' hne) ha
          ((Fin.castSucc_injective n hba).symm ▸ hb)
    · simp only [Finset.mem_map, Fin.coe_castSuccEmb] at hxA hxB
      obtain ⟨a, ha, rfl⟩ := hxA
      obtain ⟨b, hb, hba⟩ := hxB
      exact Finset.disjoint_left.mp (π'.disjoint hA' hB' hne) ha
          ((Fin.castSucc_injective n hba) ▸ hb)
  sup_parts := by
    ext x
    simp only [Finset.mem_univ, iff_true, Finset.sup_eq_biUnion, Finset.mem_biUnion,
      Finset.mem_image, id_eq]
    refine Fin.lastCases ?_ ?_ x
    · refine ⟨insert (Fin.last n) (C.1.map Fin.castSuccEmb),
        ⟨C.1, C.2, by simp⟩, Finset.mem_insert_self _ _⟩
    · intro i
      refine ⟨if blockOf π' i = C.1 then insert (Fin.last n) ((blockOf π' i).map Fin.castSuccEmb)
          else (blockOf π' i).map Fin.castSuccEmb, ⟨blockOf π' i, blockOf_mem π' i, rfl⟩, ?_⟩
      split_ifs
      · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, mem_blockOf π' i, rfl⟩)
      · exact Finset.mem_map.mpr ⟨i, mem_blockOf π' i, rfl⟩
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_image, not_exists, not_and]
    intro B hB hEq
    split_ifs at hEq
    · exact (Finset.insert_nonempty _ _).ne_empty hEq
    · exact π'.ne_bot hB (Finset.map_eq_empty.mp hEq)

lemma sigma_option_none_ext {α : Type*} {P : α → Type*} {a b : α}
    (hab : a = b) : (⟨a, none⟩ : Σ c, Option (P c)) = ⟨b, none⟩ := by
  subst hab; rfl

lemma sigma_option_some_ext {α : Type*} {P : α → Type*} {a b : α}
    (hab : a = b) {x : P a} {y : P b} (hxy : HEq x y) :
    (⟨a, some x⟩ : Σ c, Option (P c)) = ⟨b, some y⟩ := by
  subst hab
  cases eq_of_heq hxy
  rfl

/-- Decomposition of `SetPart (n + 1)` over `SetPart n`: either `{last}` is a singleton block
(`none`) or `last` lies in some block `C` of `eraseLast π` (`some C`). -/
noncomputable def setPartSuccEquiv (n : ℕ) :
    (Σ π' : SetPart n, Option π'.parts) ≃ SetPart (n + 1) where
  toFun
    | ⟨π', none⟩ => insertSingleton π'
    | ⟨π', some C⟩ => insertIntoBlock π' C
  invFun π :=
    let π' := eraseLast π
    let B₀ := blockOf π (Fin.last n)
    let C₀ := Finset.univ.filter (fun i : Fin n => i.castSucc ∈ B₀)
    if h : C₀.Nonempty then
      ⟨π', some ⟨C₀, Finset.mem_erase.mpr ⟨Finset.ne_empty_iff_nonempty.mpr h,
        Finset.mem_image.mpr ⟨B₀, blockOf_mem π (Fin.last n), rfl⟩⟩⟩⟩
    else
      ⟨π', none⟩
  left_inv := by
    rintro ⟨π', opt⟩
    rcases opt with _ | ⟨C, hC⟩
    · have hB : blockOf (insertSingleton π') (Fin.last n) = {Fin.last n} :=
        (eq_blockOf (insertSingleton π') (Finset.mem_insert_self _ _)
          (Finset.mem_singleton_self _)).symm
      have hC0 : Finset.univ.filter (fun i : Fin n =>
          i.castSucc ∈ blockOf (insertSingleton π') (Fin.last n)) = ∅ := by
        rw [hB]; ext i; simp [Fin.castSucc_ne_last]
      have hne : ¬ (Finset.univ.filter (fun i : Fin n =>
          i.castSucc ∈ blockOf (insertSingleton π') (Fin.last n))).Nonempty := by
        rw [hC0]; exact Finset.not_nonempty_empty
      have herase : eraseLast (insertSingleton π') = π' := by
        apply Finpartition.ext
        ext B
        simp only [eraseLast, insertSingleton, Finset.mem_erase, Finset.mem_image,
          Finset.mem_insert]
        constructor
        · rintro ⟨hBne, A, rfl | ⟨A', hA', rfl⟩, rfl⟩
          · exfalso; apply hBne; ext i; simp [Fin.castSucc_ne_last]
          · convert hA' using 1; ext i; simp
        · intro hB
          refine ⟨π'.ne_bot hB, B.map Fin.castSuccEmb, Or.inr ⟨B, hB, rfl⟩, ?_⟩
          ext i; simp
      dsimp only
      rw [dite_eq_right hne]
      exact sigma_option_none_ext (P := fun p : SetPart n => p.parts) herase
    · have hB : blockOf (insertIntoBlock π' ⟨C, hC⟩) (Fin.last n) =
          insert (Fin.last n) (C.map Fin.castSuccEmb) := by
        refine (eq_blockOf (insertIntoBlock π' ⟨C, hC⟩) ?_ (Finset.mem_insert_self _ _)).symm
        exact Finset.mem_image.mpr ⟨C, hC, by simp⟩
      have hC0 : Finset.univ.filter (fun i : Fin n =>
          i.castSucc ∈ blockOf (insertIntoBlock π' ⟨C, hC⟩) (Fin.last n)) = C := by
        rw [hB]; ext i; simp [Fin.castSucc_ne_last]
      have hne : (Finset.univ.filter (fun i : Fin n =>
          i.castSucc ∈ blockOf (insertIntoBlock π' ⟨C, hC⟩) (Fin.last n))).Nonempty := by
        rw [hC0]; exact Finset.ne_empty_iff_nonempty.mp (π'.ne_bot hC)
      have herase : eraseLast (insertIntoBlock π' ⟨C, hC⟩) = π' := by
        apply Finpartition.ext
        ext B
        simp only [eraseLast, insertIntoBlock, Finset.mem_erase, Finset.mem_image]
        constructor
        · rintro ⟨_, A, ⟨A', hA', rfl⟩, rfl⟩
          convert hA' using 1
          ext i
          split_ifs <;> simp [Fin.castSucc_ne_last]
        · intro hB
          refine ⟨π'.ne_bot hB, _, ⟨B, hB, rfl⟩, ?_⟩
          ext i
          split_ifs <;> simp [Fin.castSucc_ne_last]
      dsimp only
      rw [dite_eq_left hne]
      refine sigma_option_some_ext (P := fun p : SetPart n => p.parts) herase ?_
      have h1 : ∀ (π₁ : SetPart n) (heq : π₁ = π') (S : Finset (Fin n)) (hS : S ∈ π₁.parts)
          (hSC : S = C), HEq (⟨S, hS⟩ : π₁.parts) (⟨C, hC⟩ : π'.parts) := by
        intro π₁ heq S hS hSC
        subst heq; subst hSC; rfl
      exact h1 _ herase _ _ hC0
  right_inv π := by
    dsimp only
    let B₀ := blockOf π (Fin.last n)
    let C₀ := Finset.univ.filter (fun i : Fin n => i.castSucc ∈ B₀)
    have hreconstruct : ∀ B ∈ π.parts,
        let fB := Finset.univ.filter (fun i : Fin n => i.castSucc ∈ B)
        if B = B₀ then B = insert (Fin.last n) (fB.map Fin.castSuccEmb)
        else B = fB.map Fin.castSuccEmb := by
      intro B hB
      split_ifs with hBB₀
      · subst hBB₀
        ext x
        refine Fin.lastCases ?_ ?_ x
        · simp [B₀, mem_blockOf]
        · intro i; simp
      · ext x
        refine Fin.lastCases ?_ ?_ x
        · simp only [Finset.mem_map, Fin.coe_castSuccEmb, Fin.castSucc_ne_last, and_false,
            exists_false, iff_false]
          intro hmem
          exact hBB₀ (eq_blockOf π hB hmem)
        · intro i; simp
    split_ifs with hne
    · apply Finpartition.ext
      ext B
      simp only [insertIntoBlock, eraseLast, Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨A, ⟨hAne, B', hB', rfl⟩, rfl⟩
        by_cases hBB : B' = B₀
        · subst hBB
          rw [ite_eq_left rfl]
          have h := hreconstruct B₀ (blockOf_mem π (Fin.last n))
          rw [ite_eq_left rfl] at h
          rw [← h]
          exact blockOf_mem π (Fin.last n)
        · have hAneC : (Finset.univ.filter (fun i : Fin n => i.castSucc ∈ B')) ≠ C₀ := by
            intro heq
            obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp hAne
            have hi1 : i.castSucc ∈ B' := (Finset.mem_filter.mp hi).2
            have hi2 : i ∈ C₀ := heq ▸ hi
            have hi3 : i.castSucc ∈ B₀ := (Finset.mem_filter.mp hi2).2
            exact hBB ((eq_blockOf π hB' hi1).trans (eq_blockOf π (blockOf_mem π _) hi3).symm)
          rw [ite_eq_right hAneC]
          have h := hreconstruct B' hB'
          rw [ite_eq_right hBB] at h
          rwa [← h]
      · intro hB
        let fB := Finset.univ.filter (fun i : Fin n => i.castSucc ∈ B)
        by_cases hBB : B = B₀
        · subst hBB
          refine ⟨C₀, ⟨Finset.ne_empty_iff_nonempty.mpr hne, B₀, hB, rfl⟩, ?_⟩
          rw [ite_eq_left rfl]
          have h := hreconstruct B₀ hB
          rw [ite_eq_left rfl] at h
          exact h.symm
        · have hfBne : fB ≠ ∅ := by
            obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp (π.ne_bot hB)
            refine Fin.lastCases (fun hlast => absurd (eq_blockOf π hB hlast) hBB)
              (fun i hi => Finset.ne_empty_iff_nonempty.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩) x hx
          have hfBneC : fB ≠ C₀ := by
            intro heq
            obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp hfBne
            have hi1 : i.castSucc ∈ B := (Finset.mem_filter.mp hi).2
            have hi2 : i ∈ C₀ := heq ▸ hi
            have hi3 : i.castSucc ∈ B₀ := (Finset.mem_filter.mp hi2).2
            exact hBB ((eq_blockOf π hB hi1).trans (eq_blockOf π (blockOf_mem π _) hi3).symm)
          refine ⟨fB, ⟨hfBne, B, hB, rfl⟩, ?_⟩
          rw [ite_eq_right hfBneC]
          have h := hreconstruct B hB
          rw [ite_eq_right hBB] at h
          exact h.symm
    · have hC0empty : C₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hB0eq : B₀ = {Fin.last n} := by
        have h := hreconstruct B₀ (blockOf_mem π (Fin.last n))
        rw [ite_eq_left rfl] at h
        rw [h, show Finset.univ.filter (fun i : Fin n => i.castSucc ∈ B₀) = C₀ from rfl, hC0empty]
        simp
      apply Finpartition.ext
      ext B
      simp only [insertSingleton, eraseLast, Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨A, ⟨hAne, B', hB', rfl⟩, rfl⟩)
        · rw [← hB0eq]; exact blockOf_mem π (Fin.last n)
        · have hBB : B' ≠ B₀ := by
            rintro rfl
            exact hAne hC0empty
          have h := hreconstruct B' hB'
          rw [ite_eq_right hBB] at h
          rwa [← h]
      · intro hB
        by_cases hBB : B = B₀
        · left; exact hBB.trans hB0eq
        · right
          let fB := Finset.univ.filter (fun i : Fin n => i.castSucc ∈ B)
          have hfBne : fB ≠ ∅ := by
            obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp (π.ne_bot hB)
            refine Fin.lastCases (fun hlast => absurd (eq_blockOf π hB hlast) hBB)
              (fun i hi => Finset.ne_empty_iff_nonempty.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩) x hx
          refine ⟨fB, ⟨hfBne, B, hB, rfl⟩, ?_⟩
          have h := hreconstruct B hB
          rw [ite_eq_right hBB] at h
          exact h.symm

lemma setPartSuccEquiv_none {n : ℕ} (π' : SetPart n) :
    setPartSuccEquiv n ⟨π', none⟩ = insertSingleton π' := rfl

lemma setPartSuccEquiv_some {n : ℕ} (π' : SetPart n) (C : π'.parts) :
    setPartSuccEquiv n ⟨π', some C⟩ = insertIntoBlock π' C := rfl

lemma card_parts_insertSingleton {n : ℕ} (π' : SetPart n) :
    (insertSingleton π').parts.card = π'.parts.card + 1 := by
  unfold insertSingleton
  rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective]
  · intro A B h
    ext i
    have := congrArg (fun s => i.castSucc ∈ s) h
    simpa using this
  · simp only [Finset.mem_image, not_exists, not_and]
    intro B _ h
    have := congrArg (fun s => Fin.last n ∈ s) h
    simp at this

lemma card_parts_insertIntoBlock {n : ℕ} (π' : SetPart n) (C : π'.parts) :
    (insertIntoBlock π' C).parts.card = π'.parts.card := by
  unfold insertIntoBlock
  refine Finset.card_image_of_injOn fun A _ B _ h => ?_
  ext i
  have := congrArg (fun s => i.castSucc ∈ s) h
  split_ifs at this <;> simpa [Fin.castSucc_ne_last] using this

/-- **Empty-partition cumulant vanishing** (`paper.tex`, Proof of Theorem 1, $r \ge 2$ with an
empty input): if `r ≥ 2`, `F 0 = 1`, and some `lam i₀ = 0`, then the cumulant vanishes. -/
theorem cumulant_eq_zero_of_empty {A : Type*} [CommRing A]
    (F : IntPartition → A) (hF0 : F 0 = 1)
    {r : ℕ} (hr : 2 ≤ r) (lam : Fin r → IntPartition)
    (i₀ : Fin r) (hi₀ : lam i₀ = 0) :
    ∑ π : SetPart r, (mobiusTop π : A) * ∏ B ∈ π.parts, F (blockSum lam B) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap i₀ (Fin.last m)
  let lam' : Fin (m + 1) → IntPartition := fun i => lam (σ i)
  have hlast : lam' (Fin.last m) = 0 := by simp [lam', σ, hi₀]
  let actSetPart : SetPart (m + 1) ≃ SetPart (m + 1) :=
    { toFun := fun π =>
        { parts := π.parts.image (Finset.map σ.symm.toEmbedding)
          supIndep := by
            rw [Finset.supIndep_iff_pairwiseDisjoint]
            intro X hX Y hY hXY
            simp only [Finset.mem_coe, Finset.mem_image] at hX hY
            obtain ⟨X', hX', rfl⟩ := hX
            obtain ⟨Y', hY', rfl⟩ := hY
            have hne : X' ≠ Y' := fun h => hXY (by rw [h])
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro x hx hy
            simp only [id_eq, Finset.mem_map, Equiv.coe_toEmbedding] at hx hy
            obtain ⟨a, ha, rfl⟩ := hx
            obtain ⟨b, hb, hba⟩ := hy
            exact Finset.disjoint_left.mp (π.disjoint hX' hY' hne) ha (σ.symm.injective hba ▸ hb)
          sup_parts := by
            ext x
            simp only [Finset.mem_univ, iff_true, Finset.sup_eq_biUnion, Finset.mem_biUnion,
              Finset.mem_image, id_eq]
            exact ⟨(blockOf π (σ x)).map σ.symm.toEmbedding,
              ⟨blockOf π (σ x), blockOf_mem π (σ x), rfl⟩,
              Finset.mem_map.mpr ⟨σ x, mem_blockOf π (σ x), by simp⟩⟩
          bot_notMem := by
            simp only [Finset.bot_eq_empty, Finset.mem_image, not_exists, not_and]
            intro B hB h; exact π.ne_bot hB (Finset.map_eq_empty.mp h) }
      invFun := fun π =>
        { parts := π.parts.image (Finset.map σ.toEmbedding)
          supIndep := by
            rw [Finset.supIndep_iff_pairwiseDisjoint]
            intro X hX Y hY hXY
            simp only [Finset.mem_coe, Finset.mem_image] at hX hY
            obtain ⟨X', hX', rfl⟩ := hX
            obtain ⟨Y', hY', rfl⟩ := hY
            have hne : X' ≠ Y' := fun h => hXY (by rw [h])
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro x hx hy
            simp only [id_eq, Finset.mem_map, Equiv.coe_toEmbedding] at hx hy
            obtain ⟨a, ha, rfl⟩ := hx
            obtain ⟨b, hb, hba⟩ := hy
            exact Finset.disjoint_left.mp (π.disjoint hX' hY' hne) ha (σ.injective hba ▸ hb)
          sup_parts := by
            ext x
            simp only [Finset.mem_univ, iff_true, Finset.sup_eq_biUnion, Finset.mem_biUnion,
              Finset.mem_image, id_eq]
            exact ⟨(blockOf π (σ.symm x)).map σ.toEmbedding,
              ⟨blockOf π (σ.symm x), blockOf_mem π (σ.symm x), rfl⟩,
              Finset.mem_map.mpr ⟨σ.symm x, mem_blockOf π (σ.symm x), by simp⟩⟩
          bot_notMem := by
            simp only [Finset.bot_eq_empty, Finset.mem_image, not_exists, not_and]
            intro B hB h; exact π.ne_bot hB (Finset.map_eq_empty.mp h) }
      left_inv := fun π => by
        apply Finpartition.ext; ext B
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨A, ⟨B', hB', rfl⟩, rfl⟩
          convert hB' using 1; ext x; simp
        · intro hB
          refine ⟨B.map σ.symm.toEmbedding, ⟨B, hB, rfl⟩, ?_⟩; ext x; simp
      right_inv := fun π => by
        apply Finpartition.ext; ext B
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨A, ⟨B', hB', rfl⟩, rfl⟩
          convert hB' using 1; ext x; simp
        · intro hB
          refine ⟨B.map σ.toEmbedding, ⟨B, hB, rfl⟩, ?_⟩; ext x; simp }
  have hreindex :
      ∑ π : SetPart (m + 1), (mobiusTop π : A) * ∏ B ∈ π.parts, F (blockSum lam B) =
      ∑ π : SetPart (m + 1), (mobiusTop π : A) * ∏ B ∈ π.parts, F (blockSum lam' B) := by
    refine Fintype.sum_equiv actSetPart _ _ fun π => ?_
    have hcard : (actSetPart π).parts.card = π.parts.card := by
      refine Finset.card_image_of_injective _ fun X Y h => ?_
      ext x
      have := congrArg (fun s => σ.symm x ∈ s) h
      simpa using this
    congr 1
    · simp [mobiusTop, hcard]
    · change ∏ B ∈ π.parts, F (blockSum lam B) =
        ∏ B ∈ π.parts.image (Finset.map σ.symm.toEmbedding), F (blockSum lam' B)
      rw [Finset.prod_image]
      · refine Finset.prod_congr rfl fun B _ => ?_
        congr 1; unfold blockSum
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun i _ => by simp [lam']
      · intro X _ Y _ h; ext x
        have := congrArg (fun s => σ.symm x ∈ s) h; simpa using this
  rw [hreindex]
  rw [← Fintype.sum_equiv (setPartSuccEquiv m) _ _ (fun _ => rfl)]
  rw [Fintype.sum_sigma]
  refine Finset.sum_eq_zero fun π' _ => ?_
  rw [Fintype.sum_option]
  let P : A := ∏ B ∈ π'.parts, F (blockSum (fun i : Fin m => lam' i.castSucc) B)
  have hnone : ∏ B ∈ (insertSingleton π').parts, F (blockSum lam' B) = P := by
    unfold insertSingleton
    rw [Finset.prod_insert]
    · have hsing : blockSum lam' {Fin.last m} = 0 := by simp [blockSum, hlast]
      rw [hsing, hF0, one_mul, Finset.prod_image]
      · refine Finset.prod_congr rfl fun B _ => ?_
        congr 1; unfold blockSum; rw [Finset.sum_map]; rfl
      · intro X _ Y _ h; ext i
        have := congrArg (fun s => i.castSucc ∈ s) h; simpa using this
    · simp only [Finset.mem_image, not_exists, not_and]
      intro B _ h
      have := congrArg (fun s => Fin.last m ∈ s) h
      simp at this
  have hsome : ∀ C : π'.parts, ∏ B ∈ (insertIntoBlock π' C).parts, F (blockSum lam' B) = P := by
    intro C
    unfold insertIntoBlock
    rw [Finset.prod_image]
    · refine Finset.prod_congr rfl fun B _ => ?_
      congr 1; unfold blockSum
      by_cases hBC : B = C.1
      · rw [ite_eq_left hBC, Finset.sum_insert (by simp), hlast, zero_add, Finset.sum_map]; rfl
      · rw [ite_eq_right hBC, Finset.sum_map]; rfl
    · intro X _ Y _ h; ext i
      have := congrArg (fun s => i.castSucc ∈ s) h
      by_cases hX : X = C.1 <;> by_cases hY : Y = C.1 <;>
        simp [hX, hY, Fin.castSucc_ne_last] at this ⊢ <;> exact this
  rw [setPartSuccEquiv_none, hnone]
  simp_rw [setPartSuccEquiv_some, hsome]
  rw [← Finset.sum_mul, ← add_mul]
  have hbpos : 1 ≤ π'.parts.card := parts_card_pos hm π'
  have hmob : (mobiusTop (insertSingleton π') : A) +
      ∑ C : π'.parts, (mobiusTop (insertIntoBlock π' C) : A) = 0 := by
    have h1 : mobiusTop (insertSingleton π') =
        (-1 : ℤ) ^ π'.parts.card * (π'.parts.card.factorial : ℤ) := by
      simp [mobiusTop, card_parts_insertSingleton]
    have h2 : ∀ C : π'.parts, mobiusTop (insertIntoBlock π' C) = mobiusTop π' := fun C => by
      simp [mobiusTop, card_parts_insertIntoBlock]
    simp_rw [h1, h2]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    norm_cast
    unfold mobiusTop
    obtain ⟨k, hk⟩ : ∃ k, π'.parts.card = k + 1 := ⟨π'.parts.card - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, Nat.factorial_succ, pow_succ]
    push_cast
    ring
  rw [hmob, zero_mul]

/-- The sum of `mobiusTop π` over all `π ∈ Π_r` equals `1` for `r = 1` and `0` for `r ≥ 2`. -/
theorem sum_mobiusTop {r : ℕ} (hr : 1 ≤ r) :
    ∑ π : SetPart r, mobiusTop π = if r = 1 then 1 else 0 := by
  by_cases hr1 : r = 1
  · subst hr1
    rw [ite_eq_left rfl]
    have huniq : ∀ π : SetPart 1, π = ⊤ := fun π => by
      rw [eq_top_iff_parts_card_eq_one le_rfl]
      exact le_antisymm (parts_card_le π) (parts_card_pos le_rfl π)
    rw [Finset.sum_eq_single (⊤ : SetPart 1)]
    · exact mobiusTop_top le_rfl
    · intro π _ hne; exact absurd (huniq π) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hr1]
    have hr2 : 2 ≤ r := by omega
    have h := cumulant_eq_zero_of_empty (A := ℤ) (fun _ => (1 : ℤ)) rfl hr2 (fun _ => 0) ⟨0, hr⟩ rfl
    simpa using h

/-! ### 2.2 Upper Interval Order Isomorphism `[π, ⊤] ≃o SetPart |π|` & Möbius Recurrence -/

/-- For `π : SetPart r`, the upper interval `{τ : SetPart r // π ≤ τ}` is order-isomorphic
to `SetPart π.parts.card` (preserving block counts). -/
noncomputable def upperIntervalEquiv {r : ℕ} (π : SetPart r) :
    {τ : SetPart r // π ≤ τ} ≃o SetPart π.parts.card :=
  let e : Fin π.parts.card ≃ π.parts := (Fintype.equivFinOfCardEq (Fintype.card_coe π.parts)).symm
  { toFun := fun ⟨τ, hπτ⟩ =>
      { parts := τ.parts.image (fun C => Finset.univ.filter (fun j : Fin π.parts.card => (e j).1 ⊆ C))
        supIndep := by
          rw [Finset.supIndep_iff_pairwiseDisjoint]
          intro X hX Y hY hXY
          simp only [Finset.mem_coe, Finset.mem_image] at hX hY
          obtain ⟨C₁, hC₁, rfl⟩ := hX
          obtain ⟨C₂, hC₂, rfl⟩ := hY
          have hne : C₁ ≠ C₂ := fun h => hXY (by rw [h])
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro j hj₁ hj₂
          simp only [id_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          exact π.ne_bot (e j).2 (disjoint_self.mp ((τ.disjoint hC₁ hC₂ hne).mono hj₁ hj₂))
        sup_parts := by
          ext j
          simp only [Finset.mem_univ, iff_true, Finset.sup_eq_biUnion, Finset.mem_biUnion,
            Finset.mem_image, id_eq]
          obtain ⟨C, hC, hsub⟩ := hπτ (e j).2
          exact ⟨Finset.univ.filter (fun k => (e k).1 ⊆ C), ⟨C, hC, rfl⟩, by simp [hsub]⟩
        bot_notMem := by
          simp only [Finset.bot_eq_empty, Finset.mem_image, not_exists, not_and]
          intro C hC hempty
          obtain ⟨B, hB, hBC⟩ := Finpartition.exists_le_of_le hπτ hC
          have hj : e.symm ⟨B, hB⟩ ∈ Finset.univ.filter (fun k => (e k).1 ⊆ C) := by
            simp [hBC]
          rw [hempty] at hj
          exact Finset.notMem_empty _ hj }
    invFun := fun ρ =>
      ⟨{ parts := ρ.parts.image (fun S => S.biUnion (fun j => (e j).1))
         supIndep := by
           rw [Finset.supIndep_iff_pairwiseDisjoint]
           intro X hX Y hY hXY
           simp only [Finset.mem_coe, Finset.mem_image] at hX hY
           obtain ⟨S₁, hS₁, rfl⟩ := hX
           obtain ⟨S₂, hS₂, rfl⟩ := hY
           have hne : S₁ ≠ S₂ := fun h => hXY (by rw [h])
           change Disjoint _ _
           rw [Finset.disjoint_left]
           intro x hx₁ hx₂
           simp only [id_eq] at hx₁ hx₂
           rw [Finset.mem_biUnion] at hx₁ hx₂
           obtain ⟨j₁, hj₁, hxj₁⟩ := hx₁
           obtain ⟨j₂, hj₂, hxj₂⟩ := hx₂
           have hjne : j₁ ≠ j₂ := fun h =>
             Finset.disjoint_left.mp (ρ.disjoint hS₁ hS₂ hne) hj₁ (h ▸ hj₂)
           have hBne : (e j₁).1 ≠ (e j₂).1 := fun h => hjne (e.injective (Subtype.ext h))
           exact Finset.disjoint_left.mp (π.disjoint (e j₁).2 (e j₂).2 hBne) hxj₁ hxj₂
         sup_parts := by
           ext x
           simp only [Finset.mem_univ, iff_true, Finset.sup_eq_biUnion, Finset.mem_biUnion,
             Finset.mem_image, id_eq]
           let j := e.symm ⟨blockOf π x, blockOf_mem π x⟩
           refine ⟨(blockOf ρ j).biUnion (fun k => (e k).1),
             ⟨blockOf ρ j, blockOf_mem ρ j, rfl⟩,
             Finset.mem_biUnion.mpr ⟨j, mem_blockOf ρ j, by simp [j, mem_blockOf]⟩⟩
         bot_notMem := by
           simp only [Finset.bot_eq_empty, Finset.mem_image, not_exists, not_and]
           intro S hS hempty
           obtain ⟨j, hj⟩ := Finset.ne_empty_iff_nonempty.mp (ρ.ne_bot hS)
           obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp (π.ne_bot (e j).2)
           have hmem : x ∈ S.biUnion (fun k => (e k).1) := Finset.mem_biUnion.mpr ⟨j, hj, hx⟩
           rw [hempty] at hmem
           exact Finset.notMem_empty _ hmem },
       by
         intro B hB
         let j := e.symm ⟨B, hB⟩
         refine ⟨(blockOf ρ j).biUnion (fun k => (e k).1),
           Finset.mem_image.mpr ⟨blockOf ρ j, blockOf_mem ρ j, rfl⟩, ?_⟩
         intro x hx
         exact Finset.mem_biUnion.mpr ⟨j, mem_blockOf ρ j, by simpa [j] using hx⟩⟩
    left_inv := fun ⟨τ, hπτ⟩ => by
      apply Subtype.ext; apply Finpartition.ext; ext C
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨S, ⟨C', hC', rfl⟩, rfl⟩
        convert hC' using 1
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, hxj⟩; exact hj hxj
        · intro hx
          let j := e.symm ⟨blockOf π x, blockOf_mem π x⟩
          refine ⟨j, ?_, by simp [j, mem_blockOf]⟩
          obtain ⟨C'', hC'', hsub⟩ := hπτ (blockOf_mem π x)
          have hCeq : C'' = C' := by
            by_contra hne
            exact Finset.disjoint_left.mp (τ.disjoint hC'' hC' hne) (hsub (mem_blockOf π x)) hx
          simpa [j, hCeq] using hsub
      · intro hC
        refine ⟨Finset.univ.filter (fun j => (e j).1 ⊆ C), ⟨C, hC, rfl⟩, ?_⟩
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, hxj⟩; exact hj hxj
        · intro hx
          let j := e.symm ⟨blockOf π x, blockOf_mem π x⟩
          refine ⟨j, ?_, by simp [j, mem_blockOf]⟩
          obtain ⟨C'', hC'', hsub⟩ := hπτ (blockOf_mem π x)
          have hCeq : C'' = C := by
            by_contra hne
            exact Finset.disjoint_left.mp (τ.disjoint hC'' hC hne) (hsub (mem_blockOf π x)) hx
          simpa [j, hCeq] using hsub
    right_inv := fun ρ => by
      apply Finpartition.ext; ext S
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨C, ⟨S', hS', rfl⟩, rfl⟩
        convert hS' using 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hsub
          obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp (π.ne_bot (e j).2)
          obtain ⟨k, hk, hxk⟩ := Finset.mem_biUnion.mp (hsub hx)
          have hjk : j = k := e.injective (Subtype.ext (by
            by_contra hne
            exact Finset.disjoint_left.mp (π.disjoint (e j).2 (e k).2 hne) hx hxk))
          exact hjk ▸ hk
        · intro hj x hx
          exact Finset.mem_biUnion.mpr ⟨j, hj, hx⟩
      · intro hS
        refine ⟨S.biUnion (fun k => (e k).1), ⟨S, hS, rfl⟩, ?_⟩
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hsub
          obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp (π.ne_bot (e j).2)
          obtain ⟨k, hk, hxk⟩ := Finset.mem_biUnion.mp (hsub hx)
          have hjk : j = k := e.injective (Subtype.ext (by
            by_contra hne
            exact Finset.disjoint_left.mp (π.disjoint (e j).2 (e k).2 hne) hx hxk))
          exact hjk ▸ hk
        · intro hj x hx
          exact Finset.mem_biUnion.mpr ⟨j, hj, hx⟩
    map_rel_iff' := by
      rintro ⟨τ₁, h₁⟩ ⟨τ₂, h₂⟩
      constructor
      · intro hle B hB
        obtain ⟨C, hC, hsub⟩ := hle (Finset.mem_image.mpr ⟨B, hB, rfl⟩)
        obtain ⟨C', hC', rfl⟩ := Finset.mem_image.mp hC
        refine ⟨C', hC', fun x hx => ?_⟩
        let j := e.symm ⟨blockOf π x, blockOf_mem π x⟩
        have hjB : j ∈ Finset.univ.filter (fun k => (e k).1 ⊆ B) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, j, Equiv.apply_symm_apply]
          obtain ⟨B', hB', hBsub⟩ := h₁ (blockOf_mem π x)
          have hBeq : B' = B := by
            by_contra hne
            exact Finset.disjoint_left.mp (τ₁.disjoint hB' hB hne) (hBsub (mem_blockOf π x)) hx
          exact hBeq ▸ hBsub
        have hjC := (Finset.mem_filter.mp (hsub hjB)).2
        exact hjC (by simp [j, mem_blockOf])
      · intro hle S hS
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hS
        obtain ⟨C, hC, hBC⟩ := hle hB
        refine ⟨Finset.univ.filter (fun k => (e k).1 ⊆ C), Finset.mem_image.mpr ⟨C, hC, rfl⟩, ?_⟩
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj.trans hBC }

lemma upperIntervalEquiv_card {r : ℕ} (π : SetPart r) (τ : {τ : SetPart r // π ≤ τ}) :
    (upperIntervalEquiv π τ).parts.card = τ.1.parts.card := by
  let e : Fin π.parts.card ≃ π.parts := (Fintype.equivFinOfCardEq (Fintype.card_coe π.parts)).symm
  change (τ.1.parts.image (fun C =>
    Finset.univ.filter (fun j : Fin π.parts.card => (e j).1 ⊆ C))).card = τ.1.parts.card
  refine Finset.card_image_of_injOn fun C₁ hC₁ C₂ hC₂ heq => ?_
  obtain ⟨B, hB, hBC₁⟩ := Finpartition.exists_le_of_le τ.2 hC₁
  let j := e.symm ⟨B, hB⟩
  have hj1 : j ∈ Finset.univ.filter (fun k => (e k).1 ⊆ C₁) := by simp [j, hBC₁]
  have hj2 : j ∈ Finset.univ.filter (fun k => (e k).1 ⊆ C₂) := heq ▸ hj1
  have hBC₂ : B ⊆ C₂ := by simpa [j] using (Finset.mem_filter.mp hj2).2
  by_contra hne
  exact π.ne_bot hB (disjoint_self.mp ((τ.1.disjoint hC₁ hC₂ hne).mono hBC₁ hBC₂))

/-- Möbius recurrence on `Π_r`: `∑_{π ≤ τ} μ(τ, ⊤) = δ_{π, ⊤}`. -/
theorem sum_mobiusTop_ge {r : ℕ} (hr : 1 ≤ r) (π : SetPart r) :
    ∑ τ : SetPart r with π ≤ τ, mobiusTop τ = if π = ⊤ then 1 else 0 := by
  have h1 : ∑ τ : SetPart r with π ≤ τ, mobiusTop τ =
      ∑ τ : {τ : SetPart r // π ≤ τ}, mobiusTop τ.1 :=
    Finset.sum_subtype (Finset.univ.filter (π ≤ ·)) (fun _ => by simp) (fun τ => mobiusTop τ)
  rw [h1]
  have h2 : ∑ τ : {τ : SetPart r // π ≤ τ}, mobiusTop τ.1 =
      ∑ ρ : SetPart π.parts.card, mobiusTop ρ := by
    refine Fintype.sum_equiv (upperIntervalEquiv π).toEquiv _ _ fun τ => ?_
    simp [mobiusTop, upperIntervalEquiv_card]
  rw [h2, sum_mobiusTop (parts_card_pos hr π)]
  by_cases htop : π = ⊤
  · rw [ite_eq_left htop, ite_eq_left ((eq_top_iff_parts_card_eq_one hr π).mp htop)]
  · rw [ite_eq_right htop, ite_eq_right (mt (eq_top_iff_parts_card_eq_one hr π).mpr htop)]

/-! ### 2.3 Strict Chains in `Q = Π_r \ {⊤}` and Hall's Chain Formula -/

/-- Strict chains `π_0 < π_1 < ⋯ < π_k` of length `k + 1` in `Q = Π_r \ {⊤}`. -/
abbrev StrictChain (r k : ℕ) := {c : Fin (k + 1) → ProperSetPart r // StrictMono c}

/-- Strict chains in `Q` of length `k + 1` starting at `π₀ ∈ Q`. -/
abbrev StrictChainFrom {r : ℕ} (π₀ : ProperSetPart r) (k : ℕ) :=
  {c : StrictChain r k // c.1 0 = π₀}

lemma strictChain_card_bound {r k : ℕ} (c : StrictChain r k) (j : Fin (k + 1)) :
    (c.1 j).1.parts.card + j.1 ≤ (c.1 0).1.parts.card := by
  induction j using Fin.induction with
  | zero => simp
  | succ i ih =>
    have hlt : (c.1 i.succ).1.parts.card < (c.1 i.castSucc).1.parts.card :=
      lt_implies_card_lt (c.2 (Fin.castSucc_lt_succ (i := i)))
    have hval : i.castSucc.1 = i.1 := Fin.val_castSucc i
    rw [hval] at ih
    simp only [Fin.val_succ]
    omega

lemma strictChain_length_lt {r k : ℕ} (hr : 1 ≤ r) (c : StrictChain r k) :
    k < (c.1 0).1.parts.card - 1 := by
  have hlast := strictChain_card_bound c (Fin.last k)
  have hge2 : 2 ≤ (c.1 (Fin.last k)).1.parts.card := by
    have h1 := parts_card_pos hr (c.1 (Fin.last k)).1
    have hne : (c.1 (Fin.last k)).1.parts.card ≠ 1 :=
      mt (eq_top_iff_parts_card_eq_one hr _).mpr (c.1 (Fin.last k)).2
    omega
  simp only [Fin.val_last] at hlast
  omega

lemma strictChain_length_lt_r {r k : ℕ} (hr : 1 ≤ r) (c : StrictChain r k) : k < r - 1 :=
  (strictChain_length_lt hr c).trans_le (Nat.sub_le_sub_right (parts_card_le _) 1)

/-- Alternating count of strict chains starting at `π₀ ∈ Q`. -/
noncomputable def hallAltCount {r : ℕ} (π₀ : ProperSetPart r) : ℤ :=
  ∑ k ∈ Finset.range (r - 1), (-1 : ℤ) ^ k * (Fintype.card (StrictChainFrom π₀ k) : ℤ)

lemma strictChainFrom_cons_strictMono {r m : ℕ} {π₀ π₁ : ProperSetPart r}
    (h01 : π₀ < π₁) (t : StrictChainFrom π₁ m) :
    StrictMono (Fin.cons π₀ t.1.1 : Fin (m + 2) → ProperSetPart r) := by
  intro a b
  refine Fin.cases ?_ (fun a' => ?_) a
  · refine Fin.cases ?_ (fun b' => ?_) b
    · intro hab; exact absurd hab (lt_irrefl _)
    · intro _
      simp only [Fin.cons_zero, Fin.cons_succ]
      rcases eq_or_lt_of_le (Fin.zero_le b') with rfl | hb'
      · rw [t.2]; exact h01
      · have h0b : t.1.1 0 < t.1.1 b' := t.1.2 hb'
        rw [t.2] at h0b
        exact h01.trans h0b
  · refine Fin.cases ?_ (fun b' => ?_) b
    · intro hab; exact absurd hab (not_lt_of_ge (Fin.zero_le _))
    · intro hab
      simp only [Fin.cons_succ]
      exact t.1.2 (Fin.succ_lt_succ_iff.mp hab)

/-- Recurrence for `hallAltCount`: grouping chains of length ≥ 2 by their second vertex `π₁ > π₀`
gives `hallAltCount π₀ = 1 - ∑_{π₀ < π₁ < ⊤} hallAltCount π₁`. -/
lemma hallAltCount_recurrence {r : ℕ} (hr : 2 ≤ r) (π₀ : ProperSetPart r) :
    hallAltCount π₀ + ∑ π₁ : ProperSetPart r with π₀ < π₁, hallAltCount π₁ = 1 := by
  have hr1 : 1 ≤ r := by omega
  have hrange : r - 1 = (r - 2) + 1 := by omega
  unfold hallAltCount
  rw [hrange, Finset.sum_range_succ']
  have hcard0 : Fintype.card (StrictChainFrom π₀ 0) = 1 := by
    refine Fintype.card_eq_one_iff.mpr ⟨⟨⟨fun _ => π₀, fun a b h => by omega⟩, rfl⟩, ?_⟩
    rintro ⟨⟨c, hc⟩, hc0⟩
    apply Subtype.ext; apply Subtype.ext; funext i
    rw [Fin.eq_zero i]; exact hc0
  rw [pow_zero, hcard0, Nat.cast_one, mul_one]
  have hbij : ∀ m : ℕ, Fintype.card (StrictChainFrom π₀ (m + 1)) =
      ∑ π₁ : ProperSetPart r with π₀ < π₁, Fintype.card (StrictChainFrom π₁ m) := by
    intro m
    let e : StrictChainFrom π₀ (m + 1) ≃
        Σ π₁ : {p : ProperSetPart r // π₀ < p}, StrictChainFrom π₁.1 m :=
      { toFun := fun ⟨⟨c, hc⟩, hc0⟩ =>
          ⟨⟨c 1, hc0 ▸ hc (by exact Fin.zero_lt_one)⟩,
           ⟨⟨fun i => c i.succ, fun a b hab => hc (Fin.succ_lt_succ_iff.mpr hab)⟩, rfl⟩⟩
        invFun := fun ⟨⟨π₁, h01⟩, t⟩ =>
          ⟨⟨Fin.cons π₀ t.1.1, strictChainFrom_cons_strictMono h01 t⟩, rfl⟩
        left_inv := fun ⟨⟨c, hc⟩, hc0⟩ => by
          apply Subtype.ext; apply Subtype.ext; funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · change π₀ = c 0; exact hc0.symm
          · simp
        right_inv := fun ⟨⟨π₁, h01⟩, ⟨⟨t, ht⟩, ht0⟩⟩ => by
          have ht0' : t 0 = π₁ := ht0
          refine Sigma.ext (Subtype.ext ht0') ?_
          have hgen : ∀ (p₁ p₂ : {p : ProperSetPart r // π₀ < p}) (heq : p₁ = p₂)
              (s₁ : StrictChainFrom p₁.1 m) (s₂ : StrictChainFrom p₂.1 m),
              s₁.1.1 = s₂.1.1 → HEq s₁ s₂ := by
            intro p₁ p₂ heq s₁ s₂ hs
            subst heq
            exact heq_of_eq (Subtype.ext (Subtype.ext hs))
          exact hgen _ _ (Subtype.ext ht0') _ _ rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    exact (Finset.sum_subtype (Finset.univ.filter (π₀ < ·)) (fun _ => by simp)
      (fun π₁ => Fintype.card (StrictChainFrom π₁ m))).symm
  have hzero_top : ∀ π₁ : ProperSetPart r, π₀ < π₁ →
      Fintype.card (StrictChainFrom π₁ (r - 2)) = 0 := by
    intro π₁ h01
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨c, hc0⟩ => ?_⟩
    have hlt := strictChain_length_lt hr1 c
    have hcard : π₁.1.parts.card < π₀.1.parts.card := lt_implies_card_lt h01
    have hle := parts_card_le π₀.1
    rw [hc0] at hlt
    omega
  have hsum2 : ∑ π₁ : ProperSetPart r with π₀ < π₁,
      ∑ k ∈ Finset.range ((r - 2) + 1), (-1 : ℤ) ^ k * (Fintype.card (StrictChainFrom π₁ k) : ℤ) =
      ∑ m ∈ Finset.range (r - 2),
        (-1 : ℤ) ^ m * (∑ π₁ : ProperSetPart r with π₀ < π₁, (Fintype.card (StrictChainFrom π₁ m) : ℤ)) := by
    rw [Finset.sum_comm, Finset.sum_range_succ]
    have hlast0 : ∑ π₁ : ProperSetPart r with π₀ < π₁,
        (-1 : ℤ) ^ (r - 2) * (Fintype.card (StrictChainFrom π₁ (r - 2)) : ℤ) = 0 :=
      Finset.sum_eq_zero fun π₁ hπ₁ => by
        rw [hzero_top π₁ (Finset.mem_filter.mp hπ₁).2]; simp
    rw [hlast0, add_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.mul_sum]
  rw [hsum2]
  have hsum1 : ∑ m ∈ Finset.range (r - 2),
      (-1 : ℤ) ^ (m + 1) * (Fintype.card (StrictChainFrom π₀ (m + 1)) : ℤ) =
      -(∑ m ∈ Finset.range (r - 2),
        (-1 : ℤ) ^ m * (∑ π₁ : ProperSetPart r with π₀ < π₁,
          (Fintype.card (StrictChainFrom π₁ m) : ℤ))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hbij m, Nat.cast_sum, pow_succ]
    ring
  rw [hsum1]
  ring

/-- **Hall's chain formula on `Π_r`** (`paper.tex`, Proof of Theorem 1):
for every `r ≥ 2` and every `π₀ ∈ Q = Π_r \ {⊤}`, the alternating count of strict chains
`π₀ < π₁ < ⋯ < π_k` in `Q` equals `-μ(π₀, ⊤)`. -/
theorem hall_chain_formula {r : ℕ} (hr : 2 ≤ r) (π₀ : ProperSetPart r) :
    hallAltCount π₀ = -mobiusTop π₀.1 := by
  have hmain : ∀ c : ℕ, ∀ π : ProperSetPart r, π.1.parts.card = c →
      hallAltCount π = -mobiusTop π.1 := by
    intro c
    induction c using Nat.strong_induction_on with
    | ind c ih =>
      intro π hc
      have hrec := hallAltCount_recurrence hr π
      have hmob := sum_mobiusTop_ge (by omega : 1 ≤ r) π.1
      rw [ite_eq_right π.2] at hmob
      have hsplit : ∑ τ : SetPart r with π.1 ≤ τ, mobiusTop τ =
          mobiusTop π.1 + 1 + ∑ τ : ProperSetPart r with π < τ, mobiusTop τ.1 := by
        have htop : (⊤ : SetPart r) ∈ Finset.univ.filter (π.1 ≤ ·) := by simp
        rw [← Finset.add_sum_erase _ _ htop, mobiusTop_top (by omega : 1 ≤ r)]
        have hself : π.1 ∈ (Finset.univ.filter (π.1 ≤ ·)).erase ⊤ := by
          simp [π.2]
        rw [← Finset.add_sum_erase _ _ hself]
        have hrest : ∑ τ ∈ ((Finset.univ.filter (π.1 ≤ ·)).erase ⊤).erase π.1, mobiusTop τ =
            ∑ τ : ProperSetPart r with π < τ, mobiusTop τ.1 := by
          refine Finset.sum_nbij' (fun τ => if h : τ ≠ ⊤ then ⟨τ, h⟩ else π) (fun τ => τ.1)
            ?_ ?_ ?_ ?_ ?_
          · intro τ hτ
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
            rw [dite_eq_left hτ.2.1]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact lt_of_le_of_ne hτ.2.2 (fun h => hτ.1 (congrArg Subtype.val h).symm)
          · intro τ hτ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨ne_of_gt hτ, τ.2, le_of_lt hτ⟩
          · intro τ hτ
            simp only [Finset.mem_erase] at hτ
            simp [hτ.2.1]
          · intro τ _; simp [τ.2]
          · intro τ hτ
            simp only [Finset.mem_erase] at hτ
            simp [hτ.2.1]
        rw [hrest]; ring
      rw [hsplit] at hmob
      have hsub : ∑ π₁ : ProperSetPart r with π < π₁, hallAltCount π₁ =
          -(∑ π₁ : ProperSetPart r with π < π₁, mobiusTop π₁.1) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun π₁ hπ₁ => ?_
        have hlt : π < π₁ := (Finset.mem_filter.mp hπ₁).2
        have hclt : π₁.1.parts.card < c := hc ▸ lt_implies_card_lt hlt
        exact ih π₁.1.parts.card hclt π₁ rfl
      rw [hsub] at hrec
      linarith
  exact hmain π₀.1.parts.card π₀ rfl

end SetPartitions

end Dolega
