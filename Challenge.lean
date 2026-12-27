module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Nonnegative coefficients of all multivariate q,t-Kostka polynomials

This challenge module states the main theorems of
[the manuscript](https://doi.org/10.5281/zenodo.24986683) proving Maciej Dołęga's
Conjecture 1.6 (higher-order Macdonald positivity) for all orders `r ≥ 1` and all tuples of
input partitions `(λ_1, ..., λ_r)`, conditional on Mark Haiman's (2001) Procesi-bundle theorem
passed explicitly via the 2-field structure `HaimanProcesiBundleChallenge`:
1. Theorem 1 (`dolega_theorem_1_main`): existence of a finite-dimensional bigraded `S_n`-module
   concentrated in `t`-degrees `0 ≤ deg_t ≤ ∑ i, n(λ_i)` whose bigraded Frobenius characteristic
   equals the normalized modified Macdonald cumulant.
2. Corollary 2 (`dolega_conjecture_1_6`): unique plethystic Schur expansion of the normalized
   integral-form Macdonald cumulant with every multivariate `(q, t)`-Kostka coefficient in
   `ℤ_{≥ 0}[q, t]`.
3. Remark 1 (`dolega_remark_1_strong_factorization` and `dolega_remark_1_equal_inputs_Sr_Sn_action`):
   strong factorization divisibility by `(q - 1)^{r - 1}` and canonical bigraded `S_r × S_n`-action
   for equal inputs.
4. Non-vacuity controls (`dolega_procesi_nonvacuity_controls`): unconditional `HasPerfectPairing`
   witnesses on rank-1, rank-2, empty-block, and single-box-block Procesi quotients.
-/

@[expose] public section

open scoped BigOperators
namespace Dolega
/-! ## 1. Integer Partitions and Set-Partition Lattice `Π_r` -/
structure IntPartition where
  diag : YoungDiagram
@[ext]
lemma IntPartition.ext {a b : IntPartition} (h : a.diag = b.diag) : a = b :=
  IntPartition.casesOn a (fun _ => IntPartition.casesOn b (fun _ h => congrArg IntPartition.mk h)) h
instance : DecidableEq IntPartition := fun a b =>
  decidable_of_iff (a.diag.cells = b.diag.cells)
    ⟨fun h => IntPartition.ext (YoungDiagram.ext h), fun h => congrArg (fun x => x.diag.cells) h⟩
namespace IntPartition
def part (α : IntPartition) (j : ℕ) : ℕ := α.diag.rowLen j
def length (α : IntPartition) : ℕ := α.diag.colLen 0
def size (α : IntPartition) : ℕ := α.diag.card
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
def empty : IntPartition := ⟨⊥⟩
def singleRow (k : ℕ) : IntPartition :=
  ofList [k] (List.pairwise_singleton _ _ |>.sortedGE)
lemma add_sortedGE (α β : IntPartition) :
    ((List.range (max α.length β.length)).map fun j => α.part j + β.part j).SortedGE := by
  refine (List.pairwise_le_range.map _ ?_).sortedGE
  intro _ _ h
  exact Nat.add_le_add (α.part_anti h) (β.part_anti h)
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
end IntPartition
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
    ⟨fun _ _ _ h1 h2 => Nat.le_trans h2 h1⟩ ⟨fun _ _ h1 h2 => Nat.le_antisymm h2 h1⟩
    ⟨fun a b => Nat.le_total b a⟩
lemma sortDesc_pairwise (s : Multiset ℕ) : (sortDesc s).Pairwise (fun a b => a ≥ b) :=
  @Multiset.pairwise_sort ℕ s (fun a b => a ≥ b) (fun a b => Nat.decLe b a)
    ⟨fun _ _ _ h1 h2 => Nat.le_trans h2 h1⟩ ⟨fun _ _ h1 h2 => Nat.le_antisymm h2 h1⟩
    ⟨fun a b => Nat.le_total b a⟩
lemma sortDesc_sortedGE (s : Multiset ℕ) : (sortDesc s).SortedGE :=
  (sortDesc_pairwise s).sortedGE
lemma sortDesc_eq (s : Multiset ℕ) : (sortDesc s : Multiset ℕ) = s :=
  @Multiset.sort_eq ℕ s (fun a b => a ≥ b) (fun a b => Nat.decLe b a)
    ⟨fun _ _ _ h1 h2 => Nat.le_trans h2 h1⟩ ⟨fun _ _ h1 h2 => Nat.le_antisymm h2 h1⟩
    ⟨fun a b => Nat.le_total b a⟩
lemma mem_sortDesc {s : Multiset ℕ} {a : ℕ} : a ∈ sortDesc s ↔ a ∈ s :=
  @Multiset.mem_sort ℕ a s (fun a b => a ≥ b) (fun a b => Nat.decLe b a)
    ⟨fun _ _ _ h1 h2 => Nat.le_trans h2 h1⟩ ⟨fun _ _ h1 h2 => Nat.le_antisymm h2 h1⟩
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
    rw [← list_sum_map_range]; congr 1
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
  apply Subtype.ext; apply IntPartition.ext
  dsimp only [natPartitionToPartOf, partOfToNatPartition, IntPartition.ofList]
  have hsort : sortDesc (Multiset.ofList α.1.diag.rowLens) = α.1.diag.rowLens := by
    have h1 : (sortDesc (Multiset.ofList α.1.diag.rowLens)).Perm α.1.diag.rowLens :=
      Quotient.exact (sortDesc_eq (Multiset.ofList α.1.diag.rowLens))
    have h2 := sortDesc_pairwise (Multiset.ofList α.1.diag.rowLens)
    have h3 := α.1.diag.rowLens_sorted.pairwise
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ ha hb => le_antisymm hb ha) h2 h3 h1
  have hdiag : YoungDiagram.ofRowLens (sortDesc (Multiset.ofList α.1.diag.rowLens))
      (sortDesc_sortedGE (Multiset.ofList α.1.diag.rowLens)) =
      YoungDiagram.ofRowLens α.1.diag.rowLens α.1.diag.rowLens_sorted := by congr 1
  rw [hdiag]; exact YoungDiagram.ofRowLens_to_rowLens_eq_self
lemma partOfToNatPartition_right_inv {n : ℕ} (p : Nat.Partition n) :
    partOfToNatPartition (natPartitionToPartOf p) = p := by
  apply Nat.Partition.ext
  dsimp only [partOfToNatPartition, natPartitionToPartOf, IntPartition.ofList]
  have hpos : ∀ x ∈ sortDesc p.parts, 0 < x := fun x hx => p.parts_pos (mem_sortDesc.mp hx)
  rw [YoungDiagram.rowLens_ofRowLens_eq_self hpos]; exact sortDesc_eq p.parts
def partOfEquivNatPartition (n : ℕ) : PartOf n ≃ Nat.Partition n where
  toFun := partOfToNatPartition
  invFun := natPartitionToPartOf
  left_inv := partOfToNatPartition_left_inv
  right_inv := partOfToNatPartition_right_inv
noncomputable instance instFintypePartOf (n : ℕ) : Fintype (PartOf n) :=
  Fintype.ofEquiv (Nat.Partition n) (partOfEquivNatPartition n).symm
open scoped Classical TensorProduct
abbrev SetPart (r : ℕ) := Finpartition (Finset.univ : Finset (Fin r))
def mobiusTop {r : ℕ} (π : SetPart r) : ℤ :=
  (-1 : ℤ) ^ (π.parts.card - 1) * ((π.parts.card - 1).factorial : ℤ)
def blockSum {r : ℕ} (lam : Fin r → IntPartition) (B : Finset (Fin r)) : IntPartition :=
  ∑ i ∈ B, lam i
/-! ## 2. Symmetric Functions, Specht Modules, and Frobenius Characteristic -/
abbrev SymmFunc (K : Type*) [CommSemiring K] := MvPolynomial ℕ+ K
noncomputable def pGen {K : Type*} [CommSemiring K] (k : ℕ+) : SymmFunc K :=
  MvPolynomial.X k
noncomputable def partToFinsupp {n : ℕ} (μ : Nat.Partition n) : ℕ+ →₀ ℕ :=
  Finsupp.onFinset (μ.parts.toFinset.attach.image fun x =>
      ⟨x.1, μ.parts_pos (Multiset.mem_toFinset.mp x.2)⟩)
    (fun k => μ.parts.count (k : ℕ))
    (fun k hk =>
      Finset.mem_image.mpr
        ⟨⟨(k : ℕ), Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.pos_of_ne_zero hk))⟩,
          Finset.mem_attach _ _, Subtype.ext rfl⟩)
noncomputable def pPart {K : Type*} [CommSemiring K] {n : ℕ} (μ : Nat.Partition n) : SymmFunc K :=
  MvPolynomial.monomial (partToFinsupp μ) 1
noncomputable def permPartition {n : ℕ} (σ : Equiv.Perm (Fin n)) : Nat.Partition n where
  parts := (Equiv.Perm.partition σ).parts
  parts_pos := (Equiv.Perm.partition σ).parts_pos
  parts_sum := (Equiv.Perm.partition σ).parts_sum.trans (Fintype.card_fin n)
noncomputable def pPerm {K : Type*} [CommSemiring K] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    SymmFunc K :=
  pPart (permPartition σ)
abbrev Cells {n : ℕ} (ν : PartOf n) := {c : ℕ × ℕ // c ∈ ν.1.diag.cells}
noncomputable def cellEquiv {n : ℕ} (ν : PartOf n) : Cells ν ≃ Fin n :=
  Fintype.equivFinOfCardEq ((Fintype.card_coe ν.1.diag.cells).trans ν.2)
def rowStab {n : ℕ} (ν : PartOf n) : Subgroup (Equiv.Perm (Cells ν)) where
  carrier := {p | ∀ c : Cells ν, (p c).1.1 = c.1.1}
  mul_mem' {_p₁ p₂} h₁ h₂ c := (h₁ (p₂ c)).trans (h₂ c)
  one_mem' _ := rfl
  inv_mem' {p} h c := ((congrArg (fun x : Cells ν => x.1.1) (p.apply_symm_apply c)).symm.trans (h (p⁻¹ c))).symm
def colStab {n : ℕ} (ν : PartOf n) : Subgroup (Equiv.Perm (Cells ν)) where
  carrier := {q | ∀ c : Cells ν, (q c).1.2 = c.1.2}
  mul_mem' {_q₁ q₂} h₁ h₂ c := (h₁ (q₂ c)).trans (h₂ c)
  one_mem' _ := rfl
  inv_mem' {q} h c := ((congrArg (fun x : Cells ν => x.1.2) (q.apply_symm_apply c)).symm.trans (h (q⁻¹ c))).symm
abbrev AlgSn (n : ℕ) := MonoidAlgebra ℂ (Equiv.Perm (Fin n))
noncomputable def permCellEquiv {n : ℕ} (ν : PartOf n) :
    Equiv.Perm (Cells ν) ≃* Equiv.Perm (Fin n) where
  toEquiv := (cellEquiv ν).permCongr
  map_mul' a b := Equiv.ext fun i =>
    congrArg (cellEquiv ν) (congrArg a ((cellEquiv ν).symm_apply_apply (b ((cellEquiv ν).symm i))).symm)
noncomputable def rowStabFin {n : ℕ} (ν : PartOf n) : Subgroup (Equiv.Perm (Fin n)) :=
  (rowStab ν).map (permCellEquiv ν).toMonoidHom
noncomputable def colStabFin {n : ℕ} (ν : PartOf n) : Subgroup (Equiv.Perm (Fin n)) :=
  (colStab ν).map (permCellEquiv ν).toMonoidHom
noncomputable def aElem {n : ℕ} (ν : PartOf n) : AlgSn n :=
  ∑ p : rowStabFin ν, MonoidAlgebra.of ℂ (Equiv.Perm (Fin n)) p.1
noncomputable def bElem {n : ℕ} (ν : PartOf n) : AlgSn n :=
  ∑ q : colStabFin ν, ((Equiv.Perm.sign q.1 : ℤ) : ℂ) •
    MonoidAlgebra.of ℂ (Equiv.Perm (Fin n)) q.1
noncomputable def cElem {n : ℕ} (ν : PartOf n) : AlgSn n :=
  bElem ν * aElem ν
noncomputable def SpechtModule {n : ℕ} (ν : PartOf n) : Submodule ℂ (AlgSn n) :=
  LinearMap.range (LinearMap.mulRight ℂ (cElem ν))
lemma spechtRep_mul_mem {n : ℕ} (ν : PartOf n) (g : Equiv.Perm (Fin n)) (v : SpechtModule ν) :
    MonoidAlgebra.of ℂ _ g * v.1 ∈ SpechtModule ν := by
  rcases v.2 with ⟨x, hx⟩
  exact ⟨MonoidAlgebra.of ℂ _ g * x, by
    change (MonoidAlgebra.of ℂ _ g * x) * cElem ν = MonoidAlgebra.of ℂ _ g * v.1
    rw [mul_assoc]; exact congrArg (MonoidAlgebra.of ℂ _ g * ·) hx⟩
lemma spechtRep_map_one {n : ℕ} (ν : PartOf n) :
    ({ toFun := fun v : SpechtModule ν => ⟨MonoidAlgebra.of ℂ _ (1 : Equiv.Perm (Fin n)) * v.1, spechtRep_mul_mem ν 1 v⟩
       map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
       map_smul' := fun c _ => Subtype.ext (mul_smul_comm c _ _) } : Module.End ℂ (SpechtModule ν)) = 1 := by
  ext v : 1
  simp only [LinearMap.coe_mk, AddHom.coe_mk, map_one, one_mul]
  rfl
lemma spechtRep_map_mul {n : ℕ} (ν : PartOf n) (g₁ g₂ : Equiv.Perm (Fin n)) :
    ({ toFun := fun v : SpechtModule ν => ⟨MonoidAlgebra.of ℂ _ (g₁ * g₂) * v.1, spechtRep_mul_mem ν (g₁ * g₂) v⟩
       map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
       map_smul' := fun c _ => Subtype.ext (mul_smul_comm c _ _) } : Module.End ℂ (SpechtModule ν)) =
    ({ toFun := fun v : SpechtModule ν => ⟨MonoidAlgebra.of ℂ _ g₁ * v.1, spechtRep_mul_mem ν g₁ v⟩
       map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
       map_smul' := fun c _ => Subtype.ext (mul_smul_comm c _ _) } : Module.End ℂ (SpechtModule ν)) *
    ({ toFun := fun v : SpechtModule ν => ⟨MonoidAlgebra.of ℂ _ g₂ * v.1, spechtRep_mul_mem ν g₂ v⟩
       map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
       map_smul' := fun c _ => Subtype.ext (mul_smul_comm c _ _) } : Module.End ℂ (SpechtModule ν)) := by
  ext v : 1
  apply Subtype.ext
  change MonoidAlgebra.of ℂ _ (g₁ * g₂) * v.1 =
    MonoidAlgebra.of ℂ _ g₁ * (MonoidAlgebra.of ℂ _ g₂ * v.1)
  rw [map_mul, mul_assoc]
noncomputable def spechtRep {n : ℕ} (ν : PartOf n) :
    Representation ℂ (Equiv.Perm (Fin n)) (SpechtModule ν) where
  toFun g :=
    { toFun := fun v => ⟨MonoidAlgebra.of ℂ _ g * v.1, spechtRep_mul_mem ν g v⟩
      map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
      map_smul' := fun c _ => Subtype.ext (mul_smul_comm c _ _) }
  map_one' := spechtRep_map_one ν
  map_mul' := spechtRep_map_mul ν
noncomputable def frobChar {n : ℕ} (f : Equiv.Perm (Fin n) → ℂ) : SymmFunc ℂ :=
  (n.factorial : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin n), f σ • pPerm (K := ℂ) σ
noncomputable def frobRep {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (ρ : Representation ℂ (Equiv.Perm (Fin n)) V) : SymmFunc ℂ :=
  frobChar ρ.character
noncomputable def schur {n : ℕ} (ν : PartOf n) : SymmFunc ℂ :=
  frobRep (spechtRep ν)
/-! ## 3. Bigraded Representations, `(q, t)`-Coefficients, Plethysm, and Cumulants -/
noncomputable def biExp (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j
@[simp] lemma biExp_apply_zero (i j : ℕ) : biExp i j 0 = i := by simp [biExp]
@[simp] lemma biExp_apply_one (i j : ℕ) : biExp i j 1 = j := by simp [biExp]
lemma biExp_eta (e : Fin 2 →₀ ℕ) : biExp (e 0) (e 1) = e := by ext k; fin_cases k <;> simp [biExp]
lemma biExp_injective {i₁ j₁ i₂ j₂ : ℕ} (h : biExp i₁ j₁ = biExp i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ :=
  ⟨(biExp_apply_zero i₁ j₁).symm.trans ((congrArg (fun f : Fin 2 →₀ ℕ => f 0) h).trans (biExp_apply_zero i₂ j₂)),
   (biExp_apply_one i₁ j₁).symm.trans ((congrArg (fun f : Fin 2 →₀ ℕ => f 1) h).trans (biExp_apply_one i₂ j₂))⟩
abbrev PolyQT := MvPolynomial (Fin 2) ℂ
abbrev PolyQTNat := MvPolynomial (Fin 2) ℕ
abbrev QT := FractionRing PolyQT
noncomputable def qPoly : PolyQT := MvPolynomial.X 0
noncomputable def tPoly : PolyQT := MvPolynomial.X 1
noncomputable def qQT : QT := algebraMap PolyQT QT qPoly
noncomputable def tQT : QT := algebraMap PolyQT QT tPoly
noncomputable def complexToQT : ℂ →+* QT :=
  (algebraMap PolyQT QT).comp MvPolynomial.C
noncomputable def polyQTNatToQT : PolyQTNat →+* QT :=
  (algebraMap PolyQT QT).comp (MvPolynomial.map (Nat.castRingHom ℂ))
def IsNonnegIntPoly (x : QT) : Prop :=
  ∃ P : PolyQTNat, polyQTNatToQT P = x
noncomputable def polyQTToSymmFuncHom :
    MvPolynomial (Fin 2) (SymmFunc ℂ) →+* SymmFunc PolyQT :=
  MvPolynomial.eval₂Hom (MvPolynomial.map MvPolynomial.C)
    (fun i : Fin 2 => MvPolynomial.C (MvPolynomial.X i))
noncomputable def toSymmFuncQT :
    MvPolynomial (Fin 2) (SymmFunc ℂ) →+* SymmFunc QT :=
  (MvPolynomial.map (algebraMap PolyQT QT)).comp polyQTToSymmFuncHom
structure BigradedRep (n : ℕ) where
  space : ℕ → ℕ → Type*
  [addCommGroup : ∀ i j, AddCommGroup (space i j)]
  [module : ∀ i j, Module ℂ (space i j)]
  [finite : ∀ i j, Module.Finite ℂ (space i j)]
  rep : ∀ i j, Representation ℂ (Equiv.Perm (Fin n)) (space i j)
attribute [instance] BigradedRep.addCommGroup BigradedRep.module BigradedRep.finite
def BigradedRep.HasBounds {n : ℕ} (M : BigradedRep n) (Q T : ℕ) : Prop :=
  ∀ i j, Q < i ∨ T < j → Subsingleton (M.space i j)
def BigradedRep.IsFiniteDim {n : ℕ} (M : BigradedRep n) : Prop :=
  ∃ Q T, M.HasBounds Q T
def BigradedRep.HasTDegreeBound {n : ℕ} (M : BigradedRep n) (T : ℕ) : Prop :=
  ∀ i j, T < j → Subsingleton (M.space i j)
noncomputable def BigradedRep.frobPoly {n : ℕ} (M : BigradedRep n) (hfin : M.IsFiniteDim) :
    MvPolynomial (Fin 2) (SymmFunc ℂ) :=
  let Q := Classical.choose hfin
  let T := Classical.choose (Classical.choose_spec hfin)
  ∑ i ∈ Finset.range (Q + 1), ∑ j ∈ Finset.range (T + 1),
    MvPolynomial.monomial (biExp i j) (frobRep (M.rep i j))
noncomputable def BigradedRep.frobQT {n : ℕ} (M : BigradedRep n) (hfin : M.IsFiniteDim) :
    SymmFunc QT :=
  toSymmFuncQT (M.frobPoly hfin)
noncomputable def schurQT {n : ℕ} (ν : PartOf n) : SymmFunc QT :=
  MvPolynomial.map complexToQT (schur ν)
noncomputable def tInvPolyHom : PolyQT →+* QT :=
  MvPolynomial.eval₂Hom complexToQT (fun i : Fin 2 => if i = 0 then qQT else tQT⁻¹)
noncomputable def tRevPoly {R : Type*} [CommSemiring R] (N : ℕ) (P : MvPolynomial (Fin 2) R) :
    MvPolynomial (Fin 2) R :=
  ∑ e ∈ P.support, MvPolynomial.monomial (biExp (e 0) (N - e 1)) (P.coeff e)
lemma algebraMap_polyQT_QT_injective : Function.Injective (algebraMap PolyQT QT) :=
  IsFractionRing.injective PolyQT QT
lemma tPoly_ne_zero : tPoly ≠ 0 := MvPolynomial.X_ne_zero (1 : Fin 2)
lemma tQT_ne_zero : tQT ≠ 0 :=
  fun h => tPoly_ne_zero (algebraMap_polyQT_QT_injective (h.trans (map_zero (algebraMap PolyQT QT)).symm))
@[simp] lemma tInvPolyHom_C (c : ℂ) : tInvPolyHom (MvPolynomial.C c) = complexToQT c :=
  MvPolynomial.eval₂Hom_C complexToQT _ c
@[simp] lemma tInvPolyHom_qPoly : tInvPolyHom qPoly = qQT :=
  (MvPolynomial.eval₂Hom_X' complexToQT _ (0 : Fin 2)).trans (ite_eq_left rfl)
@[simp] lemma tInvPolyHom_tPoly : tInvPolyHom tPoly = tQT⁻¹ :=
  (MvPolynomial.eval₂Hom_X' complexToQT _ (1 : Fin 2)).trans
    (ite_eq_right (fun h => Nat.one_ne_zero (congrArg Fin.val h)))
lemma algebraMap_tRevPoly_eq {N : ℕ} (P : PolyQT)
    (hN : ∀ e ∈ P.support, e 1 ≤ N) :
    algebraMap PolyQT QT (tRevPoly N P) = tQT ^ N * tInvPolyHom P := by
  rw [tRevPoly, map_sum]; conv_rhs => rw [P.as_sum]
  rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl ?_; intro e he
  have he1 : e 1 ≤ N := hN e he
  have hmon_lhs : MvPolynomial.monomial (biExp (e 0) (N - e 1)) (P.coeff e) =
      MvPolynomial.C (P.coeff e) * qPoly ^ (e 0) * tPoly ^ (N - e 1) := by
    rw [MvPolynomial.monomial_eq, biExp, Finsupp.prod_add_index']
    · simp [Finsupp.prod_single_index, qPoly, tPoly, mul_assoc]
    · intro _; simp
    · intro _ _ _; rw [pow_add]
  have hmon_rhs : MvPolynomial.monomial e (P.coeff e) =
      MvPolynomial.C (P.coeff e) * qPoly ^ (e 0) * tPoly ^ (e 1) := by
    rw [show MvPolynomial.monomial e (P.coeff e) =
        MvPolynomial.monomial (biExp (e 0) (e 1)) (P.coeff e) by rw [biExp_eta]]
    rw [MvPolynomial.monomial_eq, biExp, Finsupp.prod_add_index']
    · simp [Finsupp.prod_single_index, qPoly, tPoly, mul_assoc]
    · intro _; simp
    · intro _ _ _; rw [pow_add]
  rw [hmon_lhs, hmon_rhs]
  simp only [map_mul, map_pow, tInvPolyHom_C, tInvPolyHom_qPoly, tInvPolyHom_tPoly]
  change complexToQT (P.coeff e) * qQT ^ e 0 * tQT ^ (N - e 1) =
    tQT ^ N * (complexToQT (P.coeff e) * qQT ^ e 0 * (tQT⁻¹) ^ e 1)
  have hpow : tQT ^ N * (tQT⁻¹) ^ e 1 = tQT ^ (N - e 1) := by
    have hsplit : N = (N - e 1) + e 1 := (Nat.sub_add_cancel he1).symm
    conv_lhs => rw [hsplit, pow_add]
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ tQT_ne_zero, one_pow, mul_one]
  calc complexToQT (P.coeff e) * qQT ^ e 0 * tQT ^ (N - e 1)
      = complexToQT (P.coeff e) * qQT ^ e 0 * (tQT ^ N * (tQT⁻¹) ^ e 1) := by rw [hpow]
    _ = tQT ^ N * (complexToQT (P.coeff e) * qQT ^ e 0 * (tQT⁻¹) ^ e 1) := by ring
lemma tInvPolyHom_injective : Function.Injective tInvPolyHom := by
  rw [injective_iff_map_eq_zero]; intro P hP
  let N : ℕ := P.support.sup (fun e => e 1)
  have hN : ∀ e ∈ P.support, e 1 ≤ N := fun e he => Finset.le_sup (f := fun e : Fin 2 →₀ ℕ => e 1) he
  have hrev0 : tRevPoly N P = 0 := by
    apply algebraMap_polyQT_QT_injective
    rw [algebraMap_tRevPoly_eq P hN, hP, mul_zero, map_zero]
  ext e
  by_cases he : e ∈ P.support
  · have hc := congrArg (·.coeff (biExp (e 0) (N - e 1))) hrev0
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, tRevPoly, MvPolynomial.coeff_sum] at hc
    rw [Finset.sum_eq_single e] at hc
    · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl] at hc
      exact hc
    · intro e' he' hne
      rw [MvPolynomial.coeff_monomial, ite_eq_right]; intro heq
      have h01 := biExp_injective heq
      have h1' : e' 1 = e 1 :=
        ((Nat.sub_sub_self (hN e' he')).symm.trans (congrArg (N - ·) h01.2)).trans
          (Nat.sub_sub_self (hN e he))
      exact hne (Finsupp.ext fun k => Fin.cases h01.1 (fun j => Fin.cases h1' (fun j => Fin.elim0 j) j) k)
    · intro hnot; exact absurd he hnot
  · have hzero : P.coeff e = 0 := Classical.byContradiction fun hne => he (MvPolynomial.mem_support_iff.mpr hne)
    exact hzero
lemma tInvPolyHom_isUnit (y : nonZeroDivisors PolyQT) : IsUnit (tInvPolyHom y) := by
  have hy : (y : PolyQT) ≠ 0 := nonZeroDivisors.ne_zero y.2
  have hne : tInvPolyHom y ≠ 0 := fun h => hy (tInvPolyHom_injective (h.trans (map_zero tInvPolyHom).symm))
  exact isUnit_iff_ne_zero.mpr hne
noncomputable def tInvQTHom : QT →+* QT :=
  IsLocalization.lift (M := nonZeroDivisors PolyQT) (g := tInvPolyHom) tInvPolyHom_isUnit
noncomputable def plethysmOneSubTHom : SymmFunc QT →ₐ[QT] SymmFunc QT :=
  MvPolynomial.aeval (fun k : ℕ+ => MvPolynomial.C (1 - tQT ^ (k : ℕ)) * pGen k)
noncomputable def schurPlethysm {n : ℕ} (ν : PartOf n) : SymmFunc QT :=
  plethysmOneSubTHom (schurQT ν)
noncomputable def toIntegralForm (α : IntPartition) (H : SymmFunc QT) : SymmFunc QT :=
  MvPolynomial.C (tQT ^ α.nStat) * plethysmOneSubTHom (MvPolynomial.map tInvQTHom H)
noncomputable def normalizedCumulant {r : ℕ} (lam : Fin r → IntPartition)
    (H : IntPartition → SymmFunc QT) : SymmFunc QT :=
  MvPolynomial.C (((qQT - 1) ^ (r - 1))⁻¹) *
    ∑ π : SetPart r, MvPolynomial.C (mobiusTop π : QT) *
      ∏ B ∈ π.parts, H (blockSum lam B)
/-! ## 4. Procesi Quotients, Collision Families, and Haiman's Procesi Bundle Input -/
abbrev TensorPow (S : Type*) [CommRing S] (B : Type*) [CommRing B] [Algebra S B]
    (L : Type*) [Fintype L] [DecidableEq L] :=
  PiTensorProduct S (fun _ : L => B)
lemma altMultilinear_map_add {S B ι L : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S B) (e : L ≃ ι) (x y : B) :
    (fun j : L => b.repr (x + y) (e j)) =
      (fun j : L => b.repr x (e j)) + (fun j : L => b.repr y (e j)) := by
  ext j; simp
lemma altMultilinear_map_smul {S B ι L : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S B) (e : L ≃ ι) (s : S) (x : B) :
    (fun j : L => b.repr (s • x) (e j)) =
      (RingHom.id S) s • (fun j : L => b.repr x (e j)) :=
  funext fun j => (congrArg (fun f : ι →₀ S => f (e j)) (b.repr.map_smul s x)).trans
    (@Finsupp.smul_apply ι S S MulZeroClass.toZero
      (@DistribSMul.toSMulZeroClass S S
        (AddMonoid.toAddZeroClass (M := S) (self := AddMonoidWithOne.toAddMonoid
          (self := AddGroupWithOne.toAddMonoidWithOne
            (self := Ring.toAddGroupWithOne (self := CommRing.toRing)))))
        instDistribSMul)
      s (b.repr x) (e j))
noncomputable def altMultilinear {S B ι L : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S B) (e : L ≃ ι) :
    MultilinearMap (RingHom.id S) (fun _ : L => B) S :=
  (Matrix.detRowAlternating (R := S) (n := L)).toMultilinearMap.compLinearMap
    (fun _ : L =>
      { toFun := fun x j => b.repr x (e j)
        map_add' := altMultilinear_map_add b e
        map_smul' := altMultilinear_map_smul b e })
noncomputable def altMap {S B ι L : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S B) (e : L ≃ ι) :
    TensorPow S B L →ₗ[S] S :=
  PiTensorProduct.lift (altMultilinear b e)
lemma altRadical_add_mem {S B ι L : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S B) (e : L ≃ ι) {x₁ x₂ : TensorPow S B L}
    (h₁ : ∀ y, altMap b e (x₁ * y) = 0) (h₂ : ∀ y, altMap b e (x₂ * y) = 0)
    (y : TensorPow S B L) : altMap b e ((x₁ + x₂) * y) = 0 := by
  rw [add_mul, map_add, h₁ y, h₂ y, add_zero]
lemma altRadical_zero_mem {S B ι L : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S B) (e : L ≃ ι) (y : TensorPow S B L) :
    altMap b e ((0 : TensorPow S B L) * y) = 0 := by
  rw [zero_mul, map_zero]
lemma altRadical_smul_mem {S B ι L : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S B) (e : L ≃ ι) (r : TensorPow S B L) {x : TensorPow S B L}
    (hx : ∀ y, altMap b e (x * y) = 0) (y : TensorPow S B L) :
    altMap b e ((r • x) * y) = 0 := by
  change altMap b e ((r * x) * y) = 0
  rw [mul_comm r x, mul_assoc]
  exact hx (r * y)
noncomputable def altRadical {S B ι L : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S B) (e : L ≃ ι) :
    Ideal (TensorPow S B L) where
  carrier := {x | ∀ y : TensorPow S B L, altMap b e (x * y) = 0}
  add_mem' := altRadical_add_mem b e
  zero_mem' := altRadical_zero_mem b e
  smul_mem' := altRadical_smul_mem b e
abbrev ProcesiQuot (S : Type*) [CommRing S] (B : Type*) [CommRing B] [Algebra S B]
    (L : Type*) [Fintype L] [DecidableEq L] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S B) (e : L ≃ ι) :=
  TensorPow S B L ⧸ altRadical b e
noncomputable def procesiMk {S B ι L : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S B) (e : L ≃ ι) :
    TensorPow S B L →ₐ[S] ProcesiQuot S B L b e :=
  Ideal.Quotient.mkₐ S (altRadical b e)
lemma procesiAlt_wd {S B ι L : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S B) (e : L ≃ ι) (x y : TensorPow S B L)
    (hxy : (QuotientAddGroup.leftRel (altRadical b e).toAddSubgroup) x y) :
    altMap b e x = altMap b e y := by
  have hsub : -x + y ∈ altRadical b e := QuotientAddGroup.leftRel_apply.mp hxy
  have h0 : -altMap b e x + altMap b e y = 0 := by
    have := hsub 1
    rwa [mul_one, map_add, map_neg] at this
  exact (eq_of_sub_eq_zero (by rw [sub_eq_neg_add]; exact h0)).symm
lemma procesiAlt_map_smul {S B ι L : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S B) (e : L ≃ ι) (s : S) (x : ProcesiQuot S B L b e) :
    Quotient.liftOn' (s • x) (altMap b e) (procesiAlt_wd b e) =
      s • Quotient.liftOn' x (altMap b e) (procesiAlt_wd b e) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Quotient.liftOn' (s • Ideal.Quotient.mkₐ S (altRadical b e) a) (altMap b e) _ =
    s • altMap b e a
  rw [← map_smul]
  change altMap b e (s • a) = s • altMap b e a
  exact map_smul (altMap b e) s a
noncomputable def procesiAlt {S B ι L : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι S B) (e : L ≃ ι) :
    ProcesiQuot S B L b e →ₗ[S] S where
  toFun z := Quotient.liftOn' z (altMap b e) (procesiAlt_wd b e)
  map_add' x y := Quotient.inductionOn₂' x y fun a₁ a₂ => map_add (altMap b e) a₁ a₂
  map_smul' := procesiAlt_map_smul b e
structure HasPerfectPairing (S : Type*) [CommRing S] (P : Type*) [CommRing P] [Algebra S P]
    (α : P →ₗ[S] S) where
  index : Type*
  [fintypeIndex : Fintype index]
  [decEqIndex : DecidableEq index]
  basis : Module.Basis index S P
  invGram : Matrix index index S
  mul_invGram : (Matrix.of fun p q => α (basis p * basis q)) * invGram = 1
  invGram_mul : invGram * (Matrix.of fun p q => α (basis p * basis q)) = 1
attribute [instance] HasPerfectPairing.fintypeIndex HasPerfectPairing.decEqIndex
noncomputable def centerRel (r : ℕ) : MvPolynomial (Fin r) ℂ :=
  ∑ i : Fin r, MvPolynomial.X i
noncomputable def centerIdeal (r : ℕ) : Ideal (MvPolynomial (Fin r) ℂ) :=
  Ideal.span {centerRel r}
abbrev BaseRing (r : ℕ) :=
  MvPolynomial (Fin r) ℂ ⧸ centerIdeal r
noncomputable def baseRingMk (r : ℕ) : MvPolynomial (Fin r) ℂ →ₐ[ℂ] BaseRing r :=
  Ideal.Quotient.mkₐ ℂ (centerIdeal r)
noncomputable def zVar {r : ℕ} (i : Fin r) : BaseRing r :=
  baseRingMk r (MvPolynomial.X i)
abbrev CellsOf (α : IntPartition) :=
  { c : ℕ × ℕ // c.2 < α.part c.1 }
instance instFintypeCellsOf (α : IntPartition) : Fintype (CellsOf α) :=
  Fintype.subtype α.diag.cells (fun c => Iff.trans (YoungDiagram.mem_cells c) α.mem_diag_iff)
abbrev PolyUV (S : Type*) [CommRing S] := Polynomial (Polynomial S)
noncomputable def collisionIdeal (S : Type*) [CommRing S] (g : ℕ → Polynomial S) :
    Ideal (PolyUV S) :=
  Ideal.span (Set.range fun j : ℕ => Polynomial.monomial j (g j))
structure TautAlg (S : Type*) [CommRing S] (g : ℕ → Polynomial S) where
  toQuot : PolyUV S ⧸ collisionIdeal S g
lemma TautAlg.ext {S : Type*} [CommRing S] {g : ℕ → Polynomial S} {x y : TautAlg S g}
    (h : x.toQuot = y.toQuot) : x = y := by
  cases x; cases y; congr
noncomputable instance instCommRingTautAlg (S : Type*) [CommRing S] (g : ℕ → Polynomial S) :
    CommRing (TautAlg S g) :=
  letI : Zero (TautAlg S g) := ⟨⟨0⟩⟩
  letI : One (TautAlg S g) := ⟨⟨1⟩⟩
  letI : Add (TautAlg S g) := ⟨fun a b => ⟨a.1 + b.1⟩⟩
  letI : Mul (TautAlg S g) := ⟨fun a b => ⟨a.1 * b.1⟩⟩
  letI : Neg (TautAlg S g) := ⟨fun a => ⟨-a.1⟩⟩
  letI : Sub (TautAlg S g) := ⟨fun a b => ⟨a.1 - b.1⟩⟩
  letI : SMul ℕ (TautAlg S g) := ⟨fun n a => ⟨n • a.1⟩⟩
  letI : SMul ℤ (TautAlg S g) := ⟨fun n a => ⟨n • a.1⟩⟩
  letI : Pow (TautAlg S g) ℕ := ⟨fun a n => ⟨a.1 ^ n⟩⟩
  letI : NatCast (TautAlg S g) := ⟨fun n => ⟨n⟩⟩
  letI : IntCast (TautAlg S g) := ⟨fun n => ⟨n⟩⟩
  Function.Injective.commRing TautAlg.toQuot (fun _ _ => TautAlg.ext)
    rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
noncomputable instance instAlgebraTautAlg (S : Type*) [CommRing S] (g : ℕ → Polynomial S) :
    Algebra S (TautAlg S g) :=
  RingHom.toAlgebra
    { toFun := fun s => ⟨algebraMap S (PolyUV S ⧸ collisionIdeal S g) s⟩
      map_one' := congrArg TautAlg.mk (map_one _)
      map_mul' := fun a b => congrArg TautAlg.mk (map_mul _ a b)
      map_zero' := congrArg TautAlg.mk (map_zero _)
      map_add' := fun a b => congrArg TautAlg.mk (map_add _ a b) }
noncomputable def tautAlgToQuot (S : Type*) [CommRing S] (g : ℕ → Polynomial S) :
    TautAlg S g ≃ₐ[S] (PolyUV S ⧸ collisionIdeal S g) where
  toFun := TautAlg.toQuot
  invFun := TautAlg.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
noncomputable def tautMk (S : Type*) [CommRing S] (g : ℕ → Polynomial S) :
    PolyUV S →ₐ[S] TautAlg S g :=
  (tautAlgToQuot S g).symm.toAlgHom.comp (Ideal.Quotient.mkₐ S (collisionIdeal S g))
noncomputable def tautMonom {S : Type*} [CommRing S] (g : ℕ → Polynomial S) (j a : ℕ) :
    TautAlg S g :=
  tautMk S g (Polynomial.monomial j (Polynomial.X ^ a))
noncomputable def gPoly {r : ℕ} (lam : Fin r → IntPartition) (B : Finset (Fin r)) (j : ℕ) :
    Polynomial (BaseRing r) :=
  ∏ i ∈ B, (Polynomial.X - Polynomial.C (zVar i)) ^ (lam i).part j
abbrev BlockTautAlg {r : ℕ} (lam : Fin r → IntPartition) (B : Finset (Fin r)) :=
  TautAlg (BaseRing r) (gPoly lam B)
noncomputable def monomialG (α : IntPartition) (j : ℕ) : Polynomial ℂ :=
  Polynomial.X ^ α.part j
abbrev MonomialTautAlg (α : IntPartition) :=
  TautAlg ℂ (monomialG α)
namespace ChallengeSpec
noncomputable def ghTensorPieceOf (α : IntPartition)
    (b : Module.Basis (CellsOf α) ℂ (MonomialTautAlg α)) (q t : ℕ) :
    Submodule ℂ (TensorPow ℂ (MonomialTautAlg α) (Fin α.size)) :=
  Submodule.span ℂ {v | ∃ f : Fin α.size → CellsOf α,
    (∑ l, (f l).1.2) = q ∧ (∑ l, (f l).1.1) = t ∧
    v = PiTensorProduct.tprod ℂ (fun l => b (f l))}
noncomputable def ghPieceOf (α : IntPartition)
    (b : Module.Basis (CellsOf α) ℂ (MonomialTautAlg α)) (e : Fin α.size ≃ CellsOf α) (q t : ℕ) :
    Submodule ℂ (ProcesiQuot ℂ (MonomialTautAlg α) (Fin α.size) b e) :=
  (ghTensorPieceOf α b q t).map (procesiMk b e).toLinearMap
structure HaimanProcesiBundleChallenge (H_tilde : IntPartition → SymmFunc QT) : Type 1 where
  perfect_pairing : ∀ {r : ℕ} (_hr : 1 ≤ r) (lam : Fin r → IntPartition) (B : Finset (Fin r))
    (b : Module.Basis (CellsOf (blockSum lam B)) (BaseRing r) (BlockTautAlg lam B))
    (_hb : ∀ c, b c = tautMonom (gPoly lam B) c.1.1 c.1.2)
    {L : Type} [Fintype L] [DecidableEq L] (e : L ≃ CellsOf (blockSum lam B)),
    HasPerfectPairing (BaseRing r)
      (ProcesiQuot (BaseRing r) (BlockTautAlg lam B) L b e)
      (procesiAlt b e)
  frob_garsiaHaiman : ∀ (α : IntPartition)
    (b : Module.Basis (CellsOf α) ℂ (MonomialTautAlg α))
    (_hb : ∀ c, b c = tautMonom (monomialG α) c.1.1 c.1.2)
    (e : Fin α.size ≃ CellsOf α)
    (M : BigradedRep.{0} α.size)
    (hfin : M.IsFiniteDim),
    (∀ q t, ∃ φ : M.space q t ≃ₗ[ℂ] ghPieceOf α b e q t,
      ∀ (σ : Equiv.Perm (Fin α.size)) (v : M.space q t)
        (u : TensorPow ℂ (MonomialTautAlg α) (Fin α.size)),
        (φ v).1 = procesiMk b e u →
        (φ (M.rep q t σ v)).1 =
          procesiMk b e (PiTensorProduct.reindex ℂ (fun _ : Fin α.size => MonomialTautAlg α) σ u)) →
    M.frobQT hfin = H_tilde α
end ChallengeSpec

end Dolega

open Dolega
open Dolega.ChallengeSpec

set_option warn.sorry false

/-- Theorem 1: For every `r ≥ 1` and every tuple `lam : Fin r → IntPartition`, conditional on
Haiman's 2-field Procesi-bundle input, there exists a finite-dimensional bigraded
`S_n`-representation (`n = ∑ i, |λ_i|`) concentrated in `t`-degrees `0 ≤ deg_t ≤ ∑ i, n(λ_i)`
whose bigraded Frobenius characteristic equals the normalized modified Macdonald cumulant. -/
theorem dolega_theorem_1_main {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundleChallenge H_tilde) {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition) :
    ∃ (M : BigradedRep.{0} (∑ i : Fin r, (lam i).size)) (hfin : M.IsFiniteDim),
      M.HasTDegreeBound (∑ i : Fin r, (lam i).nStat) ∧
      M.frobQT hfin = normalizedCumulant lam H_tilde := by
  sorry

/-- Corollary 2 (Dołęga's Conjecture 1.6, *J. Algebraic Combin.* 46, 2017): for every `r ≥ 1`
and every tuple `lam : Fin r → IntPartition`, the normalized integral-form Macdonald cumulant
expands uniquely in the plethystic Schur basis `{s_ν[X(1 - t)]}` with every multivariate
`(q, t)`-Kostka coefficient in `ℤ_{≥ 0}[q, t]`. -/
theorem dolega_conjecture_1_6 {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundleChallenge H_tilde) {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition) :
    ∃! c : PartOf (∑ i : Fin r, (lam i).size) → QT,
      normalizedCumulant lam (fun α => toIntegralForm α (H_tilde α)) =
        ∑ ν : PartOf (∑ i : Fin r, (lam i).size), MvPolynomial.C (c ν) * schurPlethysm ν ∧
      ∀ ν : PartOf (∑ i : Fin r, (lam i).size), IsNonnegIntPoly (c ν) := by
  sorry

/-- Remark 1 (Strong Factorization): for every `r ≥ 1` and every tuple `lam : Fin r → IntPartition`,
the unnormalized integral-form Macdonald cumulant is divisible by `(q - 1)^{r - 1}` with
plethystic Schur quotient coefficients in `ℤ_{≥ 0}[q, t]`. -/
theorem dolega_remark_1_strong_factorization {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundleChallenge H_tilde) {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition) :
    ∃ P : PartOf (∑ i : Fin r, (lam i).size) → PolyQTNat,
      ∑ π : SetPart r, MvPolynomial.C (mobiusTop π : QT) *
          ∏ B ∈ π.parts, toIntegralForm (blockSum lam B) (H_tilde (blockSum lam B)) =
        MvPolynomial.C ((qQT - 1) ^ (r - 1)) *
          ∑ ν : PartOf (∑ i : Fin r, (lam i).size),
            MvPolynomial.C (polyQTNatToQT (P ν)) * schurPlethysm ν := by
  sorry

/-- Remark 1 (Equal-Inputs `S_r × S_n`-Action): for `r ≥ 1` equal inputs `α`, the bigraded
cumulant representation carries a commuting `S_r × S_n`-action extending the `S_n`-action. -/
theorem dolega_remark_1_equal_inputs_Sr_Sn_action {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundleChallenge H_tilde) {r : ℕ} (hr : 1 ≤ r) (α : IntPartition) :
    ∃ (M : BigradedRep.{0} (∑ _ : Fin r, α.size)) (hfin : M.IsFiniteDim)
      (repProd : ∀ q t : ℕ,
        Representation ℂ (Equiv.Perm (Fin r) × Equiv.Perm (Fin (∑ _ : Fin r, α.size))) (M.space q t)),
      M.HasTDegreeBound (∑ _ : Fin r, α.nStat) ∧
      M.frobQT hfin = normalizedCumulant (fun _ : Fin r => α) H_tilde ∧
      ∀ q t g, repProd q t (1, g) = M.rep q t g := by
  sorry

/-- Unconditional non-vacuity witnesses for `HasPerfectPairing`: rank-1 and rank-2 product Procesi
quotients over any commutative ring `S`, plus empty-block and single-box-block Procesi quotients
over `BaseRing r`. -/
theorem dolega_procesi_nonvacuity_controls :
    (∀ (S : Type) [CommRing S],
      Nonempty (HasPerfectPairing.{0, 0, 0} S
        (ProcesiQuot S S (Fin 1) (Module.Basis.singleton (Fin 1) S) (Equiv.refl (Fin 1)))
        (procesiAlt (Module.Basis.singleton (Fin 1) S) (Equiv.refl (Fin 1))))) ∧
    (∀ (S : Type) [CommRing S],
      Nonempty (HasPerfectPairing.{0, 0, 0} S
        (ProcesiQuot S (Fin 2 → S) (Fin 2) (Pi.basisFun S (Fin 2)) (Equiv.refl (Fin 2)))
        (procesiAlt (Pi.basisFun S (Fin 2)) (Equiv.refl (Fin 2))))) ∧
    (∀ {r : ℕ} (_hr : 1 ≤ r) (lam : Fin r → IntPartition) (B : Finset (Fin r))
      (b : Module.Basis (CellsOf (blockSum lam B)) (BaseRing r) (BlockTautAlg lam B))
      (_hb : ∀ c, b c = tautMonom (gPoly lam B) c.1.1 c.1.2)
      {L : Type} [Fintype L] [DecidableEq L] (e : L ≃ CellsOf (blockSum lam B)),
      (blockSum lam B = 0 ∨ blockSum lam B = IntPartition.singleRow 1) →
      Nonempty (HasPerfectPairing.{0, 0, 0} (BaseRing r)
        (ProcesiQuot (BaseRing r) (BlockTautAlg lam B) L b e)
        (procesiAlt b e))) := by
  sorry
