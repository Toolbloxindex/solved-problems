module

public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Partitions, Conjugation, Dominance, Column Parities, and Kostka Numbers

This module formalizes the partition combinatorics used in both clauses of
Letellier–Nam Conjectures 1.2 and 4.1 (`RESULT-1.md`):

* `Part n`: partitions of `n`, modeled as `YoungDiagram`s of cardinality `n`.
* Conjugation `Part.conj`, dominance order `Dominates`, and dominance reversal
  under conjugation (`dominates_conj_iff`).
* Two-row partition `(n - r, r)` (`twoRowPart`) and its conjugate `(2^r, 1^s)`
  (`twoOnePart`), with `conj_dominates_twoOnePart`.
* Column parity decomposition of `τ ⊢ n`: `oddColCount`, `evenPairCount`,
  even-rounded partition `evenRound`, and horizontal strip `evenRound_isHorizontalStrip`.
* Semistandard Young tableaux `SSYT ρ ν` and Kostka numbers `kostka ρ ν`:
  unitriangularity (`kostka_self`, `dominates_of_nonempty_ssyt`),
  constructive positivity `kostka_conj_twoOnePart_pos` for `μ₁ ≤ ⌈n/2⌉`,
  and integer unitriangular inversion (`invKostka`, `inverse_kostka_expansion`).
-/

@[expose] public section

namespace LetellierNam

/-- Ceiling of `n / 2`, i.e., `⌈n / 2⌉` in `ℕ`. -/
def ceilHalf (n : ℕ) : ℕ := (n + 1) / 2

lemma two_mul_ceilHalf_ge (n : ℕ) : n ≤ 2 * ceilHalf n := by
  unfold ceilHalf; omega

lemma le_sub_of_le_ceilHalf {n r k : ℕ} (hk : k ≤ ceilHalf n) (hr : 2 * r ≤ n) :
    k ≤ n - r := by
  unfold ceilHalf at hk; omega

lemma two_mul_ge_add_two_of_gt_ceilHalf {n k : ℕ} (hk : ceilHalf n < k) :
    n + 2 ≤ 2 * k := by
  unfold ceilHalf at hk; omega

private lemma nat_eq_of_lt_iff {a b : ℕ} (h : ∀ j, j < a ↔ j < b) : a = b := by
  have h1 : ¬ a < b := by rw [← h]; exact lt_irrefl a
  have h2 : ¬ b < a := by rw [h]; exact lt_irrefl b
  omega

lemma card_transpose_eq (d : YoungDiagram) : d.transpose.card = d.card := by
  change ((Equiv.prodComm ℕ ℕ).finsetCongr d.cells).card = d.cells.card
  simp

/-! ### Partitions of `n` as Young diagrams of size `n` -/

/-- A partition of `n`, represented by its Young diagram of `n` cells. -/
@[ext]
structure Part (n : ℕ) where
  diag : YoungDiagram
  card_eq : diag.card = n

namespace Part

variable {n : ℕ}

lemma part_eq_of_diag {μ ν : Part n} (h : μ.diag = ν.diag) : μ = ν :=
  Part.casesOn μ (fun d₁ c₁ =>
    Part.casesOn ν (fun d₂ c₂ (h' : d₁ = d₂) =>
      Eq.ndrec (motive := fun d => ∀ c, Part.mk d₁ c₁ = Part.mk d c)
        (fun _ => rfl) h' c₂)) h

instance instDecidableEqPart (n : ℕ) : DecidableEq (Part n) :=
  fun μ ν => decidable_of_iff (μ.diag.cells = ν.diag.cells)
    ⟨fun h => part_eq_of_diag (YoungDiagram.ext h), fun h => congrArg (fun x : Part n => x.diag.cells) h⟩

/-- Length of row `i` (0-indexed). -/
def rowLen (μ : Part n) (i : ℕ) : ℕ := μ.diag.rowLen i

/-- Length of column `j` (0-indexed). -/
def colLen (μ : Part n) (j : ℕ) : ℕ := μ.diag.colLen j

/-- First row length `μ₁ = μ.rowLen 0`. -/
def firstRow (μ : Part n) : ℕ := μ.rowLen 0

/-- Conjugate (transposed) partition `μ'`. -/
def conj (μ : Part n) : Part n where
  diag := μ.diag.transpose
  card_eq := (card_transpose_eq μ.diag).trans μ.card_eq

@[simp] lemma conj_conj (μ : Part n) : μ.conj.conj = μ := by
  ext : 1; exact μ.diag.transpose_transpose

@[simp] lemma rowLen_conj (μ : Part n) (i : ℕ) : μ.conj.rowLen i = μ.colLen i :=
  μ.diag.rowLen_transpose i

@[simp] lemma colLen_conj (μ : Part n) (j : ℕ) : μ.conj.colLen j = μ.rowLen j :=
  μ.diag.colLen_transpose j

lemma rowLen_anti (μ : Part n) {i₁ i₂ : ℕ} (h : i₁ ≤ i₂) : μ.rowLen i₂ ≤ μ.rowLen i₁ :=
  μ.diag.rowLen_anti i₁ i₂ h

lemma colLen_anti (μ : Part n) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) : μ.colLen j₂ ≤ μ.colLen j₁ :=
  μ.diag.colLen_anti j₁ j₂ h

lemma mem_iff_lt_rowLen (μ : Part n) {i j : ℕ} : (i, j) ∈ μ.diag ↔ j < μ.rowLen i :=
  μ.diag.mem_iff_lt_rowLen

lemma mem_iff_lt_colLen (μ : Part n) {i j : ℕ} : (i, j) ∈ μ.diag ↔ i < μ.colLen j :=
  μ.diag.mem_iff_lt_colLen

lemma rowLen_le_card (d : YoungDiagram) (i : ℕ) : d.rowLen i ≤ d.card := by
  rw [d.rowLen_eq_card]
  exact Finset.card_le_card (Finset.filter_subset _ _)

lemma colLen_le_card (d : YoungDiagram) (j : ℕ) : d.colLen j ≤ d.card := by
  rw [d.colLen_eq_card]
  exact Finset.card_le_card (Finset.filter_subset _ _)

lemma mem_cells_lt_card {d : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ d.cells) :
    c.1 < d.card ∧ c.2 < d.card := by
  have h1 : c.1 < d.colLen c.2 := d.mem_iff_lt_colLen.mp hc
  have h2 : c.2 < d.rowLen c.1 := d.mem_iff_lt_rowLen.mp hc
  exact ⟨h1.trans_le (colLen_le_card d c.2), h2.trans_le (rowLen_le_card d c.1)⟩

lemma cells_subset_range_sq (μ : Part n) :
    μ.diag.cells ⊆ Finset.range n ×ˢ Finset.range n := by
  intro c hc
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
  have h := mem_cells_lt_card hc
  rw [μ.card_eq] at h
  exact h

/-- `Part n` is finite since every diagram of size `n` fits inside `[0, n) × [0, n)`. -/
noncomputable instance instFintypePart (n : ℕ) : Fintype (Part n) :=
  Fintype.ofInjective
    (fun μ : Part n => (⟨μ.diag.cells, Finset.mem_powerset.mpr μ.cells_subset_range_sq⟩ :
      {s : Finset (ℕ × ℕ) // s ∈ (Finset.range n ×ˢ Finset.range n).powerset}))
    (fun _ _ h => part_eq_of_diag (YoungDiagram.ext (congrArg Subtype.val h)))

lemma rowLen_eq_zero_of_ge (d : YoungDiagram) {i : ℕ} (hi : d.card ≤ i) : d.rowLen i = 0 := by
  by_contra h
  have h0 : (i, 0) ∈ d := d.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h)
  have hlt := (mem_cells_lt_card h0).1
  omega

lemma colLen_eq_zero_of_ge (d : YoungDiagram) {j : ℕ} (hj : d.card ≤ j) : d.colLen j = 0 := by
  have h := rowLen_eq_zero_of_ge d.transpose ((card_transpose_eq d).trans_le hj)
  simpa using h

lemma sum_rowLen_eq_card (d : YoungDiagram) {m : ℕ} (hm : d.card ≤ m) :
    ∑ i ∈ Finset.range m, d.rowLen i = d.card := by
  have hpart : d.cells = (Finset.range m).biUnion d.row := by
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, Finset.mem_biUnion, Finset.mem_range,
      YoungDiagram.mem_row_iff]
    constructor
    · intro h
      exact ⟨i, (mem_cells_lt_card h).1.trans_le hm, h, rfl⟩
    · rintro ⟨_, _, h, _⟩
      exact h
  have hdisj : Set.PairwiseDisjoint (Finset.range m : Set ℕ) d.row := by
    intro a _ b _ hab
    change Disjoint (d.row a) (d.row b)
    rw [Finset.disjoint_left]
    intro c ha hb
    rw [YoungDiagram.mem_row_iff] at ha hb
    exact hab (ha.2.symm.trans hb.2)
  rw [YoungDiagram.card, hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun i _ => d.rowLen_eq_card (i := i)

lemma sum_colLen_eq_card (d : YoungDiagram) {m : ℕ} (hm : d.card ≤ m) :
    ∑ j ∈ Finset.range m, d.colLen j = d.card := by
  have h := sum_rowLen_eq_card d.transpose (m := m) ((card_transpose_eq d).trans_le hm)
  rw [card_transpose_eq] at h
  simpa using h

lemma sum_rowLen_eq (μ : Part n) {m : ℕ} (hm : n ≤ m) :
    ∑ i ∈ Finset.range m, μ.rowLen i = n := by
  simpa [Part.rowLen, μ.card_eq] using sum_rowLen_eq_card μ.diag (by rw [μ.card_eq]; exact hm)

lemma sum_colLen_eq (μ : Part n) {m : ℕ} (hm : n ≤ m) :
    ∑ j ∈ Finset.range m, μ.colLen j = n := by
  simpa [Part.colLen, μ.card_eq] using sum_colLen_eq_card μ.diag (by rw [μ.card_eq]; exact hm)

lemma sum_rowLen_le (μ : Part n) (k : ℕ) :
    ∑ i ∈ Finset.range k, μ.rowLen i ≤ n := by
  calc ∑ i ∈ Finset.range k, μ.rowLen i
      ≤ ∑ i ∈ Finset.range (max k n), μ.rowLen i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left k n))
          (fun _ _ _ => Nat.zero_le _)
    _ = n := μ.sum_rowLen_eq (le_max_right k n)

lemma firstRow_pos {n : ℕ} (hn : 0 < n) (μ : Part n) : 0 < μ.firstRow := by
  by_contra h
  have h0 : μ.rowLen 0 = 0 := by simpa [firstRow] using h
  have hall : ∀ i, μ.rowLen i = 0 := fun i =>
    Nat.eq_zero_of_le_zero ((μ.rowLen_anti (Nat.zero_le i)).trans_eq h0)
  have hsum := μ.sum_rowLen_eq (le_refl n)
  simp [hall] at hsum
  omega

/-- Single-row partition `(n)`. -/
def rowPart (n : ℕ) : Part n where
  diag :=
    { cells := ({0} : Finset ℕ) ×ˢ Finset.range n
      isLowerSet := fun _ _ hle h =>
        Finset.mem_coe.mpr (Finset.mem_product.mpr
          ⟨Finset.mem_singleton.mpr (Nat.eq_zero_of_le_zero
            (hle.1.trans_eq (Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_coe.mp h)).1))),
           Finset.mem_range.mpr (lt_of_le_of_lt hle.2
            (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_coe.mp h)).2))⟩) }
  card_eq :=
    (Finset.card_product {0} (Finset.range n)).trans
      ((congrArg (· * (Finset.range n).card) (Finset.card_singleton 0)).trans
        ((Nat.one_mul (Finset.range n).card).trans (Finset.card_range n)))

/-- Single-column partition `(1^n)`. -/
def colPart (n : ℕ) : Part n := (rowPart n).conj

@[simp] lemma rowLen_rowPart_zero (n : ℕ) : (rowPart n).rowLen 0 = n := by
  refine nat_eq_of_lt_iff fun j => ?_
  rw [← (rowPart n).mem_iff_lt_rowLen]
  simp [rowPart]

@[simp] lemma firstRow_rowPart (n : ℕ) : (rowPart n).firstRow = n :=
  rowLen_rowPart_zero n

lemma rowLen_colPart (n i : ℕ) : (colPart n).rowLen i = if i < n then 1 else 0 := by
  refine nat_eq_of_lt_iff fun j => ?_
  rw [← (colPart n).mem_iff_lt_rowLen]
  have hmem : (i, j) ∈ (colPart n).diag ↔ j = 0 ∧ i < n := by
    change (i, j) ∈ (rowPart n).diag.transpose ↔ _
    rw [YoungDiagram.mem_transpose, Prod.swap_prod_mk, ← YoungDiagram.mem_cells]
    change (j, i) ∈ ({0} : Finset ℕ) ×ˢ Finset.range n ↔ _
    simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_range]
  rw [hmem]
  split_ifs with hi <;> omega

/-! ### Dominance order and conjugation reversal -/

/-- Dominance order `μ ⊵ ν`: every prefix sum of row lengths of `μ` is at least that of `ν`. -/
def Dominates (μ ν : Part n) : Prop :=
  ∀ k : ℕ, ∑ i ∈ Finset.range k, ν.rowLen i ≤ ∑ i ∈ Finset.range k, μ.rowLen i

lemma dominates_iff_le_n (μ ν : Part n) :
    Dominates μ ν ↔
      ∀ k ≤ n, ∑ i ∈ Finset.range k, ν.rowLen i ≤ ∑ i ∈ Finset.range k, μ.rowLen i := by
  constructor
  · intro h k _; exact h k
  · intro h k
    by_cases hk : k ≤ n
    · exact h k hk
    · have hk' : n ≤ k := le_of_not_ge hk
      rw [μ.sum_rowLen_eq hk', ν.sum_rowLen_eq hk']

noncomputable instance instDecidableRelDominates : DecidableRel (@Dominates n) :=
  fun _ _ => Classical.propDecidable _

lemma dominates_refl (μ : Part n) : Dominates μ μ := fun _ => le_rfl

lemma dominates_trans {μ ν ρ : Part n} (h1 : Dominates μ ν) (h2 : Dominates ν ρ) :
    Dominates μ ρ := fun k => (h2 k).trans (h1 k)

lemma dominates_antisymm {μ ν : Part n} (h1 : Dominates μ ν) (h2 : Dominates ν μ) :
    μ = ν := by
  have hrow : ∀ i, μ.rowLen i = ν.rowLen i := by
    intro i
    have hi1 : ∑ t ∈ Finset.range (i + 1), μ.rowLen t = ∑ t ∈ Finset.range (i + 1), ν.rowLen t :=
      le_antisymm (h2 (i + 1)) (h1 (i + 1))
    have hi0 : ∑ t ∈ Finset.range i, μ.rowLen t = ∑ t ∈ Finset.range i, ν.rowLen t :=
      le_antisymm (h2 i) (h1 i)
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at hi1
    omega
  ext1
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells,
    YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
  exact iff_of_eq (congrArg (j < ·) (hrow i))

lemma firstRow_le_of_dominates {μ ν : Part n} (h : Dominates μ ν) :
    ν.firstRow ≤ μ.firstRow := by
  simpa [firstRow] using h 1

/-- Double counting cells in the first `c` columns of a Young diagram. -/
lemma sum_colLen_eq_sum_min (μ : Part n) (c : ℕ) :
    ∑ j ∈ Finset.range c, μ.colLen j = ∑ i ∈ Finset.range n, min (μ.rowLen i) c := by
  let S := μ.diag.cells.filter (fun p => p.2 < c)
  have hleft : S.card = ∑ j ∈ Finset.range c, μ.colLen j := by
    have hS : S = (Finset.range c).biUnion μ.diag.col := by
      ext ⟨i, j⟩
      simp only [S, Finset.mem_filter, YoungDiagram.mem_cells, Finset.mem_biUnion,
        Finset.mem_range, YoungDiagram.mem_col_iff]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨j, h2, h1, rfl⟩
      · rintro ⟨j', hj', h1, rfl⟩; exact ⟨h1, hj'⟩
    have hdisj : Set.PairwiseDisjoint (Finset.range c : Set ℕ) μ.diag.col := by
      intro a _ b _ hab
      change Disjoint (μ.diag.col a) (μ.diag.col b)
      rw [Finset.disjoint_left]
      intro x ha hb
      rw [YoungDiagram.mem_col_iff] at ha hb
      exact hab (ha.2.symm.trans hb.2)
    rw [hS, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (μ.diag.colLen_eq_card (j := j)).symm
  have hright : S.card = ∑ i ∈ Finset.range n, min (μ.rowLen i) c := by
    have hS : S = (Finset.range n).biUnion (fun i => {i} ×ˢ Finset.range (min (μ.rowLen i) c)) := by
      ext ⟨i, j⟩
      simp only [S, Finset.mem_filter, YoungDiagram.mem_cells, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_product, Finset.mem_singleton, lt_min_iff]
      constructor
      · rintro ⟨h1, h2⟩
        have hi : i < n := by
          have := (mem_cells_lt_card h1).1
          rwa [μ.card_eq] at this
        exact ⟨i, hi, rfl, μ.mem_iff_lt_rowLen.mp h1, h2⟩
      · rintro ⟨i', _, rfl, h1, h2⟩
        exact ⟨μ.mem_iff_lt_rowLen.mpr h1, h2⟩
    have hdisj : Set.PairwiseDisjoint (Finset.range n : Set ℕ)
        (fun i => ({i} : Finset ℕ) ×ˢ Finset.range (min (μ.rowLen i) c)) := by
      intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x ha hb
      simp only [Finset.mem_product, Finset.mem_singleton] at ha hb
      exact hab (ha.1.symm.trans hb.1)
    rw [hS, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun i _ => by simp
  omega

/-- Conjugation reverses the dominance order: if `ν ⊵ μ`, then `μ' ⊵ ν'`. -/
theorem dominates_conj_of_dominates {μ ν : Part n} (h : Dominates ν μ) :
    Dominates μ.conj ν.conj := by
  intro c
  simp only [rowLen_conj]
  rw [sum_colLen_eq_sum_min ν c, sum_colLen_eq_sum_min μ c]
  let r := μ.colLen c
  have hr : r ≤ n := by
    have := colLen_le_card μ.diag c
    rwa [μ.card_eq] at this
  have hμ_split : ∑ i ∈ Finset.range n, min (μ.rowLen i) c =
      r * c + (n - ∑ i ∈ Finset.range r, μ.rowLen i) := by
    have h1 : ∀ i ∈ Finset.range r, min (μ.rowLen i) c = c := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hmem : (i, c) ∈ μ.diag := μ.mem_iff_lt_colLen.mpr hi
      have hlt : c < μ.rowLen i := μ.mem_iff_lt_rowLen.mp hmem
      exact min_eq_right (le_of_lt hlt)
    have h2 : ∀ i ∈ Finset.Ico r n, min (μ.rowLen i) c = μ.rowLen i := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      have hnot : (i, c) ∉ μ.diag := by
        rw [μ.mem_iff_lt_colLen]; omega
      have hle : μ.rowLen i ≤ c := by
        rw [μ.mem_iff_lt_rowLen] at hnot; omega
      exact min_eq_left hle
    have hunion : Finset.range n = Finset.range r ∪ Finset.Ico r n := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range r) (Finset.Ico r n) := by
      rw [Finset.disjoint_left]; intro x hx hy
      simp only [Finset.mem_range, Finset.mem_Ico] at hx hy; omega
    have htot := μ.sum_rowLen_eq (le_refl n)
    rw [hunion, Finset.sum_union hdisj] at htot ⊢
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hsum_eq : ∑ i ∈ Finset.Ico r n, μ.rowLen i = n - ∑ i ∈ Finset.range r, μ.rowLen i := by
      omega
    rw [hsum_eq]
  have hν_bound : ∑ i ∈ Finset.range n, min (ν.rowLen i) c ≤
      r * c + (n - ∑ i ∈ Finset.range r, ν.rowLen i) := by
    have hunion : Finset.range n = Finset.range r ∪ Finset.Ico r n := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range r) (Finset.Ico r n) := by
      rw [Finset.disjoint_left]; intro x hx hy
      simp only [Finset.mem_range, Finset.mem_Ico] at hx hy; omega
    have htot := ν.sum_rowLen_eq (le_refl n)
    rw [hunion, Finset.sum_union hdisj] at htot ⊢
    have h1 : ∑ i ∈ Finset.range r, min (ν.rowLen i) c ≤ r * c := by
      calc ∑ i ∈ Finset.range r, min (ν.rowLen i) c
          ≤ ∑ _i ∈ Finset.range r, c := Finset.sum_le_sum fun i _ => min_le_right _ _
        _ = r * c := by simp
    have h2 : ∑ i ∈ Finset.Ico r n, min (ν.rowLen i) c ≤ ∑ i ∈ Finset.Ico r n, ν.rowLen i :=
      Finset.sum_le_sum fun i _ => min_le_left _ _
    omega
  have hdom := h r
  have hle1 := ν.sum_rowLen_le r
  have hle2 := μ.sum_rowLen_le r
  omega

/-- Conjugation is an order-reversing involution for dominance order. -/
theorem dominates_conj_iff {μ ν : Part n} :
    Dominates μ.conj ν.conj ↔ Dominates ν μ :=
  ⟨fun h => by simpa using dominates_conj_of_dominates h, dominates_conj_of_dominates⟩

/-! ### Two-row partition `(n - r, r)` and its conjugate `(2^r, 1^s)` -/

/-- The two-row partition `(n - r, r)` for `2 * r ≤ n` (single row `(n)` when `r = 0`). -/
def twoRowPart (n r : ℕ) (hr : 2 * r ≤ n) : Part n where
  diag :=
    { cells := (({0} : Finset ℕ) ×ˢ Finset.range (n - r)) ∪
        (({1} : Finset ℕ) ×ˢ Finset.range r)
      isLowerSet := by
        rintro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ ⟨hi, hj⟩ h
        simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_product,
          Finset.mem_singleton, Finset.mem_range] at h ⊢
        rcases h with ⟨rfl, hj₂⟩ | ⟨rfl, hj₂⟩
        · left; exact ⟨by omega, lt_of_le_of_lt hj hj₂⟩
        · by_cases hi₁ : i₁ = 0
          · left; exact ⟨hi₁, by omega⟩
          · right; exact ⟨by omega, lt_of_le_of_lt hj hj₂⟩ }
  card_eq := by
    rw [YoungDiagram.card, Finset.card_union_of_disjoint]
    · simp; omega
    · rw [Finset.disjoint_left]
      intro x hx hy
      simp only [Finset.mem_product, Finset.mem_singleton] at hx hy
      omega

/-- The partition `(2^r, 1^(n - 2r)) = (n - r, r)'`. -/
def twoOnePart (n r : ℕ) (hr : 2 * r ≤ n) : Part n := (twoRowPart n r hr).conj

lemma rowLen_twoRowPart_zero (n r : ℕ) (hr : 2 * r ≤ n) :
    (twoRowPart n r hr).rowLen 0 = n - r := by
  refine nat_eq_of_lt_iff fun j => ?_
  rw [← (twoRowPart n r hr).mem_iff_lt_rowLen]
  simp [twoRowPart]

lemma rowLen_twoRowPart_one (n r : ℕ) (hr : 2 * r ≤ n) :
    (twoRowPart n r hr).rowLen 1 = r := by
  refine nat_eq_of_lt_iff fun j => ?_
  rw [← (twoRowPart n r hr).mem_iff_lt_rowLen]
  simp [twoRowPart]

lemma rowLen_twoOnePart (n r : ℕ) (hr : 2 * r ≤ n) (i : ℕ) :
    (twoOnePart n r hr).rowLen i = if i < r then 2 else if i < n - r then 1 else 0 := by
  refine nat_eq_of_lt_iff fun j => ?_
  rw [← (twoOnePart n r hr).mem_iff_lt_rowLen]
  have hmem : (i, j) ∈ (twoOnePart n r hr).diag ↔ (j = 0 ∧ i < n - r) ∨ (j = 1 ∧ i < r) := by
    change (i, j) ∈ (twoRowPart n r hr).diag.transpose ↔ _
    rw [YoungDiagram.mem_transpose, Prod.swap_prod_mk, ← YoungDiagram.mem_cells]
    change (j, i) ∈ (({0} : Finset ℕ) ×ˢ Finset.range (n - r)) ∪
      (({1} : Finset ℕ) ×ˢ Finset.range r) ↔ _
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_range]
  rw [hmem]
  split_ifs with h1 h2 <;> omega

/-- If `μ₁ ≤ ⌈n/2⌉` and `2r ≤ n`, then `(n - r, r) ⊵ μ`. -/
theorem twoRowPart_dominates {μ : Part n} (hμ : μ.firstRow ≤ ceilHalf n)
    {r : ℕ} (hr : 2 * r ≤ n) : Dominates (twoRowPart n r hr) μ := by
  intro k
  match k with
  | 0 => simp
  | 1 =>
    simp only [Finset.sum_range_one, rowLen_twoRowPart_zero]
    exact le_sub_of_le_ceilHalf hμ hr
  | k + 2 =>
    have h2 : ∑ i ∈ Finset.range 2, (twoRowPart n r hr).rowLen i = n := by
      rw [Finset.sum_range_succ, Finset.sum_range_one,
        rowLen_twoRowPart_zero, rowLen_twoRowPart_one]
      omega
    calc ∑ i ∈ Finset.range (k + 2), μ.rowLen i
        ≤ n := μ.sum_rowLen_le (k + 2)
      _ = ∑ i ∈ Finset.range 2, (twoRowPart n r hr).rowLen i := h2.symm
      _ ≤ ∑ i ∈ Finset.range (k + 2), (twoRowPart n r hr).rowLen i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun _ _ _ => Nat.zero_le _)

/-- If `μ₁ ≤ ⌈n/2⌉` and `2r ≤ n`, then `μ' ⊵ (2^r, 1^(n - 2r))`. -/
theorem conj_dominates_twoOnePart {μ : Part n} (hμ : μ.firstRow ≤ ceilHalf n)
    {r : ℕ} (hr : 2 * r ≤ n) : Dominates μ.conj (twoOnePart n r hr) :=
  dominates_conj_of_dominates (twoRowPart_dominates hμ hr)

/-! ### Column parity decomposition, even-rounded `β`, and horizontal strip `τ / β` -/

/-- Number of odd-height columns of `τ` (`s` in `RESULT-1.md`). -/
def oddColCount (τ : Part n) : ℕ :=
  ((Finset.range n).filter (fun j => τ.colLen j % 2 = 1)).card

/-- Total number of two-box vertical pairs in `τ` (`r = (n - s) / 2` in `RESULT-1.md`). -/
def evenPairCount (τ : Part n) : ℕ :=
  ∑ j ∈ Finset.range n, τ.colLen j / 2

theorem two_mul_evenPairCount_add_oddColCount (τ : Part n) :
    2 * τ.evenPairCount + τ.oddColCount = n := by
  unfold evenPairCount oddColCount
  rw [Finset.mul_sum]
  have hodd : ((Finset.range n).filter (fun j => τ.colLen j % 2 = 1)).card =
      ∑ j ∈ Finset.range n, τ.colLen j % 2 := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmod := Nat.mod_two_eq_zero_or_one (τ.colLen j)
    rcases hmod with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hodd, ← Finset.sum_add_distrib]
  have hsum : ∑ j ∈ Finset.range n, (2 * (τ.colLen j / 2) + τ.colLen j % 2) =
      ∑ j ∈ Finset.range n, τ.colLen j :=
    Finset.sum_congr rfl fun j _ => Nat.div_add_mod (τ.colLen j) 2
  rw [hsum]
  exact τ.sum_colLen_eq (le_refl n)

theorem two_mul_evenPairCount_le (τ : Part n) : 2 * τ.evenPairCount ≤ n := by
  have := two_mul_evenPairCount_add_oddColCount τ; omega

/-- Even-rounded partition `β ⊢ 2r` obtained by rounding every column height of `τ` down
to an even integer (`RESULT-1.md`, line 51). -/
def evenRound (τ : Part n) : Part (2 * τ.evenPairCount) where
  diag :=
    { cells := (Finset.range n).biUnion (fun j => Finset.range (2 * (τ.colLen j / 2)) ×ˢ {j})
      isLowerSet := by
        rintro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ ⟨hi, hj⟩ h
        simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range,
          Finset.mem_product, Finset.mem_singleton] at h ⊢
        rcases h with ⟨j', hj', hi₂, rfl⟩
        refine ⟨j₁, lt_of_le_of_lt hj hj', ?_, rfl⟩
        have hanti : τ.colLen j₂ ≤ τ.colLen j₁ := τ.colLen_anti hj
        have hdiv : τ.colLen j₂ / 2 ≤ τ.colLen j₁ / 2 := Nat.div_le_div_right hanti
        omega }
  card_eq := by
    rw [YoungDiagram.card, Finset.card_biUnion]
    · simp only [Finset.card_product, Finset.card_range, Finset.card_singleton, mul_one,
        evenPairCount, Finset.mul_sum]
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x ha hb
      simp only [Finset.mem_product, Finset.mem_singleton] at ha hb
      exact hab (ha.2.symm.trans hb.2)

private lemma cells_evenRound (τ : Part n) :
    (evenRound τ).diag.cells =
      (Finset.range n).biUnion (fun j => Finset.range (2 * (τ.colLen j / 2)) ×ˢ {j}) := rfl

lemma mem_evenRound_iff (τ : Part n) (i j : ℕ) :
    (i, j) ∈ (evenRound τ).diag ↔ i < 2 * (τ.colLen j / 2) := by
  rw [← YoungDiagram.mem_cells, cells_evenRound]
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_product, Finset.mem_singleton]
  constructor
  · rintro ⟨j', _, hi, rfl⟩; exact hi
  · intro hi
    have hjn : j < n := by
      by_contra hge
      have h0 : τ.colLen j = 0 := colLen_eq_zero_of_ge τ.diag (by rw [τ.card_eq]; omega)
      omega
    exact ⟨j, hjn, hi, rfl⟩

lemma colLen_evenRound (τ : Part n) (j : ℕ) :
    (evenRound τ).colLen j = 2 * (τ.colLen j / 2) := by
  refine nat_eq_of_lt_iff fun i => ?_
  rw [← (evenRound τ).mem_iff_lt_colLen, mem_evenRound_iff]

lemma evenRound_le (τ : Part n) : (evenRound τ).diag ≤ τ.diag := by
  intro ⟨i, j⟩ h
  rw [YoungDiagram.mem_iff_lt_colLen] at h ⊢
  change i < (evenRound τ).colLen j at h
  rw [colLen_evenRound] at h
  change i < τ.colLen j
  omega

/-- Skew shape `τ / β` is a horizontal strip of size `s`: `β ⊆ τ`, at most one removed box
per column, and `|τ| = |β| + s`. -/
def IsHorizontalStrip (β τ : YoungDiagram) (s : ℕ) : Prop :=
  β ≤ τ ∧ (∀ j, τ.colLen j ≤ β.colLen j + 1) ∧ τ.card = β.card + s

theorem evenRound_isHorizontalStrip (τ : Part n) :
    IsHorizontalStrip (evenRound τ).diag τ.diag τ.oddColCount := by
  refine ⟨evenRound_le τ, fun j => ?_, ?_⟩
  · change τ.colLen j ≤ (evenRound τ).colLen j + 1
    rw [colLen_evenRound]
    omega
  · rw [τ.card_eq, (evenRound τ).card_eq]
    exact (two_mul_evenPairCount_add_oddColCount τ).symm

/-! ### Semistandard Young tableaux and Kostka numbers -/

instance instFintypeYoungDiagramCells (d : YoungDiagram) : Fintype {c : ℕ × ℕ // c ∈ d} :=
  Finset.fintypeCoeSort d.cells

/-- A semistandard Young tableau of shape `ρ` and content `lam` (`ρ, lam ⊢ n`). -/
@[ext]
structure SSYT {n : ℕ} (ρ lam : Part n) where
  entry : {c : ℕ × ℕ // c ∈ ρ.diag} → Fin n
  row_weak : ∀ {i j₁ j₂} (h₁ : (i, j₁) ∈ ρ.diag) (h₂ : (i, j₂) ∈ ρ.diag),
    j₁ ≤ j₂ → entry ⟨(i, j₁), h₁⟩ ≤ entry ⟨(i, j₂), h₂⟩
  col_strict : ∀ {i₁ i₂ j} (h₁ : (i₁, j) ∈ ρ.diag) (h₂ : (i₂, j) ∈ ρ.diag),
    i₁ < i₂ → entry ⟨(i₁, j), h₁⟩ < entry ⟨(i₂, j), h₂⟩
  content : ∀ k : Fin n, (Finset.univ.filter (fun c => entry c = k)).card = lam.rowLen k.1

lemma ssyt_injective {n : ℕ} {ρ lam : Part n} :
    Function.Injective (fun T : SSYT ρ lam => T.entry) := by
  intro T₁ T₂ h
  cases T₁; cases T₂; cases h; rfl

noncomputable instance instFintypeSSYT {n : ℕ} (ρ lam : Part n) : Fintype (SSYT ρ lam) :=
  Fintype.ofInjective (fun T : SSYT ρ lam => T.entry) ssyt_injective

/-- The Kostka number `K_{ρ, lam} = |SSYT(ρ, lam)|`. -/
noncomputable def kostka {n : ℕ} (ρ lam : Part n) : ℕ := Fintype.card (SSYT ρ lam)

lemma SSYT.row_le_entry {ρ lam : Part n} (T : SSYT ρ lam) :
    ∀ {i j : ℕ} (h : (i, j) ∈ ρ.diag), i ≤ (T.entry ⟨(i, j), h⟩).1 := by
  intro i
  induction i with
  | zero => intro j _; exact Nat.zero_le _
  | succ i ih =>
    intro j h
    have hprev : (i, j) ∈ ρ.diag := ρ.diag.up_left_mem (Nat.le_succ i) le_rfl h
    have hlt : T.entry ⟨(i, j), hprev⟩ < T.entry ⟨(i + 1, j), h⟩ :=
      T.col_strict hprev h (Nat.lt_succ_self i)
    have hih := ih hprev
    exact Nat.succ_le_of_lt (lt_of_le_of_lt hih hlt)

/-- If `SSYT ρ lam` is nonempty, then `ρ ⊵ lam` (upper-triangularity of Kostka numbers). -/
theorem dominates_of_nonempty_ssyt {ρ lam : Part n} (T : SSYT ρ lam) : Dominates ρ lam := by
  intro k
  let A : Finset {c : ℕ × ℕ // c ∈ ρ.diag} :=
    Finset.univ.filter (fun c => (T.entry c).1 < k)
  let B : Finset {c : ℕ × ℕ // c ∈ ρ.diag} :=
    Finset.univ.filter (fun c => c.1.1 < k)
  have hsub : A ⊆ B := by
    intro c hc
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    rcases c with ⟨⟨i, j⟩, hmem⟩
    exact lt_of_le_of_lt (T.row_le_entry hmem) hc
  have hA' : ∑ t ∈ Finset.range k, lam.rowLen t = A.card := by
    have hpart : A = (Finset.univ.filter (fun t : Fin n => t.1 < k)).biUnion
        (fun t => Finset.univ.filter (fun c => T.entry c = t)) := by
      ext c
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h => ⟨T.entry c, h, rfl⟩, fun ⟨t, ht, h⟩ => h ▸ ht⟩
    have hdisj : Set.PairwiseDisjoint
        (Finset.univ.filter (fun t : Fin n => t.1 < k) : Set (Fin n))
        (fun t => Finset.univ.filter (fun c => T.entry c = t)) := by
      intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro c ha hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact hab (ha.symm.trans hb)
    rw [hpart, Finset.card_biUnion hdisj]
    have hcongr : ∑ t ∈ Finset.univ.filter (fun t : Fin n => t.1 < k),
        (Finset.univ.filter (fun c => T.entry c = t)).card =
        ∑ t ∈ Finset.univ.filter (fun t : Fin n => t.1 < k), lam.rowLen t.1 :=
      Finset.sum_congr rfl fun t _ => T.content t
    rw [hcongr]
    have hmin : ∑ t ∈ Finset.univ.filter (fun t : Fin n => t.1 < k), lam.rowLen t.1 =
        ∑ t ∈ Finset.range (min k n), lam.rowLen t := by
      refine Finset.sum_nbij (fun t : Fin n => t.1) ?_ ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range, lt_min_iff] at ht ⊢; exact ⟨ht, t.2⟩
      · intro a _ b _ h; exact Fin.ext h
      · intro x hx
        simp only [Finset.coe_range, Set.mem_Iio, lt_min_iff] at hx
        exact ⟨⟨x, hx.2⟩, by simp [hx.1], rfl⟩
      · intro _ _; rfl
    rw [hmin]
    symm
    refine Finset.sum_subset (Finset.range_mono (min_le_left k n)) ?_
    intro x hx hnot
    simp only [Finset.mem_range, lt_min_iff, not_and, not_lt] at hx hnot
    exact rowLen_eq_zero_of_ge lam.diag (by rw [lam.card_eq]; exact hnot hx)
  have hB : B.card = ∑ i ∈ Finset.range k, ρ.rowLen i := by
    have hbij : B.card = (ρ.diag.cells.filter (fun c => c.1 < k)).card := by
      refine Finset.card_bij (fun c _ => c.1) ?_ ?_ ?_
      · intro c hc
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        exact ⟨c.2, hc⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro c hc
        simp only [Finset.mem_filter, YoungDiagram.mem_cells] at hc
        exact ⟨⟨c, hc.1⟩, by simp [B, hc.2], rfl⟩
    rw [hbij]
    have hS : ρ.diag.cells.filter (fun c => c.1 < k) = (Finset.range k).biUnion ρ.diag.row := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, YoungDiagram.mem_cells, Finset.mem_biUnion,
        Finset.mem_range, YoungDiagram.mem_row_iff]
      exact ⟨fun ⟨h1, h2⟩ => ⟨i, h2, h1, rfl⟩, fun ⟨_, hi, h1, heq⟩ => ⟨h1, heq ▸ hi⟩⟩
    have hdisj : Set.PairwiseDisjoint (Finset.range k : Set ℕ) ρ.diag.row := by
      intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x ha hb
      rw [YoungDiagram.mem_row_iff] at ha hb
      exact hab (ha.2.symm.trans hb.2)
    rw [hS, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun i _ => (ρ.diag.rowLen_eq_card (i := i)).symm
  linarith [Finset.card_le_card hsub]

lemma kostka_eq_zero_of_not_dominates {ρ lam : Part n} (h : ¬ Dominates ρ lam) :
    kostka ρ lam = 0 := by
  unfold kostka
  rw [Fintype.card_eq_zero_iff]
  exact ⟨fun T => h (dominates_of_nonempty_ssyt T)⟩

/-- Diagonal Kostka number `K_{lam, lam} = 1`. -/
theorem kostka_self (lam : Part n) : kostka lam lam = 1 := by
  unfold kostka
  rw [Fintype.card_eq_one_iff]
  let T₀ : SSYT lam lam :=
    { entry := fun c => ⟨c.1.1, by
        have h := (mem_cells_lt_card c.2).1
        rwa [lam.card_eq] at h⟩
      row_weak := fun _ _ _ => le_rfl
      col_strict := fun _ _ h => h
      content := fun k => by
        have hcard : (Finset.univ.filter
            (fun c : {c : ℕ × ℕ // c ∈ lam.diag} => c.1.1 = k.1)).card =
            (lam.diag.row k.1).card := by
          refine Finset.card_bij (fun c _ => c.1) ?_ ?_ ?_
          · intro c hc
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
            exact YoungDiagram.mem_row_iff.mpr ⟨c.2, hc⟩
          · intro a _ b _ h; exact Subtype.ext h
          · intro c hc
            rw [YoungDiagram.mem_row_iff] at hc
            exact ⟨⟨c, hc.1⟩, by simp [hc.2], rfl⟩
        have hfilt : Finset.univ.filter
            (fun c : {c : ℕ × ℕ // c ∈ lam.diag} =>
              (⟨c.1.1, by have h := (mem_cells_lt_card c.2).1; rwa [lam.card_eq] at h⟩ : Fin n) = k) =
            Finset.univ.filter (fun c : {c : ℕ × ℕ // c ∈ lam.diag} => c.1.1 = k.1) := by
          ext c; simp [Fin.ext_iff]
        rw [hfilt, hcard, ← lam.diag.rowLen_eq_card]
        rfl }
  refine ⟨T₀, fun T => ?_⟩
  ext c
  change (T.entry c).1 = c.1.1
  have hge : ∀ x : {c : ℕ × ℕ // c ∈ lam.diag}, x.1.1 ≤ (T.entry x).1 :=
    fun x => T.row_le_entry x.2
  have hsum_eq : ∑ x : {c : ℕ × ℕ // c ∈ lam.diag}, (T.entry x).1 =
      ∑ x : {c : ℕ × ℕ // c ∈ lam.diag}, x.1.1 := by
    have h1 : ∑ x : {c : ℕ × ℕ // c ∈ lam.diag}, (T.entry x).1 =
        ∑ k : Fin n, k.1 * lam.rowLen k.1 := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (t := (Finset.univ : Finset (Fin n))) (g := T.entry)
        (f := fun x => (T.entry x).1) (fun _ _ => Finset.mem_univ _)
      rw [← hfib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hcongr : ∑ x ∈ Finset.univ.filter (fun c => T.entry c = k), (T.entry x).1 =
          ∑ _x ∈ Finset.univ.filter (fun c => T.entry c = k), k.1 :=
        Finset.sum_congr rfl (fun x hx => by
          rw [Finset.mem_filter] at hx; exact congrArg Fin.val hx.2)
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm, T.content k]
    have h2 : ∑ x : {c : ℕ × ℕ // c ∈ lam.diag}, x.1.1 =
        ∑ k : Fin n, k.1 * lam.rowLen k.1 := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (t := (Finset.univ : Finset (Fin n))) (g := T₀.entry)
        (f := fun x => (T₀.entry x).1) (fun _ _ => Finset.mem_univ _)
      change ∑ x : {c : ℕ × ℕ // c ∈ lam.diag}, (T₀.entry x).1 = _
      rw [← hfib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hcongr : ∑ x ∈ Finset.univ.filter (fun c => T₀.entry c = k), (T₀.entry x).1 =
          ∑ _x ∈ Finset.univ.filter (fun c => T₀.entry c = k), k.1 :=
        Finset.sum_congr rfl (fun x hx => by
          rw [Finset.mem_filter] at hx; exact congrArg Fin.val hx.2)
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm, T₀.content k]
    exact h1.trans h2.symm
  by_contra hne
  have hlt : c.1.1 < (T.entry c).1 := lt_of_le_of_ne (hge c) (Ne.symm hne)
  have hstrict : ∑ x : {c : ℕ × ℕ // c ∈ lam.diag}, x.1.1 <
      ∑ x : {c : ℕ × ℕ // c ∈ lam.diag}, (T.entry x).1 :=
    Finset.sum_lt_sum (fun x _ => hge x) ⟨c, Finset.mem_univ c, hlt⟩
  omega

/-! ### Constructive Kostka positivity `K_{μ', (2^r, 1^s)} > 0` for `μ₁ ≤ ⌈n/2⌉` -/

/-- A valid transposed filling of a Young diagram `d` with `r` pairs (labels `0..r-1`) and
`s` singletons (labels `r..r+s-1`), strictly increasing along rows and weakly increasing
down columns. -/
structure PairFilling (d : YoungDiagram) (r s : ℕ) where
  lab : ℕ × ℕ → ℕ
  lt_bound : ∀ c ∈ d, lab c < r + s
  row_strict : ∀ {i j₁ j₂}, (i, j₁) ∈ d → (i, j₂) ∈ d → j₁ < j₂ → lab (i, j₁) < lab (i, j₂)
  col_weak : ∀ {i₁ i₂ j}, (i₁, j) ∈ d → (i₂, j) ∈ d → i₁ ≤ i₂ → lab (i₁, j) ≤ lab (i₂, j)
  count_pair : ∀ m < r, (d.cells.filter (fun c => lab c = m)).card = 2
  count_single : ∀ j < s, (d.cells.filter (fun c => lab c = r + j)).card = 1

/-- Removing a single corner cell `(i, d.rowLen i - 1)` from a Young diagram `d`. -/
private def eraseCorner (d : YoungDiagram) (i : ℕ)
    (hi : 0 < d.rowLen i) (hcorner : d.rowLen (i + 1) < d.rowLen i) : YoungDiagram where
  cells := d.cells.erase (i, d.rowLen i - 1)
  isLowerSet := by
    rintro ⟨a₂, b₂⟩ ⟨a₁, b₁⟩ ⟨ha, hb⟩ h
    simp only [Finset.mem_coe, Finset.mem_erase, YoungDiagram.mem_cells] at h ⊢
    refine ⟨?_, d.up_left_mem ha hb h.2⟩
    intro heq
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    have hlt2 : b₂ < d.rowLen a₂ := d.mem_iff_lt_rowLen.mp h.2
    by_cases ha' : a₁ = a₂
    · subst ha'
      have : b₂ = d.rowLen a₁ - 1 := by omega
      exact h.1 (Prod.ext rfl this)
    · have ha_ge : a₁ + 1 ≤ a₂ := by omega
      have hanti := d.rowLen_anti (a₁ + 1) a₂ ha_ge
      omega

private lemma mem_eraseCorner_iff (d : YoungDiagram) (i : ℕ)
    (hi : 0 < d.rowLen i) (hcorner : d.rowLen (i + 1) < d.rowLen i) (c : ℕ × ℕ) :
    c ∈ eraseCorner d i hi hcorner ↔ c ≠ (i, d.rowLen i - 1) ∧ c ∈ d := by
  rw [← YoungDiagram.mem_cells]
  change c ∈ d.cells.erase (i, d.rowLen i - 1) ↔ _
  simp [YoungDiagram.mem_cells]

private lemma eraseCorner_card (d : YoungDiagram) (i : ℕ)
    (hi : 0 < d.rowLen i) (hcorner : d.rowLen (i + 1) < d.rowLen i) :
    (eraseCorner d i hi hcorner).card + 1 = d.card := by
  have hmem : (i, d.rowLen i - 1) ∈ d.cells :=
    d.mem_iff_lt_rowLen.mpr (by omega)
  change (d.cells.erase (i, d.rowLen i - 1)).card + 1 = d.cells.card
  exact Finset.card_erase_add_one hmem

private lemma eraseCorner_rowLen (d : YoungDiagram) (i : ℕ)
    (hi : 0 < d.rowLen i) (hcorner : d.rowLen (i + 1) < d.rowLen i) (k : ℕ) :
    (eraseCorner d i hi hcorner).rowLen k =
      if k = i then d.rowLen i - 1 else d.rowLen k := by
  refine nat_eq_of_lt_iff fun j => ?_
  rw [← YoungDiagram.mem_iff_lt_rowLen, mem_eraseCorner_iff, YoungDiagram.mem_iff_lt_rowLen]
  split_ifs with hk
  · subst hk; simp only [ne_eq, Prod.mk.injEq, true_and]; omega
  · simp [hk]

/-- The index of the last nonempty row of a nonempty Young diagram. -/
private lemma exists_lastRow (d : YoungDiagram) (hd : 0 < d.card) :
    ∃ L : ℕ, 0 < d.rowLen L ∧ d.rowLen (L + 1) = 0 := by
  have h0 : 0 < d.colLen 0 := by
    by_contra h
    have h0' : d.colLen 0 = 0 := by omega
    have hbot : d.cells = ∅ := by
      ext ⟨i, j⟩
      simp only [YoungDiagram.mem_cells, Finset.notMem_empty, iff_false]
      intro hc
      have h00 : (0, 0) ∈ d := d.up_left_mem (Nat.zero_le i) (Nat.zero_le j) hc
      have := d.mem_iff_lt_colLen.mp h00
      omega
    rw [YoungDiagram.card, hbot] at hd
    simp at hd
  refine ⟨d.colLen 0 - 1, ?_, ?_⟩
  · have hmem : (d.colLen 0 - 1, 0) ∈ d := d.mem_iff_lt_colLen.mpr (by omega)
    exact d.mem_iff_lt_rowLen.mp hmem
  · by_contra hne
    have hpos : 0 < d.rowLen (d.colLen 0 - 1 + 1) := Nat.pos_of_ne_zero hne
    have hmem : (d.colLen 0 - 1 + 1, 0) ∈ d := d.mem_iff_lt_rowLen.mpr hpos
    have hlt := d.mem_iff_lt_colLen.mp hmem
    omega

/-- Removing two corner cells in distinct rows `i₁ < i₂` from `d`. -/
private def eraseTwoCorners (d : YoungDiagram) (i₁ i₂ : ℕ)
    (hlt : i₁ < i₂) (h₁ : 0 < d.rowLen i₁) (h₂ : 0 < d.rowLen i₂)
    (hc₂ : d.rowLen (i₂ + 1) < d.rowLen i₂)
    (hc₁ : (if i₁ + 1 = i₂ then d.rowLen i₂ - 1 else d.rowLen (i₁ + 1)) < d.rowLen i₁) :
    YoungDiagram :=
  let d₁ := eraseCorner d i₂ h₂ hc₂
  have h₁' : 0 < d₁.rowLen i₁ := by
    rw [eraseCorner_rowLen]; simp [ne_of_lt hlt, h₁]
  have hc₁' : d₁.rowLen (i₁ + 1) < d₁.rowLen i₁ := by
    rw [eraseCorner_rowLen, eraseCorner_rowLen]
    simp only [ne_of_lt hlt, ↓reduceIte]
    exact hc₁
  eraseCorner d₁ i₁ h₁' hc₁'

/-- Purely paired case (`s = 0`): any Young diagram of size `2r` with `d.rowLen 0 ≤ r`
admits a `PairFilling d r 0`. -/
private theorem exists_pairFilling_zero :
    ∀ r : ℕ, ∀ d : YoungDiagram, d.card = 2 * r → d.rowLen 0 ≤ r →
      Nonempty (PairFilling d r 0)
  | 0, d, hcard, _ => by
    have hempty : d.cells = ∅ := Finset.card_eq_zero.mp hcard
    have hnot : ∀ c, c ∉ d := fun c hc => by
      have : c ∈ d.cells := hc
      rw [hempty] at this
      exact Finset.notMem_empty c this
    exact ⟨{
      lab := fun _ => 0
      lt_bound := fun c hc => absurd hc (hnot c)
      row_strict := fun h _ _ => absurd h (hnot _)
      col_weak := fun h _ _ => absurd h (hnot _)
      count_pair := fun m hm => by omega
      count_single := fun j hj => by omega }⟩
  | r + 1, d, hcard, hrow0 => by
    obtain ⟨L, hLpos, hLnext⟩ := exists_lastRow d (by omega)
    have hLge1 : 1 ≤ L := by
      by_contra hL0
      have hLeq : L = 0 := by omega
      have htot : d.card = d.rowLen 0 := by
        have h1 := sum_rowLen_eq_card d (le_refl d.card)
        have hzero : ∀ i, 1 ≤ i → d.rowLen i = 0 := fun i hi =>
          Nat.eq_zero_of_le_zero ((d.rowLen_anti 1 i hi).trans_eq (by simpa [hLeq] using hLnext))
        have h1' : ∑ i ∈ Finset.range d.card, d.rowLen i = d.rowLen 0 := by
          rw [Finset.sum_eq_single 0]
          · intro b _ hb; exact hzero b (by omega)
          · intro h0; simp only [Finset.mem_range] at h0; omega
        omega
      omega
    have hstep : ∃ (i₁ i₂ : ℕ) (hlt : i₁ < i₂)
        (h₁ : 0 < d.rowLen i₁) (h₂ : 0 < d.rowLen i₂)
        (hc₂ : d.rowLen (i₂ + 1) < d.rowLen i₂)
        (hc₁ : (if i₁ + 1 = i₂ then d.rowLen i₂ - 1 else d.rowLen (i₁ + 1)) < d.rowLen i₁),
        (eraseTwoCorners d i₁ i₂ hlt h₁ h₂ hc₂ hc₁).rowLen 0 ≤ r := by
      by_cases hcase : d.rowLen 0 = r + 1 ∧ 2 ≤ L
      · refine ⟨0, L, by omega, by omega, hLpos, by omega, ?_, ?_⟩
        · rw [ite_eq_right (by omega)]
          have hsum3 : d.rowLen 0 + d.rowLen 1 + d.rowLen L ≤ d.card := by
            have htot := sum_rowLen_eq_card d (le_refl d.card)
            have hLlt : L < d.card := by
              have hmem : (L, 0) ∈ d := d.mem_iff_lt_rowLen.mpr hLpos
              exact (mem_cells_lt_card hmem).1
            have hsub : ({0, 1, L} : Finset ℕ) ⊆ Finset.range d.card := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              simp only [Finset.mem_range]
              rcases hx with rfl | rfl | rfl <;> omega
            have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := d.rowLen) hsub
              (fun _ _ _ => Nat.zero_le _)
            have h01 : (0 : ℕ) ∉ ({1, L} : Finset ℕ) := by simp; omega
            have h1L : (1 : ℕ) ∉ ({L} : Finset ℕ) := by simp; omega
            rw [Finset.sum_insert h01, Finset.sum_insert h1L, Finset.sum_singleton] at hle
            omega
          change d.rowLen 1 < d.rowLen 0
          omega
        · unfold eraseTwoCorners
          rw [eraseCorner_rowLen, ite_eq_left rfl, eraseCorner_rowLen, ite_eq_right (by omega)]
          omega
      · refine ⟨L - 1, L, by omega, ?_, hLpos, by omega, ?_, ?_⟩
        · exact lt_of_lt_of_le hLpos (d.rowLen_anti (L - 1) L (by omega))
        · rw [ite_eq_left (by omega)]
          have hanti := d.rowLen_anti (L - 1) L (by omega)
          omega
        · unfold eraseTwoCorners
          rw [eraseCorner_rowLen]
          by_cases hL1 : L = 1
          · rw [ite_eq_left (by omega), eraseCorner_rowLen, ite_eq_right (by omega)]
            have hL1' : L - 1 = 0 := by omega
            rw [hL1']; omega
          · rw [ite_eq_right (by omega), eraseCorner_rowLen, ite_eq_right (by omega)]
            by_contra hgt
            exact hcase ⟨by omega, by omega⟩
    obtain ⟨i₁, i₂, hlt, h₁, h₂, hc₂, hc₁, hrow0'⟩ := hstep
    let d₁ := eraseCorner d i₂ h₂ hc₂
    let d' := eraseTwoCorners d i₁ i₂ hlt h₁ h₂ hc₂ hc₁
    have hcard₁ : d₁.card + 1 = d.card := eraseCorner_card d i₂ h₂ hc₂
    have h₁' : 0 < d₁.rowLen i₁ := by
      dsimp only [d₁]; rw [eraseCorner_rowLen]; simp [ne_of_lt hlt, h₁]
    have hc₁' : d₁.rowLen (i₁ + 1) < d₁.rowLen i₁ := by
      dsimp only [d₁]; rw [eraseCorner_rowLen, eraseCorner_rowLen]
      simp only [ne_of_lt hlt, ↓reduceIte]; exact hc₁
    have hcard' : d'.card + 1 = d₁.card := eraseCorner_card d₁ i₁ h₁' hc₁'
    have hcard_eq : d'.card = 2 * r := by omega
    obtain ⟨F⟩ := exists_pairFilling_zero r d' hcard_eq hrow0'
    let c₂ : ℕ × ℕ := (i₂, d.rowLen i₂ - 1)
    let c₁ : ℕ × ℕ := (i₁, d.rowLen i₁ - 1)
    have hc₁_eq : (i₁, d₁.rowLen i₁ - 1) = c₁ := by
      simp only [c₁, d₁, eraseCorner_rowLen, ne_of_lt hlt, ↓reduceIte]
    have hne12 : c₁ ≠ c₂ := fun h => ne_of_lt hlt (congrArg Prod.fst h)
    have hc₂_mem : c₂ ∈ d := d.mem_iff_lt_rowLen.mpr (by omega)
    have hc₁_mem : c₁ ∈ d := d.mem_iff_lt_rowLen.mpr (by omega)
    have hd'_cells : d'.cells = (d.cells.erase c₂).erase c₁ := by
      change (d₁.cells.erase (i₁, d₁.rowLen i₁ - 1)) = (d.cells.erase c₂).erase c₁
      rw [hc₁_eq]; rfl
    have hc₁_not : c₁ ∉ d' := by
      rw [← YoungDiagram.mem_cells, hd'_cells]; simp
    have hc₂_not : c₂ ∉ d' := by
      rw [← YoungDiagram.mem_cells, hd'_cells]; simp [hne12.symm]
    have hmem_iff : ∀ c, c ∈ d ↔ c ∈ d' ∨ c = c₁ ∨ c = c₂ := by
      intro c
      rw [← YoungDiagram.mem_cells, ← YoungDiagram.mem_cells, hd'_cells]
      simp only [Finset.mem_erase]
      constructor
      · intro hc
        by_cases h1 : c = c₁
        · right; left; exact h1
        · by_cases h2 : c = c₂
          · right; right; exact h2
          · left; exact ⟨h1, h2, hc⟩
      · rintro (⟨_, _, hc⟩ | rfl | rfl)
        · exact hc
        · exact hc₁_mem
        · exact hc₂_mem
    refine ⟨{
      lab := fun c => if c ∈ d' then F.lab c else r
      lt_bound := fun c hc => by
        by_cases h : c ∈ d'
        · simp only [h, ↓reduceIte]; have := F.lt_bound c h; omega
        · simp [h]
      row_strict := fun {i j₁ j₂} hmem1 hmem2 hj => by
        by_cases h2' : (i, j₂) ∈ d'
        · have h1' : (i, j₁) ∈ d' := d'.up_left_mem le_rfl (le_of_lt hj) h2'
          simp only [h1', h2', ↓reduceIte]
          exact F.row_strict h1' h2' hj
        · have h1' : (i, j₁) ∈ d' := by
            rcases (hmem_iff (i, j₁)).mp hmem1 with h | h | h
            · exact h
            · rcases (hmem_iff (i, j₂)).mp hmem2 with h2'' | h2'' | h2''
              · exact absurd h2'' h2'
              · have := congrArg Prod.snd (h.trans h2''.symm); omega
              · have h1f := congrArg Prod.fst h; have h2f := congrArg Prod.fst h2''; simp only [c₁, c₂] at h1f h2f; omega
            · rcases (hmem_iff (i, j₂)).mp hmem2 with h2'' | h2'' | h2''
              · exact absurd h2'' h2'
              · have h1f := congrArg Prod.fst h; have h2f := congrArg Prod.fst h2''; simp only [c₁, c₂] at h1f h2f; omega
              · have := congrArg Prod.snd (h.trans h2''.symm); omega
          simp only [h1', h2', ↓reduceIte]
          have := F.lt_bound _ h1'; omega
      col_weak := fun {i₁' i₂' j} hmem1 hmem2 hi => by
        by_cases h2' : (i₂', j) ∈ d'
        · have h1' : (i₁', j) ∈ d' := d'.up_left_mem hi le_rfl h2'
          simp only [h1', h2', ↓reduceIte]
          exact F.col_weak h1' h2' hi
        · by_cases h1' : (i₁', j) ∈ d'
          · simp only [h1', h2', ↓reduceIte]
            have := F.lt_bound _ h1'; omega
          · simp [h1', h2']
      count_pair := fun m hm => by
        by_cases hmr : m < r
        · have hfilt : d.cells.filter (fun c => (if c ∈ d' then F.lab c else r) = m) =
              d'.cells.filter (fun c => F.lab c = m) := by
            ext c
            simp only [Finset.mem_filter, YoungDiagram.mem_cells]
            constructor
            · rintro ⟨hc, heq⟩
              by_cases h' : c ∈ d'
              · simp only [h', ↓reduceIte] at heq; exact ⟨h', heq⟩
              · simp only [h', ↓reduceIte] at heq; omega
            · rintro ⟨h', heq⟩
              exact ⟨(hmem_iff c).mpr (Or.inl h'), by simp [h', heq]⟩
          rw [hfilt]
          exact F.count_pair m hmr
        · have hmeq : m = r := by omega
          rw [hmeq]
          have hfilt : d.cells.filter (fun c => (if c ∈ d' then F.lab c else r) = r) =
              {c₁, c₂} := by
            ext c
            simp only [Finset.mem_filter, YoungDiagram.mem_cells, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · rintro ⟨hc, heq⟩
              by_cases h' : c ∈ d'
              · simp only [h', ↓reduceIte] at heq
                have := F.lt_bound c h'; omega
              · rcases (hmem_iff c).mp hc with h'' | h'' | h''
                · exact absurd h'' h'
                · exact Or.inl h''
                · exact Or.inr h''
            · rintro (rfl | rfl)
              · exact ⟨hc₁_mem, by simp [hc₁_not]⟩
              · exact ⟨hc₂_mem, by simp [hc₂_not]⟩
          rw [hfilt, Finset.card_pair hne12]
      count_single := fun j hj => by omega }⟩

/-- General `PairFilling d r s` whenever `|d| = 2r + s` and `d.rowLen 0 ≤ ⌈|d|/2⌉`. -/
theorem exists_pairFilling :
    ∀ s : ℕ, ∀ (r : ℕ) (d : YoungDiagram), d.card = 2 * r + s → d.rowLen 0 ≤ ceilHalf (2 * r + s) →
      Nonempty (PairFilling d r s)
  | 0, r, d, hcard, hrow0 => by
    have hr0 : d.rowLen 0 ≤ r := by
      unfold ceilHalf at hrow0; omega
    exact exists_pairFilling_zero r d (by omega) hr0
  | s + 1, r, d, hcard, hrow0 => by
    have hstep : ∃ (i : ℕ) (hi : 0 < d.rowLen i) (hc : d.rowLen (i + 1) < d.rowLen i),
        (eraseCorner d i hi hc).rowLen 0 ≤ ceilHalf (2 * r + s) := by
      by_cases hcase : d.rowLen 0 = ceilHalf (2 * r + (s + 1)) ∧ (2 * r + s + 1) % 2 = 1
      · have h0pos : 0 < d.rowLen 0 := by unfold ceilHalf at hcase; omega
        have h1lt : d.rowLen 1 < d.rowLen 0 := by
          have hsum2 : d.rowLen 0 + d.rowLen 1 ≤ d.card := by
            by_cases h2 : 2 ≤ d.card
            · have htot := sum_rowLen_eq_card d (le_refl d.card)
              have hle : ∑ i ∈ Finset.range 2, d.rowLen i ≤ ∑ i ∈ Finset.range d.card, d.rowLen i :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h2)
                  (fun _ _ _ => Nat.zero_le _)
              rw [Finset.sum_range_succ, Finset.sum_range_one] at hle
              omega
            · have hle1 : d.rowLen 1 = 0 := by
                by_contra hne
                have h00 : (0, 0) ∈ d := d.mem_iff_lt_rowLen.mpr h0pos
                have h10 : (1, 0) ∈ d := d.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
                have h2c : ({(0, 0), (1, 0)} : Finset (ℕ × ℕ)) ⊆ d.cells := by
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl <;> assumption
                have := Finset.card_le_card h2c
                rw [Finset.card_pair (by decide)] at this
                rw [YoungDiagram.card] at h2; omega
              have h0le : d.rowLen 0 ≤ d.card := rowLen_le_card d 0
              omega
          unfold ceilHalf at hcase; omega
        refine ⟨0, h0pos, h1lt, ?_⟩
        rw [eraseCorner_rowLen]; simp [hcase.1]; unfold ceilHalf; omega
      · obtain ⟨L, hLpos, hLnext⟩ := exists_lastRow d (by omega)
        refine ⟨L, hLpos, by omega, ?_⟩
        rw [eraseCorner_rowLen]
        unfold ceilHalf at hrow0 hcase ⊢
        split_ifs with hL0
        · rw [← hL0]; omega
        · omega
    obtain ⟨i, hi, hc, hrow0'⟩ := hstep
    let d' := eraseCorner d i hi hc
    have hcard' : d'.card = 2 * r + s := by
      have h1 : d'.card + 1 = d.card := eraseCorner_card d i hi hc
      omega
    obtain ⟨F⟩ := exists_pairFilling s r d' hcard' hrow0'
    let c₀ : ℕ × ℕ := (i, d.rowLen i - 1)
    have hc₀_mem : c₀ ∈ d := d.mem_iff_lt_rowLen.mpr (by omega)
    have hc₀_not : c₀ ∉ d' := by
      rw [mem_eraseCorner_iff]; simp [c₀]
    have hmem_iff : ∀ c, c ∈ d ↔ c ∈ d' ∨ c = c₀ := by
      intro c
      rw [mem_eraseCorner_iff]
      constructor
      · intro hmem; by_cases h : c = c₀
        · exact Or.inr h
        · exact Or.inl ⟨h, hmem⟩
      · rintro (⟨_, hmem⟩ | rfl)
        · exact hmem
        · exact hc₀_mem
    refine ⟨{
      lab := fun c => if c ∈ d' then F.lab c else r + s
      lt_bound := fun c hc => by
        by_cases h : c ∈ d'
        · simp only [h, ↓reduceIte]; have := F.lt_bound c h; omega
        · simp [h]
      row_strict := fun {a j₁ j₂} hmem1 hmem2 hj => by
        by_cases h2' : (a, j₂) ∈ d'
        · have h1' : (a, j₁) ∈ d' := d'.up_left_mem le_rfl (le_of_lt hj) h2'
          simp only [h1', h2', ↓reduceIte]
          exact F.row_strict h1' h2' hj
        · have h1' : (a, j₁) ∈ d' := by
            rcases (hmem_iff (a, j₁)).mp hmem1 with h | h
            · exact h
            · rcases (hmem_iff (a, j₂)).mp hmem2 with h2'' | h2''
              · exact absurd h2'' h2'
              · have := congrArg Prod.snd (h.trans h2''.symm); omega
          simp only [h1', h2', ↓reduceIte]
          have := F.lt_bound _ h1'; omega
      col_weak := fun {i₁ i₂ j} hmem1 hmem2 hij => by
        by_cases h2' : (i₂, j) ∈ d'
        · have h1' : (i₁, j) ∈ d' := d'.up_left_mem hij le_rfl h2'
          simp only [h1', h2', ↓reduceIte]
          exact F.col_weak h1' h2' hij
        · by_cases h1' : (i₁, j) ∈ d'
          · simp only [h1', h2', ↓reduceIte]
            have := F.lt_bound _ h1'; omega
          · simp [h1', h2']
      count_pair := fun m hm => by
        have hfilt : d.cells.filter (fun c => (if c ∈ d' then F.lab c else r + s) = m) =
            d'.cells.filter (fun c => F.lab c = m) := by
          ext c
          simp only [Finset.mem_filter, YoungDiagram.mem_cells]
          constructor
          · rintro ⟨hmem, heq⟩
            by_cases h' : c ∈ d'
            · simp only [h', ↓reduceIte] at heq; exact ⟨h', heq⟩
            · simp only [h', ↓reduceIte] at heq; omega
          · rintro ⟨h', heq⟩
            exact ⟨(hmem_iff c).mpr (Or.inl h'), by simp [h', heq]⟩
        rw [hfilt]; exact F.count_pair m hm
      count_single := fun j hj => by
        by_cases hjs : j < s
        · have hfilt : d.cells.filter (fun c => (if c ∈ d' then F.lab c else r + s) = r + j) =
              d'.cells.filter (fun c => F.lab c = r + j) := by
            ext c
            simp only [Finset.mem_filter, YoungDiagram.mem_cells]
            constructor
            · rintro ⟨hmem, heq⟩
              by_cases h' : c ∈ d'
              · simp only [h', ↓reduceIte] at heq; exact ⟨h', heq⟩
              · simp only [h', ↓reduceIte] at heq; omega
            · rintro ⟨h', heq⟩
              exact ⟨(hmem_iff c).mpr (Or.inl h'), by simp [h', heq]⟩
          rw [hfilt]; exact F.count_single j hjs
        · have hjeq : j = s := by omega
          rw [hjeq]
          have hfilt : d.cells.filter (fun c => (if c ∈ d' then F.lab c else r + s) = r + s) =
              {c₀} := by
            ext c
            simp only [Finset.mem_filter, YoungDiagram.mem_cells, Finset.mem_singleton]
            constructor
            · rintro ⟨hmem, heq⟩
              by_cases h' : c ∈ d'
              · simp only [h', ↓reduceIte] at heq
                have := F.lt_bound c h'; omega
              · rcases (hmem_iff c).mp hmem with h'' | h''
                · exact absurd h'' h'
                · exact h''
            · rintro rfl
              exact ⟨hc₀_mem, by simp [hc₀_not]⟩
          rw [hfilt, Finset.card_singleton] }⟩

/-- Any `PairFilling μ.diag r s` transposes to an `SSYT μ.conj (twoOnePart n r hr)`. -/
def PairFilling.toSSYT {μ : Part n} {r s : ℕ} (hrs : 2 * r + s = n)
    (F : PairFilling μ.diag r s) : SSYT μ.conj (twoOnePart n r (by omega)) where
  entry := fun c => ⟨F.lab c.1.swap, by
    have hmem : c.1.swap ∈ μ.diag := YoungDiagram.mem_transpose.mp c.2
    have := F.lt_bound _ hmem; omega⟩
  row_weak := fun {i j₁ j₂} h₁ h₂ hj =>
    F.col_weak (YoungDiagram.mem_transpose.mp h₁) (YoungDiagram.mem_transpose.mp h₂) hj
  col_strict := fun {i₁ i₂ j} h₁ h₂ hi =>
    F.row_strict (YoungDiagram.mem_transpose.mp h₁) (YoungDiagram.mem_transpose.mp h₂) hi
  content := fun k => by
    have hbij : (Finset.univ.filter (fun c : {c : ℕ × ℕ // c ∈ μ.conj.diag} =>
        F.lab c.1.swap = k.1)).card = (μ.diag.cells.filter (fun c => F.lab c = k.1)).card := by
      refine Finset.card_bij (fun c _ => c.1.swap) ?_ ?_ ?_
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, YoungDiagram.mem_cells] at hc ⊢
        exact ⟨YoungDiagram.mem_transpose.mp c.2, hc⟩
      · intro a _ b _ h
        exact Subtype.ext (Prod.swap_injective h)
      · intro c hc
        simp only [Finset.mem_filter, YoungDiagram.mem_cells] at hc
        refine ⟨⟨c.swap, YoungDiagram.mem_transpose.mpr (by simpa using hc.1)⟩, ?_, by simp⟩
        simp [hc.2]
    have hfilt : (Finset.univ.filter (fun c : {c : ℕ × ℕ // c ∈ μ.conj.diag} =>
        (⟨F.lab c.1.swap, by
          have hmem : c.1.swap ∈ μ.diag := YoungDiagram.mem_transpose.mp c.2
          have := F.lt_bound _ hmem; omega⟩ : Fin n) = k)).card =
        (Finset.univ.filter (fun c : {c : ℕ × ℕ // c ∈ μ.conj.diag} =>
        F.lab c.1.swap = k.1)).card := by
      congr 1
    rw [hfilt, hbij, rowLen_twoOnePart n r (by omega) k.1]
    split_ifs with h1 h2
    · exact F.count_pair k.1 h1
    · have hk : k.1 = r + (k.1 - r) := by omega
      rw [hk]
      exact F.count_single (k.1 - r) (by omega)
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c hc
      have := F.lt_bound c hc
      omega

/-- Constructive Kostka positivity (`RESULT-1.md`, line 36): if `μ₁ ≤ ⌈n/2⌉` and `2r ≤ n`,
then `K_{μ', (2^r, 1^(n-2r))} > 0`. -/
theorem kostka_conj_twoOnePart_pos {μ : Part n} (hμ : μ.firstRow ≤ ceilHalf n)
    {r : ℕ} (hr : 2 * r ≤ n) : 0 < kostka μ.conj (twoOnePart n r hr) := by
  have hrs : 2 * r + (n - 2 * r) = n := by omega
  obtain ⟨F⟩ := exists_pairFilling (n - 2 * r) r μ.diag
    (by rw [μ.card_eq]; omega) (by rw [hrs]; exact hμ)
  unfold kostka
  exact Fintype.card_pos_iff.mpr ⟨F.toSSYT hrs⟩

/-! ### Integer unitriangular matrix inversion and inverse Kostka expansion -/

section UnitriangularInv

variable {α : Type*} [Fintype α]
variable (R : α → α → Prop) [DecidableRel R]

def strictBelowCount (x : α) : ℕ :=
  (Finset.univ.filter (fun w => R x w)).card

private lemma strictBelowCount_lt
    (h_refl : ∀ a, R a a)
    (h_trans : ∀ {a b c}, R a b → R b c → R a c)
    (h_antisymm : ∀ {a b}, R a b → R b a → a = b)
    {x y : α} (hxy : R x y) (hne : x ≠ y) :
    strictBelowCount R y < strictBelowCount R x := by
  unfold strictBelowCount
  refine Finset.card_lt_card ⟨?_, ?_⟩
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact h_trans hxy hw
  · intro hsub
    have hx : x ∈ Finset.univ.filter (fun w => R x w) := by
      simp [h_refl x]
    have hyx : R y x := by
      have := hsub hx
      simpa using this
    exact hne (h_antisymm hxy hyx)

/-- Explicit integer inverse of a unitriangular matrix `K` with respect to a partial order `R`. -/
def unitriangularInv [DecidableEq α]
    (h_refl : ∀ a, R a a)
    (h_trans : ∀ {a b c}, R a b → R b c → R a c)
    (h_antisymm : ∀ {a b}, R a b → R b a → a = b)
    (K : α → α → ℤ) (x y : α) : ℤ :=
  if x = y then 1
  else if R x y then
    - ∑ z ∈ (Finset.univ.filter (fun z => R x z ∧ R z y ∧ z ≠ x)).attach,
        K x z.1 * unitriangularInv h_refl h_trans h_antisymm K z.1 y
  else 0
termination_by strictBelowCount R x
decreasing_by
  have hz := z.2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
  exact strictBelowCount_lt R h_refl h_trans h_antisymm hz.1 hz.2.2.symm

lemma unitriangularInv_eq_zero_of_not_rel [DecidableEq α]
    (h_refl : ∀ a, R a a)
    (h_trans : ∀ {a b c}, R a b → R b c → R a c)
    (h_antisymm : ∀ {a b}, R a b → R b a → a = b)
    (K : α → α → ℤ) {x y : α} (h : ¬ R x y) :
    unitriangularInv R h_refl h_trans h_antisymm K x y = 0 := by
  rw [unitriangularInv]
  have hne : x ≠ y := fun hxy => h (hxy ▸ h_refl x)
  simp [hne, h]

theorem sum_mul_unitriangularInv [DecidableEq α]
    (h_refl : ∀ a, R a a)
    (h_trans : ∀ {a b c}, R a b → R b c → R a c)
    (h_antisymm : ∀ {a b}, R a b → R b a → a = b)
    (K : α → α → ℤ)
    (h_diag : ∀ a, K a a = 1)
    (h_tri : ∀ a b, ¬ R a b → K a b = 0)
    (x y : α) :
    ∑ z : α, K x z * unitriangularInv R h_refl h_trans h_antisymm K z y =
      if x = y then 1 else 0 := by
  let I := unitriangularInv R h_refl h_trans h_antisymm K
  change ∑ z : α, K x z * I z y = if x = y then 1 else 0
  by_cases hxy_eq : x = y
  · subst hxy_eq
    rw [ite_eq_left rfl, Finset.sum_eq_single x]
    · simp only [I, h_diag x, one_mul]
      rw [unitriangularInv]; simp
    · intro z _ hzx
      by_cases h1 : R x z
      · by_cases h2 : R z x
        · exact absurd (h_antisymm h1 h2).symm hzx
        · simp [I, unitriangularInv_eq_zero_of_not_rel R h_refl h_trans h_antisymm K h2]
      · simp [h_tri x z h1]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  · rw [ite_eq_right hxy_eq]
    by_cases hxy : R x y
    · have hsplit : ∑ z : α, K x z * I z y =
          K x x * I x y + ∑ z ∈ Finset.univ.erase x, K x z * I z y := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
      rw [hsplit, h_diag x, one_mul]
      have hIxy : I x y = - ∑ z ∈ Finset.univ.filter (fun z => R x z ∧ R z y ∧ z ≠ x),
          K x z * I z y := by
        dsimp only [I]
        conv_lhs => rw [unitriangularInv]
        simp only [hxy_eq, ↓reduceIte, hxy]
        rw [Finset.sum_attach (Finset.univ.filter (fun z => R x z ∧ R z y ∧ z ≠ x))
          (fun z => K x z * unitriangularInv R h_refl h_trans h_antisymm K z y)]
      rw [hIxy]
      have hfilt_eq : ∑ z ∈ Finset.univ.erase x, K x z * I z y =
          ∑ z ∈ Finset.univ.filter (fun z => R x z ∧ R z y ∧ z ≠ x), K x z * I z y := by
        symm
        refine Finset.sum_subset ?_ ?_
        · intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hz ⊢
          exact ⟨hz.2.2, trivial⟩
        · intro z hz hnot
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hnot
          by_cases h1 : R x z
          · have h2 : ¬ R z y := fun h2 => hnot h1 h2 hz
            simp [I, unitriangularInv_eq_zero_of_not_rel R h_refl h_trans h_antisymm K h2]
          · simp [h_tri x z h1]
      rw [hfilt_eq, neg_add_cancel]
    · refine Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : R x z
      · have h2 : ¬ R z y := fun h2 => hxy (h_trans h1 h2)
        simp [I, unitriangularInv_eq_zero_of_not_rel R h_refl h_trans h_antisymm K h2]
      · simp [h_tri x z h1]

end UnitriangularInv

/-- Inverse Kostka coefficients `K⁻¹_{lam, μ} ∈ ℤ` (`RESULT-1.md`, line 62). -/
noncomputable def invKostka {n : ℕ} (lam μ : Part n) : ℤ :=
  unitriangularInv (@Dominates n) dominates_refl
    (fun h1 h2 => dominates_trans h1 h2)
    (fun h1 h2 => dominates_antisymm h1 h2)
    (fun ρ τ => (kostka ρ τ : ℤ)) lam μ

lemma invKostka_eq_zero_of_not_dominates {n : ℕ} {lam μ : Part n} (h : ¬ Dominates lam μ) :
    invKostka lam μ = 0 :=
  unitriangularInv_eq_zero_of_not_rel (@Dominates n) dominates_refl
    (fun h1 h2 => dominates_trans h1 h2)
    (fun h1 h2 => dominates_antisymm h1 h2)
    (fun ρ τ => (kostka ρ τ : ℤ)) h

theorem sum_kostka_mul_invKostka {n : ℕ} (ρ μ : Part n) :
    ∑ lam : Part n, (kostka ρ lam : ℤ) * invKostka lam μ = if ρ = μ then 1 else 0 :=
  sum_mul_unitriangularInv (@Dominates n) dominates_refl
    (fun h1 h2 => dominates_trans h1 h2)
    (fun h1 h2 => dominates_antisymm h1 h2)
    (fun a b => (kostka a b : ℤ))
    (fun a => by exact_mod_cast kostka_self a)
    (fun a b h => by exact_mod_cast kostka_eq_zero_of_not_dominates h)
    ρ μ

/-- Inverse Kostka expansion (`RESULT-1.md`, line 62): in any `ℤ`-module `M`, if
`π_lam = ∑_ρ K_{ρ, lam} • U_ρ`, then `U_μ = ∑_{lam ⊵ μ} K⁻¹_{lam, μ} • π_lam`. -/
theorem inverse_kostka_expansion {n : ℕ} {M : Type*} [AddCommGroup M]
    (π U : Part n → M)
    (h_young : ∀ lam : Part n, π lam = ∑ ρ : Part n, (kostka ρ lam : ℤ) • U ρ)
    (μ : Part n) :
    U μ = ∑ lam ∈ Finset.univ.filter (fun lam : Part n => Dominates lam μ),
      invKostka lam μ • π lam := by
  have hfull : ∑ lam : Part n, invKostka lam μ • π lam =
      ∑ lam ∈ Finset.univ.filter (fun lam : Part n => Dominates lam μ),
        invKostka lam μ • π lam := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro lam _ hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    rw [invKostka_eq_zero_of_not_dominates hnot, zero_zsmul]
  rw [← hfull]
  calc U μ
      = ∑ ρ : Part n, (if ρ = μ then (1 : ℤ) else 0) • U ρ := by
          simp
    _ = ∑ ρ : Part n, (∑ lam : Part n, (kostka ρ lam : ℤ) * invKostka lam μ) • U ρ := by
          refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [sum_kostka_mul_invKostka]
    _ = ∑ ρ : Part n, ∑ lam : Part n, invKostka lam μ • ((kostka ρ lam : ℤ) • U ρ) := by
          refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun lam _ => ?_
          rw [mul_comm, mul_zsmul]
    _ = ∑ lam : Part n, ∑ ρ : Part n, invKostka lam μ • ((kostka ρ lam : ℤ) • U ρ) :=
          Finset.sum_comm
    _ = ∑ lam : Part n, invKostka lam μ • π lam := by
          refine Finset.sum_congr rfl fun lam _ => ?_
          rw [← Finset.smul_sum, h_young lam]

end Part

end LetellierNam
