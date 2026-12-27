module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Fin.Tuple.Reflection
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic

/-!
# Literal Definitions and Stankova's Characterization of Skew-Merged Permutations

This file defines skew-merged permutations directly on `Equiv.Perm (Fin n)` via pattern avoidance
of `2143` and `3412`, defines longest increasing/decreasing subsequence lengths `lis` and `lds`,
the exact LIS distribution count `skewMergedLisCount n k`, and the generating polynomials
`lisPoly` and `hookPoly`.

It then gives a complete, self-contained proof of Stankova's characterization (1994):
a permutation avoids `2143` and `3412` if and only if its entries can be partitioned into one
increasing subsequence and one decreasing subsequence. The proof passes through the inversion graph
and a self-contained proof of the Foldes-Hammer split-graph theorem.
-/

@[expose] public section

namespace SkewMergedLIS

open Finset Polynomial

/-! ## 1. Pattern Avoidance and Monotone Subsequences -/

/-- A permutation avoids the pattern `2143` if there are no positions `i < j < k < l`
with `π j < π i < π l < π k`. -/
def Avoids2143 {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (π j < π i ∧ π i < π l ∧ π l < π k)

/-- A permutation avoids the pattern `3412` if there are no positions `i < j < k < l`
with `π k < π l < π i < π j`. -/
def Avoids3412 {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (π k < π l ∧ π l < π i ∧ π i < π j)

/-- A permutation is skew-merged if it avoids both `2143` and `3412`. -/
def IsSkewMerged {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  Avoids2143 π ∧ Avoids3412 π

instance instDecidableAvoids2143 {n : ℕ} (π : Equiv.Perm (Fin n)) : Decidable (Avoids2143 π) := by
  unfold Avoids2143; infer_instance

instance instDecidableAvoids3412 {n : ℕ} (π : Equiv.Perm (Fin n)) : Decidable (Avoids3412 π) := by
  unfold Avoids3412; infer_instance

instance instDecidableIsSkewMerged {n : ℕ} (π : Equiv.Perm (Fin n)) : Decidable (IsSkewMerged π) := by
  unfold IsSkewMerged; infer_instance

/-- A subset `S` of positions forms a strictly increasing subsequence of `π`. -/
def IsIncSubseq {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i < j → π i < π j

/-- A subset `S` of positions forms a strictly decreasing subsequence of `π`. -/
def IsDecSubseq {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i < j → π j < π i

instance instDecidableIsIncSubseq {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    Decidable (IsIncSubseq π S) := by
  unfold IsIncSubseq; infer_instance

instance instDecidableIsDecSubseq {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    Decidable (IsDecSubseq π S) := by
  unfold IsDecSubseq; infer_instance

/-- A permutation has a monotone partition (two-coloring) if its indices can be partitioned into
an increasing subsequence `A` and a decreasing subsequence `Aᶜ`. -/
def HasMonotonePartition {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ A : Finset (Fin n), IsIncSubseq π A ∧ IsDecSubseq π Aᶜ

instance instDecidableHasMonotonePartition {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Decidable (HasMonotonePartition π) := by
  unfold HasMonotonePartition; infer_instance

/-! ## 2. Longest Increasing/Decreasing Subsequence Lengths and Counts -/

/-- Length of a longest increasing subsequence of `π`. -/
def lis {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (IsIncSubseq π)).sup Finset.card

/-- Length of a longest decreasing subsequence of `π`. -/
def lds {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (IsDecSubseq π)).sup Finset.card

/-- `S` is a longest increasing subsequence of `π`. -/
def IsLIS {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : Prop :=
  IsIncSubseq π S ∧ S.card = lis π

/-- `S` is a longest decreasing subsequence of `π`. -/
def IsLDS {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : Prop :=
  IsDecSubseq π S ∧ S.card = lds π

instance instDecidableIsLIS {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    Decidable (IsLIS π S) := by
  unfold IsLIS; infer_instance

instance instDecidableIsLDS {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    Decidable (IsLDS π S) := by
  unfold IsLDS; infer_instance

/-- Exact number `s_{n,k}` of skew-merged permutations of `Fin n` with `lis π = k`. -/
def skewMergedLisCount (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun π : Equiv.Perm (Fin n) => IsSkewMerged π ∧ lis π = k).card

/-- Generating polynomial `L_n(x) = ∑_{k=1}^n s_{n,k} x^k` over a semiring `R`. -/
noncomputable def lisPoly (R : Type*) [Semiring R] (n : ℕ) : Polynomial R :=
  ∑ k ∈ Finset.Icc 1 n, Polynomial.C (skewMergedLisCount n k : R) * Polynomial.X ^ k

/-- Hook generating polynomial `H_m(x) = ∑_{j=0}^m C(m, j)^2 x^j` over a semiring `R`. -/
noncomputable def hookPoly (R : Type*) [Semiring R] (m : ℕ) : Polynomial R :=
  ∑ j ∈ Finset.range (m + 1), Polynomial.C (((m.choose j) ^ 2 : ℕ) : R) * Polynomial.X ^ j

/-! ## 3. Basic Lemmas on `lis`, `lds`, `lisPoly`, and `hookPoly` -/

lemma isIncSubseq_empty {n : ℕ} (π : Equiv.Perm (Fin n)) : IsIncSubseq π ∅ := by
  intro i hi; simp at hi

lemma isDecSubseq_empty {n : ℕ} (π : Equiv.Perm (Fin n)) : IsDecSubseq π ∅ := by
  intro i hi; simp at hi

lemma isIncSubseq_singleton {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    IsIncSubseq π {i} := by
  intro a ha b hb hab
  simp only [mem_singleton] at ha hb
  subst ha; subst hb
  exact (lt_irrefl _ hab).elim

lemma isDecSubseq_singleton {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    IsDecSubseq π {i} := by
  intro a ha b hb hab
  simp only [mem_singleton] at ha hb
  subst ha; subst hb
  exact (lt_irrefl _ hab).elim

lemma isIncSubseq_subset {n : ℕ} {π : Equiv.Perm (Fin n)} {S T : Finset (Fin n)}
    (hT : IsIncSubseq π T) (hST : S ⊆ T) : IsIncSubseq π S :=
  fun i hi j hj hij => hT i (hST hi) j (hST hj) hij

lemma isDecSubseq_subset {n : ℕ} {π : Equiv.Perm (Fin n)} {S T : Finset (Fin n)}
    (hT : IsDecSubseq π T) (hST : S ⊆ T) : IsDecSubseq π S :=
  fun i hi j hj hij => hT i (hST hi) j (hST hj) hij

lemma card_le_lis {n : ℕ} {π : Equiv.Perm (Fin n)} {S : Finset (Fin n)}
    (hS : IsIncSubseq π S) : S.card ≤ lis π := by
  exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ S, hS⟩)

lemma card_le_lds {n : ℕ} {π : Equiv.Perm (Fin n)} {S : Finset (Fin n)}
    (hS : IsDecSubseq π S) : S.card ≤ lds π := by
  exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ S, hS⟩)

lemma lis_le_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {m : ℕ} :
    lis π ≤ m ↔ ∀ S : Finset (Fin n), IsIncSubseq π S → S.card ≤ m := by
  simp [lis, Finset.sup_le_iff]

lemma lds_le_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {m : ℕ} :
    lds π ≤ m ↔ ∀ S : Finset (Fin n), IsDecSubseq π S → S.card ≤ m := by
  simp [lds, Finset.sup_le_iff]

lemma exists_isLIS {n : ℕ} (π : Equiv.Perm (Fin n)) : ∃ S : Finset (Fin n), IsLIS π S := by
  have hne : (Finset.univ.filter (IsIncSubseq π)).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_univ _, isIncSubseq_empty π⟩⟩
  obtain ⟨S, hSmem, hScard⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨S, (mem_filter.mp hSmem).2, hScard.symm⟩

lemma exists_isLDS {n : ℕ} (π : Equiv.Perm (Fin n)) : ∃ S : Finset (Fin n), IsLDS π S := by
  have hne : (Finset.univ.filter (IsDecSubseq π)).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_univ _, isDecSubseq_empty π⟩⟩
  obtain ⟨S, hSmem, hScard⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨S, (mem_filter.mp hSmem).2, hScard.symm⟩

lemma lis_pos {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) : 1 ≤ lis π := by
  have h := card_le_lis (isIncSubseq_singleton π ⟨0, hn⟩)
  simpa using h

lemma lds_pos {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) : 1 ≤ lds π := by
  have h := card_le_lds (isDecSubseq_singleton π ⟨0, hn⟩)
  simpa using h

lemma lis_le_n {n : ℕ} (π : Equiv.Perm (Fin n)) : lis π ≤ n := by
  rw [lis_le_iff]
  intro S _
  simpa using S.card_le_univ

lemma lds_le_n {n : ℕ} (π : Equiv.Perm (Fin n)) : lds π ≤ n := by
  rw [lds_le_iff]
  intro S _
  simpa using S.card_le_univ

/-- Any increasing subsequence and decreasing subsequence intersect in at most one point. -/
lemma inc_inter_dec_card_le_one {n : ℕ} {π : Equiv.Perm (Fin n)} {I D : Finset (Fin n)}
    (hI : IsIncSubseq π I) (hD : IsDecSubseq π D) : (I ∩ D).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  by_contra hne
  rcases lt_or_gt_of_ne hne with hab | hba
  · have h1 := hI a (mem_inter.mp ha).1 b (mem_inter.mp hb).1 hab
    have h2 := hD a (mem_inter.mp ha).2 b (mem_inter.mp hb).2 hab
    exact lt_asymm h1 h2
  · have h1 := hI b (mem_inter.mp hb).1 a (mem_inter.mp ha).1 hba
    have h2 := hD b (mem_inter.mp hb).2 a (mem_inter.mp ha).2 hba
    exact lt_asymm h1 h2

/-- For every permutation of `Fin n`, `lis π + lds π ≤ n + 1`. -/
lemma lis_add_lds_le {n : ℕ} (π : Equiv.Perm (Fin n)) : lis π + lds π ≤ n + 1 := by
  obtain ⟨I, hI, hIcard⟩ := exists_isLIS π
  obtain ⟨D, hD, hDcard⟩ := exists_isLDS π
  have h1 : (I ∪ D).card + (I ∩ D).card = I.card + D.card := Finset.card_union_add_card_inter I D
  have h2 : (I ∪ D).card ≤ n := by simpa using (I ∪ D).card_le_univ
  have h3 : (I ∩ D).card ≤ 1 := inc_inter_dec_card_le_one hI hD
  omega

lemma skewMergedLisCount_eq_zero_of_zero {n : ℕ} (hn : 1 ≤ n) :
    skewMergedLisCount n 0 = 0 := by
  rw [skewMergedLisCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro π _ h
  have := lis_pos hn π
  omega

lemma skewMergedLisCount_eq_zero_of_gt {n k : ℕ} (hk : n < k) :
    skewMergedLisCount n k = 0 := by
  rw [skewMergedLisCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro π _ h
  have := lis_le_n π
  omega

@[simp]
lemma lisPoly_coeff (R : Type*) [Semiring R] (n k : ℕ) :
    (lisPoly R n).coeff k = if 1 ≤ k ∧ k ≤ n then (skewMergedLisCount n k : R) else 0 := by
  simp only [lisPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_Icc]

lemma lisPoly_coeff_eq (R : Type*) [Semiring R] {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (lisPoly R n).coeff k = (skewMergedLisCount n k : R) := by
  rw [lisPoly_coeff]
  split_ifs with h
  · rfl
  · by_cases hk0 : k = 0
    · subst hk0; simp [skewMergedLisCount_eq_zero_of_zero hn]
    · have hgt : n < k := by omega
      simp [skewMergedLisCount_eq_zero_of_gt hgt]

@[simp]
lemma hookPoly_coeff (R : Type*) [Semiring R] (m j : ℕ) :
    (hookPoly R m).coeff j = ((m.choose j ^ 2 : ℕ) : R) := by
  simp only [hookPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · simp only [Finset.mem_range, not_lt] at h
    have hgt : m < j := by omega
    simp [Nat.choose_eq_zero_of_lt hgt]

/-! ## 4. Value Reversal and Inverse Symmetries -/

/-- Reverse all values of a permutation: `(revVal π) i = Fin.rev (π i)`. -/
def revVal {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  π.trans Fin.revPerm

@[simp]
lemma revVal_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    revVal π i = Fin.rev (π i) := rfl

@[simp]
lemma revVal_revVal {n : ℕ} (π : Equiv.Perm (Fin n)) : revVal (revVal π) = π := by
  ext i; simp [revVal]

lemma isIncSubseq_revVal {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    IsIncSubseq (revVal π) S ↔ IsDecSubseq π S := by
  simp [IsIncSubseq, IsDecSubseq, Fin.rev_lt_rev]

lemma isDecSubseq_revVal {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    IsDecSubseq (revVal π) S ↔ IsIncSubseq π S := by
  simp [IsIncSubseq, IsDecSubseq, Fin.rev_lt_rev]

@[simp]
lemma lis_revVal {n : ℕ} (π : Equiv.Perm (Fin n)) : lis (revVal π) = lds π := by
  simp [lis, lds, isIncSubseq_revVal]

@[simp]
lemma lds_revVal {n : ℕ} (π : Equiv.Perm (Fin n)) : lds (revVal π) = lis π := by
  simp [lis, lds, isDecSubseq_revVal]

lemma avoids2143_revVal {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Avoids2143 (revVal π) ↔ Avoids3412 π := by
  constructor
  · intro h i j k l hij hjk hkl ⟨h1, h2, h3⟩
    exact h i j k l hij hjk hkl
      ⟨Fin.rev_lt_rev.mpr h3, Fin.rev_lt_rev.mpr h2, Fin.rev_lt_rev.mpr h1⟩
  · intro h i j k l hij hjk hkl ⟨h1, h2, h3⟩
    exact h i j k l hij hjk hkl
      ⟨Fin.rev_lt_rev.mp h3, Fin.rev_lt_rev.mp h2, Fin.rev_lt_rev.mp h1⟩

lemma avoids3412_revVal {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Avoids3412 (revVal π) ↔ Avoids2143 π := by
  rw [← revVal_revVal π, avoids2143_revVal, revVal_revVal]

lemma isSkewMerged_revVal {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsSkewMerged (revVal π) ↔ IsSkewMerged π := by
  simp [IsSkewMerged, avoids2143_revVal, avoids3412_revVal, and_comm]

lemma hasMonotonePartition_revVal {n : ℕ} (π : Equiv.Perm (Fin n)) :
    HasMonotonePartition (revVal π) ↔ HasMonotonePartition π := by
  constructor <;> rintro ⟨A, hA, hAc⟩
  · refine ⟨Aᶜ, ?_, ?_⟩
    · exact (isDecSubseq_revVal π Aᶜ).mp hAc
    · simpa [compl_compl] using (isIncSubseq_revVal π A).mp hA
  · refine ⟨Aᶜ, ?_, ?_⟩
    · exact (isIncSubseq_revVal π Aᶜ).mpr hAc
    · simpa [compl_compl] using (isDecSubseq_revVal π A).mpr hA

lemma isIncSubseq_inv_image {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    IsIncSubseq π⁻¹ (S.image π) ↔ IsIncSubseq π S := by
  constructor
  · intro h i hi j hj hij
    by_contra hge
    have hlt : π j < π i := lt_of_le_of_ne (not_lt.mp hge) (fun heq => ne_of_lt hij (π.injective heq.symm))
    have hinv := h (π j) (mem_image_of_mem π hj) (π i) (mem_image_of_mem π hi) hlt
    simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hinv
    exact lt_asymm hij hinv
  · intro h x hx y hy hxy
    rcases mem_image.mp hx with ⟨i, hi, rfl⟩
    rcases mem_image.mp hy with ⟨j, hj, rfl⟩
    simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    by_contra hge
    have hlt : j < i := lt_of_le_of_ne (not_lt.mp hge) (fun heq => ne_of_lt hxy (by rw [heq]))
    exact lt_asymm hxy (h j hj i hi hlt)

lemma isDecSubseq_inv_image {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    IsDecSubseq π⁻¹ (S.image π) ↔ IsDecSubseq π S := by
  constructor
  · intro h i hi j hj hij
    by_contra hge
    have hlt : π i < π j := lt_of_le_of_ne (not_lt.mp hge) (fun heq => ne_of_lt hij (π.injective heq))
    have hinv := h (π i) (mem_image_of_mem π hi) (π j) (mem_image_of_mem π hj) hlt
    simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hinv
    exact lt_asymm hij hinv
  · intro h x hx y hy hxy
    rcases mem_image.mp hx with ⟨i, hi, rfl⟩
    rcases mem_image.mp hy with ⟨j, hj, rfl⟩
    simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    by_contra hge
    have hlt : i < j := lt_of_le_of_ne (not_lt.mp hge) (fun heq => ne_of_lt hxy (by rw [heq]))
    exact lt_asymm hxy (h i hi j hj hlt)

@[simp]
lemma lis_inv {n : ℕ} (π : Equiv.Perm (Fin n)) : lis π⁻¹ = lis π := by
  apply le_antisymm
  · rw [lis_le_iff]
    intro S hS
    have h' : IsIncSubseq π (S.image (π⁻¹ : Equiv.Perm (Fin n))) := by
      have := (isIncSubseq_inv_image π⁻¹ S).mpr hS
      simpa using this
    calc S.card = (S.image (π⁻¹ : Equiv.Perm (Fin n))).card :=
          (Finset.card_image_of_injective S (π⁻¹ : Equiv.Perm (Fin n)).injective).symm
      _ ≤ lis π := card_le_lis h'
  · rw [lis_le_iff]
    intro S hS
    have h' : IsIncSubseq π⁻¹ (S.image π) := (isIncSubseq_inv_image π S).mpr hS
    calc S.card = (S.image π).card := (Finset.card_image_of_injective S π.injective).symm
      _ ≤ lis π⁻¹ := card_le_lis h'

@[simp]
lemma lds_inv {n : ℕ} (π : Equiv.Perm (Fin n)) : lds π⁻¹ = lds π := by
  apply le_antisymm
  · rw [lds_le_iff]
    intro S hS
    have h' : IsDecSubseq π (S.image (π⁻¹ : Equiv.Perm (Fin n))) := by
      have := (isDecSubseq_inv_image π⁻¹ S).mpr hS
      simpa using this
    calc S.card = (S.image (π⁻¹ : Equiv.Perm (Fin n))).card :=
          (Finset.card_image_of_injective S (π⁻¹ : Equiv.Perm (Fin n)).injective).symm
      _ ≤ lds π := card_le_lds h'
  · rw [lds_le_iff]
    intro S hS
    have h' : IsDecSubseq π⁻¹ (S.image π) := (isDecSubseq_inv_image π S).mpr hS
    calc S.card = (S.image π).card := (Finset.card_image_of_injective S π.injective).symm
      _ ≤ lds π⁻¹ := card_le_lds h'

/-! ## 5. Foldes-Hammer Split-Graph Theorem and Stankova's Theorem -/

section SplitGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A graph has no induced `2K_2`. -/
private def No2K2 (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    G.Adj a b → G.Adj c d → ¬ G.Adj a c → ¬ G.Adj a d → ¬ G.Adj b c → ¬ G.Adj b d → False

/-- A graph has no induced `C_4`. -/
private def NoC4 (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, a ≠ c → b ≠ d →
    G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → ¬ G.Adj a c → ¬ G.Adj b d → False

/-- A graph has no induced `C_5`. -/
private def NoC5 (G : SimpleGraph V) : Prop :=
  ∀ v0 v1 v2 v3 v4 : V,
    G.Adj v0 v1 → G.Adj v1 v2 → G.Adj v2 v3 → G.Adj v3 v4 → G.Adj v4 v0 →
    ¬ G.Adj v0 v2 → ¬ G.Adj v0 v3 → ¬ G.Adj v1 v3 → ¬ G.Adj v1 v4 → ¬ G.Adj v2 v4 → False

/-- Foldes-Hammer (1977): a finite simple graph with no induced `2K_2`, `C_4`, or `C_5`
can be partitioned into a clique `K` and an independent set `Kᶜ`. -/
private theorem split_of_forb {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2K2 : No2K2 G) (hC4 : NoC4 G) (hC5 : NoC5 G) :
    ∃ K : Finset V, G.IsClique (K : Set V) ∧ G.IsIndepSet ((Kᶜ : Finset V) : Set V) := by
  let cliques : Finset (Finset V) := Finset.univ.filter fun S => G.IsClique (S : Set V)
  have hcl_ne : cliques.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp⟩⟩
  let ω := cliques.sup Finset.card
  let maxCliques : Finset (Finset V) := cliques.filter fun S => S.card = ω
  have hmax_ne : maxCliques.Nonempty := by
    obtain ⟨S, hSm, hSc⟩ := Finset.exists_mem_eq_sup cliques hcl_ne Finset.card
    exact ⟨S, mem_filter.mpr ⟨hSm, hSc.symm⟩⟩
  let compEdges (K : Finset V) : ℕ := ((Kᶜ ×ˢ Kᶜ).filter fun p => G.Adj p.1 p.2).card
  obtain ⟨K, hKmem, hKmin⟩ := Finset.exists_min_image maxCliques compEdges hmax_ne
  have hKcl : G.IsClique (K : Set V) := (mem_filter.mp (mem_filter.mp hKmem).1).2
  have hKcard : K.card = ω := (mem_filter.mp hKmem).2
  have hKmax : ∀ S : Finset V, G.IsClique (S : Set V) → S.card ≤ K.card := by
    intro S hS
    rw [hKcard]
    exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ S, hS⟩)
  refine ⟨K, hKcl, ?_⟩
  intro x hx y hy hxy hadj
  rw [Finset.mem_coe, Finset.mem_compl] at hx hy
  -- Neighbor sets in K are comparable by NoC4
  let Nx := K.filter (G.Adj x)
  let Ny := K.filter (G.Adj y)
  have hcomp : Ny ⊆ Nx ∨ Nx ⊆ Ny := by
    by_contra hnot
    simp only [Finset.subset_iff] at hnot
    push Not at hnot
    obtain ⟨⟨u, huNy, huNx⟩, ⟨v, hvNx, hvNy⟩⟩ := hnot
    simp only [Nx, Ny, mem_filter] at huNy huNx hvNx hvNy
    have huv : u ≠ v := fun heq => huNx ⟨huNy.1, heq ▸ hvNx.2⟩
    have hadj_uv : G.Adj u v := hKcl huNy.1 hvNx.1 huv
    have hxu : x ≠ u := fun heq => hx (heq ▸ huNy.1)
    have hyv : y ≠ v := fun heq => hy (heq ▸ hvNx.1)
    exact hC4 x y u v hxu hyv hadj huNy.2 hadj_uv hvNx.2.symm
      (fun h => huNx ⟨huNy.1, h⟩) (fun h => hvNy ⟨hvNx.1, h⟩)
  -- Helper assuming N_K(b) ⊆ N_K(a) for adjacent a, b ∉ K
  have hcontra : ∀ a b : V, a ∉ K → b ∉ K → G.Adj a b →
      K.filter (G.Adj b) ⊆ K.filter (G.Adj a) → False := by
    intro a b ha hb hab hsub
    -- Since K is a maximum clique and a ∉ K, some u ∈ K is non-adjacent to a
    have hna : ∃ u ∈ K, ¬ G.Adj a u := by
      by_contra hall
      push Not at hall
      have hcl' : G.IsClique ((insert a K : Finset V) : Set V) := by
        rw [Finset.coe_insert]
        exact hKcl.insert fun u hu _ => hall u hu
      have hle := hKmax (insert a K) hcl'
      rw [Finset.card_insert_of_notMem ha] at hle
      omega
    obtain ⟨u, huK, hau⟩ := hna
    -- u is the unique non-neighbor of a in K (otherwise 2K2 with {a, b, u, u'})
    have hunique : ∀ w ∈ K, w ≠ u → G.Adj a w := by
      intro w hwK hwu
      by_contra haw
      have hbu : ¬ G.Adj b u := fun h => hau (mem_filter.mp (hsub (mem_filter.mpr ⟨huK, h⟩))).2
      have hbw : ¬ G.Adj b w := fun h => haw (mem_filter.mp (hsub (mem_filter.mpr ⟨hwK, h⟩))).2
      exact h2K2 a b u w
        (fun h => ha (h ▸ huK)) (fun h => ha (h ▸ hwK))
        (fun h => hb (h ▸ huK)) (fun h => hb (h ▸ hwK))
        hab (hKcl huK hwK hwu.symm) hau haw hbu hbw
    have hbu : ¬ G.Adj b u := fun h => hau (mem_filter.mp (hsub (mem_filter.mpr ⟨huK, h⟩))).2
    -- Form K' = insert a (K.erase u)
    let K' : Finset V := insert a (K.erase u)
    have ha_not : a ∉ K.erase u := fun h => ha (mem_of_mem_erase h)
    have hK'cl : G.IsClique (K' : Set V) := by
      rw [Finset.coe_insert]
      apply (hKcl.subset (by simp [Finset.coe_erase])).insert
      intro w hw _
      rw [Finset.mem_coe, Finset.mem_erase] at hw
      exact hunique w hw.2 hw.1
    have hK'card : K'.card = ω := by
      rw [Finset.card_insert_of_notMem ha_not, Finset.card_erase_of_mem huK, ← hKcard]
      have : 1 ≤ K.card := Finset.card_pos.mpr ⟨u, huK⟩
      omega
    have hK'mem : K' ∈ maxCliques :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ K', hK'cl⟩, hK'card⟩
    -- Every neighbor z ∈ Kᶜ \ {a} of u is also a neighbor of a
    have hu_adj_imp : ∀ z : V, z ∉ K → z ≠ a → G.Adj u z → G.Adj a z := by
      intro z hzK hza huz
      by_contra haz
      have hzb : z ≠ b := fun h => hbu (h ▸ huz.symm)
      by_cases hbz : G.Adj b z
      · -- z is adjacent to b and u, non-adjacent to a; find non-neighbor w ∈ K of z
        have hnz : ∃ w ∈ K, ¬ G.Adj z w := by
          by_contra hall
          push Not at hall
          have hcl' : G.IsClique ((insert z K : Finset V) : Set V) := by
            rw [Finset.coe_insert]
            exact hKcl.insert fun w hw _ => hall w hw
          have hle := hKmax (insert z K) hcl'
          rw [Finset.card_insert_of_notMem hzK] at hle
          omega
        obtain ⟨w, hwK, hzw⟩ := hnz
        have hwu : w ≠ u := fun h => hzw (h ▸ huz.symm)
        have haw : G.Adj a w := hunique w hwK hwu
        have huw : G.Adj u w := hKcl huK hwK hwu.symm
        by_cases hbw : G.Adj b w
        · -- Induced C4: b - z - u - w - b
          exact hC4 b z u w (fun h => hb (h ▸ huK)) (fun h => hzK (h ▸ hwK))
            hbz huz.symm huw hbw.symm hbu hzw
        · -- Induced C5: a - b - z - u - w - a
          exact hC5 a b z u w
            hab hbz huz.symm huw haw.symm
            haz hau hbu hbw hzw
      · -- Induced 2K2: {a, b} and {u, z}
        exact h2K2 a b u z
          (fun h => ha (h ▸ huK)) hza.symm (fun h => hb (h ▸ huK)) hzb.symm
          hab huz hau haz hbu hbz
    -- Now show compEdges K' < compEdges K via injection of ordered adjacent pairs
    let E := (Kᶜ ×ˢ Kᶜ).filter fun p => G.Adj p.1 p.2
    let E' := (K'ᶜ ×ˢ K'ᶜ).filter fun p => G.Adj p.1 p.2
    -- Map (u, z) ↦ (a, z), (z, u) ↦ (z, a), others fixed
    let f : V × V → V × V := fun p =>
      (if p.1 = u then a else p.1, if p.2 = u then a else p.2)
    have hf_maps : ∀ p ∈ E', f p ∈ E := by
      intro p hp
      simp only [E', mem_filter, mem_product, mem_compl] at hp
      rcases hp with ⟨⟨hp1, hp2⟩, hadj_p⟩
      have hp1_not_a : p.1 ≠ a := fun h => hp1 (by simp [K', h])
      have hp2_not_a : p.2 ≠ a := fun h => hp2 (by simp [K', h])
      have hp1_or : p.1 = u ∨ p.1 ∉ K := by
        by_cases h : p.1 = u
        · exact Or.inl h
        · right; intro hK; exact hp1 (by simp [K', h, hK])
      have hp2_or : p.2 = u ∨ p.2 ∉ K := by
        by_cases h : p.2 = u
        · exact Or.inl h
        · right; intro hK; exact hp2 (by simp [K', h, hK])
      simp only [E, mem_filter, mem_product, mem_compl, f]
      rcases hp1_or with hp1u | hp1K <;> rcases hp2_or with hp2u | hp2K
      · rw [hp1u, hp2u] at hadj_p
        exact (G.loopless.irrefl u hadj_p).elim
      · have hne2 : p.2 ≠ u := fun h => hp2K (h ▸ huK)
        simp only [hp1u, ite_true, ite_eq_right hne2]
        exact ⟨⟨ha, hp2K⟩, hu_adj_imp p.2 hp2K hp2_not_a (hp1u ▸ hadj_p)⟩
      · have hne1 : p.1 ≠ u := fun h => hp1K (h ▸ huK)
        simp only [hp2u, ite_eq_right hne1, ite_true]
        exact ⟨⟨hp1K, ha⟩, (hu_adj_imp p.1 hp1K hp1_not_a (hp2u ▸ hadj_p).symm).symm⟩
      · have hne1 : p.1 ≠ u := fun h => hp1K (h ▸ huK)
        have hne2 : p.2 ≠ u := fun h => hp2K (h ▸ huK)
        simp only [ite_eq_right hne1, ite_eq_right hne2]
        exact ⟨⟨hp1K, hp2K⟩, hadj_p⟩
    have hf_inj : Set.InjOn f E' := by
      intro p hp q hq hfpq
      simp only [E', Finset.mem_coe, mem_filter, mem_product, mem_compl] at hp hq
      have hp1a : p.1 ≠ a := fun h => hp.1.1 (by simp [K', h])
      have hp2a : p.2 ≠ a := fun h => hp.1.2 (by simp [K', h])
      have hq1a : q.1 ≠ a := fun h => hq.1.1 (by simp [K', h])
      have hq2a : q.2 ≠ a := fun h => hq.1.2 (by simp [K', h])
      have h1 : (if p.1 = u then a else p.1) = (if q.1 = u then a else q.1) :=
        congrArg Prod.fst hfpq
      have h2 : (if p.2 = u then a else p.2) = (if q.2 = u then a else q.2) :=
        congrArg Prod.snd hfpq
      have heq1 : p.1 = q.1 := by
        split_ifs at h1 with hp1u hq1u
        · rw [hp1u, hq1u]
        · exact (hq1a h1.symm).elim
        · exact (hp1a h1).elim
        · exact h1
      have heq2 : p.2 = q.2 := by
        split_ifs at h2 with hp2u hq2u
        · rw [hp2u, hq2u]
        · exact (hq2a h2.symm).elim
        · exact (hp2a h2).elim
        · exact h2
      exact Prod.ext heq1 heq2
    -- (a, b) ∈ E \ image f E'
    have hab_E : (a, b) ∈ E := by
      simp only [E, mem_filter, mem_product, mem_compl]
      exact ⟨⟨ha, hb⟩, hab⟩
    have hab_not_im : (a, b) ∉ E'.image f := by
      intro hmem
      rcases mem_image.mp hmem with ⟨p, hp, hfp⟩
      simp only [E', mem_filter, mem_product, mem_compl] at hp
      have hp1a : p.1 ≠ a := fun h => hp.1.1 (by simp [K', h])
      have hp1u : p.1 = u := by
        have h1 : (if p.1 = u then a else p.1) = a := congrArg Prod.fst hfp
        split_ifs at h1 with hu
        · exact hu
        · exact (hp1a h1).elim
      have hp2b : p.2 = b := by
        have h2 : (if p.2 = u then a else p.2) = b := congrArg Prod.snd hfp
        split_ifs at h2 with hu
        · exact (G.ne_of_adj hab h2).elim
        · exact h2
      exact hbu (hp1u ▸ hp2b ▸ hp.2).symm
    have hlt : E'.card < E.card := by
      rw [← Finset.card_image_of_injOn hf_inj]
      exact Finset.card_lt_card ⟨fun x hx => by
        rcases mem_image.mp hx with ⟨p, hp, rfl⟩
        exact hf_maps p hp,
        fun hsubE => hab_not_im (hsubE hab_E)⟩
    have hmin := hKmin K' hK'mem
    exact not_lt_of_ge hmin hlt
  rcases hcomp with hsub | hsub
  · exact hcontra x y hx hy hadj hsub
  · exact hcontra y x hy hx hadj.symm hsub

end SplitGraph

/-- The inversion graph of a permutation `π`: vertices `i` and `j` are adjacent iff they form
an inversion. -/
def invGraph {n : ℕ} (π : Equiv.Perm (Fin n)) : SimpleGraph (Fin n) where
  Adj i j := (i < j ∧ π j < π i) ∨ (j < i ∧ π i < π j)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact lt_irrefl _ h⟩

instance instDecidableRelInvGraph {n : ℕ} (π : Equiv.Perm (Fin n)) :
    DecidableRel (invGraph π).Adj := by
  intro i j; unfold invGraph; dsimp; infer_instance

lemma isDecSubseq_iff_isClique_invGraph {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    IsDecSubseq π S ↔ (invGraph π).IsClique (S : Set (Fin n)) := by
  constructor
  · intro h i hi j hj hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact Or.inl ⟨hij, h i hi j hj hij⟩
    · exact Or.inr ⟨hji, h j hj i hi hji⟩
  · intro h i hi j hj hij
    rcases h hi hj (ne_of_lt hij) with ⟨_, hlt⟩ | ⟨hji, _⟩
    · exact hlt
    · exact (lt_asymm hij hji).elim

lemma isIncSubseq_iff_isIndepSet_invGraph {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    IsIncSubseq π S ↔ (invGraph π).IsIndepSet (S : Set (Fin n)) := by
  constructor
  · intro h i hi j hj hne hadj
    rcases hadj with ⟨hij, hlt⟩ | ⟨hji, hlt⟩
    · exact lt_asymm (h i hi j hj hij) hlt
    · exact lt_asymm (h j hj i hi hji) hlt
  · intro h i hi j hj hij
    have hna := h hi hj (ne_of_lt hij)
    have hne : π i ≠ π j := fun heq => ne_of_lt hij (π.injective heq)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt
    · exact (hna (Or.inl ⟨hij, hgt⟩)).elim

private lemma invGraph_no2K2 {n : ℕ} {π : Equiv.Perm (Fin n)} (h2143 : Avoids2143 π) :
    No2K2 (invGraph π) := by
  intro a b c d hac had hbc hbd hab hcd hnac hnad hnbc hnbd
  -- Helper assuming a < b, c < d, a < c
  have hord : ∀ x y z w : Fin n, x < y → z < w → x < z →
      π y < π x → π w < π z →
      ¬ (invGraph π).Adj x z → ¬ (invGraph π).Adj x w →
      ¬ (invGraph π).Adj y z → ¬ (invGraph π).Adj y w → False := by
    intro x y z w hxy hzw hxz hpyx hpwz hnxz hnxw hnyz _
    have hpxz : π x < π z := by
      have hne : π x ≠ π z := fun h => ne_of_lt hxz (π.injective h)
      rcases lt_or_gt_of_ne hne with h | h
      · exact h
      · exact (hnxz (Or.inl ⟨hxz, h⟩)).elim
    have hyz : y < z := by
      by_contra hge
      have hzy : z < y := lt_of_le_of_ne (not_lt.mp hge) (fun h => hnyz (by
        exfalso; exact (lt_asymm (h ▸ hpyx) hpxz)))
      exact hnyz (Or.inr ⟨hzy, lt_trans hpyx hpxz⟩)
    have hxw : x < w := lt_trans hxz hzw
    have hpxw : π x < π w := by
      have hne : π x ≠ π w := fun h => ne_of_lt hxw (π.injective h)
      rcases lt_or_gt_of_ne hne with h | h
      · exact h
      · exact (hnxw (Or.inl ⟨hxw, h⟩)).elim
    exact h2143 x y z w hxy hyz hzw ⟨hpyx, hpxw, hpwz⟩
  rcases hab with ⟨hab, hpba⟩ | ⟨hba, hpab⟩ <;>
  rcases hcd with ⟨hcd, hpdc⟩ | ⟨hdc, hpcd⟩
  · rcases lt_or_gt_of_ne hac with h | h
    · exact hord a b c d hab hcd h hpba hpdc hnac hnad hnbc hnbd
    · exact hord c d a b hcd hab h hpdc hpba (fun e => hnac e.symm) (fun e => hnbc e.symm)
        (fun e => hnad e.symm) (fun e => hnbd e.symm)
  · rcases lt_or_gt_of_ne had with h | h
    · exact hord a b d c hab hdc h hpba hpcd hnad hnac hnbd hnbc
    · exact hord d c a b hdc hab h hpcd hpba (fun e => hnad e.symm) (fun e => hnbd e.symm)
        (fun e => hnac e.symm) (fun e => hnbc e.symm)
  · rcases lt_or_gt_of_ne hbc with h | h
    · exact hord b a c d hba hcd h hpab hpdc hnbc hnbd hnac hnad
    · exact hord c d b a hcd hba h hpdc hpab (fun e => hnbc e.symm) (fun e => hnac e.symm)
        (fun e => hnbd e.symm) (fun e => hnad e.symm)
  · rcases lt_or_gt_of_ne hbd with h | h
    · exact hord b a d c hba hdc h hpab hpcd hnbd hnbc hnad hnac
    · exact hord d c b a hdc hba h hpcd hpab (fun e => hnbd e.symm) (fun e => hnad e.symm)
        (fun e => hnbc e.symm) (fun e => hnac e.symm)

private lemma invGraph_revVal_adj {n : ℕ} (π : Equiv.Perm (Fin n)) {i j : Fin n} (hne : i ≠ j) :
    (invGraph (revVal π)).Adj i j ↔ ¬ (invGraph π).Adj i j := by
  simp only [invGraph, revVal_apply, Fin.rev_lt_rev]
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hpne : π i ≠ π j := fun h => hne (π.injective h)
    rcases lt_or_gt_of_ne hpne with hlt | hgt
    · simp [hij, not_lt_of_gt hij, hlt, not_lt_of_gt hlt]
    · simp [hij, not_lt_of_gt hij, hgt, not_lt_of_gt hgt]
  · have hpne : π i ≠ π j := fun h => hne (π.injective h)
    rcases lt_or_gt_of_ne hpne with hlt | hgt
    · simp [hji, not_lt_of_gt hji, hlt, not_lt_of_gt hlt]
    · simp [hji, not_lt_of_gt hji, hgt, not_lt_of_gt hgt]

private lemma invGraph_noC4 {n : ℕ} {π : Equiv.Perm (Fin n)} (h3412 : Avoids3412 π) :
    NoC4 (invGraph π) := by
  have h2K2_rev : No2K2 (invGraph (revVal π)) :=
    invGraph_no2K2 ((avoids2143_revVal π).mpr h3412)
  intro a b c d hac hbd hab hbc hcd hda hnac hnbd
  have hab_ne : a ≠ b := (invGraph π).ne_of_adj hab
  have hbc_ne : b ≠ c := (invGraph π).ne_of_adj hbc
  have hcd_ne : c ≠ d := (invGraph π).ne_of_adj hcd
  have hda_ne : d ≠ a := (invGraph π).ne_of_adj hda
  exact h2K2_rev a c b d hab_ne hda_ne.symm hbc_ne.symm hcd_ne
    ((invGraph_revVal_adj π hac).mpr hnac)
    ((invGraph_revVal_adj π hbd).mpr hnbd)
    (fun h => ((invGraph_revVal_adj π hab_ne).mp h) hab)
    (fun h => ((invGraph_revVal_adj π hda_ne.symm).mp h) hda.symm)
    (fun h => ((invGraph_revVal_adj π hbc_ne.symm).mp h) hbc.symm)
    (fun h => ((invGraph_revVal_adj π hcd_ne).mp h) hcd)

private lemma invGraph_noC5 {n : ℕ} (π : Equiv.Perm (Fin n)) : NoC5 (invGraph π) := by
  intro v0 v1 v2 v3 v4 h01 h12 h23 h34 h40 hn02 hn03 hn13 hn14 hn24
  -- Direct edge x → y means x < y ∧ π y < π x (strictly transitive!).
  -- No two consecutive edges of the 5-cycle can point the same way (else chord!).
  have hno2 : ∀ x y z : Fin n, ¬ (invGraph π).Adj x z →
      (x < y ∧ π y < π x) → (y < z ∧ π z < π y) → False := by
    intro x y z hnxz ⟨hxy, hpyx⟩ ⟨hyz, hpzy⟩
    exact hnxz (Or.inl ⟨lt_trans hxy hyz, lt_trans hpzy hpyx⟩)
  rcases h01 with d01 | d10 <;>
  rcases h12 with d12 | d21
  · exact hno2 v0 v1 v2 hn02 d01 d12
  · rcases h23 with d23 | d32
    · rcases h34 with d34 | d43
      · exact hno2 v2 v3 v4 hn24 d23 d34
      · rcases h40 with d40 | d04
        · exact hno2 v4 v0 v1 (fun h => hn14 h.symm) d40 d01
        · exact hno2 v0 v4 v3 hn03 d04 d43
    · exact hno2 v3 v2 v1 (fun h => hn13 h.symm) d32 d21
  · rcases h23 with d23 | d32
    · exact hno2 v1 v2 v3 hn13 d12 d23
    · rcases h34 with d34 | d43
      · rcases h40 with d40 | d04
        · exact hno2 v3 v4 v0 (fun h => hn03 h.symm) d34 d40
        · exact hno2 v1 v0 v4 hn14 d10 d04
      · exact hno2 v4 v3 v2 (fun h => hn24 h.symm) d43 d32
  · exact hno2 v2 v1 v0 (fun h => hn02 h.symm) d21 d10

/-- **Stankova's Theorem (1994):** A permutation avoids `2143` and `3412` if and only if
its entries can be partitioned into one increasing subsequence and one decreasing subsequence. -/
theorem isSkewMerged_iff_hasMonotonePartition {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsSkewMerged π ↔ HasMonotonePartition π := by
  constructor
  · rintro ⟨h2143, h3412⟩
    obtain ⟨K, hKcl, hKind⟩ :=
      split_of_forb (invGraph_no2K2 h2143) (invGraph_noC4 h3412) (invGraph_noC5 π)
    refine ⟨Kᶜ, (isIncSubseq_iff_isIndepSet_invGraph π Kᶜ).mpr hKind, ?_⟩
    simpa [compl_compl] using (isDecSubseq_iff_isClique_invGraph π K).mpr hKcl
  · rintro ⟨A, hA, hAc⟩
    constructor
    · intro i j k l hij hjk hkl ⟨hji, hil, hlk⟩
      have h1 : i ∈ Aᶜ ∨ j ∈ Aᶜ := by
        by_contra h; push Not at h
        simp only [mem_compl, not_not] at h
        exact lt_asymm hji (hA i h.1 j h.2 hij)
      have h2 : k ∈ Aᶜ ∨ l ∈ Aᶜ := by
        by_contra h; push Not at h
        simp only [mem_compl, not_not] at h
        exact lt_asymm hlk (hA k h.1 l h.2 hkl)
      rcases h1 with hi | hj <;> rcases h2 with hk | hl
      · exact lt_asymm (lt_trans hil hlk) (hAc i hi k hk (lt_trans hij hjk))
      · exact lt_asymm hil (hAc i hi l hl (lt_trans (lt_trans hij hjk) hkl))
      · exact lt_asymm (lt_trans (lt_trans hji hil) hlk) (hAc j hj k hk hjk)
      · exact lt_asymm (lt_trans hji hil) (hAc j hj l hl (lt_trans hjk hkl))
    · intro i j k l hij hjk hkl ⟨hkl', hli, hij'⟩
      have h1 : i ∈ A ∨ j ∈ A := by
        by_contra h; push Not at h
        have hi : i ∈ Aᶜ := mem_compl.mpr h.1
        have hj : j ∈ Aᶜ := mem_compl.mpr h.2
        exact lt_asymm hij' (hAc i hi j hj hij)
      have h2 : k ∈ A ∨ l ∈ A := by
        by_contra h; push Not at h
        have hk : k ∈ Aᶜ := mem_compl.mpr h.1
        have hl : l ∈ Aᶜ := mem_compl.mpr h.2
        exact lt_asymm hkl' (hAc k hk l hl hkl)
      rcases h1 with hi | hj <;> rcases h2 with hk | hl
      · exact lt_asymm (lt_trans hkl' hli) (hA i hi k hk (lt_trans hij hjk))
      · exact lt_asymm hli (hA i hi l hl (lt_trans (lt_trans hij hjk) hkl))
      · exact lt_asymm (lt_trans (lt_trans hkl' hli) hij') (hA j hj k hk hjk)
      · exact lt_asymm (lt_trans hli hij') (hA j hj l hl (lt_trans hjk hkl))

end SkewMergedLIS
