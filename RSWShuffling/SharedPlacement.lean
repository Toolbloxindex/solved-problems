module

public import RSWShuffling.ExteriorGap
public import RSWShuffling.ContrastGrid

@[expose] public section

/-!
# Shared Marginal Placement Counting, Singleton Elimination, and Gap Inner Products

Reusable infrastructure shared across Theorems 2, 3, and 4:
1. `sortedParts` and `D_factor` for `tripleFamilyPartition k m` and `fourFamilyPartition k m`.
2. Exact marginal placement counting (`card_blockColoring_restrict_blocks`,
   `card_labeledWord_pair_same_block`, `card_labeledWord_pair_diff_block`) for `LabeledWord L hsum`.
3. General singleton elimination (`singleton_elim_gram`) on `Λ^{r+1} V₀` via `insertAlt`.
4. Concrete gap-monomial inner products (`vecDot_gM2`, `vecDot_gM3`, `vecDot_gM4`) and binomial casts.
-/

namespace RSWShuffling

open scoped BigOperators

/-! ## Section 1: Basic `vecDot` / `stdBasis` Helpers and Partition `sortedParts` -/

lemma vecDot_zero_left {ι : Type*} [Fintype ι] (v : ι → ℝ) : vecDot (0 : ι → ℝ) v = 0 := by
  simp [vecDot]

lemma vecDot_zero_right {ι : Type*} [Fintype ι] (v : ι → ℝ) : vecDot v (0 : ι → ℝ) = 0 := by
  simp [vecDot]

lemma stdBasis_apply_self {ι : Type*} [DecidableEq ι] (i : ι) : stdBasis i i = 1 := by
  simp [stdBasis]

lemma stdBasis_apply_ne {ι : Type*} [DecidableEq ι] {i j : ι} (h : j ≠ i) : stdBasis i j = 0 := by
  simp [stdBasis, h]

/-- Helper: two `Pairwise (· ≥ ·)` lists that are permutations of each other are equal. -/
lemma list_eq_of_perm_ge {L₁ L₂ : List ℕ} (hperm : L₁.Perm L₂)
    (h1 : L₁.Pairwise (· ≥ ·)) (h2 : L₂.Pairwise (· ≥ ·)) : L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil => exact (List.perm_nil.mp hperm.symm).symm
  | cons a t₁ ih =>
      cases L₂ with
      | nil => exact absurd hperm.symm (List.not_perm_nil_cons _ _)
      | cons b t₂ =>
          have ha_mem : a ∈ b :: t₂ := hperm.subset List.mem_cons_self
          have hb_mem : b ∈ a :: t₁ := hperm.symm.subset List.mem_cons_self
          have hab : a ≥ b := by
            rcases List.mem_cons.mp hb_mem with rfl | hb'
            · exact le_rfl
            · exact (List.pairwise_cons.mp h1).1 b hb'
          have hba : b ≥ a := by
            rcases List.mem_cons.mp ha_mem with rfl | ha'
            · exact le_rfl
            · exact (List.pairwise_cons.mp h2).1 a ha'
          have heq : a = b := le_antisymm hba hab
          subst heq
          congr 1
          exact ih ((List.perm_cons a).mp hperm) (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2

/-- Explicit `sortedParts` for `tripleFamilyPartition k m`. -/
lemma sortedParts_tripleFamily (k m : ℕ) :
    sortedParts (tripleFamilyPartition k m) =
      3 :: (List.replicate k 2 ++ List.replicate m 1) := by
  let L : List ℕ := 3 :: (List.replicate k 2 ++ List.replicate m 1)
  have hperm : (sortedParts (tripleFamilyPartition k m)).Perm L := by
    rw [← Multiset.coe_eq_coe, sortedParts_coe]
    change 3 ::ₘ (Multiset.replicate k 2 + Multiset.replicate m 1) =
      ((3 :: (List.replicate k 2 ++ List.replicate m 1) : List ℕ) : Multiset ℕ)
    rw [← Multiset.cons_coe, ← Multiset.coe_add, Multiset.coe_replicate, Multiset.coe_replicate]
  have h1 : (sortedParts (tripleFamilyPartition k m)).Pairwise (· ≥ ·) :=
    Multiset.pairwise_sort _ _
  have h2 : L.Pairwise (· ≥ ·) := by
    refine List.pairwise_cons.mpr ⟨?_, ?_⟩
    · intro x hx
      simp only [List.mem_append, List.mem_replicate] at hx
      rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    · refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
      · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
      · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
      · intro a ha b hb
        simp only [List.mem_replicate] at ha hb
        omega
  exact list_eq_of_perm_ge hperm h1 h2

/-- Explicit `sortedParts` for `fourFamilyPartition k m`. -/
lemma sortedParts_fourFamily (k m : ℕ) :
    sortedParts (fourFamilyPartition k m) =
      4 :: (List.replicate k 2 ++ List.replicate m 1) := by
  let L : List ℕ := 4 :: (List.replicate k 2 ++ List.replicate m 1)
  have hperm : (sortedParts (fourFamilyPartition k m)).Perm L := by
    rw [← Multiset.coe_eq_coe, sortedParts_coe]
    change 4 ::ₘ (Multiset.replicate k 2 + Multiset.replicate m 1) =
      ((4 :: (List.replicate k 2 ++ List.replicate m 1) : List ℕ) : Multiset ℕ)
    rw [← Multiset.cons_coe, ← Multiset.coe_add, Multiset.coe_replicate, Multiset.coe_replicate]
  have h1 : (sortedParts (fourFamilyPartition k m)).Pairwise (· ≥ ·) :=
    Multiset.pairwise_sort _ _
  have h2 : L.Pairwise (· ≥ ·) := by
    refine List.pairwise_cons.mpr ⟨?_, ?_⟩
    · intro x hx
      simp only [List.mem_append, List.mem_replicate] at hx
      rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    · refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
      · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
      · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
      · intro a ha b hb
        simp only [List.mem_replicate] at ha hb
        omega
  exact list_eq_of_perm_ge hperm h1 h2

/-- Exact `D_factor` for `tripleFamilyPartition k m` when `1 ≤ k`. -/
lemma D_factor_tripleFamily (k m : ℕ) (hk : 1 ≤ k) :
    D_factor (tripleFamilyPartition k m) = k.factorial * m.factorial := by
  unfold D_factor
  have hparts : (tripleFamilyPartition k m).parts =
      3 ::ₘ (Multiset.replicate k 2 + Multiset.replicate m 1) := rfl
  rw [hparts]
  have hc3 : Multiset.count 3 (3 ::ₘ (Multiset.replicate k 2 + Multiset.replicate m 1)) = 1 := by
    simp [Multiset.count_replicate]
  have hc2 : Multiset.count 2 (3 ::ₘ (Multiset.replicate k 2 + Multiset.replicate m 1)) = k := by
    simp [Multiset.count_replicate]
  have hc1 : Multiset.count 1 (3 ::ₘ (Multiset.replicate k 2 + Multiset.replicate m 1)) = m := by
    simp [Multiset.count_replicate]
  by_cases hm : m = 0
  · subst hm
    have hset : (3 ::ₘ (Multiset.replicate k 2 + Multiset.replicate 0 1)).toFinset = {3, 2} := by
      ext x
      simp only [Multiset.mem_toFinset, Multiset.mem_cons, Multiset.mem_add,
        Multiset.mem_replicate, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | ⟨_, rfl⟩ | ⟨h0, _⟩)
        · left; rfl
        · right; rfl
        · omega
      · rintro (rfl | rfl)
        · left; rfl
        · right; left; exact ⟨by omega, rfl⟩
    rw [hset, Finset.prod_pair (by decide), hc3, hc2]
    simp
  · have hset : (3 ::ₘ (Multiset.replicate k 2 + Multiset.replicate m 1)).toFinset = {3, 2, 1} := by
      ext x
      simp only [Multiset.mem_toFinset, Multiset.mem_cons, Multiset.mem_add,
        Multiset.mem_replicate, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩)
        · left; rfl
        · right; left; rfl
        · right; right; rfl
      · rintro (rfl | rfl | rfl)
        · left; rfl
        · right; left; exact ⟨by omega, rfl⟩
        · right; right; exact ⟨hm, rfl⟩
    rw [hset, Finset.prod_insert (by decide), Finset.prod_pair (by decide), hc3, hc2, hc1]
    simp

/-- Exact `D_factor` for `fourFamilyPartition k m` when `1 ≤ k`. -/
lemma D_factor_fourFamily (k m : ℕ) (hk : 1 ≤ k) :
    D_factor (fourFamilyPartition k m) = k.factorial * m.factorial := by
  unfold D_factor
  have hparts : (fourFamilyPartition k m).parts =
      4 ::ₘ (Multiset.replicate k 2 + Multiset.replicate m 1) := rfl
  rw [hparts]
  have hc4 : Multiset.count 4 (4 ::ₘ (Multiset.replicate k 2 + Multiset.replicate m 1)) = 1 := by
    simp [Multiset.count_replicate]
  have hc2 : Multiset.count 2 (4 ::ₘ (Multiset.replicate k 2 + Multiset.replicate m 1)) = k := by
    simp [Multiset.count_replicate]
  have hc1 : Multiset.count 1 (4 ::ₘ (Multiset.replicate k 2 + Multiset.replicate m 1)) = m := by
    simp [Multiset.count_replicate]
  by_cases hm : m = 0
  · subst hm
    have hset : (4 ::ₘ (Multiset.replicate k 2 + Multiset.replicate 0 1)).toFinset = {4, 2} := by
      ext x
      simp only [Multiset.mem_toFinset, Multiset.mem_cons, Multiset.mem_add,
        Multiset.mem_replicate, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | ⟨_, rfl⟩ | ⟨h0, _⟩)
        · left; rfl
        · right; rfl
        · omega
      · rintro (rfl | rfl)
        · left; rfl
        · right; left; exact ⟨by omega, rfl⟩
    rw [hset, Finset.prod_pair (by decide), hc4, hc2]
    simp
  · have hset : (4 ::ₘ (Multiset.replicate k 2 + Multiset.replicate m 1)).toFinset = {4, 2, 1} := by
      ext x
      simp only [Multiset.mem_toFinset, Multiset.mem_cons, Multiset.mem_add,
        Multiset.mem_replicate, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩)
        · left; rfl
        · right; left; rfl
        · right; right; rfl
      · rintro (rfl | rfl | rfl)
        · left; rfl
        · right; left; exact ⟨by omega, rfl⟩
        · right; right; exact ⟨hm, rfl⟩
    rw [hset, Finset.prod_insert (by decide), Finset.prod_pair (by decide), hc4, hc2, hc1]
    simp

/-! ## Section 2: General Marginal Placement Counting for `LabeledWord L hsum` -/

/-- Product of `L[b]!` over all blocks `b ∉ B`. -/
def prodFactCompl (L : List ℕ) (B : Finset (Fin L.length)) : ℕ :=
  ∏ b ∈ Finset.univ \ B, (L[b.val]).factorial

lemma prodFactCompl_pos (L : List ℕ) (B : Finset (Fin L.length)) :
    0 < prodFactCompl L B :=
  Finset.prod_pos fun _ _ => Nat.factorial_pos _

/-- Number of `BlockColoring L` extending a full coloring `f : T_pos → Fin L.length` of a block
subset `B` (using all `L[b]` occurrences for each `b ∈ B`, and zero for `b ∉ B`). -/
theorem card_blockColoring_restrict_blocks {n : ℕ} (L : List ℕ) (hsum : L.sum = n)
    (B : Finset (Fin L.length)) (T_pos : Finset (Fin n)) (f : T_pos → Fin L.length)
    (hB : ∀ b : Fin L.length,
      (Finset.univ.filter (fun x : T_pos => f x = b)).card = if b ∈ B then L[b.val] else 0) :
    Fintype.card { c : BlockColoring (n := n) L // ∀ x : T_pos, c.1 x.1 = f x } *
        prodFactCompl L B =
      (n - T_pos.card).factorial := by
  have hsum_fin : (∑ b : Fin L.length, L[b.val]) = Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    simpa [Fin.sum_univ_def, List.sum_ofFn] using hsum
  have hle : ∀ b : Fin L.length, (Finset.univ.filter (fun x : T_pos => f x = b)).card ≤ L[b.val] := by
    intro b; rw [hB b]; split_ifs <;> omega
  have hres := card_genColoring_restrict (fun b : Fin L.length => L[b.val]) hsum_fin T_pos f hle
  rw [Fintype.card_fin] at hres
  have hprod : (∏ b : Fin L.length,
      (L[b.val] - (Finset.univ.filter (fun x : T_pos => f x = b)).card).factorial) =
      prodFactCompl L B := by
    unfold prodFactCompl
    rw [← Finset.prod_sdiff (Finset.subset_univ B)]
    have hB1 : (∏ b ∈ B, (L[b.val] - (Finset.univ.filter (fun x : T_pos => f x = b)).card).factorial) = 1 := by
      refine Finset.prod_eq_one fun b hb => ?_
      rw [hB b, ite_eq_left hb, Nat.sub_self]; rfl
    have hB2 : (∏ b ∈ Finset.univ \ B,
        (L[b.val] - (Finset.univ.filter (fun x : T_pos => f x = b)).card).factorial) =
        ∏ b ∈ Finset.univ \ B, (L[b.val]).factorial := by
      refine Finset.prod_congr rfl fun b hb => ?_
      have hnb : b ∉ B := (Finset.mem_sdiff.mp hb).2
      rw [hB b, ite_eq_right hnb, Nat.sub_zero]
    rw [hB1, hB2, mul_one]
  rw [← hprod]
  exact hres

/-- Number of pairs `(A, B)` of disjoint subsets of `I` with `|A| = u` and `|B| = v`. -/
lemma card_disjoint_pair_subsets {α : Type*} [DecidableEq α] (I : Finset α) (u v : ℕ) :
    ((I.powersetCard u ×ˢ I.powersetCard v).filter (fun p => Disjoint p.1 p.2)).card =
      I.card.choose (u + v) * (u + v).choose u := by
  let S := (I.powersetCard u ×ˢ I.powersetCard v).filter (fun p => Disjoint p.1 p.2)
  have hcard : S.card = ∑ U ∈ I.powersetCard (u + v), (U.powersetCard u).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Finset α × Finset α => p.1 ∪ p.2)
      (s := S) (t := I.powersetCard (u + v))]
    · refine Finset.sum_congr rfl fun U hU => ?_
      rcases Finset.mem_powersetCard.mp hU with ⟨hUI, hUcard⟩
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpS, hEq⟩
        rcases Finset.mem_filter.mp hpS with ⟨hpProd, _⟩
        rcases Finset.mem_product.mp hpProd with ⟨h1, _⟩
        rcases Finset.mem_powersetCard.mp h1 with ⟨_, hc1⟩
        exact Finset.mem_powersetCard.mpr ⟨hEq ▸ Finset.subset_union_left, hc1⟩
      · intro p₁ hp₁ p₂ hp₂ h1eq
        rcases Finset.mem_filter.mp hp₁ with ⟨hp₁S, hEq₁⟩
        rcases Finset.mem_filter.mp hp₁S with ⟨_, hdisj₁⟩
        rcases Finset.mem_filter.mp hp₂ with ⟨hp₂S, hEq₂⟩
        rcases Finset.mem_filter.mp hp₂S with ⟨_, hdisj₂⟩
        have h2eq : p₁.2 = p₂.2 := by
          have hs1 : p₁.2 = U \ p₁.1 := by rw [← hEq₁, Finset.union_sdiff_cancel_left hdisj₁]
          have hs2 : p₂.2 = U \ p₂.1 := by rw [← hEq₂, Finset.union_sdiff_cancel_left hdisj₂]
          rw [hs1, hs2, h1eq]
        exact Prod.ext h1eq h2eq
      · intro A hA
        rcases Finset.mem_powersetCard.mp hA with ⟨hAU, hAc⟩
        refine ⟨(A, U \ A), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩, rfl⟩
        · exact Finset.mem_powersetCard.mpr ⟨hAU.trans hUI, hAc⟩
        · exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset.trans hUI, by
            rw [Finset.card_sdiff_of_subset hAU, hUcard, hAc]; omega⟩
        · exact disjoint_sdiff_self_right
        · exact Finset.union_sdiff_of_subset hAU
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpProd, hdisj⟩
      rcases Finset.mem_product.mp hpProd with ⟨h1, h2⟩
      rcases Finset.mem_powersetCard.mp h1 with ⟨h1I, hc1⟩
      rcases Finset.mem_powersetCard.mp h2 with ⟨h2I, hc2⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.union_subset h1I h2I, by
        rw [Finset.card_union_of_disjoint hdisj, hc1, hc2]⟩
  rw [hcard]
  have hconst : ∀ U ∈ I.powersetCard (u + v), (U.powersetCard u).card = (u + v).choose u := by
    intro U hU
    rw [Finset.card_powersetCard, (Finset.mem_powersetCard.mp hU).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]

/-- Characterization of `u.1 (blockElem L hsum b r hr) = k` in terms of `c = labeledWordEquivColoring u`. -/
lemma labeledWord_apply_blockElem_iff {n : ℕ} (L : List ℕ) (hsum : L.sum = n)
    (u : LabeledWord L hsum) (b : Fin L.length) (r : ℕ) (hr : r < L[b.val]) (k : Fin n) :
    u.1 (blockElem L hsum b r hr) = k ↔
      (labeledWordEquivColoring L hsum u).1 k = b ∧
      (Finset.univ.filter (fun m : Fin n => m < k ∧ (labeledWordEquivColoring L hsum u).1 m = b)).card = r := by
  have hinv := labeledWord_inv_eq_blockElem L hsum u k
  dsimp only at hinv
  rcases hinv with ⟨hrk, hkeq⟩
  constructor
  · intro hu
    have hinv_k : u.1⁻¹ k = blockElem L hsum b r hr := by
      rw [← hu]; exact Equiv.symm_apply_apply u.1 _
    have hbk : (labeledWordEquivColoring L hsum u).1 k = b := by
      rw [labeledWordEquivColoring_apply, hinv_k, blockOf_blockElem]
    refine ⟨hbk, ?_⟩
    rw [hinv_k] at hkeq
    have hrk' : (Finset.univ.filter (fun m : Fin n => m < k ∧
        (labeledWordEquivColoring L hsum u).1 m = b)).card < L[b.val] := by
      simpa [hbk] using hrk
    have hkeq' : blockElem L hsum b r hr =
        blockElem L hsum b (Finset.univ.filter (fun m : Fin n => m < k ∧
          (labeledWordEquivColoring L hsum u).1 m = b)).card hrk' := by
      have hcast : ∀ (b' : Fin L.length) (hb : b' = b) (s : ℕ) (hs : s < L[b'.val]),
          blockElem L hsum b' s hs = blockElem L hsum b s (hb ▸ hs) := by
        intro b' hb s hs; subst hb; rfl
      rw [hkeq, hcast _ hbk]
      congr 1; congr 1
      ext m; simp [hbk]
    exact ((blockElem_eq_iff L hsum b hr hrk').mp hkeq').symm
  · rintro ⟨hbk, hrc⟩
    have hkeq' : u.1⁻¹ k = blockElem L hsum b r hr := by
      have hcast : ∀ (b' : Fin L.length) (hb : b' = b) (s : ℕ) (hs : s < L[b'.val]),
          blockElem L hsum b' s hs = blockElem L hsum b s (hb ▸ hs) := by
        intro b' hb s hs; subst hb; rfl
      rw [hkeq, hcast _ hbk]
      have hcard : (Finset.univ.filter (fun m : Fin n => m < k ∧
          (labeledWordEquivColoring L hsum u).1 m = (labeledWordEquivColoring L hsum u).1 k)).card = r := by
        simpa [hbk] using hrc
      congr 1
    calc u.1 (blockElem L hsum b r hr) = u.1 (u.1⁻¹ k) := by rw [← hkeq']
      _ = k := Equiv.apply_symm_apply u.1 k

/-- Exact cardinality of `LabeledWord` sending two tokens of the SAME block `b` (ranks `r₁ < r₂`)
to positions `i < j`, expressed in gaps `(x, y, z) = (i, j - i - 1, n - 1 - j)`. -/
theorem card_labeledWord_pair_same_block {n : ℕ} (L : List ℕ) (hsum : L.sum = n)
    (b : Fin L.length) {r₁ r₂ : ℕ} (hr₁ : r₁ < L[b.val]) (hr₂ : r₂ < L[b.val]) (hr12 : r₁ < r₂)
    {i j : Fin n} (hij : i < j) :
    Fintype.card { u : LabeledWord L hsum //
        u.1 (blockElem L hsum b r₁ hr₁) = i ∧ u.1 (blockElem L hsum b r₂ hr₂) = j } *
        prodFactCompl L {b} =
      (i.val.choose r₁ * (j.val - i.val - 1).choose (r₂ - r₁ - 1) *
        (n - 1 - j.val).choose (L[b.val] - 1 - r₂)) * (n - L[b.val]).factorial := by
  let I0 : Finset (Fin n) := Finset.univ.filter (fun m => m < i)
  let I1 : Finset (Fin n) := Finset.univ.filter (fun m => i < m ∧ m < j)
  let I2 : Finset (Fin n) := Finset.univ.filter (fun m => j < m)
  have hI0 : I0.card = i.val := by
    have hbij : I0.card = (Finset.range i.val).card := by
      refine Finset.card_bij (fun m _ => m.val) ?_ ?_ ?_
      · intro m hm; exact Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
      · intro _ _ _ _ h; exact Fin.ext h
      · intro k hk; exact ⟨⟨k, lt_trans (Finset.mem_range.mp hk) i.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hI1 : I1.card = j.val - i.val - 1 := by
    have hbij : I1.card = (Finset.Ioo i.val j.val).card := by
      refine Finset.card_bij (fun m _ => m.val) ?_ ?_ ?_
      · intro m hm; have h := (Finset.mem_filter.mp hm).2; exact Finset.mem_Ioo.mpr ⟨h.1, h.2⟩
      · intro _ _ _ _ h; exact Fin.ext h
      · intro k hk; have h := Finset.mem_Ioo.mp hk
        exact ⟨⟨k, lt_trans h.2 j.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2⟩, rfl⟩
    rw [hbij, Nat.card_Ioo]
  have hI2 : I2.card = n - 1 - j.val := by
    have hbij : I2.card = (Finset.Ioo j.val n).card := by
      refine Finset.card_bij (fun m _ => m.val) ?_ ?_ ?_
      · intro m hm; exact Finset.mem_Ioo.mpr ⟨(Finset.mem_filter.mp hm).2, m.isLt⟩
      · intro _ _ _ _ h; exact Fin.ext h
      · intro k hk; have h := Finset.mem_Ioo.mp hk
        exact ⟨⟨k, h.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩, rfl⟩
    rw [hbij, Nat.card_Ioo]; omega
  let Target := { c : BlockColoring (n := n) L //
    c.1 i = b ∧ c.1 j = b ∧
    (Finset.univ.filter (fun m => m < i ∧ c.1 m = b)).card = r₁ ∧
    (Finset.univ.filter (fun m => m < j ∧ c.1 m = b)).card = r₂ }
  have hcard_col :
      Fintype.card { u : LabeledWord L hsum //
          u.1 (blockElem L hsum b r₁ hr₁) = i ∧ u.1 (blockElem L hsum b r₂ hr₂) = j } =
      Fintype.card Target := by
    refine Fintype.card_congr ?_
    exact Equiv.subtypeEquiv (labeledWordEquivColoring L hsum) fun u => by
      rw [labeledWord_apply_blockElem_iff, labeledWord_apply_blockElem_iff]
      tauto
  rw [hcard_col]
  let Choices := I0.powersetCard r₁ ×ˢ I1.powersetCard (r₂ - r₁ - 1) ×ˢ I2.powersetCard (L[b.val] - 1 - r₂)
  let mkSet : Finset (Fin n) × Finset (Fin n) × Finset (Fin n) → Finset (Fin n) :=
    fun p => insert i (insert j (p.1 ∪ p.2.1 ∪ p.2.2))
  have hTcard : ∀ p ∈ Choices, (mkSet p).card = L[b.val] := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨h0, h12⟩
    rcases Finset.mem_product.mp h12 with ⟨h1, h2⟩
    rcases Finset.mem_powersetCard.mp h0 with ⟨h0s, h0c⟩
    rcases Finset.mem_powersetCard.mp h1 with ⟨h1s, h1c⟩
    rcases Finset.mem_powersetCard.mp h2 with ⟨h2s, h2c⟩
    have hd01 : Disjoint p.1 p.2.1 := Finset.disjoint_left.mpr fun x hx0 hx1 =>
      lt_asymm (Finset.mem_filter.mp (h0s hx0)).2 (Finset.mem_filter.mp (h1s hx1)).2.1
    have hd01_2 : Disjoint (p.1 ∪ p.2.1) p.2.2 := Finset.disjoint_left.mpr fun x hx01 hx2 => by
      have b' := (Finset.mem_filter.mp (h2s hx2)).2
      rcases Finset.mem_union.mp hx01 with hx0 | hx1
      · exact lt_asymm (lt_trans (Finset.mem_filter.mp (h0s hx0)).2 hij) b'
      · exact lt_asymm (Finset.mem_filter.mp (h1s hx1)).2.2 b'
    have hj_not : j ∉ p.1 ∪ p.2.1 ∪ p.2.2 := fun hmem => by
      rcases Finset.mem_union.mp hmem with h01 | h2m
      · rcases Finset.mem_union.mp h01 with h0m | h1m
        · exact lt_asymm hij (Finset.mem_filter.mp (h0s h0m)).2
        · exact lt_irrefl j (Finset.mem_filter.mp (h1s h1m)).2.2
      · exact lt_irrefl j (Finset.mem_filter.mp (h2s h2m)).2
    have hi_not : i ∉ insert j (p.1 ∪ p.2.1 ∪ p.2.2) := fun hmem => by
      rcases Finset.mem_insert.mp hmem with rfl | h012
      · exact lt_irrefl _ hij
      · rcases Finset.mem_union.mp h012 with h01 | h2m
        · rcases Finset.mem_union.mp h01 with h0m | h1m
          · exact lt_irrefl i (Finset.mem_filter.mp (h0s h0m)).2
          · exact lt_irrefl i (Finset.mem_filter.mp (h1s h1m)).2.1
        · exact lt_asymm hij (Finset.mem_filter.mp (h2s h2m)).2
    dsimp only [mkSet]
    rw [Finset.card_insert_of_notMem hi_not, Finset.card_insert_of_notMem hj_not,
      Finset.card_union_of_disjoint hd01_2, Finset.card_union_of_disjoint hd01, h0c, h1c, h2c]
    omega
  let toChoice : Target → Choices := fun c =>
    ⟨(I0.filter (fun m => c.1.1 m = b),
      I1.filter (fun m => c.1.1 m = b),
      I2.filter (fun m => c.1.1 m = b)), by
      have hc0 : (I0.filter (fun m => c.1.1 m = b)).card = r₁ := by
        have hEq : I0.filter (fun m => c.1.1 m = b) = Finset.univ.filter (fun m => m < i ∧ c.1.1 m = b) := by
          ext m; simp [I0]
        rw [hEq]; exact c.2.2.2.1
      have hc1 : (I1.filter (fun m => c.1.1 m = b)).card = r₂ - r₁ - 1 := by
        have hpart : Finset.univ.filter (fun m => m < j ∧ c.1.1 m = b) =
            insert i (I0.filter (fun m => c.1.1 m = b) ∪ I1.filter (fun m => c.1.1 m = b)) := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_union, I0, I1]
          constructor
          · rintro ⟨hmj, hmb⟩
            rcases lt_trichotomy m i with hlt | rfl | hgt
            · right; left; exact ⟨hlt, hmb⟩
            · left; rfl
            · right; right; exact ⟨⟨hgt, hmj⟩, hmb⟩
          · rintro (rfl | ⟨hmi, hmb⟩ | ⟨⟨_, hmj⟩, hmb⟩)
            · exact ⟨hij, c.2.1⟩
            · exact ⟨lt_trans hmi hij, hmb⟩
            · exact ⟨hmj, hmb⟩
        have hd01 : Disjoint (I0.filter (fun m => c.1.1 m = b)) (I1.filter (fun m => c.1.1 m = b)) :=
          Finset.disjoint_left.mpr fun m h0 h1 =>
            lt_asymm (Finset.mem_filter.mp (Finset.mem_filter.mp h0).1).2 (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.1
        have hni : i ∉ I0.filter (fun m => c.1.1 m = b) ∪ I1.filter (fun m => c.1.1 m = b) := by
          simp [I0, I1]
        have hcard2 := c.2.2.2.2
        rw [hpart, Finset.card_insert_of_notMem hni, Finset.card_union_of_disjoint hd01, hc0] at hcard2
        omega
      have hc2 : (I2.filter (fun m => c.1.1 m = b)).card = L[b.val] - 1 - r₂ := by
        have hpart : Finset.univ.filter (fun m => c.1.1 m = b) =
            insert j (Finset.univ.filter (fun m => m < j ∧ c.1.1 m = b) ∪ I2.filter (fun m => c.1.1 m = b)) := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_union, I2]
          constructor
          · intro hmb
            rcases lt_trichotomy m j with hlt | rfl | hgt
            · right; left; exact ⟨hlt, hmb⟩
            · left; rfl
            · right; right; exact ⟨hgt, hmb⟩
          · rintro (rfl | ⟨_, hmb⟩ | ⟨_, hmb⟩)
            · exact c.2.2.1
            · exact hmb
            · exact hmb
        have hd : Disjoint (Finset.univ.filter (fun m => m < j ∧ c.1.1 m = b)) (I2.filter (fun m => c.1.1 m = b)) :=
          Finset.disjoint_left.mpr fun m h0 h1 =>
            lt_asymm (Finset.mem_filter.mp h0).2.1 (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
        have hnj : j ∉ Finset.univ.filter (fun m => m < j ∧ c.1.1 m = b) ∪ I2.filter (fun m => c.1.1 m = b) := by
          simp [I2]
        have htot : (Finset.univ.filter (fun m => c.1.1 m = b)).card = L[b.val] := c.1.2 b
        rw [hpart, Finset.card_insert_of_notMem hnj, Finset.card_union_of_disjoint hd, c.2.2.2.2] at htot
        omega
      refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hc0⟩,
        Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hc1⟩,
          Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hc2⟩⟩⟩⟩
  have hfib : Fintype.card Target =
      ∑ p : Choices, Fintype.card { c : BlockColoring (n := n) L // ∀ x : mkSet p.1, c.1 x.1 = b } := by
    rw [Fintype.card_congr (Equiv.sigmaFiberEquiv toChoice).symm, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun p _ => ?_
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨c, hc⟩ => ⟨c.1, by
          intro x
          have hmem : x.1 ∈ mkSet (toChoice c).1 := by rw [hc]; exact x.2
          dsimp only [mkSet, toChoice] at hmem
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter] at hmem
          rcases hmem with hx | hx | ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩)
          · rw [hx]; exact c.2.1
          · rw [hx]; exact c.2.2.1
          · exact h
          · exact h
          · exact h⟩
        invFun := fun ⟨c, hc⟩ =>
          have hprops : c.1 i = b ∧ c.1 j = b ∧
              (Finset.univ.filter (fun m => m < i ∧ c.1 m = b)).card = r₁ ∧
              (Finset.univ.filter (fun m => m < j ∧ c.1 m = b)).card = r₂ ∧
              (I0.filter (fun m => c.1 m = b), I1.filter (fun m => c.1 m = b),
               I2.filter (fun m => c.1 m = b)) = p.1 := by
            have hall : ∀ m : Fin n, c.1 m = b ↔ m ∈ mkSet p.1 := by
              have hsub : mkSet p.1 ⊆ Finset.univ.filter (fun m => c.1 m = b) := fun m hm =>
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc ⟨m, hm⟩⟩
              have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [c.2 b, hTcard p.1 p.2])
              intro m
              have hm : m ∈ mkSet p.1 ↔ m ∈ Finset.univ.filter (fun m => c.1 m = b) := by rw [hEq]
              simpa using hm.symm
            rcases Finset.mem_product.mp p.2 with ⟨hp0, hp12⟩
            rcases Finset.mem_product.mp hp12 with ⟨hp1, hp2⟩
            rcases Finset.mem_powersetCard.mp hp0 with ⟨hp0s, hp0c⟩
            rcases Finset.mem_powersetCard.mp hp1 with ⟨hp1s, hp1c⟩
            rcases Finset.mem_powersetCard.mp hp2 with ⟨hp2s, _⟩
            have hf0 : Finset.univ.filter (fun m => m < i ∧ c.1 m = b) = p.1.1 := by
              ext m
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hall, mkSet, Finset.mem_insert, Finset.mem_union]
              constructor
              · rintro ⟨hmi, rfl | rfl | ((h0 | h1) | h2)⟩
                · exact absurd hmi (lt_irrefl _)
                · exact absurd hmi (lt_asymm hij)
                · exact h0
                · exact absurd hmi (lt_asymm (Finset.mem_filter.mp (hp1s h1)).2.1)
                · exact absurd hmi (lt_asymm (lt_trans hij (Finset.mem_filter.mp (hp2s h2)).2))
              · intro h0
                exact ⟨(Finset.mem_filter.mp (hp0s h0)).2, Or.inr (Or.inr (Or.inl (Or.inl h0)))⟩
            have hf1 : I1.filter (fun m => c.1 m = b) = p.1.2.1 := by
              ext m
              simp only [Finset.mem_filter, hall, mkSet, Finset.mem_insert, Finset.mem_union]
              constructor
              · rintro ⟨hmI1, rfl | rfl | ((h0 | h1) | h2)⟩
                · exact absurd (Finset.mem_filter.mp hmI1).2.1 (lt_irrefl _)
                · exact absurd (Finset.mem_filter.mp hmI1).2.2 (lt_irrefl _)
                · exact absurd (Finset.mem_filter.mp hmI1).2.1 (lt_asymm (Finset.mem_filter.mp (hp0s h0)).2)
                · exact h1
                · exact absurd (Finset.mem_filter.mp hmI1).2.2 (lt_asymm (Finset.mem_filter.mp (hp2s h2)).2)
              · intro h1
                exact ⟨hp1s h1, Or.inr (Or.inr (Or.inl (Or.inr h1)))⟩
            have hf2 : I2.filter (fun m => c.1 m = b) = p.1.2.2 := by
              ext m
              simp only [Finset.mem_filter, hall, mkSet, Finset.mem_insert, Finset.mem_union]
              constructor
              · rintro ⟨hmI2, rfl | rfl | ((h0 | h1) | h2)⟩
                · exact absurd (Finset.mem_filter.mp hmI2).2 (lt_asymm hij)
                · exact absurd (Finset.mem_filter.mp hmI2).2 (lt_irrefl _)
                · exact absurd (Finset.mem_filter.mp hmI2).2 (lt_asymm (lt_trans (Finset.mem_filter.mp (hp0s h0)).2 hij))
                · exact absurd (Finset.mem_filter.mp hmI2).2 (lt_asymm (Finset.mem_filter.mp (hp1s h1)).2.2)
                · exact h2
              · intro h2
                exact ⟨hp2s h2, Or.inr (Or.inr (Or.inr h2))⟩
            have hf_ltj : Finset.univ.filter (fun m => m < j ∧ c.1 m = b) = insert i (p.1.1 ∪ p.1.2.1) := by
              ext m
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hall, mkSet, Finset.mem_insert, Finset.mem_union]
              constructor
              · rintro ⟨hmj, rfl | rfl | ((h0 | h1) | h2)⟩
                · left; rfl
                · exact absurd hmj (lt_irrefl _)
                · right; left; exact h0
                · right; right; exact h1
                · exact absurd hmj (lt_asymm (Finset.mem_filter.mp (hp2s h2)).2)
              · rintro (rfl | h0 | h1)
                · exact ⟨hij, Or.inl rfl⟩
                · exact ⟨lt_trans (Finset.mem_filter.mp (hp0s h0)).2 hij, Or.inr (Or.inr (Or.inl (Or.inl h0)))⟩
                · exact ⟨(Finset.mem_filter.mp (hp1s h1)).2.2, Or.inr (Or.inr (Or.inl (Or.inr h1)))⟩
            have hd01 : Disjoint p.1.1 p.1.2.1 := Finset.disjoint_left.mpr fun m h0 h1 =>
              lt_asymm (Finset.mem_filter.mp (hp0s h0)).2 (Finset.mem_filter.mp (hp1s h1)).2.1
            have hni : i ∉ p.1.1 ∪ p.1.2.1 := fun hmem => by
              rcases Finset.mem_union.mp hmem with h0 | h1
              · exact lt_irrefl i (Finset.mem_filter.mp (hp0s h0)).2
              · exact lt_irrefl i (Finset.mem_filter.mp (hp1s h1)).2.1
            have hEq0 : I0.filter (fun m => c.1 m = b) = Finset.univ.filter (fun m => m < i ∧ c.1 m = b) := by
              ext m; simp [I0]
            exact ⟨hc ⟨i, Finset.mem_insert_self _ _⟩,
              hc ⟨j, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩,
              by rw [hf0, hp0c],
              by rw [hf_ltj, Finset.card_insert_of_notMem hni, Finset.card_union_of_disjoint hd01, hp0c, hp1c]; omega,
              Prod.ext (hEq0.trans hf0) (Prod.ext hf1 hf2)⟩
          ⟨⟨c, hprops.1, hprops.2.1, hprops.2.2.1, hprops.2.2.2.1⟩, Subtype.ext hprops.2.2.2.2⟩
        left_inv := fun ⟨c, _⟩ => by apply Subtype.ext; apply Subtype.ext; rfl
        right_inv := fun ⟨c, _⟩ => by apply Subtype.ext; rfl }
  rw [hfib, Finset.sum_mul]
  have hterm : ∀ p : Choices,
      Fintype.card { c : BlockColoring (n := n) L // ∀ x : mkSet p.1, c.1 x.1 = b } * prodFactCompl L {b} =
        (n - L[b.val]).factorial := by
    intro p
    have hres := card_blockColoring_restrict_blocks L hsum {b} (mkSet p.1) (fun _ => b) (by
      intro b'
      by_cases hbb : b' = b
      · subst hbb
        rw [ite_eq_left (Finset.mem_singleton_self _)]
        simp only [Finset.filter_true, Finset.card_univ, Fintype.card_coe]
        exact hTcard p.1 p.2
      · rw [ite_eq_right (by simpa [Finset.mem_singleton] using hbb)]
        have : Finset.univ.filter (fun _ : mkSet p.1 => b = b') = ∅ := by
          ext x; simp [Ne.symm hbb]
        rw [this, Finset.card_empty])
    rw [hTcard p.1 p.2] at hres
    exact hres
  rw [Finset.sum_congr rfl fun p _ => hterm p, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    smul_eq_mul]
  congr 1
  dsimp only [Choices]
  rw [Finset.card_product, Finset.card_product, Finset.card_powersetCard,
    Finset.card_powersetCard, Finset.card_powersetCard, hI0, hI1, hI2, mul_assoc]

/-- Exact cardinality of `LabeledWord` sending two tokens of DISTINCT blocks `b₁ ≠ b₂`
(ranks `r₁, r₂`) to positions `i < j`, expressed in gaps `(x, y, z) = (i, j - i - 1, n - 1 - j)`. -/
theorem card_labeledWord_pair_diff_block {n : ℕ} (L : List ℕ) (hsum : L.sum = n)
    {b₁ b₂ : Fin L.length} (hb : b₁ ≠ b₂)
    {r₁ r₂ : ℕ} (hr₁ : r₁ < L[b₁.val]) (hr₂ : r₂ < L[b₂.val])
    {i j : Fin n} (hij : i < j) :
    Fintype.card { u : LabeledWord L hsum //
        u.1 (blockElem L hsum b₁ r₁ hr₁) = i ∧ u.1 (blockElem L hsum b₂ r₂ hr₂) = j } *
        prodFactCompl L {b₁, b₂} =
      (∑ p₁ ∈ Finset.range (L[b₁.val] - r₁), ∑ q₁ ∈ Finset.range (r₂ + 1),
        (i.val.choose (r₁ + q₁) * (r₁ + q₁).choose r₁) *
        ((j.val - i.val - 1).choose (p₁ + (r₂ - q₁)) * (p₁ + (r₂ - q₁)).choose p₁) *
        ((n - 1 - j.val).choose ((L[b₁.val] - 1 - r₁ - p₁) + (L[b₂.val] - 1 - r₂)) *
          ((L[b₁.val] - 1 - r₁ - p₁) + (L[b₂.val] - 1 - r₂)).choose (L[b₁.val] - 1 - r₁ - p₁))) *
        (n - (L[b₁.val] + L[b₂.val])).factorial := by
  let I0 : Finset (Fin n) := Finset.univ.filter (fun m => m < i)
  let I1 : Finset (Fin n) := Finset.univ.filter (fun m => i < m ∧ m < j)
  let I2 : Finset (Fin n) := Finset.univ.filter (fun m => j < m)
  have hI0 : I0.card = i.val := by
    have hbij : I0.card = (Finset.range i.val).card := by
      refine Finset.card_bij (fun m _ => m.val) ?_ ?_ ?_
      · intro m hm; exact Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
      · intro _ _ _ _ h; exact Fin.ext h
      · intro k hk; exact ⟨⟨k, lt_trans (Finset.mem_range.mp hk) i.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hI1 : I1.card = j.val - i.val - 1 := by
    have hbij : I1.card = (Finset.Ioo i.val j.val).card := by
      refine Finset.card_bij (fun m _ => m.val) ?_ ?_ ?_
      · intro m hm; have h := (Finset.mem_filter.mp hm).2; exact Finset.mem_Ioo.mpr ⟨h.1, h.2⟩
      · intro _ _ _ _ h; exact Fin.ext h
      · intro k hk; have h := Finset.mem_Ioo.mp hk
        exact ⟨⟨k, lt_trans h.2 j.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2⟩, rfl⟩
    rw [hbij, Nat.card_Ioo]
  have hI2 : I2.card = n - 1 - j.val := by
    have hbij : I2.card = (Finset.Ioo j.val n).card := by
      refine Finset.card_bij (fun m _ => m.val) ?_ ?_ ?_
      · intro m hm; exact Finset.mem_Ioo.mpr ⟨(Finset.mem_filter.mp hm).2, m.isLt⟩
      · intro _ _ _ _ h; exact Fin.ext h
      · intro k hk; have h := Finset.mem_Ioo.mp hk
        exact ⟨⟨k, h.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩, rfl⟩
    rw [hbij, Nat.card_Ioo]; omega
  let Target := { c : BlockColoring (n := n) L //
    c.1 i = b₁ ∧ c.1 j = b₂ ∧
    (Finset.univ.filter (fun m => m < i ∧ c.1 m = b₁)).card = r₁ ∧
    (Finset.univ.filter (fun m => m < j ∧ c.1 m = b₂)).card = r₂ }
  have hcard_col :
      Fintype.card { u : LabeledWord L hsum //
          u.1 (blockElem L hsum b₁ r₁ hr₁) = i ∧ u.1 (blockElem L hsum b₂ r₂ hr₂) = j } =
      Fintype.card Target := by
    refine Fintype.card_congr ?_
    exact Equiv.subtypeEquiv (labeledWordEquivColoring L hsum) fun u => by
      rw [labeledWord_apply_blockElem_iff, labeledWord_apply_blockElem_iff]
      tauto
  rw [hcard_col]
  let DisjPair (I : Finset (Fin n)) (u v : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
    (I.powersetCard u ×ˢ I.powersetCard v).filter (fun p => Disjoint p.1 p.2)
  let Choices := (Finset.range (L[b₁.val] - r₁) ×ˢ Finset.range (r₂ + 1)).biUnion fun pq =>
    ((DisjPair I0 r₁ pq.2 ×ˢ DisjPair I1 pq.1 (r₂ - pq.2)) ×ˢ
      DisjPair I2 (L[b₁.val] - 1 - r₁ - pq.1) (L[b₂.val] - 1 - r₂))
  have hChoices_card : Choices.card =
      ∑ p₁ ∈ Finset.range (L[b₁.val] - r₁), ∑ q₁ ∈ Finset.range (r₂ + 1),
        (i.val.choose (r₁ + q₁) * (r₁ + q₁).choose r₁) *
        ((j.val - i.val - 1).choose (p₁ + (r₂ - q₁)) * (p₁ + (r₂ - q₁)).choose p₁) *
        ((n - 1 - j.val).choose ((L[b₁.val] - 1 - r₁ - p₁) + (L[b₂.val] - 1 - r₂)) *
          ((L[b₁.val] - 1 - r₁ - p₁) + (L[b₂.val] - 1 - r₂)).choose (L[b₁.val] - 1 - r₁ - p₁)) := by
    rw [Finset.card_biUnion]
    · rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.card_product, Finset.card_product, card_disjoint_pair_subsets,
        card_disjoint_pair_subsets, card_disjoint_pair_subsets, hI0, hI1, hI2]
    · intro pq₁ _ pq₂ _ hne
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => hne ?_
      rcases Finset.mem_product.mp hx₁ with ⟨h01_1, _⟩
      rcases Finset.mem_product.mp h01_1 with ⟨h0_1, h1_1⟩
      rcases Finset.mem_product.mp hx₂ with ⟨h01_2, _⟩
      rcases Finset.mem_product.mp h01_2 with ⟨h0_2, h1_2⟩
      have hq : pq₁.2 = pq₂.2 := by
        have c1 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_filter.mp h0_1).1).2).2
        have c2 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_filter.mp h0_2).1).2).2
        omega
      have hp : pq₁.1 = pq₂.1 := by
        have c1 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1_1).1).1).2
        have c2 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1_2).1).1).2
        omega
      exact Prod.ext hp hq
  let S1of : ((Finset (Fin n) × Finset (Fin n)) × (Finset (Fin n) × Finset (Fin n))) ×
      (Finset (Fin n) × Finset (Fin n)) → Finset (Fin n) :=
    fun x => insert i (x.1.1.1 ∪ x.1.2.1 ∪ x.2.1)
  let S2of : ((Finset (Fin n) × Finset (Fin n)) × (Finset (Fin n) × Finset (Fin n))) ×
      (Finset (Fin n) × Finset (Fin n)) → Finset (Fin n) :=
    fun x => insert j (x.1.1.2 ∪ x.1.2.2 ∪ x.2.2)
  let S12of : ((Finset (Fin n) × Finset (Fin n)) × (Finset (Fin n) × Finset (Fin n))) ×
      (Finset (Fin n) × Finset (Fin n)) → Finset (Fin n) :=
    fun x => S1of x ∪ S2of x
  have hS_props : ∀ x ∈ Choices,
      (S1of x).card = L[b₁.val] ∧ (S2of x).card = L[b₂.val] ∧ Disjoint (S1of x) (S2of x) := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨pq, hpq, hx_in⟩
    rcases Finset.mem_product.mp hpq with ⟨hp1, hq1⟩
    have hp1_lt : pq.1 < L[b₁.val] - r₁ := Finset.mem_range.mp hp1
    have hq1_le : pq.2 ≤ r₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq1)
    rcases Finset.mem_product.mp hx_in with ⟨h01, h2⟩
    rcases Finset.mem_product.mp h01 with ⟨h0, h1⟩
    rcases Finset.mem_filter.mp h0 with ⟨h0p, hd0⟩
    rcases Finset.mem_product.mp h0p with ⟨hA0, hB0⟩
    rcases Finset.mem_powersetCard.mp hA0 with ⟨hA0s, hA0c⟩
    rcases Finset.mem_powersetCard.mp hB0 with ⟨hB0s, hB0c⟩
    rcases Finset.mem_filter.mp h1 with ⟨h1p, hd1⟩
    rcases Finset.mem_product.mp h1p with ⟨hA1, hB1⟩
    rcases Finset.mem_powersetCard.mp hA1 with ⟨hA1s, hA1c⟩
    rcases Finset.mem_powersetCard.mp hB1 with ⟨hB1s, hB1c⟩
    rcases Finset.mem_filter.mp h2 with ⟨h2p, hd2⟩
    rcases Finset.mem_product.mp h2p with ⟨hA2, hB2⟩
    rcases Finset.mem_powersetCard.mp hA2 with ⟨hA2s, hA2c⟩
    rcases Finset.mem_powersetCard.mp hB2 with ⟨hB2s, hB2c⟩
    have hdisj01 : Disjoint I0 I1 := Finset.disjoint_left.mpr fun m h0m h1m =>
      lt_asymm (Finset.mem_filter.mp h0m).2 (Finset.mem_filter.mp h1m).2.1
    have hdisj02 : Disjoint I0 I2 := Finset.disjoint_left.mpr fun m h0m h2m =>
      lt_asymm (lt_trans (Finset.mem_filter.mp h0m).2 hij) (Finset.mem_filter.mp h2m).2
    have hdisj12 : Disjoint I1 I2 := Finset.disjoint_left.mpr fun m h1m h2m =>
      lt_asymm (Finset.mem_filter.mp h1m).2.2 (Finset.mem_filter.mp h2m).2
    have hi0 : i ∉ I0 := by simp [I0]
    have hi1 : i ∉ I1 := by simp [I1]
    have hi2 : i ∉ I2 := by simp [I2, lt_asymm hij]
    have hj0 : j ∉ I0 := by simp [I0, lt_asymm hij]
    have hj1 : j ∉ I1 := by simp [I1]
    have hj2 : j ∉ I2 := by simp [I2]
    have hc1 : (S1of x).card = L[b₁.val] := by
      dsimp only [S1of]
      have hni : i ∉ x.1.1.1 ∪ x.1.2.1 ∪ x.2.1 := fun hm => by
        rcases Finset.mem_union.mp hm with h01' | h2'
        · rcases Finset.mem_union.mp h01' with h0' | h1'
          · exact hi0 (hA0s h0')
          · exact hi1 (hA1s h1')
        · exact hi2 (hA2s h2')
      have hdA01 : Disjoint x.1.1.1 x.1.2.1 := hdisj01.mono hA0s hA1s
      have hdA012 : Disjoint (x.1.1.1 ∪ x.1.2.1) x.2.1 :=
        Finset.disjoint_union_left.mpr ⟨hdisj02.mono hA0s hA2s, hdisj12.mono hA1s hA2s⟩
      rw [Finset.card_insert_of_notMem hni, Finset.card_union_of_disjoint hdA012,
        Finset.card_union_of_disjoint hdA01, hA0c, hA1c, hA2c]
      omega
    have hc2 : (S2of x).card = L[b₂.val] := by
      dsimp only [S2of]
      have hnj : j ∉ x.1.1.2 ∪ x.1.2.2 ∪ x.2.2 := fun hm => by
        rcases Finset.mem_union.mp hm with h01' | h2'
        · rcases Finset.mem_union.mp h01' with h0' | h1'
          · exact hj0 (hB0s h0')
          · exact hj1 (hB1s h1')
        · exact hj2 (hB2s h2')
      have hdB01 : Disjoint x.1.1.2 x.1.2.2 := hdisj01.mono hB0s hB1s
      have hdB012 : Disjoint (x.1.1.2 ∪ x.1.2.2) x.2.2 :=
        Finset.disjoint_union_left.mpr ⟨hdisj02.mono hB0s hB2s, hdisj12.mono hB1s hB2s⟩
      rw [Finset.card_insert_of_notMem hnj, Finset.card_union_of_disjoint hdB012,
        Finset.card_union_of_disjoint hdB01, hB0c, hB1c, hB2c]
      omega
    have hdisj : Disjoint (S1of x) (S2of x) := by
      refine Finset.disjoint_left.mpr fun m hm1 hm2 => ?_
      dsimp only [S1of, S2of] at hm1 hm2
      simp only [Finset.mem_insert, Finset.mem_union] at hm1 hm2
      rcases hm1 with rfl | ((hA0m | hA1m) | hA2m)
      · rcases hm2 with hij' | ((hB0m | hB1m) | hB2m)
        · exact ne_of_lt hij hij'
        · exact hi0 (hB0s hB0m)
        · exact hi1 (hB1s hB1m)
        · exact hi2 (hB2s hB2m)
      · rcases hm2 with rfl | ((hB0m | hB1m) | hB2m)
        · exact hj0 (hA0s hA0m)
        · exact Finset.disjoint_left.mp hd0 hA0m hB0m
        · exact Finset.disjoint_left.mp hdisj01 (hA0s hA0m) (hB1s hB1m)
        · exact Finset.disjoint_left.mp hdisj02 (hA0s hA0m) (hB2s hB2m)
      · rcases hm2 with rfl | ((hB0m | hB1m) | hB2m)
        · exact hj1 (hA1s hA1m)
        · exact Finset.disjoint_left.mp hdisj01 (hB0s hB0m) (hA1s hA1m)
        · exact Finset.disjoint_left.mp hd1 hA1m hB1m
        · exact Finset.disjoint_left.mp hdisj12 (hA1s hA1m) (hB2s hB2m)
      · rcases hm2 with rfl | ((hB0m | hB1m) | hB2m)
        · exact hj2 (hA2s hA2m)
        · exact Finset.disjoint_left.mp hdisj02 (hB0s hB0m) (hA2s hA2m)
        · exact Finset.disjoint_left.mp hdisj12 (hB1s hB1m) (hA2s hA2m)
        · exact Finset.disjoint_left.mp hd2 hA2m hB2m
    exact ⟨hc1, hc2, hdisj⟩
  let toChoice : Target → Choices := fun c =>
    ⟨(((I0.filter (fun m => c.1.1 m = b₁), I0.filter (fun m => c.1.1 m = b₂)),
       (I1.filter (fun m => c.1.1 m = b₁), I1.filter (fun m => c.1.1 m = b₂))),
      (I2.filter (fun m => c.1.1 m = b₁), I2.filter (fun m => c.1.1 m = b₂))), by
      let p₁ := (I1.filter (fun m => c.1.1 m = b₁)).card
      let q₁ := (I0.filter (fun m => c.1.1 m = b₂)).card
      have hcA0 : (I0.filter (fun m => c.1.1 m = b₁)).card = r₁ := by
        have hEq : I0.filter (fun m => c.1.1 m = b₁) = Finset.univ.filter (fun m => m < i ∧ c.1.1 m = b₁) := by
          ext m; simp [I0]
        rw [hEq]; exact c.2.2.2.1
      have hB_ltj : Finset.univ.filter (fun m => m < j ∧ c.1.1 m = b₂) =
          I0.filter (fun m => c.1.1 m = b₂) ∪ I1.filter (fun m => c.1.1 m = b₂) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, I0, I1]
        constructor
        · rintro ⟨hmj, hmb⟩
          rcases lt_trichotomy m i with hlt | rfl | hgt
          · left; exact ⟨hlt, hmb⟩
          · exact absurd (c.2.1.symm.trans hmb) hb
          · right; exact ⟨⟨hgt, hmj⟩, hmb⟩
        · rintro (⟨hmi, hmb⟩ | ⟨⟨_, hmj⟩, hmb⟩)
          · exact ⟨lt_trans hmi hij, hmb⟩
          · exact ⟨hmj, hmb⟩
      have hdB01 : Disjoint (I0.filter (fun m => c.1.1 m = b₂)) (I1.filter (fun m => c.1.1 m = b₂)) :=
        Finset.disjoint_left.mpr fun m h0 h1 =>
          lt_asymm (Finset.mem_filter.mp (Finset.mem_filter.mp h0).1).2
            (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.1
      have hq1_sum : q₁ + (I1.filter (fun m => c.1.1 m = b₂)).card = r₂ := by
        have h := c.2.2.2.2
        rw [hB_ltj, Finset.card_union_of_disjoint hdB01] at h
        exact h
      have hA_all : Finset.univ.filter (fun m => c.1.1 m = b₁) =
          insert i (I0.filter (fun m => c.1.1 m = b₁) ∪ I1.filter (fun m => c.1.1 m = b₁) ∪
            I2.filter (fun m => c.1.1 m = b₁)) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_union, I0, I1, I2]
        constructor
        · intro hmb
          rcases lt_trichotomy m i with hlt | rfl | hgt
          · right; left; left; exact ⟨hlt, hmb⟩
          · left; rfl
          · rcases lt_trichotomy m j with hltj | rfl | hgtj
            · right; left; right; exact ⟨⟨hgt, hltj⟩, hmb⟩
            · exact absurd (hmb.symm.trans c.2.2.1) hb
            · right; right; exact ⟨hgtj, hmb⟩
        · rintro (rfl | ((⟨_, hmb⟩ | ⟨_, hmb⟩) | ⟨_, hmb⟩))
          · exact c.2.1
          · exact hmb
          · exact hmb
          · exact hmb
      have hA_sum : 1 + (r₁ + p₁ + (I2.filter (fun m => c.1.1 m = b₁)).card) = L[b₁.val] := by
        have htot : (Finset.univ.filter (fun m => c.1.1 m = b₁)).card = L[b₁.val] := c.1.2 b₁
        have hd01 : Disjoint (I0.filter (fun m => c.1.1 m = b₁)) (I1.filter (fun m => c.1.1 m = b₁)) :=
          Finset.disjoint_left.mpr fun m h0 h1 =>
            lt_asymm (Finset.mem_filter.mp (Finset.mem_filter.mp h0).1).2
              (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.1
        have hd012 : Disjoint (I0.filter (fun m => c.1.1 m = b₁) ∪ I1.filter (fun m => c.1.1 m = b₁))
            (I2.filter (fun m => c.1.1 m = b₁)) :=
          Finset.disjoint_left.mpr fun m h01 h2 => by
            have hmj := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
            rcases Finset.mem_union.mp h01 with h0 | h1
            · exact lt_asymm (lt_trans (Finset.mem_filter.mp (Finset.mem_filter.mp h0).1).2 hij) hmj
            · exact lt_asymm (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.2 hmj
        have hni : i ∉ I0.filter (fun m => c.1.1 m = b₁) ∪ I1.filter (fun m => c.1.1 m = b₁) ∪
            I2.filter (fun m => c.1.1 m = b₁) := by
          simp [I0, I1, I2, lt_asymm hij]
        rw [hA_all, Finset.card_insert_of_notMem hni, Finset.card_union_of_disjoint hd012,
          Finset.card_union_of_disjoint hd01, hcA0] at htot
        dsimp only [p₁]; omega
      have hB_all : Finset.univ.filter (fun m => c.1.1 m = b₂) =
          insert j (Finset.univ.filter (fun m => m < j ∧ c.1.1 m = b₂) ∪
            I2.filter (fun m => c.1.1 m = b₂)) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_union, I2]
        constructor
        · intro hmb
          rcases lt_trichotomy m j with hlt | rfl | hgt
          · right; left; exact ⟨hlt, hmb⟩
          · left; rfl
          · right; right; exact ⟨hgt, hmb⟩
        · rintro (rfl | ⟨_, hmb⟩ | ⟨_, hmb⟩)
          · exact c.2.2.1
          · exact hmb
          · exact hmb
      have hB2_card : (I2.filter (fun m => c.1.1 m = b₂)).card = L[b₂.val] - 1 - r₂ := by
        have htot : (Finset.univ.filter (fun m => c.1.1 m = b₂)).card = L[b₂.val] := c.1.2 b₂
        have hd : Disjoint (Finset.univ.filter (fun m => m < j ∧ c.1.1 m = b₂))
            (I2.filter (fun m => c.1.1 m = b₂)) :=
          Finset.disjoint_left.mpr fun m h0 h2 =>
            lt_asymm (Finset.mem_filter.mp h0).2.1 (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
        have hnj : j ∉ Finset.univ.filter (fun m => m < j ∧ c.1.1 m = b₂) ∪
            I2.filter (fun m => c.1.1 m = b₂) := by simp [I2]
        rw [hB_all, Finset.card_insert_of_notMem hnj, Finset.card_union_of_disjoint hd, c.2.2.2.2] at htot
        omega
      refine Finset.mem_biUnion.mpr ⟨(p₁, q₁), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩, ?_⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨
          Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hcA0⟩,
          Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, rfl⟩⟩,
          Finset.disjoint_left.mpr fun m h1 h2 => hb ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨
          Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, rfl⟩,
          Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, by dsimp only [q₁]; omega⟩⟩,
          Finset.disjoint_left.mpr fun m h1 h2 => hb ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨
          Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, by dsimp only [p₁]; omega⟩,
          Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hB2_card⟩⟩,
          Finset.disjoint_left.mpr fun m h1 h2 => hb ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)⟩⟩
  have hfib : Fintype.card Target =
      ∑ x : Choices, Fintype.card { c : BlockColoring (n := n) L //
        ∀ m : S12of x.1, c.1 m.1 = if m.1 ∈ S1of x.1 then b₁ else b₂ } := by
    classical
    rw [Fintype.card_congr (Equiv.sigmaFiberEquiv toChoice).symm, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases hS_props x.1 x.2 with ⟨hcS1, hcS2, hdisjS⟩
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨c, hc⟩ => ⟨c.1, by
          intro m
          have hmem : m.1 ∈ S1of (toChoice c).1 ∪ S2of (toChoice c).1 := by rw [hc]; exact m.2
          have hS1_eq : S1of x.1 = S1of (toChoice c).1 := by rw [← hc]
          rw [hS1_eq]
          by_cases h1 : m.1 ∈ S1of (toChoice c).1
          · rw [ite_eq_left h1]
            dsimp only [S1of, toChoice] at h1
            simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter] at h1
            rcases h1 with hm | ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩)
            · rw [hm]; exact c.2.1
            · exact h
            · exact h
            · exact h
          · rw [ite_eq_right h1]
            have h2 : m.1 ∈ S2of (toChoice c).1 := (Finset.mem_union.mp hmem).resolve_left h1
            dsimp only [S2of, toChoice] at h2
            simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter] at h2
            rcases h2 with hm | ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩)
            · rw [hm]; exact c.2.2.1
            · exact h
            · exact h
            · exact h⟩
        invFun := fun ⟨c, hc⟩ =>
          have hprops : c.1 i = b₁ ∧ c.1 j = b₂ ∧
              (Finset.univ.filter (fun m => m < i ∧ c.1 m = b₁)).card = r₁ ∧
              (Finset.univ.filter (fun m => m < j ∧ c.1 m = b₂)).card = r₂ ∧
              (((I0.filter (fun m => c.1 m = b₁), I0.filter (fun m => c.1 m = b₂)),
                (I1.filter (fun m => c.1 m = b₁), I1.filter (fun m => c.1 m = b₂))),
               (I2.filter (fun m => c.1 m = b₁), I2.filter (fun m => c.1 m = b₂))) = x.1 := by
            have hall1 : ∀ m : Fin n, c.1 m = b₁ ↔ m ∈ S1of x.1 := by
              have hsub : S1of x.1 ⊆ Finset.univ.filter (fun m => c.1 m = b₁) := fun m hm =>
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  have := hc ⟨m, Finset.mem_union_left _ hm⟩; rwa [ite_eq_left hm] at this⟩
              have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [c.2 b₁, hcS1])
              intro m
              have hm : m ∈ S1of x.1 ↔ m ∈ Finset.univ.filter (fun m => c.1 m = b₁) := by rw [hEq]
              simpa using hm.symm
            have hall2 : ∀ m : Fin n, c.1 m = b₂ ↔ m ∈ S2of x.1 := by
              have hsub : S2of x.1 ⊆ Finset.univ.filter (fun m => c.1 m = b₂) := fun m hm =>
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  have hnot : m ∉ S1of x.1 := Finset.disjoint_right.mp hdisjS hm
                  have := hc ⟨m, Finset.mem_union_right _ hm⟩; rwa [ite_eq_right hnot] at this⟩
              have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [c.2 b₂, hcS2])
              intro m
              have hm : m ∈ S2of x.1 ↔ m ∈ Finset.univ.filter (fun m => c.1 m = b₂) := by rw [hEq]
              simpa using hm.symm
            rcases Finset.mem_biUnion.mp x.2 with ⟨pq, hpq, hx_in⟩
            rcases Finset.mem_product.mp hpq with ⟨_, hq1⟩
            have hq1_le : pq.2 ≤ r₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq1)
            rcases Finset.mem_product.mp hx_in with ⟨h01, h2⟩
            rcases Finset.mem_product.mp h01 with ⟨h0, h1⟩
            rcases Finset.mem_product.mp (Finset.mem_filter.mp h0).1 with ⟨hA0, hB0⟩
            rcases Finset.mem_powersetCard.mp hA0 with ⟨hA0s, hA0c⟩
            rcases Finset.mem_powersetCard.mp hB0 with ⟨hB0s, hB0c⟩
            rcases Finset.mem_product.mp (Finset.mem_filter.mp h1).1 with ⟨hA1, hB1⟩
            rcases Finset.mem_powersetCard.mp hA1 with ⟨hA1s, _⟩
            rcases Finset.mem_powersetCard.mp hB1 with ⟨hB1s, hB1c⟩
            rcases Finset.mem_product.mp (Finset.mem_filter.mp h2).1 with ⟨hA2, hB2⟩
            rcases Finset.mem_powersetCard.mp hA2 with ⟨hA2s, _⟩
            rcases Finset.mem_powersetCard.mp hB2 with ⟨hB2s, _⟩
            have hfA0 : I0.filter (fun m => c.1 m = b₁) = x.1.1.1.1 := by
              ext m; simp only [Finset.mem_filter, hall1, S1of, Finset.mem_insert, Finset.mem_union]
              constructor
              · rintro ⟨hmI0, rfl | ((h0' | h1') | h2')⟩
                · exact absurd (Finset.mem_filter.mp hmI0).2 (lt_irrefl _)
                · exact h0'
                · exact absurd (Finset.mem_filter.mp hmI0).2 (lt_asymm (Finset.mem_filter.mp (hA1s h1')).2.1)
                · exact absurd (Finset.mem_filter.mp hmI0).2 (lt_asymm (lt_trans hij (Finset.mem_filter.mp (hA2s h2')).2))
              · intro h0'; exact ⟨hA0s h0', Or.inr (Or.inl (Or.inl h0'))⟩
            have hfA1 : I1.filter (fun m => c.1 m = b₁) = x.1.1.2.1 := by
              ext m; simp only [Finset.mem_filter, hall1, S1of, Finset.mem_insert, Finset.mem_union]
              constructor
              · rintro ⟨hmI1, rfl | ((h0' | h1') | h2')⟩
                · exact absurd (Finset.mem_filter.mp hmI1).2.1 (lt_irrefl _)
                · exact absurd (Finset.mem_filter.mp hmI1).2.1 (lt_asymm (Finset.mem_filter.mp (hA0s h0')).2)
                · exact h1'
                · exact absurd (Finset.mem_filter.mp hmI1).2.2 (lt_asymm (Finset.mem_filter.mp (hA2s h2')).2)
              · intro h1'; exact ⟨hA1s h1', Or.inr (Or.inl (Or.inr h1'))⟩
            have hfA2 : I2.filter (fun m => c.1 m = b₁) = x.1.2.1 := by
              ext m; simp only [Finset.mem_filter, hall1, S1of, Finset.mem_insert, Finset.mem_union]
              constructor
              · rintro ⟨hmI2, rfl | ((h0' | h1') | h2')⟩
                · exact absurd (Finset.mem_filter.mp hmI2).2 (lt_asymm hij)
                · exact absurd (Finset.mem_filter.mp hmI2).2 (lt_asymm (lt_trans (Finset.mem_filter.mp (hA0s h0')).2 hij))
                · exact absurd (Finset.mem_filter.mp hmI2).2 (lt_asymm (Finset.mem_filter.mp (hA1s h1')).2.2)
                · exact h2'
              · intro h2'; exact ⟨hA2s h2', Or.inr (Or.inr h2')⟩
            have hfB0 : I0.filter (fun m => c.1 m = b₂) = x.1.1.1.2 := by
              ext m; simp only [Finset.mem_filter, hall2, S2of, Finset.mem_insert, Finset.mem_union]
              constructor
              · rintro ⟨hmI0, rfl | ((h0' | h1') | h2')⟩
                · exact absurd (Finset.mem_filter.mp hmI0).2 (lt_asymm hij)
                · exact h0'
                · exact absurd (Finset.mem_filter.mp hmI0).2 (lt_asymm (Finset.mem_filter.mp (hB1s h1')).2.1)
                · exact absurd (Finset.mem_filter.mp hmI0).2 (lt_asymm (lt_trans hij (Finset.mem_filter.mp (hB2s h2')).2))
              · intro h0'; exact ⟨hB0s h0', Or.inr (Or.inl (Or.inl h0'))⟩
            have hfB1 : I1.filter (fun m => c.1 m = b₂) = x.1.1.2.2 := by
              ext m; simp only [Finset.mem_filter, hall2, S2of, Finset.mem_insert, Finset.mem_union]
              constructor
              · rintro ⟨hmI1, rfl | ((h0' | h1') | h2')⟩
                · exact absurd (Finset.mem_filter.mp hmI1).2.2 (lt_irrefl _)
                · exact absurd (Finset.mem_filter.mp hmI1).2.1 (lt_asymm (Finset.mem_filter.mp (hB0s h0')).2)
                · exact h1'
                · exact absurd (Finset.mem_filter.mp hmI1).2.2 (lt_asymm (Finset.mem_filter.mp (hB2s h2')).2)
              · intro h1'; exact ⟨hB1s h1', Or.inr (Or.inl (Or.inr h1'))⟩
            have hfB2 : I2.filter (fun m => c.1 m = b₂) = x.1.2.2 := by
              ext m; simp only [Finset.mem_filter, hall2, S2of, Finset.mem_insert, Finset.mem_union]
              constructor
              · rintro ⟨hmI2, rfl | ((h0' | h1') | h2')⟩
                · exact absurd (Finset.mem_filter.mp hmI2).2 (lt_irrefl _)
                · exact absurd (Finset.mem_filter.mp hmI2).2 (lt_asymm (lt_trans (Finset.mem_filter.mp (hB0s h0')).2 hij))
                · exact absurd (Finset.mem_filter.mp hmI2).2 (lt_asymm (Finset.mem_filter.mp (hB1s h1')).2.2)
                · exact h2'
              · intro h2'; exact ⟨hB2s h2', Or.inr (Or.inr h2')⟩
            have hci : c.1 i = b₁ := (hall1 i).mpr (Finset.mem_insert_self _ _)
            have hcj : c.1 j = b₂ := (hall2 j).mpr (Finset.mem_insert_self _ _)
            have hlti : (Finset.univ.filter (fun m => m < i ∧ c.1 m = b₁)).card = r₁ := by
              have hEq : Finset.univ.filter (fun m => m < i ∧ c.1 m = b₁) = I0.filter (fun m => c.1 m = b₁) := by
                ext m; simp [I0]
              rw [hEq, hfA0, hA0c]
            have hltj : (Finset.univ.filter (fun m => m < j ∧ c.1 m = b₂)).card = r₂ := by
              have hEq : Finset.univ.filter (fun m => m < j ∧ c.1 m = b₂) =
                  x.1.1.1.2 ∪ x.1.1.2.2 := by
                ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hall2, S2of,
                  Finset.mem_insert, Finset.mem_union]
                constructor
                · rintro ⟨hmj, rfl | ((h0' | h1') | h2')⟩
                  · exact absurd hmj (lt_irrefl _)
                  · left; exact h0'
                  · right; exact h1'
                  · exact absurd hmj (lt_asymm (Finset.mem_filter.mp (hB2s h2')).2)
                · rintro (h0' | h1')
                  · exact ⟨lt_trans (Finset.mem_filter.mp (hB0s h0')).2 hij, Or.inr (Or.inl (Or.inl h0'))⟩
                  · exact ⟨(Finset.mem_filter.mp (hB1s h1')).2.2, Or.inr (Or.inl (Or.inr h1'))⟩
              have hd01 : Disjoint x.1.1.1.2 x.1.1.2.2 := Finset.disjoint_left.mpr fun m h0' h1' =>
                lt_asymm (Finset.mem_filter.mp (hB0s h0')).2 (Finset.mem_filter.mp (hB1s h1')).2.1
              rw [hEq, Finset.card_union_of_disjoint hd01, hB0c, hB1c]; omega
            exact ⟨hci, hcj, hlti, hltj,
              Prod.ext (Prod.ext (Prod.ext hfA0 hfB0) (Prod.ext hfA1 hfB1)) (Prod.ext hfA2 hfB2)⟩
          ⟨⟨c, hprops.1, hprops.2.1, hprops.2.2.1, hprops.2.2.2.1⟩, Subtype.ext hprops.2.2.2.2⟩
        left_inv := fun ⟨c, _⟩ => by apply Subtype.ext; apply Subtype.ext; rfl
        right_inv := fun ⟨c, _⟩ => by apply Subtype.ext; rfl }
  rw [hfib, Finset.sum_mul]
  have hterm : ∀ x : Choices,
      Fintype.card { c : BlockColoring (n := n) L //
          ∀ m : S12of x.1, c.1 m.1 = if m.1 ∈ S1of x.1 then b₁ else b₂ } *
        prodFactCompl L {b₁, b₂} =
      (n - (L[b₁.val] + L[b₂.val])).factorial := by
    intro x
    rcases hS_props x.1 x.2 with ⟨hcS1, hcS2, hdisjS⟩
    have hUcard : (S12of x.1).card = L[b₁.val] + L[b₂.val] := by
      dsimp only [S12of]; rw [Finset.card_union_of_disjoint hdisjS, hcS1, hcS2]
    have hres := card_blockColoring_restrict_blocks L hsum {b₁, b₂} (S12of x.1)
      (fun m => if m.1 ∈ S1of x.1 then b₁ else b₂) (by
        intro b'
        by_cases h1 : b' = b₁
        · subst b'
          rw [ite_eq_left (Finset.mem_insert_self _ _)]
          have hbij : (Finset.univ.filter (fun m : S12of x.1 =>
              (if m.1 ∈ S1of x.1 then b₁ else b₂) = b₁)).card = (S1of x.1).card := by
            refine Finset.card_bij (fun m _ => m.1) ?_ ?_ ?_
            · intro m hm
              have h := (Finset.mem_filter.mp hm).2
              by_contra hnot
              rw [ite_eq_right hnot] at h
              exact hb h.symm
            · intro _ _ _ _ h; exact Subtype.ext h
            · intro m hm
              exact ⟨⟨m, Finset.mem_union_left _ hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ite_eq_left hm⟩, rfl⟩
          rw [hbij, hcS1]
        · by_cases h2 : b' = b₂
          · subst b'
            rw [ite_eq_left (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
            have hbij : (Finset.univ.filter (fun m : S12of x.1 =>
                (if m.1 ∈ S1of x.1 then b₁ else b₂) = b₂)).card = (S2of x.1).card := by
              refine Finset.card_bij (fun m _ => m.1) ?_ ?_ ?_
              · intro m hm
                have h := (Finset.mem_filter.mp hm).2
                by_cases h1m : m.1 ∈ S1of x.1
                · rw [ite_eq_left h1m] at h; exact absurd h hb
                · exact (Finset.mem_union.mp m.2).resolve_left h1m
              · intro _ _ _ _ h; exact Subtype.ext h
              · intro m hm
                have hnot : m ∉ S1of x.1 := Finset.disjoint_right.mp hdisjS hm
                exact ⟨⟨m, Finset.mem_union_right _ hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ite_eq_right hnot⟩, rfl⟩
            rw [hbij, hcS2]
          · rw [ite_eq_right (by simp [Finset.mem_insert, Finset.mem_singleton, h1, h2])]
            have hemp : Finset.univ.filter (fun m : S12of x.1 =>
                (if m.1 ∈ S1of x.1 then b₁ else b₂) = b') = ∅ := by
              ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
              split_ifs <;> [exact Ne.symm h1; exact Ne.symm h2]
            rw [hemp, Finset.card_empty])
    rw [hUcard] at hres
    exact hres
  rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    smul_eq_mul, hChoices_card]

/-- Column entry of `K_elem` on `rhoAlt n 2` written via pair counts for `a₁ < a₂` and `i < j`. -/
lemma evalRep_rhoAlt2_K_stdBasis {n : ℕ} (L : List ℕ) (hsum : L.sum = n)
    {a₁ a₂ i j : Fin n} (ha : a₁ < a₂) (hij : i < j) :
    evalRep (rhoAlt n 2) (K_elem ℝ L hsum)
        (stdBasis ⟨{a₁, a₂}, Finset.card_pair (ne_of_lt ha)⟩)
        ⟨{i, j}, Finset.card_pair (ne_of_lt hij)⟩ =
      (Fintype.card { u : LabeledWord L hsum // u.1 a₁ = i ∧ u.1 a₂ = j } : ℝ) -
      (Fintype.card { u : LabeledWord L hsum // u.1 a₁ = j ∧ u.1 a₂ = i } : ℝ) := by
  rw [evalRep_rhoAlt_K_stdBasis]
  have h1 : ∀ u : LabeledWord L hsum,
      (if mapAltIdx u.1 ⟨{a₁, a₂}, Finset.card_pair (ne_of_lt ha)⟩ = ⟨{i, j}, Finset.card_pair (ne_of_lt hij)⟩
       then permSetSign u.1 {a₁, a₂} else 0) =
      (if u.1 a₁ = i ∧ u.1 a₂ = j then (1 : ℝ) else 0) -
      (if u.1 a₁ = j ∧ u.1 a₂ = i then (1 : ℝ) else 0) := by
    intro u
    have hmap_iff : mapAltIdx u.1 ⟨{a₁, a₂}, Finset.card_pair (ne_of_lt ha)⟩ =
        ⟨{i, j}, Finset.card_pair (ne_of_lt hij)⟩ ↔
        (u.1 a₁ = i ∧ u.1 a₂ = j) ∨ (u.1 a₁ = j ∧ u.1 a₂ = i) := by
      rw [Subtype.ext_iff]
      simp only [mapAltIdx, Finset.map_insert, Finset.map_singleton, Equiv.toEmbedding_apply]
      constructor
      · intro hEq
        have h1m : u.1 a₁ ∈ ({i, j} : Finset (Fin n)) := hEq ▸ Finset.mem_insert_self _ _
        have h2m : u.1 a₂ ∈ ({i, j} : Finset (Fin n)) := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hne : u.1 a₁ ≠ u.1 a₂ := fun h => ne_of_lt ha (u.1.injective h)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1m h2m
        rcases h1m with h1 | h1 <;> rcases h2m with h2 | h2
        · exact absurd (h1.trans h2.symm) hne
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact absurd (h1.trans h2.symm) hne
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · rw [h1, h2]
        · rw [h1, h2, Finset.pair_comm]
    have hsign_pair : permSetSign u.1 {a₁, a₂} = if u.1 a₂ < u.1 a₁ then -1 else 1 := by
      unfold permSetSign
      have hflt : ({a₁, a₂} ×ˢ {a₁, a₂} : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2) = {(a₁, a₂)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨rfl | rfl, rfl | rfl⟩, hlt⟩
          · exact absurd hlt (lt_irrefl _)
          · exact ⟨rfl, rfl⟩
          · exact absurd hlt (lt_asymm ha)
          · exact absurd hlt (lt_irrefl _)
        · rintro ⟨rfl, rfl⟩; exact ⟨⟨Or.inl rfl, Or.inr rfl⟩, ha⟩
      rw [hflt, Finset.prod_singleton]
    by_cases hfwd : u.1 a₁ = i ∧ u.1 a₂ = j
    · have hnotrev : ¬ (u.1 a₁ = j ∧ u.1 a₂ = i) := fun hr => ne_of_lt hij (hfwd.1.symm.trans hr.1)
      rw [ite_eq_left (hmap_iff.mpr (Or.inl hfwd)), ite_eq_left hfwd, ite_eq_right hnotrev, hsign_pair,
        hfwd.1, hfwd.2, ite_eq_right (not_lt.mpr (le_of_lt hij)), sub_zero]
    · by_cases hrev : u.1 a₁ = j ∧ u.1 a₂ = i
      · rw [ite_eq_left (hmap_iff.mpr (Or.inr hrev)), ite_eq_right hfwd, ite_eq_left hrev, hsign_pair,
          hrev.1, hrev.2, ite_eq_left hij, zero_sub]
      · rw [ite_eq_right (by rw [hmap_iff]; tauto), ite_eq_right hfwd, ite_eq_right hrev, sub_self]
  rw [Finset.sum_congr rfl fun u _ => h1 u, Finset.sum_sub_distrib]
  congr 1 <;> simp [Fintype.card_subtype]

/-! ## Section 3: General Singleton Elimination on `Λ^{r+1} V₀` -/

/-- `projAlt n r (wedgeU n r g) = 0`: the image of `u ∧ ·` is killed by `P = projAlt`. -/
lemma projAlt_wedgeU {n r : ℕ} (hn : 1 ≤ n) (g : AltVec n r) :
    projAlt n r (wedgeU n r g) = 0 := by
  apply (vecDot_self_eq_zero_iff _).mp
  rw [vecDot_projAlt_left, vecDot_comm, ← vecDot_iotaU_eq_wedgeU, iotaU_projAlt hn]
  simp [vecDot]

/-- `projRevAlt n r sgn (wedgeU n r g) = 0`. -/
lemma projRevAlt_wedgeU {n r : ℕ} (hn : 1 ≤ n) (sgn : ℝ) (g : AltVec n r) :
    projRevAlt n r sgn (wedgeU n r g) = 0 := by
  have h1 : revAlt n (r + 1) (wedgeU n r g) = wedgeU n r (revAlt n r g) := by
    unfold revAlt; exact (wedgeU_rhoAlt_comm (revPerm n) g).symm
  change projAlt n r ((1 / 2 : ℝ) • (wedgeU n r g + sgn • revAlt n (r + 1) (wedgeU n r g))) = 0
  rw [h1, map_smul, map_add, map_smul, projAlt_wedgeU hn, projAlt_wedgeU hn]
  simp

/-- Non-dependent basis insertion: `stdBasis (insert x D)` if `x ∉ D`, else `0`. -/
noncomputable def insertAlt {n r : ℕ} (D : AltIdx n r) (x : Fin n) : AltVec n (r + 1) :=
  if hx : x ∉ D.1 then
    stdBasis ⟨insert x D.1, by rw [Finset.card_insert_of_notMem hx, D.2]⟩
  else 0

lemma insertAlt_of_notMem {n r : ℕ} (D : AltIdx n r) {x : Fin n} (hx : x ∉ D.1) :
    insertAlt D x = stdBasis ⟨insert x D.1, by rw [Finset.card_insert_of_notMem hx, D.2]⟩ :=
  dite_eq_left hx

lemma insertAlt_of_mem {n r : ℕ} (D : AltIdx n r) {x : Fin n} (hx : x ∈ D.1) :
    insertAlt D x = 0 :=
  dite_eq_right (not_not.mpr hx)

/-- Action of `wedgeU n r` on a standard basis vector `stdBasis D`, cleanly written via `insertAlt`. -/
lemma wedgeU_stdBasis {n r : ℕ} (D : AltIdx n r) :
    wedgeU n r (stdBasis D) = ∑ x : Fin n, insertSign D.1 x • insertAlt D x := by
  funext S
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ x : Fin n, if hx : x ∈ S.1 then
      insertSign (S.1.erase x) x * stdBasis D ⟨S.1.erase x, by rw [Finset.card_erase_of_mem hx, S.2]; omega⟩
    else 0) =
    ∑ x : Fin n, insertSign D.1 x * insertAlt D x S
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hxS : x ∈ S.1
  · rw [dite_eq_left hxS]
    by_cases hxD : x ∈ D.1
    · rw [insertAlt_of_mem D hxD]
      have hne : (⟨S.1.erase x, by rw [Finset.card_erase_of_mem hxS, S.2]; omega⟩ : AltIdx n r) ≠ D := by
        intro h
        have hv : S.1.erase x = D.1 := congrArg Subtype.val h
        rw [← hv] at hxD
        exact Finset.notMem_erase x S.1 hxD
      rw [stdBasis_apply_ne hne, Pi.zero_apply, mul_zero, mul_zero]
    · rw [insertAlt_of_notMem D hxD]
      by_cases hEq : S.1.erase x = D.1
      · have hidx1 : (⟨S.1.erase x, by rw [Finset.card_erase_of_mem hxS, S.2]; omega⟩ : AltIdx n r) = D :=
          Subtype.ext hEq
        have hSeq : insert x D.1 = S.1 := by rw [← hEq, Finset.insert_erase hxS]
        have hidx2 : (⟨insert x D.1, by rw [Finset.card_insert_of_notMem hxD, D.2]⟩ : AltIdx n (r + 1)) = S :=
          Subtype.ext hSeq
        rw [hidx1, hidx2, hEq, stdBasis_apply_self, stdBasis_apply_self]
      · have hne1 : (⟨S.1.erase x, by rw [Finset.card_erase_of_mem hxS, S.2]; omega⟩ : AltIdx n r) ≠ D :=
          fun h => hEq (congrArg Subtype.val h)
        have hne2 : S ≠ (⟨insert x D.1, by rw [Finset.card_insert_of_notMem hxD, D.2]⟩ : AltIdx n (r + 1)) := by
          intro h; apply hEq
          have hv : S.1 = insert x D.1 := congrArg Subtype.val h
          rw [hv, Finset.erase_insert hxD]
        rw [stdBasis_apply_ne hne1, stdBasis_apply_ne hne2, mul_zero, mul_zero]
  · rw [dite_eq_right hxS]
    by_cases hxD : x ∈ D.1
    · rw [insertAlt_of_mem D hxD, Pi.zero_apply, mul_zero]
    · rw [insertAlt_of_notMem D hxD]
      have hne : S ≠ (⟨insert x D.1, by rw [Finset.card_insert_of_notMem hxD, D.2]⟩ : AltIdx n (r + 1)) := by
        intro h; exact hxS (congrArg Subtype.val h ▸ Finset.mem_insert_self _ _)
      rw [stdBasis_apply_ne hne, mul_zero]

/-- Swapping two singleton tokens in `LabeledWord L hsum`. -/
def labeledWordSwapSingletons {n : ℕ} {L : List ℕ} {hsum : L.sum = n}
    (s₁ s₂ : Fin n) (h1 : L[(blockOf L hsum s₁).val] = 1) (h2 : L[(blockOf L hsum s₂).val] = 1)
    (u : LabeledWord L hsum) : LabeledWord L hsum :=
  ⟨u.1 * Equiv.swap s₁ s₂, by
    intro x y hblk hxy
    have hx_ne : x ≠ s₁ ∧ x ≠ s₂ := by
      constructor <;> intro hx <;> subst hx
      · have hmem1 : x ∈ refBlock L hsum (blockOf L hsum x) := by simp [refBlock]
        have hmem2 : y ∈ refBlock L hsum (blockOf L hsum x) := by simp [refBlock, hblk]
        have hc := card_refBlock L hsum (blockOf L hsum x); rw [h1] at hc
        exact ne_of_lt hxy (Finset.card_le_one.mp (le_of_eq hc) x hmem1 y hmem2)
      · have hmem1 : x ∈ refBlock L hsum (blockOf L hsum x) := by simp [refBlock]
        have hmem2 : y ∈ refBlock L hsum (blockOf L hsum x) := by simp [refBlock, hblk]
        have hc := card_refBlock L hsum (blockOf L hsum x); rw [h2] at hc
        exact ne_of_lt hxy (Finset.card_le_one.mp (le_of_eq hc) x hmem1 y hmem2)
    have hy_ne : y ≠ s₁ ∧ y ≠ s₂ := by
      constructor <;> intro hy <;> subst hy
      · have hmem1 : x ∈ refBlock L hsum (blockOf L hsum y) := by simp [refBlock, hblk]
        have hmem2 : y ∈ refBlock L hsum (blockOf L hsum y) := by simp [refBlock]
        have hc := card_refBlock L hsum (blockOf L hsum y); rw [h1] at hc
        exact ne_of_lt hxy (Finset.card_le_one.mp (le_of_eq hc) x hmem1 y hmem2)
      · have hmem1 : x ∈ refBlock L hsum (blockOf L hsum y) := by simp [refBlock, hblk]
        have hmem2 : y ∈ refBlock L hsum (blockOf L hsum y) := by simp [refBlock]
        have hc := card_refBlock L hsum (blockOf L hsum y); rw [h2] at hc
        exact ne_of_lt hxy (Finset.card_le_one.mp (le_of_eq hc) x hmem1 y hmem2)
    change u.1 (Equiv.swap s₁ s₂ x) < u.1 (Equiv.swap s₁ s₂ y)
    rw [Equiv.swap_apply_of_ne_of_ne hx_ne.1 hx_ne.2, Equiv.swap_apply_of_ne_of_ne hy_ne.1 hy_ne.2]
    exact u.2 x y hblk hxy⟩

lemma labeledWordSwapSingletons_involutive {n : ℕ} {L : List ℕ} {hsum : L.sum = n}
    (s₁ s₂ : Fin n) (h1 : L[(blockOf L hsum s₁).val] = 1) (h2 : L[(blockOf L hsum s₂).val] = 1)
    (u : LabeledWord L hsum) :
    labeledWordSwapSingletons s₁ s₂ h1 h2 (labeledWordSwapSingletons s₁ s₂ h1 h2 u) = u := by
  apply Subtype.ext
  change u.1 * Equiv.swap s₁ s₂ * Equiv.swap s₁ s₂ = u.1
  rw [mul_assoc, Equiv.swap_mul_self, mul_one]

lemma K_elem_mul_swap_singletons {n : ℕ} (L : List ℕ) (hsum : L.sum = n)
    (s₁ s₂ : Fin n) (h1 : L[(blockOf L hsum s₁).val] = 1) (h2 : L[(blockOf L hsum s₂).val] = 1) :
    K_elem ℝ L hsum * MonoidAlgebra.single (Equiv.swap s₁ s₂) (1 : ℝ) = K_elem ℝ L hsum := by
  unfold K_elem
  rw [Finset.sum_mul]
  let e : LabeledWord L hsum ≃ LabeledWord L hsum :=
    ⟨labeledWordSwapSingletons s₁ s₂ h1 h2, labeledWordSwapSingletons s₁ s₂ h1 h2,
      labeledWordSwapSingletons_involutive s₁ s₂ h1 h2, labeledWordSwapSingletons_involutive s₁ s₂ h1 h2⟩
  refine Fintype.sum_equiv e _ _ fun u => ?_
  rw [MonoidAlgebra.single_mul_single, mul_one]
  rfl

/-- If `A` contains two distinct singleton tokens `s₁ < s₂`, then `K_elem e_A = 0` on `Λʳ ℝⁿ`. -/
lemma evalRep_rhoAlt_K_two_singletons_zero {n r : ℕ} (L : List ℕ) (hsum : L.sum = n)
    (A : AltIdx n r) (s₁ s₂ : Fin n) (hs12 : s₁ < s₂) (hA1 : s₁ ∈ A.1) (hA2 : s₂ ∈ A.1)
    (h1 : L[(blockOf L hsum s₁).val] = 1) (h2 : L[(blockOf L hsum s₂).val] = 1) :
    evalRep (rhoAlt n r) (K_elem ℝ L hsum) (stdBasis A) = 0 := by
  have hswap_fix : mapAltIdx (Equiv.swap s₁ s₂) A = A := by
    apply Subtype.ext; ext x
    simp only [mapAltIdx, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      by_cases hy1 : y = s₁
      · subst hy1; rwa [Equiv.swap_apply_left]
      · by_cases hy2 : y = s₂
        · subst hy2; rwa [Equiv.swap_apply_right]
        · rwa [Equiv.swap_apply_of_ne_of_ne hy1 hy2]
    · intro hx
      refine ⟨Equiv.swap s₁ s₂ x, ?_, Equiv.swap_apply_self s₁ s₂ x⟩
      by_cases hx1 : x = s₁
      · subst hx1; rwa [Equiv.swap_apply_left]
      · by_cases hx2 : x = s₂
        · subst hx2; rwa [Equiv.swap_apply_right]
        · rwa [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
  have hswap_sign : permSetSign (Equiv.swap s₁ s₂) A.1 = -1 := by
    let M := A.1.filter (fun z => s₁ < z ∧ z < s₂)
    let P_inv := ((A.1 ×ˢ A.1).filter (fun p => p.1 < p.2)).filter
      (fun p => Equiv.swap s₁ s₂ p.2 < Equiv.swap s₁ s₂ p.1)
    have hP_eq : P_inv =
        insert (s₁, s₂) (M.image (fun z => (s₁, z)) ∪ M.image (fun z => (z, s₂))) := by
      ext ⟨x, y⟩
      simp only [P_inv, M, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
        Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨hxA, hyA⟩, hxy⟩, hinv⟩
        by_cases hx1 : x = s₁
        · subst hx1; rw [Equiv.swap_apply_left] at hinv
          by_cases hy2 : y = s₂
          · subst hy2; left; exact ⟨rfl, rfl⟩
          · rw [Equiv.swap_apply_of_ne_of_ne (ne_of_gt hxy) hy2] at hinv
            right; left; exact ⟨y, ⟨hyA, hxy, hinv⟩, rfl, rfl⟩
        · by_cases hx2 : x = s₂
          · subst hx2; rw [Equiv.swap_apply_right] at hinv
            have hy1 : y ≠ s₁ := ne_of_gt (lt_trans hs12 hxy)
            rw [Equiv.swap_apply_of_ne_of_ne hy1 (ne_of_gt hxy)] at hinv
            exact absurd hinv (not_lt.mpr (le_of_lt (lt_trans hs12 hxy)))
          · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2] at hinv
            by_cases hy1 : y = s₁
            · subst hy1; rw [Equiv.swap_apply_left] at hinv
              exact absurd hinv (not_lt.mpr (le_of_lt (lt_trans hxy hs12)))
            · by_cases hy2 : y = s₂
              · subst hy2; rw [Equiv.swap_apply_right] at hinv
                right; right; exact ⟨x, ⟨hxA, hinv, hxy⟩, rfl, rfl⟩
              · rw [Equiv.swap_apply_of_ne_of_ne hy1 hy2] at hinv
                exact absurd hinv (not_lt.mpr (le_of_lt hxy))
      · rintro (⟨rfl, rfl⟩ | ⟨z, ⟨hzA, hz1, hz2⟩, rfl, rfl⟩ | ⟨z, ⟨hzA, hz1, hz2⟩, rfl, rfl⟩)
        · exact ⟨⟨⟨hA1, hA2⟩, hs12⟩, by rw [Equiv.swap_apply_left, Equiv.swap_apply_right]; exact hs12⟩
        · exact ⟨⟨⟨hA1, hzA⟩, hz1⟩, by rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_gt hz1) (ne_of_lt hz2)]; exact hz2⟩
        · exact ⟨⟨⟨hzA, hA2⟩, hz2⟩, by rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (ne_of_gt hz1) (ne_of_lt hz2)]; exact hz1⟩
    have hcard : P_inv.card = 2 * M.card + 1 := by
      have hd : Disjoint (M.image (fun z => (s₁, z))) (M.image (fun z => (z, s₂))) := by
        refine Finset.disjoint_left.mpr fun p h1p h2p => ?_
        rcases Finset.mem_image.mp h1p with ⟨z1, hz1, rfl⟩
        rcases Finset.mem_image.mp h2p with ⟨z2, _, heq⟩
        exact ne_of_lt (Finset.mem_filter.mp hz1).2.2 (Prod.mk.inj heq).2.symm
      have hnot : (s₁, s₂) ∉ M.image (fun z => (s₁, z)) ∪ M.image (fun z => (z, s₂)) := fun hm => by
        rcases Finset.mem_union.mp hm with hm1 | hm2
        · rcases Finset.mem_image.mp hm1 with ⟨z, hz, heq⟩
          exact ne_of_lt (Finset.mem_filter.mp hz).2.2 (Prod.mk.inj heq).2
        · rcases Finset.mem_image.mp hm2 with ⟨z, hz, heq⟩
          exact ne_of_gt (Finset.mem_filter.mp hz).2.1 (Prod.mk.inj heq).1
      have hc1 : (M.image (fun z => (s₁, z))).card = M.card :=
        Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
      have hc2 : (M.image (fun z => (z, s₂))).card = M.card :=
        Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1
      rw [hP_eq, Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hd, hc1, hc2]
      omega
    unfold permSetSign
    rw [← Finset.prod_filter_mul_prod_filter_not ((A.1 ×ˢ A.1).filter (fun p => p.1 < p.2))
      (fun p => Equiv.swap s₁ s₂ p.2 < Equiv.swap s₁ s₂ p.1)]
    have hL : (∏ x ∈ P_inv, if Equiv.swap s₁ s₂ x.2 < Equiv.swap s₁ s₂ x.1 then (-1 : ℝ) else 1) =
        (-1 : ℝ) ^ P_inv.card := by
      rw [Finset.prod_congr rfl fun x hx => ite_eq_left (Finset.mem_filter.mp hx).2, Finset.prod_const]
    have hR : (∏ x ∈ ((A.1 ×ˢ A.1).filter (fun p => p.1 < p.2)).filter
        (fun p => ¬ Equiv.swap s₁ s₂ p.2 < Equiv.swap s₁ s₂ p.1),
        if Equiv.swap s₁ s₂ x.2 < Equiv.swap s₁ s₂ x.1 then (-1 : ℝ) else 1) = 1 :=
      Finset.prod_eq_one fun x hx => ite_eq_right (Finset.mem_filter.mp hx).2
    change (∏ x ∈ P_inv, _) * _ = -1
    rw [hL, hR, mul_one, hcard, pow_add, pow_mul]; norm_num
  have hrho : rhoAlt n r (Equiv.swap s₁ s₂) (stdBasis A) = -(stdBasis A) := by
    funext S
    change permSetSign (Equiv.swap s₁ s₂)⁻¹ S.1 * stdBasis A (mapAltIdx (Equiv.swap s₁ s₂)⁻¹ S) = -stdBasis A S
    rw [Equiv.swap_inv]
    by_cases hSA : S = A
    · subst hSA; rw [hswap_fix, hswap_sign, stdBasis_apply_self]; ring
    · have hne : mapAltIdx (Equiv.swap s₁ s₂) S ≠ A := by
        intro heq; apply hSA
        have := congrArg (mapAltIdx (Equiv.swap s₁ s₂)) heq
        rw [hswap_fix, ← mapAltIdx_mul, Equiv.swap_mul_self, mapAltIdx_one] at this
        exact this
      rw [stdBasis_apply_ne hne, stdBasis_apply_ne hSA, mul_zero, neg_zero]
  have hK := congrArg (fun x => evalRep (rhoAlt n r) x (stdBasis A))
    (K_elem_mul_swap_singletons L hsum s₁ s₂ h1 h2)
  rw [evalRep_mul, mul_apply_eq_comp, evalRep_single, one_smul, hrho, map_neg] at hK
  funext S
  have hS := congrFun hK S
  simp only [Pi.neg_apply, Pi.zero_apply] at hS ⊢
  linarith

/-- If `D` lies strictly below two singleton tokens `s₁, s₂`, then `K_elem (insertAlt D s₁) = K_elem (insertAlt D s₂)`. -/
lemma evalRep_rhoAlt_K_one_singleton_eq {n r : ℕ} (L : List ℕ) (hsum : L.sum = n)
    (D : AltIdx n r) (s₁ s₂ : Fin n) (hD1 : ∀ d ∈ D.1, d < s₁) (hD2 : ∀ d ∈ D.1, d < s₂)
    (h1 : L[(blockOf L hsum s₁).val] = 1) (h2 : L[(blockOf L hsum s₂).val] = 1) :
    evalRep (rhoAlt n (r + 1)) (K_elem ℝ L hsum) (insertAlt D s₁) =
    evalRep (rhoAlt n (r + 1)) (K_elem ℝ L hsum) (insertAlt D s₂) := by
  have hn1 : s₁ ∉ D.1 := fun hm => lt_irrefl _ (hD1 s₁ hm)
  have hn2 : s₂ ∉ D.1 := fun hm => lt_irrefl _ (hD2 s₂ hm)
  rw [insertAlt_of_notMem D hn1, insertAlt_of_notMem D hn2]
  let A₁ : AltIdx n (r + 1) := ⟨insert s₁ D.1, by rw [Finset.card_insert_of_notMem hn1, D.2]⟩
  let A₂ : AltIdx n (r + 1) := ⟨insert s₂ D.1, by rw [Finset.card_insert_of_notMem hn2, D.2]⟩
  by_cases hs : s₁ = s₂
  · subst hs; rfl
  have hmap : mapAltIdx (Equiv.swap s₁ s₂) A₁ = A₂ := by
    apply Subtype.ext; ext x
    simp only [mapAltIdx, A₁, A₂, Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_insert]
    constructor
    · rintro ⟨y, rfl | hyD, rfl⟩
      · left; exact Equiv.swap_apply_left _ _
      · right; rw [Equiv.swap_apply_of_ne_of_ne (ne_of_lt (hD1 y hyD)) (ne_of_lt (hD2 y hyD))]; exact hyD
    · rintro (rfl | hxD)
      · exact ⟨s₁, Or.inl rfl, Equiv.swap_apply_left _ _⟩
      · exact ⟨x, Or.inr hxD, Equiv.swap_apply_of_ne_of_ne (ne_of_lt (hD1 x hxD)) (ne_of_lt (hD2 x hxD))⟩
  have hsign : permSetSign (Equiv.swap s₁ s₂) A₁.1 = 1 := by
    unfold permSetSign
    refine Finset.prod_eq_one fun p hp => ?_
    rcases Finset.mem_filter.mp hp with ⟨hprod, hlt⟩
    rcases Finset.mem_product.mp hprod with ⟨hp1, hp2⟩
    rcases Finset.mem_insert.mp hp1 with hp1eq | h1D
    · rcases Finset.mem_insert.mp hp2 with hp2eq | h2D
      · exact absurd (hp1eq ▸ hp2eq ▸ hlt) (lt_irrefl _)
      · exact absurd (hp1eq ▸ hlt) (lt_asymm (hD1 p.2 h2D))
    · have hp1' : Equiv.swap s₁ s₂ p.1 = p.1 :=
        Equiv.swap_apply_of_ne_of_ne (ne_of_lt (hD1 p.1 h1D)) (ne_of_lt (hD2 p.1 h1D))
      rcases Finset.mem_insert.mp hp2 with hp2eq | h2D
      · rw [hp1', hp2eq, Equiv.swap_apply_left, ite_eq_right (not_lt.mpr (le_of_lt (hD2 p.1 h1D)))]
      · have hp2' : Equiv.swap s₁ s₂ p.2 = p.2 :=
          Equiv.swap_apply_of_ne_of_ne (ne_of_lt (hD1 p.2 h2D)) (ne_of_lt (hD2 p.2 h2D))
        rw [hp1', hp2', ite_eq_right (not_lt.mpr (le_of_lt hlt))]
  have hrho : rhoAlt n (r + 1) (Equiv.swap s₁ s₂) (stdBasis A₁) = stdBasis A₂ := by
    funext S
    change permSetSign (Equiv.swap s₁ s₂)⁻¹ S.1 * stdBasis A₁ (mapAltIdx (Equiv.swap s₁ s₂)⁻¹ S) = stdBasis A₂ S
    rw [Equiv.swap_inv]
    by_cases hSA : S = A₂
    · subst hSA
      have hback : mapAltIdx (Equiv.swap s₁ s₂) A₂ = A₁ := by
        rw [← hmap, ← mapAltIdx_mul, Equiv.swap_mul_self, mapAltIdx_one]
      have hsign2 : permSetSign (Equiv.swap s₁ s₂) A₂.1 = 1 := by
        have := permSetSign_inv (Equiv.swap s₁ s₂) A₁.1
        rw [Equiv.swap_inv] at this
        have hEq : A₁.1.map (Equiv.swap s₁ s₂).toEmbedding = A₂.1 := congrArg Subtype.val hmap
        rw [hEq, hsign] at this; exact this
      rw [hback, hsign2, stdBasis_apply_self, stdBasis_apply_self, one_mul]
    · have hne : mapAltIdx (Equiv.swap s₁ s₂) S ≠ A₁ := by
        intro heq; apply hSA
        have := congrArg (mapAltIdx (Equiv.swap s₁ s₂)) heq
        rw [hmap, ← mapAltIdx_mul, Equiv.swap_mul_self, mapAltIdx_one] at this
        exact this
      rw [stdBasis_apply_ne hne, stdBasis_apply_ne hSA, mul_zero]
  have hK := congrArg (fun x => evalRep (rhoAlt n (r + 1)) x (stdBasis A₁))
    (K_elem_mul_swap_singletons L hsum s₁ s₂ h1 h2)
  rw [evalRep_mul, mul_apply_eq_comp, evalRep_single, one_smul, hrho] at hK
  exact hK.symm

/-- **Master Singleton Elimination Identity on `Λ^{r+1} V₀`**:
Suppose all tokens `< c` are core tokens and all `m = n - c > 0` tokens `≥ c` are singleton blocks.
Then for any `Q = projRevAlt n r sgn` and `u, w : AltVec n (r + 1)`, the full sum of squared
projected placement columns splits into core columns plus `(1 / m)` times the sum over core
`r`-subsets `D` of the squared boundary combination `∑_{x < c, x ∉ D} insertSign D x • Q(K (insertAlt D x))`. -/
theorem singleton_elim_gram {n r c : ℕ} (L : List ℕ) (hsum : L.sum = n) (hc : c < n)
    (hsing : ∀ x : Fin n, c ≤ x.val → L[(blockOf L hsum x).val] = 1)
    (sgn : ℝ) (u w : AltVec n (r + 1)) :
    let K := evalRep (rhoAlt n (r + 1)) (K_elem ℝ L hsum)
    let Q := projRevAlt n r sgn
    (∑ A : AltIdx n (r + 1), vecDot (Q (K (stdBasis A))) u * vecDot (Q (K (stdBasis A))) w) =
      (∑ A ∈ Finset.univ.filter (fun A : AltIdx n (r + 1) => ∀ x ∈ A.1, x.val < c),
        vecDot (Q (K (stdBasis A))) u * vecDot (Q (K (stdBasis A))) w) +
      ((1 : ℝ) / ((n - c : ℕ) : ℝ)) *
        ∑ D ∈ Finset.univ.filter (fun D : AltIdx n r => ∀ x ∈ D.1, x.val < c),
          (∑ x ∈ (Finset.univ.filter (fun x : Fin n => x.val < c)) \ D.1,
            insertSign D.1 x * vecDot (Q (K (insertAlt D x))) u) *
          (∑ x ∈ (Finset.univ.filter (fun x : Fin n => x.val < c)) \ D.1,
            insertSign D.1 x * vecDot (Q (K (insertAlt D x))) w) := by
  intro K Q
  have hn : 1 ≤ n := by omega
  let Core : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => x.val < c)
  let Sing : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => c ≤ x.val)
  have hSing_card : Sing.card = n - c := by
    have hbij : Sing.card = (Finset.Ico c n).card := by
      refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
      · intro x hx; exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hx).2, x.isLt⟩
      · intro _ _ _ _ h; exact Fin.ext h
      · intro k hk; have h := Finset.mem_Ico.mp hk
        exact ⟨⟨k, h.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
  let S0 := Finset.univ.filter (fun A : AltIdx n (r + 1) => (A.1 ∩ Sing).card = 0)
  let S1 := Finset.univ.filter (fun A : AltIdx n (r + 1) => (A.1 ∩ Sing).card = 1)
  let S2 := Finset.univ.filter (fun A : AltIdx n (r + 1) => 2 ≤ (A.1 ∩ Sing).card)
  have hS0_eq : S0 = Finset.univ.filter (fun A : AltIdx n (r + 1) => ∀ x ∈ A.1, x.val < c) := by
    ext A
    simp only [S0, Sing, Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem, Finset.mem_inter]
    constructor
    · intro h x hx; by_contra hge; exact h x ⟨hx, by omega⟩
    · intro h x ⟨hx, hge⟩; have := h x hx; omega
  have hpart : (∑ A : AltIdx n (r + 1), vecDot (Q (K (stdBasis A))) u * vecDot (Q (K (stdBasis A))) w) =
      (∑ A ∈ S0, vecDot (Q (K (stdBasis A))) u * vecDot (Q (K (stdBasis A))) w) +
      (∑ A ∈ S1, vecDot (Q (K (stdBasis A))) u * vecDot (Q (K (stdBasis A))) w) +
      (∑ A ∈ S2, vecDot (Q (K (stdBasis A))) u * vecDot (Q (K (stdBasis A))) w) := by
    have hunion : (Finset.univ : Finset (AltIdx n (r + 1))) = S0 ∪ S1 ∪ S2 := by
      ext A; simp only [S0, S1, S2, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]; omega
    have hd01 : Disjoint S0 S1 := Finset.disjoint_left.mpr fun A h0 h1 => by
      simp only [S0, S1, Finset.mem_filter] at h0 h1; omega
    have hd012 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_left.mpr fun A h01 h2 => by
      simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter] at h01 h2; omega
    rw [← Finset.sum_union hd01, ← Finset.sum_union hd012, ← hunion]
  have hS2_zero : (∑ A ∈ S2, vecDot (Q (K (stdBasis A))) u * vecDot (Q (K (stdBasis A))) w) = 0 := by
    refine Finset.sum_eq_zero fun A hA => ?_
    have hge2 : 1 < (A.1 ∩ Sing).card := by have := (Finset.mem_filter.mp hA).2; omega
    rcases Finset.one_lt_card.mp hge2 with ⟨x, hx, y, hy, hxy⟩
    rcases Finset.mem_inter.mp hx with ⟨hxA, hxS⟩
    rcases Finset.mem_inter.mp hy with ⟨hyA, hyS⟩
    have hx1 := hsing x (Finset.mem_filter.mp hxS).2
    have hy1 := hsing y (Finset.mem_filter.mp hyS).2
    have hKz : K (stdBasis A) = 0 := by
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact evalRep_rhoAlt_K_two_singletons_zero L hsum A x y hlt hxA hyA hx1 hy1
      · exact evalRep_rhoAlt_K_two_singletons_zero L hsum A y x hgt hyA hxA hy1 hx1
    rw [hKz, map_zero, vecDot_zero_left, zero_mul]
  rw [hpart, hS2_zero, add_zero, ← hS0_eq]
  congr 1
  let CoreD := Finset.univ.filter (fun D : AltIdx n r => ∀ x ∈ D.1, x.val < c)
  have hS1_sum : (∑ A ∈ S1, vecDot (Q (K (stdBasis A))) u * vecDot (Q (K (stdBasis A))) w) =
      ∑ D ∈ CoreD, ∑ s ∈ Sing,
        vecDot (Q (K (insertAlt D s))) u * vecDot (Q (K (insertAlt D s))) w := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij'
      (fun A hA =>
        let s := (A.1 ∩ Sing).min' (Finset.card_pos.mp (by have := (Finset.mem_filter.mp hA).2; omega))
        (⟨A.1.erase s, by
          have hsA : s ∈ A.1 := (Finset.mem_inter.mp (Finset.min'_mem _ _)).1
          rw [Finset.card_erase_of_mem hsA, A.2]; omega⟩, s))
      (fun p hp =>
        ⟨insert p.2 p.1.1, by
          have hnot : p.2 ∉ p.1.1 := fun hm => by
            have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2 p.2 hm
            have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
            omega
          rw [Finset.card_insert_of_notMem hnot, p.1.2]⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro A hA
      have hcard1 : (A.1 ∩ Sing).card = 1 := (Finset.mem_filter.mp hA).2
      let s := (A.1 ∩ Sing).min' (Finset.card_pos.mp (by omega))
      have hs_mem : s ∈ A.1 ∩ Sing := Finset.min'_mem _ _
      have hsing_eq : A.1 ∩ Sing = {s} := by
        rcases Finset.card_eq_one.mp hcard1 with ⟨t, ht⟩
        have hst : s = t := Finset.mem_singleton.mp (ht ▸ hs_mem)
        rw [ht, hst]
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩,
        (Finset.mem_inter.mp hs_mem).2⟩
      rcases Finset.mem_erase.mp hx with ⟨hxs, hxA⟩
      by_contra hge
      have hx_in : x ∈ A.1 ∩ Sing := Finset.mem_inter.mpr ⟨hxA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
      rw [hsing_eq, Finset.mem_singleton] at hx_in
      exact hxs hx_in
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hD, hs⟩
      have hDc := (Finset.mem_filter.mp hD).2
      have hsc := (Finset.mem_filter.mp hs).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hinter : insert p.2 p.1.1 ∩ Sing = {p.2} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Sing, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨rfl | hxD, hge⟩
          · rfl
          · have := hDc x hxD; omega
        · rintro rfl; exact ⟨Or.inl rfl, hsc⟩
      rw [hinter, Finset.card_singleton]
    · intro A hA
      apply Subtype.ext
      have hsA : (A.1 ∩ Sing).min' (Finset.card_pos.mp (by have := (Finset.mem_filter.mp hA).2; omega)) ∈ A.1 :=
        (Finset.mem_inter.mp (Finset.min'_mem _ _)).1
      exact Finset.insert_erase hsA
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hD, hs⟩
      have hDc := (Finset.mem_filter.mp hD).2
      have hsc := (Finset.mem_filter.mp hs).2
      have hinter : insert p.2 p.1.1 ∩ Sing = {p.2} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Sing, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨rfl | hxD, hge⟩
          · rfl
          · have := hDc x hxD; omega
        · rintro rfl; exact ⟨Or.inl rfl, hsc⟩
      have hmin : (insert p.2 p.1.1 ∩ Sing).min' (by rw [hinter]; simp) = p.2 := by
        have hm := Finset.min'_mem (insert p.2 p.1.1 ∩ Sing) (by rw [hinter]; simp)
        exact Finset.mem_singleton.mp ((Finset.ext_iff.mp hinter _).mp hm)
      have hnot : p.2 ∉ p.1.1 := fun hm => by have := hDc p.2 hm; omega
      apply Prod.ext
      · apply Subtype.ext; dsimp only; rw [hmin, Finset.erase_insert hnot]
      · exact hmin
    · intro A hA
      let s := (A.1 ∩ Sing).min' (Finset.card_pos.mp (by have := (Finset.mem_filter.mp hA).2; omega))
      have hsA : s ∈ A.1 := (Finset.mem_inter.mp (Finset.min'_mem _ _)).1
      let D' : AltIdx n r := ⟨A.1.erase s, by rw [Finset.card_erase_of_mem hsA, A.2]; omega⟩
      have hnot : s ∉ D'.1 := Finset.notMem_erase s A.1
      have hEq : (⟨insert s D'.1, by rw [Finset.card_insert_of_notMem hnot, D'.2]⟩ : AltIdx n (r + 1)) = A :=
        Subtype.ext (Finset.insert_erase hsA)
      change vecDot (Q (K (stdBasis A))) u * vecDot (Q (K (stdBasis A))) w =
        vecDot (Q (K (insertAlt D' s))) u * vecDot (Q (K (insertAlt D' s))) w
      rw [insertAlt_of_notMem D' hnot, hEq]
  rw [hS1_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun D hD => ?_
  have hDc := (Finset.mem_filter.mp hD).2
  let s0 : Fin n := ⟨c, hc⟩
  have hsame : ∀ s ∈ Sing, K (insertAlt D s) = K (insertAlt D s0) := by
    intro s hs
    have hsc : c ≤ s.val := (Finset.mem_filter.mp hs).2
    exact evalRep_rhoAlt_K_one_singleton_eq L hsum D s s0
      (fun d hd => Fin.lt_def.mpr (lt_of_lt_of_le (hDc d hd) hsc))
      (fun d hd => Fin.lt_def.mpr (hDc d hd))
      (hsing s hsc)
      (hsing s0 le_rfl)
  have hzero : Q (K (wedgeU n r (stdBasis D))) = 0 := by
    have hcomm : K (wedgeU n r (stdBasis D)) = wedgeU n r (evalRep (rhoAlt n r) (K_elem ℝ L hsum) (stdBasis D)) := by
      dsimp only [K, evalRep]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
      refine Finset.sum_congr rfl fun σ _ => by rw [wedgeU_rhoAlt_comm]
    rw [hcomm, projRevAlt_wedgeU hn]
  rw [wedgeU_stdBasis, map_sum, map_sum] at hzero
  have hsplit : ∀ z : AltVec n (r + 1),
      (∑ x ∈ Core \ D.1, insertSign D.1 x * vecDot (Q (K (insertAlt D x))) z) =
      -((n - c : ℕ) : ℝ) * ((-1 : ℝ) ^ r * vecDot (Q (K (insertAlt D s0))) z) := by
    intro z
    have hdot0 : vecDot (∑ x : Fin n, insertSign D.1 x • Q (K (insertAlt D x))) z = 0 := by
      have h1 : (∑ x : Fin n, insertSign D.1 x • Q (K (insertAlt D x))) = 0 := by
        simpa [map_smul] using hzero
      rw [h1, vecDot_zero_left]
    rw [vecDot_sum_left] at hdot0
    simp only [vecDot_smul_left] at hdot0
    have hun : (Finset.univ : Finset (Fin n)) = (Core \ D.1) ∪ (Core ∩ D.1) ∪ Sing := by
      ext x; simp only [Core, Sing, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_inter, Finset.mem_filter, true_and, true_iff]
      by_cases hxc : x.val < c
      · by_cases hxD : x ∈ D.1
        · left; right; exact ⟨hxc, hxD⟩
        · left; left; exact ⟨hxc, hxD⟩
      · right; omega
    have hd1 : Disjoint (Core \ D.1) (Core ∩ D.1) :=
      Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
    have hd2 : Disjoint ((Core \ D.1) ∪ (Core ∩ D.1)) Sing :=
      Finset.disjoint_left.mpr fun x h1 h2 => by
        have hx1 : x ∈ Core := by
          rcases Finset.mem_union.mp h1 with ha | hb
          · exact (Finset.mem_sdiff.mp ha).1
          · exact (Finset.mem_inter.mp hb).1
        have hlt := (Finset.mem_filter.mp hx1).2
        have hge := (Finset.mem_filter.mp h2).2
        omega
    rw [hun, Finset.sum_union hd2, Finset.sum_union hd1] at hdot0
    have hD_zero : (∑ x ∈ Core ∩ D.1, insertSign D.1 x * vecDot (Q (K (insertAlt D x))) z) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [insertAlt_of_mem D (Finset.mem_inter.mp hx).2, map_zero, map_zero, vecDot_zero_left, mul_zero]
    have hsing_val : (∑ s ∈ Sing, insertSign D.1 s * vecDot (Q (K (insertAlt D s))) z) =
        ((n - c : ℕ) : ℝ) * ((-1 : ℝ) ^ r * vecDot (Q (K (insertAlt D s0))) z) := by
      have hterm : ∀ s ∈ Sing,
          insertSign D.1 s * vecDot (Q (K (insertAlt D s))) z =
          (-1 : ℝ) ^ r * vecDot (Q (K (insertAlt D s0))) z := by
        intro s hs
        rw [hsame s hs]
        have hsign_s : insertSign D.1 s = (-1 : ℝ) ^ r := by
          unfold insertSign
          have hflt : D.1.filter (fun y => y < s) = D.1 :=
            Finset.filter_true_of_mem fun d hd =>
              Fin.lt_def.mpr (lt_of_lt_of_le (hDc d hd) (Finset.mem_filter.mp hs).2)
          rw [hflt, D.2]
        rw [hsign_s]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hSing_card, nsmul_eq_mul]
    rw [hD_zero, add_zero, hsing_val] at hdot0
    linarith
  have hLHS : (∑ s ∈ Sing, vecDot (Q (K (insertAlt D s))) u * vecDot (Q (K (insertAlt D s))) w) =
      ((n - c : ℕ) : ℝ) * (vecDot (Q (K (insertAlt D s0))) u * vecDot (Q (K (insertAlt D s0))) w) := by
    rw [Finset.sum_congr rfl fun s hs => by rw [hsame s hs], Finset.sum_const, hSing_card, nsmul_eq_mul]
  rw [hLHS, hsplit u, hsplit w]
  have hm_ne : ((n - c : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - c ≠ 0 by omega)
  have hsq : ((-1 : ℝ) ^ r) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  field_simp [hm_ne]
  rw [hsq, mul_one]

/-! ## Section 4: Concrete Gap-Monomial Inner Products (`r = 1, 2, 3`) and Binomial Casts -/

lemma choose_natCast_eq (n k : ℕ) :
    (n.choose k : ℝ) = (n.descFactorial k : ℝ) / (k.factorial : ℝ) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n k
  have hfac : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp [hfac]
  exact_mod_cast (mul_comm (n.choose k) k.factorial).trans h.symm

lemma choose_cast_2 {n : ℕ} (hn : 2 ≤ n) :
    (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rw [choose_natCast_eq, Nat.descFactorial_succ, Nat.descFactorial_one]
  have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  push_cast; rw [h1]; ring

lemma choose_cast_3 {n : ℕ} (hn : 3 ≤ n) :
    (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
  rw [choose_natCast_eq, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
  have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have h2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
  push_cast; rw [h1, h2]; ring

lemma choose_cast_4 {n : ℕ} (hn : 4 ≤ n) :
    (n.choose 4 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) / 24 := by
  rw [choose_natCast_eq, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
  have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have h2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
  have h3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; simp
  push_cast; rw [h1, h2, h3]; ring

lemma choose_cast_5 {n : ℕ} (hn : 5 ≤ n) :
    (n.choose 5 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) / 120 := by
  rw [choose_natCast_eq, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_succ, Nat.descFactorial_one]
  have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have h2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
  have h3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; simp
  have h4 : ((n - 4 : ℕ) : ℝ) = (n : ℝ) - 4 := by rw [Nat.cast_sub (by omega)]; simp
  push_cast; rw [h1, h2, h3, h4]; ring

lemma choose_cast_6 {n : ℕ} (hn : 5 ≤ n) :
    (n.choose 6 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) * ((n : ℝ) - 5) / 720 := by
  by_cases h6 : 6 ≤ n
  · rw [choose_natCast_eq, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
    have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have h2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
    have h3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; simp
    have h4 : ((n - 4 : ℕ) : ℝ) = (n : ℝ) - 4 := by rw [Nat.cast_sub (by omega)]; simp
    have h5 : ((n - 5 : ℕ) : ℝ) = (n : ℝ) - 5 := by rw [Nat.cast_sub (by omega)]; simp
    push_cast; rw [h1, h2, h3, h4, h5]; ring
  · have hn5 : n = 5 := by omega
    subst hn5; norm_num [Nat.choose]

lemma choose_cast_7 {n : ℕ} (hn : 5 ≤ n) :
    (n.choose 7 : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) * ((n : ℝ) - 5) * ((n : ℝ) - 6) / 5040 := by
  by_cases h7 : 7 ≤ n
  · rw [choose_natCast_eq, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
    have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have h2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
    have h3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; simp
    have h4 : ((n - 4 : ℕ) : ℝ) = (n : ℝ) - 4 := by rw [Nat.cast_sub (by omega)]; simp
    have h5 : ((n - 5 : ℕ) : ℝ) = (n : ℝ) - 5 := by rw [Nat.cast_sub (by omega)]; simp
    have h6 : ((n - 6 : ℕ) : ℝ) = (n : ℝ) - 6 := by rw [Nat.cast_sub (by omega)]; simp
    push_cast; rw [h1, h2, h3, h4, h5, h6]; ring
  · interval_cases n <;> norm_num [Nat.choose]

lemma choose_cast_8 {n : ℕ} (hn : 5 ≤ n) :
    (n.choose 8 : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) *
        ((n : ℝ) - 5) * ((n : ℝ) - 6) * ((n : ℝ) - 7) / 40320 := by
  by_cases h8 : 8 ≤ n
  · rw [choose_natCast_eq, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
    have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have h2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
    have h3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; simp
    have h4 : ((n - 4 : ℕ) : ℝ) = (n : ℝ) - 4 := by rw [Nat.cast_sub (by omega)]; simp
    have h5 : ((n - 5 : ℕ) : ℝ) = (n : ℝ) - 5 := by rw [Nat.cast_sub (by omega)]; simp
    have h6 : ((n - 6 : ℕ) : ℝ) = (n : ℝ) - 6 := by rw [Nat.cast_sub (by omega)]; simp
    have h7 : ((n - 7 : ℕ) : ℝ) = (n : ℝ) - 7 := by rw [Nat.cast_sub (by omega)]; simp
    push_cast; rw [h1, h2, h3, h4, h5, h6, h7]; ring
  · interval_cases n <;> norm_num [Nat.choose]

lemma choose_cast_9 {n : ℕ} (hn : 5 ≤ n) :
    (n.choose 9 : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) *
        ((n : ℝ) - 5) * ((n : ℝ) - 6) * ((n : ℝ) - 7) * ((n : ℝ) - 8) / 362880 := by
  by_cases h9 : 9 ≤ n
  · rw [choose_natCast_eq, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_succ, Nat.descFactorial_one]
    have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have h2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
    have h3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; simp
    have h4 : ((n - 4 : ℕ) : ℝ) = (n : ℝ) - 4 := by rw [Nat.cast_sub (by omega)]; simp
    have h5 : ((n - 5 : ℕ) : ℝ) = (n : ℝ) - 5 := by rw [Nat.cast_sub (by omega)]; simp
    have h6 : ((n - 6 : ℕ) : ℝ) = (n : ℝ) - 6 := by rw [Nat.cast_sub (by omega)]; simp
    have h7 : ((n - 7 : ℕ) : ℝ) = (n : ℝ) - 7 := by rw [Nat.cast_sub (by omega)]; simp
    have h8 : ((n - 8 : ℕ) : ℝ) = (n : ℝ) - 8 := by rw [Nat.cast_sub (by omega)]; simp
    push_cast; rw [h1, h2, h3, h4, h5, h6, h7, h8]; ring
  · interval_cases n <;> norm_num [Nat.choose]

lemma nat_choose_two_real (x : ℕ) : (x.choose 2 : ℝ) = (x : ℝ) * ((x : ℝ) - 1) / 2 := by
  have h : 2 * x.choose 2 = x * (x - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self x).two_dvd]
  cases x with
  | zero => simp
  | succ m =>
      have h' : (2 : ℝ) * ((m + 1).choose 2 : ℝ) = ((m + 1 : ℕ) : ℝ) * (m : ℝ) := by exact_mod_cast h
      push_cast at h' ⊢; linarith

lemma nat_choose_three_real (x : ℕ) :
    (x.choose 3 : ℝ) = (x : ℝ) * ((x : ℝ) - 1) * ((x : ℝ) - 2) / 6 := by
  by_cases hx : 3 ≤ x
  · exact choose_cast_3 hx
  · interval_cases x <;> norm_num [Nat.choose]

lemma nat_choose_four_real (x : ℕ) :
    (x.choose 4 : ℝ) = (x : ℝ) * ((x : ℝ) - 1) * ((x : ℝ) - 2) * ((x : ℝ) - 3) / 24 := by
  by_cases hx : 4 ≤ x
  · exact choose_cast_4 hx
  · interval_cases x <;> norm_num [Nat.choose]

/-- Helper: `gapMonom` on `AltIdx n 1` (2 gaps `(a0, a1)`). -/
noncomputable def gM2 (n a0 a1 : ℕ) : AltVec n 1 :=
  gapMonom ![a0, a1]

/-- Helper: `gapMonom` on `AltIdx n 2` (3 gaps `(a0, a1, a2)`). -/
noncomputable def gM3 (n a0 a1 a2 : ℕ) : AltVec n 2 :=
  gapMonom ![a0, a1, a2]

/-- Helper: `gapMonom` on `AltIdx n 3` (4 gaps `(a0, a1, a2, a3)`). -/
noncomputable def gM4 (n a0 a1 a2 a3 : ℕ) : AltVec n 3 :=
  gapMonom ![a0, a1, a2, a3]

lemma gM2_apply {n : ℕ} (a0 a1 : ℕ) (S : AltIdx n 1) :
    gM2 n a0 a1 S = ((gapVec S 0).choose a0 : ℝ) * ((gapVec S 1).choose a1 : ℝ) := by
  change (∏ i : Fin 2, ((gapVec S i).choose (![a0, a1] i) : ℝ)) = _
  rw [Fin.prod_univ_two]; rfl

lemma gM3_apply {n : ℕ} (a0 a1 a2 : ℕ) (S : AltIdx n 2) :
    gM3 n a0 a1 a2 S = ((gapVec S 0).choose a0 : ℝ) * ((gapVec S 1).choose a1 : ℝ) *
      ((gapVec S 2).choose a2 : ℝ) := by
  change (∏ i : Fin 3, ((gapVec S i).choose (![a0, a1, a2] i) : ℝ)) = _
  rw [Fin.prod_univ_three]; rfl

lemma gM4_apply {n : ℕ} (a0 a1 a2 a3 : ℕ) (S : AltIdx n 3) :
    gM4 n a0 a1 a2 a3 S = ((gapVec S 0).choose a0 : ℝ) * ((gapVec S 1).choose a1 : ℝ) *
      ((gapVec S 2).choose a2 : ℝ) * ((gapVec S 3).choose a3 : ℝ) := by
  change (∏ i : Fin 4, ((gapVec S i).choose (![a0, a1, a2, a3] i) : ℝ)) = _
  rw [Fin.prod_univ_four]; rfl

lemma vecDot_gM2 {n : ℕ} (hn : 1 ≤ n) (a0 a1 b0 b1 : ℕ) :
    vecDot (gM2 n a0 a1) (gM2 n b0 b1) =
      ∑ t0 ∈ Finset.range (min a0 b0 + 1), ∑ t1 ∈ Finset.range (min a1 b1 + 1),
        (((a0 + b0 - t0).choose a0 * a0.choose t0 *
          ((a1 + b1 - t1).choose a1 * a1.choose t1) : ℕ) : ℝ) *
        (n.choose (1 + (a0 + b0 - t0) + (a1 + b1 - t1)) : ℝ) := by
  have h1 : ∀ S : AltIdx n 1, gM2 n a0 a1 S * gM2 n b0 b1 S =
      ∑ t0 ∈ Finset.range (min a0 b0 + 1), ∑ t1 ∈ Finset.range (min a1 b1 + 1),
        (((a0 + b0 - t0).choose a0 * a0.choose t0 *
          ((a1 + b1 - t1).choose a1 * a1.choose t1) : ℕ) : ℝ) *
        gM2 n (a0 + b0 - t0) (a1 + b1 - t1) S := by
    intro S
    simp only [gM2_apply]
    have hm0 : ((gapVec S 0).choose a0 : ℝ) * ((gapVec S 0).choose b0 : ℝ) =
        ∑ t0 ∈ Finset.range (min a0 b0 + 1),
          (((a0 + b0 - t0).choose a0 * a0.choose t0 : ℕ) : ℝ) * ((gapVec S 0).choose (a0 + b0 - t0) : ℝ) := by
      exact_mod_cast choose_mul_choose_eq_sum (gapVec S 0) a0 b0
    have hm1 : ((gapVec S 1).choose a1 : ℝ) * ((gapVec S 1).choose b1 : ℝ) =
        ∑ t1 ∈ Finset.range (min a1 b1 + 1),
          (((a1 + b1 - t1).choose a1 * a1.choose t1 : ℕ) : ℝ) * ((gapVec S 1).choose (a1 + b1 - t1) : ℝ) := by
      exact_mod_cast choose_mul_choose_eq_sum (gapVec S 1) a1 b1
    calc (((gapVec S 0).choose a0 : ℝ) * ((gapVec S 1).choose a1 : ℝ)) *
          (((gapVec S 0).choose b0 : ℝ) * ((gapVec S 1).choose b1 : ℝ))
        = (((gapVec S 0).choose a0 : ℝ) * ((gapVec S 0).choose b0 : ℝ)) *
          (((gapVec S 1).choose a1 : ℝ) * ((gapVec S 1).choose b1 : ℝ)) := by ring
      _ = _ := by
          rw [hm0, hm1, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t0 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t1 _ => by push_cast; ring
  unfold vecDot
  rw [Finset.sum_congr rfl fun S _ => h1 S, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t0 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t1 _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  have hs := sum_gapMonom hn ![a0 + b0 - t0, a1 + b1 - t1]
  change (∑ S : AltIdx n 1, gapMonom ![a0 + b0 - t0, a1 + b1 - t1] S) = _
  rw [hs]; congr 2
  have hsum2 : (∑ i : Fin 2, ![a0 + b0 - t0, a1 + b1 - t1] i) = (a0 + b0 - t0) + (a1 + b1 - t1) := by
    rw [Fin.sum_univ_two]; rfl
  change 1 + (∑ i : Fin 2, ![a0 + b0 - t0, a1 + b1 - t1] i) = _
  rw [hsum2]; omega

lemma vecDot_gM3 {n : ℕ} (hn : 2 ≤ n) (a0 a1 a2 b0 b1 b2 : ℕ) :
    vecDot (gM3 n a0 a1 a2) (gM3 n b0 b1 b2) =
      ∑ t0 ∈ Finset.range (min a0 b0 + 1), ∑ t1 ∈ Finset.range (min a1 b1 + 1),
        ∑ t2 ∈ Finset.range (min a2 b2 + 1),
        (((a0 + b0 - t0).choose a0 * a0.choose t0 *
          ((a1 + b1 - t1).choose a1 * a1.choose t1) *
          ((a2 + b2 - t2).choose a2 * a2.choose t2) : ℕ) : ℝ) *
        (n.choose (2 + (a0 + b0 - t0) + (a1 + b1 - t1) + (a2 + b2 - t2)) : ℝ) := by
  have h1 : ∀ S : AltIdx n 2, gM3 n a0 a1 a2 S * gM3 n b0 b1 b2 S =
      ∑ t0 ∈ Finset.range (min a0 b0 + 1), ∑ t1 ∈ Finset.range (min a1 b1 + 1),
        ∑ t2 ∈ Finset.range (min a2 b2 + 1),
        (((a0 + b0 - t0).choose a0 * a0.choose t0 *
          ((a1 + b1 - t1).choose a1 * a1.choose t1) *
          ((a2 + b2 - t2).choose a2 * a2.choose t2) : ℕ) : ℝ) *
        gM3 n (a0 + b0 - t0) (a1 + b1 - t1) (a2 + b2 - t2) S := by
    intro S
    simp only [gM3_apply]
    have hm0 : ((gapVec S 0).choose a0 : ℝ) * ((gapVec S 0).choose b0 : ℝ) =
        ∑ t0 ∈ Finset.range (min a0 b0 + 1),
          (((a0 + b0 - t0).choose a0 * a0.choose t0 : ℕ) : ℝ) * ((gapVec S 0).choose (a0 + b0 - t0) : ℝ) := by
      exact_mod_cast choose_mul_choose_eq_sum (gapVec S 0) a0 b0
    have hm1 : ((gapVec S 1).choose a1 : ℝ) * ((gapVec S 1).choose b1 : ℝ) =
        ∑ t1 ∈ Finset.range (min a1 b1 + 1),
          (((a1 + b1 - t1).choose a1 * a1.choose t1 : ℕ) : ℝ) * ((gapVec S 1).choose (a1 + b1 - t1) : ℝ) := by
      exact_mod_cast choose_mul_choose_eq_sum (gapVec S 1) a1 b1
    have hm2 : ((gapVec S 2).choose a2 : ℝ) * ((gapVec S 2).choose b2 : ℝ) =
        ∑ t2 ∈ Finset.range (min a2 b2 + 1),
          (((a2 + b2 - t2).choose a2 * a2.choose t2 : ℕ) : ℝ) * ((gapVec S 2).choose (a2 + b2 - t2) : ℝ) := by
      exact_mod_cast choose_mul_choose_eq_sum (gapVec S 2) a2 b2
    calc (((gapVec S 0).choose a0 : ℝ) * ((gapVec S 1).choose a1 : ℝ) * ((gapVec S 2).choose a2 : ℝ)) *
          (((gapVec S 0).choose b0 : ℝ) * ((gapVec S 1).choose b1 : ℝ) * ((gapVec S 2).choose b2 : ℝ))
        = (((gapVec S 0).choose a0 : ℝ) * ((gapVec S 0).choose b0 : ℝ)) *
          ((((gapVec S 1).choose a1 : ℝ) * ((gapVec S 1).choose b1 : ℝ)) *
           (((gapVec S 2).choose a2 : ℝ) * ((gapVec S 2).choose b2 : ℝ))) := by ring
      _ = _ := by
          rw [hm0, hm1, hm2, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t0 _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t1 _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t2 _ => by push_cast; ring
  unfold vecDot
  rw [Finset.sum_congr rfl fun S _ => h1 S, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t0 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t1 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t2 _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  have hs := sum_gapMonom hn ![a0 + b0 - t0, a1 + b1 - t1, a2 + b2 - t2]
  change (∑ S : AltIdx n 2, gapMonom ![a0 + b0 - t0, a1 + b1 - t1, a2 + b2 - t2] S) = _
  rw [hs]; congr 2
  have hsum3 : (∑ i : Fin 3, ![a0 + b0 - t0, a1 + b1 - t1, a2 + b2 - t2] i) =
      (a0 + b0 - t0) + (a1 + b1 - t1) + (a2 + b2 - t2) := by
    rw [Fin.sum_univ_three]; rfl
  change 2 + (∑ i : Fin 3, ![a0 + b0 - t0, a1 + b1 - t1, a2 + b2 - t2] i) = _
  rw [hsum3]; omega

lemma vecDot_gM4 {n : ℕ} (hn : 3 ≤ n) (a0 a1 a2 a3 b0 b1 b2 b3 : ℕ) :
    vecDot (gM4 n a0 a1 a2 a3) (gM4 n b0 b1 b2 b3) =
      ∑ t0 ∈ Finset.range (min a0 b0 + 1), ∑ t1 ∈ Finset.range (min a1 b1 + 1),
        ∑ t2 ∈ Finset.range (min a2 b2 + 1), ∑ t3 ∈ Finset.range (min a3 b3 + 1),
        (((a0 + b0 - t0).choose a0 * a0.choose t0 *
          ((a1 + b1 - t1).choose a1 * a1.choose t1) *
          ((a2 + b2 - t2).choose a2 * a2.choose t2) *
          ((a3 + b3 - t3).choose a3 * a3.choose t3) : ℕ) : ℝ) *
        (n.choose (3 + (a0 + b0 - t0) + (a1 + b1 - t1) + (a2 + b2 - t2) + (a3 + b3 - t3)) : ℝ) := by
  have h1 : ∀ S : AltIdx n 3, gM4 n a0 a1 a2 a3 S * gM4 n b0 b1 b2 b3 S =
      ∑ t0 ∈ Finset.range (min a0 b0 + 1), ∑ t1 ∈ Finset.range (min a1 b1 + 1),
        ∑ t2 ∈ Finset.range (min a2 b2 + 1), ∑ t3 ∈ Finset.range (min a3 b3 + 1),
        (((a0 + b0 - t0).choose a0 * a0.choose t0 *
          ((a1 + b1 - t1).choose a1 * a1.choose t1) *
          ((a2 + b2 - t2).choose a2 * a2.choose t2) *
          ((a3 + b3 - t3).choose a3 * a3.choose t3) : ℕ) : ℝ) *
        gM4 n (a0 + b0 - t0) (a1 + b1 - t1) (a2 + b2 - t2) (a3 + b3 - t3) S := by
    intro S
    simp only [gM4_apply]
    have hm0 : ((gapVec S 0).choose a0 : ℝ) * ((gapVec S 0).choose b0 : ℝ) =
        ∑ t0 ∈ Finset.range (min a0 b0 + 1),
          (((a0 + b0 - t0).choose a0 * a0.choose t0 : ℕ) : ℝ) * ((gapVec S 0).choose (a0 + b0 - t0) : ℝ) := by
      exact_mod_cast choose_mul_choose_eq_sum (gapVec S 0) a0 b0
    have hm1 : ((gapVec S 1).choose a1 : ℝ) * ((gapVec S 1).choose b1 : ℝ) =
        ∑ t1 ∈ Finset.range (min a1 b1 + 1),
          (((a1 + b1 - t1).choose a1 * a1.choose t1 : ℕ) : ℝ) * ((gapVec S 1).choose (a1 + b1 - t1) : ℝ) := by
      exact_mod_cast choose_mul_choose_eq_sum (gapVec S 1) a1 b1
    have hm2 : ((gapVec S 2).choose a2 : ℝ) * ((gapVec S 2).choose b2 : ℝ) =
        ∑ t2 ∈ Finset.range (min a2 b2 + 1),
          (((a2 + b2 - t2).choose a2 * a2.choose t2 : ℕ) : ℝ) * ((gapVec S 2).choose (a2 + b2 - t2) : ℝ) := by
      exact_mod_cast choose_mul_choose_eq_sum (gapVec S 2) a2 b2
    have hm3 : ((gapVec S 3).choose a3 : ℝ) * ((gapVec S 3).choose b3 : ℝ) =
        ∑ t3 ∈ Finset.range (min a3 b3 + 1),
          (((a3 + b3 - t3).choose a3 * a3.choose t3 : ℕ) : ℝ) * ((gapVec S 3).choose (a3 + b3 - t3) : ℝ) := by
      exact_mod_cast choose_mul_choose_eq_sum (gapVec S 3) a3 b3
    calc (((gapVec S 0).choose a0 : ℝ) * ((gapVec S 1).choose a1 : ℝ) *
            ((gapVec S 2).choose a2 : ℝ) * ((gapVec S 3).choose a3 : ℝ)) *
          (((gapVec S 0).choose b0 : ℝ) * ((gapVec S 1).choose b1 : ℝ) *
            ((gapVec S 2).choose b2 : ℝ) * ((gapVec S 3).choose b3 : ℝ))
        = (((gapVec S 0).choose a0 : ℝ) * ((gapVec S 0).choose b0 : ℝ)) *
          ((((gapVec S 1).choose a1 : ℝ) * ((gapVec S 1).choose b1 : ℝ)) *
           ((((gapVec S 2).choose a2 : ℝ) * ((gapVec S 2).choose b2 : ℝ)) *
            (((gapVec S 3).choose a3 : ℝ) * ((gapVec S 3).choose b3 : ℝ)))) := by ring
      _ = _ := by
          rw [hm0, hm1, hm2, hm3, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t0 _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t1 _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t2 _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t3 _ => by push_cast; ring
  unfold vecDot
  rw [Finset.sum_congr rfl fun S _ => h1 S, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t0 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t1 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t2 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t3 _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  have hs := sum_gapMonom hn ![a0 + b0 - t0, a1 + b1 - t1, a2 + b2 - t2, a3 + b3 - t3]
  change (∑ S : AltIdx n 3, gapMonom ![a0 + b0 - t0, a1 + b1 - t1, a2 + b2 - t2, a3 + b3 - t3] S) = _
  rw [hs]; congr 2
  have hsum4 : (∑ i : Fin 4, ![a0 + b0 - t0, a1 + b1 - t1, a2 + b2 - t2, a3 + b3 - t3] i) =
      (a0 + b0 - t0) + (a1 + b1 - t1) + (a2 + b2 - t2) + (a3 + b3 - t3) := by
    rw [Fin.sum_univ_four]; rfl
  change 3 + (∑ i : Fin 4, ![a0 + b0 - t0, a1 + b1 - t1, a2 + b2 - t2, a3 + b3 - t3] i) = _
  rw [hsum4]; omega

lemma iotaU_gM3 {n : ℕ} (hn : 2 ≤ n) (a0 a1 a2 : ℕ) :
    iotaU n 1 (gM3 n a0 a1 a2) =
      gM2 n (a0 + a1 + 1) a2 - gM2 n a0 (a1 + a2 + 1) := by
  funext T
  have h := iotaU_gapMonom (n := n) (r := 1) hn ![a0, a1, a2] T
  rw [Fin.sum_univ_two] at h
  change iotaU n 1 (gM3 n a0 a1 a2) T = _
  rw [gM3, h]
  have hm0 : mergeExp (0 : Fin 2) ![a0, a1, a2] = ![a0 + a1 + 1, a2] := by
    funext i; fin_cases i <;> rfl
  have hm1 : mergeExp (1 : Fin 2) ![a0, a1, a2] = ![a0, a1 + a2 + 1] := by
    funext i; fin_cases i <;> rfl
  rw [hm0, hm1]
  simp only [gM2, Pi.sub_apply, Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul]
  ring

lemma iotaU_gM4 {n : ℕ} (hn : 3 ≤ n) (a0 a1 a2 a3 : ℕ) :
    iotaU n 2 (gM4 n a0 a1 a2 a3) =
      gM3 n (a0 + a1 + 1) a2 a3 - gM3 n a0 (a1 + a2 + 1) a3 + gM3 n a0 a1 (a2 + a3 + 1) := by
  funext T
  have h := iotaU_gapMonom (n := n) (r := 2) hn ![a0, a1, a2, a3] T
  rw [Fin.sum_univ_three] at h
  change iotaU n 2 (gM4 n a0 a1 a2 a3) T = _
  rw [gM4, h]
  have hm0 : mergeExp (0 : Fin 3) ![a0, a1, a2, a3] = ![a0 + a1 + 1, a2, a3] := by
    funext i; fin_cases i <;> rfl
  have hm1 : mergeExp (1 : Fin 3) ![a0, a1, a2, a3] = ![a0, a1 + a2 + 1, a3] := by
    funext i; fin_cases i <;> rfl
  have hm2 : mergeExp (2 : Fin 3) ![a0, a1, a2, a3] = ![a0, a1, a2 + a3 + 1] := by
    funext i; fin_cases i <;> rfl
  rw [hm0, hm1, hm2]
  simp only [gM3, Pi.add_apply, Pi.sub_apply, Fin.val_zero, pow_zero, one_mul, Fin.val_one,
    pow_one, Fin.val_two]
  ring

end RSWShuffling
