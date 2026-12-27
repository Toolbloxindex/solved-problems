module

public import SkewMergedLIS.HookRSK
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Crossing-Block Structure, Strehl's Recurrence, and Exact LIS Enumeration (Theorem 1.1)

This module proves:
1. Lemma `unique_partition_of_sum_eq_n`: for skew-merged permutations, `lis π + lds π ∈ {n, n + 1}`,
   and when `lis π + lds π = n` the monotone two-coloring is unique.
2. Lemma `crossing_block_*`: when `lis π + lds π = n + 1`, every crossing point determines a unique
   pair `(I, D)` of LIS and LDS, at least one of LIS/LDS is unique, and if there are at least two
   crossing points they form a contiguous block in consecutive positions and consecutive values.
3. Proposition `markedCount_rec` (Strehl's refined recurrence): the orientation-sensitive
   contraction-expansion bijection via `finSuccEquiv'` and `Equiv.swap` proves
   `markedCount n k = ((n - 1).choose (k - 1)) ^ 2 + markedCount (n - 1) k + markedCount (n - 1) (k - 1)`.
4. Proposition `two_coloring_identity`: exact 4-way partition of monotone two-colorings proves
   `(n.choose k) ^ 2 = skewMergedLisCount n k + ((n - 1).choose k) ^ 2 + 2 * markedCount (n - 1) k`.
5. **Theorem 1.1** (`skewMergedLisCount_formula_int`, `lisPoly_recurrence`): exact closed-form
   double sum and one-step generating-polynomial recurrence for all `n ≥ 1` and `1 ≤ k ≤ n`.
-/

@[expose] public section

namespace SkewMergedLIS

open Finset Polynomial

/-! ## 1. Lemma 2.1: Covering Split `k + d ∈ {n, n + 1}` and Uniqueness at `k + d = n` -/

lemma hasMonotonePartition_imp_sum_ge {n : ℕ} {π : Equiv.Perm (Fin n)}
    (h : HasMonotonePartition π) : n ≤ lis π + lds π := by
  rcases h with ⟨A, hA, hAc⟩
  have h1 : A.card ≤ lis π := card_le_lis hA
  have h2 : Aᶜ.card ≤ lds π := card_le_lds hAc
  have h3 : A.card + Aᶜ.card = n := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  omega

lemma skewMerged_sum_eq_n_or_succ {n : ℕ} {π : Equiv.Perm (Fin n)} (h : IsSkewMerged π) :
    lis π + lds π = n ∨ lis π + lds π = n + 1 := by
  have hge := hasMonotonePartition_imp_sum_ge ((isSkewMerged_iff_hasMonotonePartition π).mp h)
  have hle := lis_add_lds_le π
  omega

lemma hook_union_eq_univ {n : ℕ} {π : Equiv.Perm (Fin n)} {I D : Finset (Fin n)}
    (hsum : lis π + lds π = n + 1) (hI : IsLIS π I) (hD : IsLDS π D) :
    I ∪ D = Finset.univ ∧ (I ∩ D).card = 1 := by
  have h1 : (I ∪ D).card + (I ∩ D).card = I.card + D.card := Finset.card_union_add_card_inter I D
  have h2 : (I ∪ D).card ≤ n := by simpa using (I ∪ D).card_le_univ
  have h3 : (I ∩ D).card ≤ 1 := inc_inter_dec_card_le_one hI.1 hD.1
  have hcard_u : (I ∪ D).card = n := by rw [hI.2, hD.2] at h1; omega
  have hcard_i : (I ∩ D).card = 1 := by rw [hI.2, hD.2] at h1; omega
  refine ⟨Finset.eq_univ_of_card _ (by simpa using hcard_u), hcard_i⟩

lemma hook_imp_isSkewMerged {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hsum : lis π + lds π = n + 1) : IsSkewMerged π := by
  rw [isSkewMerged_iff_hasMonotonePartition]
  obtain ⟨I, hI⟩ := exists_isLIS π
  obtain ⟨D, hD⟩ := exists_isLDS π
  have hU := (hook_union_eq_univ hsum hI hD).1
  refine ⟨I, hI.1, isDecSubseq_subset hD.1 ?_⟩
  intro x hx
  have hxU : x ∈ I ∪ D := hU ▸ mem_univ x
  rcases mem_union.mp hxU with h | h
  · exact ((mem_compl.mp hx) h).elim
  · exact h

/-- **Lemma 2.1:** If `lis π + lds π = n`, then every monotone two-coloring `(A, Aᶜ)` satisfies
`A.card = lis π` and `Aᶜ.card = lds π`, and the monotone two-coloring is unique. -/
theorem unique_partition_of_sum_eq_n {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hsum : lis π + lds π = n) {A₁ A₂ : Finset (Fin n)}
    (hA₁ : IsIncSubseq π A₁) (hA₁c : IsDecSubseq π A₁ᶜ)
    (hA₂ : IsIncSubseq π A₂) (hA₂c : IsDecSubseq π A₂ᶜ) :
    A₁.card = lis π ∧ A₁ = A₂ := by
  have hcard1 : A₁.card = lis π := by
    have h1 := card_le_lis hA₁
    have h2 := card_le_lds hA₁c
    have h3 : A₁.card + A₁ᶜ.card = n := by rw [Finset.card_add_card_compl, Fintype.card_fin]
    omega
  have hcard2 : A₂.card = lis π := by
    have h1 := card_le_lis hA₂
    have h2 := card_le_lds hA₂c
    have h3 : A₂.card + A₂ᶜ.card = n := by rw [Finset.card_add_card_compl, Fintype.card_fin]
    omega
  refine ⟨hcard1, ?_⟩
  by_contra hne
  have hle12 : (A₁ ∩ A₂ᶜ).card ≤ 1 := inc_inter_dec_card_le_one hA₁ hA₂c
  have hle21 : (A₂ ∩ A₁ᶜ).card ≤ 1 := inc_inter_dec_card_le_one hA₂ hA₁c
  have hsdiff1 : A₁ \ A₂ = A₁ ∩ A₂ᶜ := by ext x; simp [mem_sdiff, mem_inter, mem_compl]
  have hsdiff2 : A₂ \ A₁ = A₂ ∩ A₁ᶜ := by ext x; simp [mem_sdiff, mem_inter, mem_compl]
  have hne1 : (A₁ ∩ A₂ᶜ).Nonempty := by
    rw [← hsdiff1, Finset.sdiff_nonempty]
    intro hsub
    exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
  have hne2 : (A₂ ∩ A₁ᶜ).Nonempty := by
    rw [← hsdiff2, Finset.sdiff_nonempty]
    intro hsub
    exact hne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hc1 : (A₁ ∩ A₂ᶜ).card = 1 := le_antisymm hle12 (Finset.card_pos.mpr hne1)
  have hc2 : (A₂ ∩ A₁ᶜ).card = 1 := le_antisymm hle21 (Finset.card_pos.mpr hne2)
  obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hc1
  obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hc2
  have hp_mem : p ∈ A₁ ∩ A₂ᶜ := hp_eq ▸ mem_singleton_self p
  have hq_mem : q ∈ A₂ ∩ A₁ᶜ := hq_eq ▸ mem_singleton_self q
  have hp1 : p ∈ A₁ := (mem_inter.mp hp_mem).1
  have hp2 : p ∉ A₂ := mem_compl.mp (mem_inter.mp hp_mem).2
  have hq2 : q ∈ A₂ := (mem_inter.mp hq_mem).1
  have hq1 : q ∉ A₁ := mem_compl.mp (mem_inter.mp hq_mem).2
  have hpq : p ≠ q := fun h => hp2 (h ▸ hq2)
  have hA1_sub : ∀ x ∈ A₁, x ≠ p → x ∈ A₂ := by
    intro x hx hxp
    by_contra hx2
    have : x ∈ A₁ ∩ A₂ᶜ := mem_inter.mpr ⟨hx, mem_compl.mpr hx2⟩
    rw [hp_eq, mem_singleton] at this
    exact hxp this
  have hA1c_sub : ∀ x ∈ A₁ᶜ, x ≠ q → x ∈ A₂ᶜ := by
    intro x hx hxq
    by_contra hx2
    have hx2' : x ∈ A₂ := by simpa [mem_compl] using hx2
    have : x ∈ A₂ ∩ A₁ᶜ := mem_inter.mpr ⟨hx2', hx⟩
    rw [hq_eq, mem_singleton] at this
    exact hxq this
  -- Compare p and q: either {p, q} is increasing (extends A₁) or decreasing (extends A₁ᶜ)
  have hor : (p < q ∧ π p < π q) ∨ (q < p ∧ π q < π p) ∨
      (p < q ∧ π q < π p) ∨ (q < p ∧ π p < π q) := by
    have hval_ne : π p ≠ π q := fun h => hpq (π.injective h)
    rcases lt_or_gt_of_ne hpq with h1 | h1 <;> rcases lt_or_gt_of_ne hval_ne with h2 | h2
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
  rcases hor with ⟨hpq_lt, hval_lt⟩ | ⟨hqp_lt, hval_lt⟩ | ⟨hpq_lt, hval_gt⟩ | ⟨hqp_lt, hval_gt⟩
  · -- {p, q} increasing: insert q into A₁ gives inc subseq of size lis π + 1
    have hinc : IsIncSubseq π (insert q A₁) := by
      intro i hi j hj hij
      rcases mem_insert.mp hi with hiq | hi1 <;> rcases mem_insert.mp hj with hjq | hj1
      · rw [hiq, hjq] at hij; exact (lt_irrefl _ hij).elim
      · rw [hiq] at hij ⊢
        by_cases hjp : j = p
        · subst hjp; exact (lt_asymm hpq_lt hij).elim
        · exact hA₂ q hq2 j (hA1_sub j hj1 hjp) hij
      · rw [hjq] at hij ⊢
        by_cases hip : i = p
        · subst hip; exact hval_lt
        · exact hA₂ i (hA1_sub i hi1 hip) q hq2 hij
      · exact hA₁ i hi1 j hj1 hij
    have hle := card_le_lis hinc
    rw [Finset.card_insert_of_notMem hq1, hcard1] at hle
    omega
  · have hinc : IsIncSubseq π (insert q A₁) := by
      intro i hi j hj hij
      rcases mem_insert.mp hi with hiq | hi1 <;> rcases mem_insert.mp hj with hjq | hj1
      · rw [hiq, hjq] at hij; exact (lt_irrefl _ hij).elim
      · rw [hiq] at hij ⊢
        by_cases hjp : j = p
        · subst hjp; exact hval_lt
        · exact hA₂ q hq2 j (hA1_sub j hj1 hjp) hij
      · rw [hjq] at hij ⊢
        by_cases hip : i = p
        · subst hip; exact (lt_asymm hqp_lt hij).elim
        · exact hA₂ i (hA1_sub i hi1 hip) q hq2 hij
      · exact hA₁ i hi1 j hj1 hij
    have hle := card_le_lis hinc
    rw [Finset.card_insert_of_notMem hq1, hcard1] at hle
    omega
  · -- {p, q} decreasing: insert p into A₁ᶜ gives dec subseq of size lds π + 1
    have hdec : IsDecSubseq π (insert p A₁ᶜ) := by
      intro i hi j hj hij
      rcases mem_insert.mp hi with hip | hi1 <;> rcases mem_insert.mp hj with hjp | hj1
      · rw [hip, hjp] at hij; exact (lt_irrefl _ hij).elim
      · rw [hip] at hij ⊢
        by_cases hjq : j = q
        · subst hjq; exact hval_gt
        · exact hA₂c p (mem_compl.mpr hp2) j (hA1c_sub j hj1 hjq) hij
      · rw [hjp] at hij ⊢
        by_cases hiq : i = q
        · subst hiq; exact (lt_asymm hpq_lt hij).elim
        · exact hA₂c i (hA1c_sub i hi1 hiq) p (mem_compl.mpr hp2) hij
      · exact hA₁c i hi1 j hj1 hij
    have hle := card_le_lds hdec
    have hp_not_c : p ∉ A₁ᶜ := by simp [hp1]
    have hcard_c : A₁ᶜ.card = lds π := by
      have h3 : A₁.card + A₁ᶜ.card = n := by rw [Finset.card_add_card_compl, Fintype.card_fin]
      omega
    rw [Finset.card_insert_of_notMem hp_not_c, hcard_c] at hle
    omega
  · have hdec : IsDecSubseq π (insert p A₁ᶜ) := by
      intro i hi j hj hij
      rcases mem_insert.mp hi with hip | hi1 <;> rcases mem_insert.mp hj with hjp | hj1
      · rw [hip, hjp] at hij; exact (lt_irrefl _ hij).elim
      · rw [hip] at hij ⊢
        by_cases hjq : j = q
        · subst hjq; exact (lt_asymm hqp_lt hij).elim
        · exact hA₂c p (mem_compl.mpr hp2) j (hA1c_sub j hj1 hjq) hij
      · rw [hjp] at hij ⊢
        by_cases hiq : i = q
        · subst hiq; exact hval_gt
        · exact hA₂c i (hA1c_sub i hi1 hiq) p (mem_compl.mpr hp2) hij
      · exact hA₁c i hi1 j hj1 hij
    have hle := card_le_lds hdec
    have hp_not_c : p ∉ A₁ᶜ := by simp [hp1]
    have hcard_c : A₁ᶜ.card = lds π := by
      have h3 : A₁.card + A₁ᶜ.card = n := by rw [Finset.card_add_card_compl, Fintype.card_fin]
      omega
    rw [Finset.card_insert_of_notMem hp_not_c, hcard_c] at hle
    omega

/-! ## 2. Lemma 2.2: Crossing Points and Contiguous Monotone Crossing Blocks -/

/-- A position `p` is a *crossing point* of `π` if it lies in the intersection of some
longest increasing subsequence and some longest decreasing subsequence of `π`. -/
def IsCrossing {n : ℕ} (π : Equiv.Perm (Fin n)) (p : Fin n) : Prop :=
  ∃ I D : Finset (Fin n), IsLIS π I ∧ IsLDS π D ∧ p ∈ I ∧ p ∈ D

instance instDecidableIsCrossing {n : ℕ} (π : Equiv.Perm (Fin n)) (p : Fin n) :
    Decidable (IsCrossing π p) := by
  unfold IsCrossing; infer_instance

/-- The set of all crossing points of `π`. -/
def crossingSet {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (IsCrossing π)

lemma crossingSet_nonempty {n : ℕ} {π : Equiv.Perm (Fin n)} (hsum : lis π + lds π = n + 1) :
    (crossingSet π).Nonempty := by
  obtain ⟨I, hI⟩ := exists_isLIS π
  obtain ⟨D, hD⟩ := exists_isLDS π
  have hcard := (hook_union_eq_univ hsum hI hD).2
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
  have hpm : p ∈ I ∩ D := hp ▸ mem_singleton_self p
  exact ⟨p, mem_filter.mpr ⟨mem_univ p, I, D, hI, hD, (mem_inter.mp hpm).1, (mem_inter.mp hpm).2⟩⟩

/-- **Lemma 2.2(i):** When `lis π + lds π = n + 1`, each crossing point `p` uniquely determines
the pair `(I, D)` of longest increasing and decreasing subsequences meeting at `p`. -/
lemma crossing_unique_pair {n : ℕ} {π : Equiv.Perm (Fin n)} (hsum : lis π + lds π = n + 1)
    {I₁ D₁ I₂ D₂ : Finset (Fin n)} {p : Fin n}
    (hI₁ : IsLIS π I₁) (hD₁ : IsLDS π D₁) (hp₁ : p ∈ I₁ ∧ p ∈ D₁)
    (hI₂ : IsLIS π I₂) (hD₂ : IsLDS π D₂) (hp₂ : p ∈ I₂ ∧ p ∈ D₂) :
    I₁ = I₂ ∧ D₁ = D₂ := by
  obtain ⟨hU12, hC12⟩ := hook_union_eq_univ hsum hI₁ hD₂
  obtain ⟨hU22, hC22⟩ := hook_union_eq_univ hsum hI₂ hD₂
  have hinter12 : I₁ ∩ D₂ = {p} := by
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hC12
    have hpm : p ∈ I₁ ∩ D₂ := mem_inter.mpr ⟨hp₁.1, hp₂.2⟩
    rw [hq, mem_singleton] at hpm
    rw [hq, hpm]
  have hinter22 : I₂ ∩ D₂ = {p} := by
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hC22
    have hpm : p ∈ I₂ ∩ D₂ := mem_inter.mpr ⟨hp₂.1, hp₂.2⟩
    rw [hq, mem_singleton] at hpm
    rw [hq, hpm]
  have hIeq : I₁ = I₂ := by
    ext x
    by_cases hxp : x = p
    · subst hxp; exact ⟨fun _ => hp₂.1, fun _ => hp₁.1⟩
    · constructor
      · intro hx1
        have hxnotD2 : x ∉ D₂ := fun hxD2 => by
          have : x ∈ I₁ ∩ D₂ := mem_inter.mpr ⟨hx1, hxD2⟩
          rw [hinter12, mem_singleton] at this; exact hxp this
        have hxU : x ∈ I₂ ∪ D₂ := hU22 ▸ mem_univ x
        rcases mem_union.mp hxU with h | h
        · exact h
        · exact (hxnotD2 h).elim
      · intro hx2
        have hxnotD2 : x ∉ D₂ := fun hxD2 => by
          have : x ∈ I₂ ∩ D₂ := mem_inter.mpr ⟨hx2, hxD2⟩
          rw [hinter22, mem_singleton] at this; exact hxp this
        have hxU : x ∈ I₁ ∪ D₂ := hU12 ▸ mem_univ x
        rcases mem_union.mp hxU with h | h
        · exact h
        · exact (hxnotD2 h).elim
  subst hIeq
  obtain ⟨hU11, hC11⟩ := hook_union_eq_univ hsum hI₁ hD₁
  have hinter11 : I₁ ∩ D₁ = {p} := by
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hC11
    have hpm : p ∈ I₁ ∩ D₁ := mem_inter.mpr ⟨hp₁.1, hp₁.2⟩
    rw [hq, mem_singleton] at hpm
    rw [hq, hpm]
  refine ⟨rfl, ?_⟩
  ext x
  by_cases hxp : x = p
  · subst hxp; exact ⟨fun _ => hp₂.2, fun _ => hp₁.2⟩
  · constructor
    · intro hx1
      have hxnotI : x ∉ I₁ := fun hxI => by
        have : x ∈ I₁ ∩ D₁ := mem_inter.mpr ⟨hxI, hx1⟩
        rw [hinter11, mem_singleton] at this; exact hxp this
      have hxU : x ∈ I₁ ∪ D₂ := hU12 ▸ mem_univ x
      rcases mem_union.mp hxU with h | h
      · exact (hxnotI h).elim
      · exact h
    · intro hx2
      have hxnotI : x ∉ I₁ := fun hxI => by
        have : x ∈ I₁ ∩ D₂ := mem_inter.mpr ⟨hxI, hx2⟩
        rw [hinter12, mem_singleton] at this; exact hxp this
      have hxU : x ∈ I₁ ∪ D₁ := hU11 ▸ mem_univ x
      rcases mem_union.mp hxU with h | h
      · exact (hxnotI h).elim
      · exact h

/-- **Lemma 2.2(ii):** When `lis π + lds π = n + 1`, either the longest increasing subsequence
is unique or the longest decreasing subsequence is unique. -/
lemma hook_unique_lis_or_lds {n : ℕ} {π : Equiv.Perm (Fin n)} (hsum : lis π + lds π = n + 1) :
    (∀ I₁ I₂, IsLIS π I₁ → IsLIS π I₂ → I₁ = I₂) ∨
    (∀ D₁ D₂, IsLDS π D₁ → IsLDS π D₂ → D₁ = D₂) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨⟨I₁, I₂, hI₁, hI₂, hIne⟩, ⟨D₁, D₂, hD₁, hD₂, hDne⟩⟩ := hnot
  obtain ⟨hU11, hC11⟩ := hook_union_eq_univ hsum hI₁ hD₁
  obtain ⟨hU21, hC21⟩ := hook_union_eq_univ hsum hI₂ hD₁
  obtain ⟨hU12, hC12⟩ := hook_union_eq_univ hsum hI₁ hD₂
  obtain ⟨_, hC22⟩ := hook_union_eq_univ hsum hI₂ hD₂
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hC11
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hC21
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hC12
  have hp_mem : p ∈ I₁ ∩ D₁ := hp ▸ mem_singleton_self p
  have hq_mem : q ∈ I₂ ∩ D₁ := hq ▸ mem_singleton_self q
  have hr_mem : r ∈ I₁ ∩ D₂ := hr ▸ mem_singleton_self r
  have hpq : p ≠ q := by
    intro heq
    have := (crossing_unique_pair hsum hI₁ hD₁ (mem_inter.mp hp_mem) hI₂ hD₁
      (heq ▸ mem_inter.mp hq_mem)).1
    exact hIne this
  have hpr : p ≠ r := by
    intro heq
    have := (crossing_unique_pair hsum hI₁ hD₁ (mem_inter.mp hp_mem) hI₁ hD₂
      (heq ▸ mem_inter.mp hr_mem)).2
    exact hDne this
  have hr_not_D1 : r ∉ D₁ := fun hrD1 => by
    have : r ∈ I₁ ∩ D₁ := mem_inter.mpr ⟨(mem_inter.mp hr_mem).1, hrD1⟩
    rw [hp, mem_singleton] at this; exact hpr this.symm
  have hr_in_I2 : r ∈ I₂ := by
    have hrU : r ∈ I₂ ∪ D₁ := hU21 ▸ mem_univ r
    rcases mem_union.mp hrU with h | h
    · exact h
    · exact (hr_not_D1 h).elim
  have hq_not_I1 : q ∉ I₁ := fun hqI1 => by
    have : q ∈ I₁ ∩ D₁ := mem_inter.mpr ⟨hqI1, (mem_inter.mp hq_mem).2⟩
    rw [hp, mem_singleton] at this; exact hpq this.symm
  have hq_in_D2 : q ∈ D₂ := by
    have hqU : q ∈ I₁ ∪ D₂ := hU12 ▸ mem_univ q
    rcases mem_union.mp hqU with h | h
    · exact (hq_not_I1 h).elim
    · exact h
  have hrq : r ≠ q := fun heq => hq_not_I1 (heq ▸ (mem_inter.mp hr_mem).1)
  have h2le : 2 ≤ (I₂ ∩ D₂).card := by
    have hsub : ({r, q} : Finset (Fin n)) ⊆ I₂ ∩ D₂ := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · exact mem_inter.mpr ⟨hr_in_I2, (mem_inter.mp hr_mem).2⟩
      · rw [mem_singleton] at hx'; subst hx'
        exact mem_inter.mpr ⟨(mem_inter.mp hq_mem).1, hq_in_D2⟩
    calc 2 = ({r, q} : Finset (Fin n)).card := (Finset.card_pair hrq).symm
      _ ≤ (I₂ ∩ D₂).card := Finset.card_le_card hsub
  omega

lemma isCrossing_revVal {n : ℕ} (π : Equiv.Perm (Fin n)) (p : Fin n) :
    IsCrossing (revVal π) p ↔ IsCrossing π p := by
  constructor
  · rintro ⟨I, D, hI, hD, hpI, hpD⟩
    refine ⟨D, I, ?_, ?_, hpD, hpI⟩
    · exact ⟨(isDecSubseq_revVal π D).mp hD.1, by simpa [lds_revVal] using hD.2⟩
    · exact ⟨(isIncSubseq_revVal π I).mp hI.1, by simpa [lis_revVal] using hI.2⟩
  · rintro ⟨I, D, hI, hD, hpI, hpD⟩
    refine ⟨D, I, ?_, ?_, hpD, hpI⟩
    · exact ⟨(isIncSubseq_revVal π D).mpr hD.1, by simpa [lis_revVal] using hD.2⟩
    · exact ⟨(isDecSubseq_revVal π I).mpr hI.1, by simpa [lds_revVal] using hI.2⟩

lemma crossingSet_revVal {n : ℕ} (π : Equiv.Perm (Fin n)) :
    crossingSet (revVal π) = crossingSet π := by
  ext p; simp [crossingSet, isCrossing_revVal]

lemma isCrossing_inv {n : ℕ} (π : Equiv.Perm (Fin n)) (p : Fin n) :
    IsCrossing π⁻¹ (π p) ↔ IsCrossing π p := by
  constructor
  · rintro ⟨I, D, hI, hD, hpI, hpD⟩
    refine ⟨I.image (π⁻¹ : Equiv.Perm (Fin n)), D.image (π⁻¹ : Equiv.Perm (Fin n)), ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · have := (isIncSubseq_inv_image π⁻¹ I).mpr hI.1; simpa using this
      · rw [Finset.card_image_of_injective _ (π⁻¹ : Equiv.Perm (Fin n)).injective, hI.2, lis_inv]
    · refine ⟨?_, ?_⟩
      · have := (isDecSubseq_inv_image π⁻¹ D).mpr hD.1; simpa using this
      · rw [Finset.card_image_of_injective _ (π⁻¹ : Equiv.Perm (Fin n)).injective, hD.2, lds_inv]
    · exact mem_image.mpr ⟨π p, hpI, by simp [Equiv.Perm.inv_def]⟩
    · exact mem_image.mpr ⟨π p, hpD, by simp [Equiv.Perm.inv_def]⟩
  · rintro ⟨I, D, hI, hD, hpI, hpD⟩
    refine ⟨I.image π, D.image π, ?_, ?_, mem_image_of_mem π hpI, mem_image_of_mem π hpD⟩
    · exact ⟨(isIncSubseq_inv_image π I).mpr hI.1,
        by rw [Finset.card_image_of_injective _ π.injective, hI.2, lis_inv]⟩
    · exact ⟨(isDecSubseq_inv_image π D).mpr hD.1,
        by rw [Finset.card_image_of_injective _ π.injective, hD.2, lds_inv]⟩

/-- **Lemma 2.2(iii), increasing-unique case:** If `lis π + lds π = n + 1` and `I` is the unique
LIS of `π`, then any two crossing points `p₁ < p₂` lie in `I` (hence `π p₁ < π p₂`), every
position `u` between `p₁` and `p₂` is also a crossing point, and every value `v` between `π p₁`
and `π p₂` is the value of a crossing point. -/
lemma crossing_interval_of_unique_lis {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hsum : lis π + lds π = n + 1)
    (huniq : ∀ I₁ I₂, IsLIS π I₁ → IsLIS π I₂ → I₁ = I₂)
    {p₁ p₂ : Fin n} (hp₁ : IsCrossing π p₁) (hp₂ : IsCrossing π p₂) (h12 : p₁ < p₂) :
    π p₁ < π p₂ ∧
    (∀ u : Fin n, p₁ ≤ u → u ≤ p₂ → IsCrossing π u) ∧
    (∀ v : Fin n, π p₁ ≤ v → v ≤ π p₂ → IsCrossing π (π⁻¹ v)) := by
  obtain ⟨I, D₁, hI, hD₁, hp₁I, hp₁D₁⟩ := hp₁
  obtain ⟨I', D₂, hI', hD₂, hp₂I', hp₂D₂⟩ := hp₂
  have hII' : I' = I := huniq I' I hI' hI
  subst I'
  have hv12 : π p₁ < π p₂ := hI.1 p₁ hp₁I p₂ hp₂I' h12
  -- Position interval proof
  have hpos_int : ∀ {π' : Equiv.Perm (Fin n)}, lis π' + lds π' = n + 1 →
      (∀ I₁ I₂, IsLIS π' I₁ → IsLIS π' I₂ → I₁ = I₂) →
      ∀ {a b : Fin n}, IsCrossing π' a → IsCrossing π' b → a < b →
      ∀ u : Fin n, a ≤ u → u ≤ b → IsCrossing π' u := by
    intro π' hsum' huniq' a b ha hb hab u hau hub
    obtain ⟨Ia, Da, hIa, hDa, haIa, haDa⟩ := ha
    obtain ⟨Ib, Db, hIb, hDb, hbIb, hbDb⟩ := hb
    have hIeq : Ib = Ia := huniq' Ib Ia hIb hIa
    subst Ib
    have hab_val : π' a < π' b := hIa.1 a haIa b hbIb hab
    -- Let D0 = Iaᶜ; both Da = insert a D0 and Db = insert b D0
    have hD0_sub_Da : Iaᶜ ⊆ Da := by
      intro w hw
      have hwU : w ∈ Ia ∪ Da := (hook_union_eq_univ hsum' hIa hDa).1 ▸ mem_univ w
      rcases mem_union.mp hwU with h | h
      · exact ((mem_compl.mp hw) h).elim
      · exact h
    have hD0_sub_Db : Iaᶜ ⊆ Db := by
      intro w hw
      have hwU : w ∈ Ia ∪ Db := (hook_union_eq_univ hsum' hIa hDb).1 ▸ mem_univ w
      rcases mem_union.mp hwU with h | h
      · exact ((mem_compl.mp hw) h).elim
      · exact h
    -- First show u ∈ Ia (no point of Iaᶜ can lie strictly between a and b)
    have hu_in_I : u ∈ Ia := by
      by_cases hua : u = a
      · exact hua ▸ haIa
      by_cases hub' : u = b
      · exact hub' ▸ hbIb
      have hau' : a < u := lt_of_le_of_ne hau (Ne.symm hua)
      have hub'' : u < b := lt_of_le_of_ne hub hub'
      by_contra hu_not
      have hu_c : u ∈ Iaᶜ := mem_compl.mpr hu_not
      have h1 : π' u < π' a := hDa.1 a haDa u (hD0_sub_Da hu_c) hau'
      have h2 : π' b < π' u := hDb.1 u (hD0_sub_Db hu_c) b hbDb hub''
      exact lt_asymm hab_val (lt_trans h2 h1)
    -- Show insert u Iaᶜ is decreasing of card lds π'
    have hdec_u : IsDecSubseq π' (insert u Iaᶜ) := by
      have hD0_dec : IsDecSubseq π' Iaᶜ := isDecSubseq_subset hDa.1 hD0_sub_Da
      have hval_lo : π' a ≤ π' u := by
        rcases eq_or_lt_of_le hau with rfl | h
        · exact le_rfl
        · exact le_of_lt (hIa.1 a haIa u hu_in_I h)
      have hval_hi : π' u ≤ π' b := by
        rcases eq_or_lt_of_le hub with rfl | h
        · exact le_rfl
        · exact le_of_lt (hIa.1 u hu_in_I b hbIb h)
      intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl | hxc <;> rcases mem_insert.mp hy with rfl | hyc
      · exact (lt_irrefl _ hxy).elim
      · -- u < y with y ∈ Iaᶜ: hence b < y (otherwise y < b gives contradiction)
        have hby : b < y := by
          by_contra hge
          have hyb : y < b := lt_of_le_of_ne (not_lt.mp hge) (fun h => (mem_compl.mp hyc) (h ▸ hbIb))
          have hay : a < y := lt_of_le_of_lt hau hxy
          have h1 : π' y < π' a := hDa.1 a haDa y (hD0_sub_Da hyc) hay
          have h2 : π' b < π' y := hDb.1 y (hD0_sub_Db hyc) b hbDb hyb
          exact lt_asymm hab_val (lt_trans h2 h1)
        exact lt_of_lt_of_le (hDa.1 a haDa y (hD0_sub_Da hyc) (lt_of_le_of_lt hau hxy)) hval_lo
      · -- x < u with x ∈ Iaᶜ: hence x < a
        have hxa : x < a := by
          by_contra hge
          have hax : a < x := lt_of_le_of_ne (not_lt.mp hge) (fun h => (mem_compl.mp hxc) (h ▸ haIa))
          have hxb : x < b := lt_of_lt_of_le hxy hub
          have h1 : π' x < π' a := hDa.1 a haDa x (hD0_sub_Da hxc) hax
          have h2 : π' b < π' x := hDb.1 x (hD0_sub_Db hxc) b hbDb hxb
          exact lt_asymm hab_val (lt_trans h2 h1)
        exact lt_of_le_of_lt hval_hi (hDb.1 x (hD0_sub_Db hxc) b hbDb (lt_of_lt_of_le hxy hub))
      · exact hD0_dec x hxc y hyc hxy
    have hu_not_c : u ∉ Iaᶜ := by simp [hu_in_I]
    have hcard_u : (insert u Iaᶜ).card = lds π' := by
      rw [Finset.card_insert_of_notMem hu_not_c]
      have htot : Ia.card + Iaᶜ.card = n := by rw [Finset.card_add_card_compl, Fintype.card_fin]
      rw [hIa.2] at htot; omega
    exact ⟨Ia, insert u Iaᶜ, hIa, ⟨hdec_u, hcard_u⟩, hu_in_I, mem_insert_self _ _⟩
  refine ⟨hv12, hpos_int hsum huniq ⟨I, D₁, hI, hD₁, hp₁I, hp₁D₁⟩
      ⟨I, D₂, hI, hD₂, hp₂I', hp₂D₂⟩ h12, ?_⟩
  -- Apply position-interval argument to π⁻¹
  have hsum_inv : lis π⁻¹ + lds π⁻¹ = n + 1 := by simp [hsum]
  have huniq_inv : ∀ I₁ I₂, IsLIS π⁻¹ I₁ → IsLIS π⁻¹ I₂ → I₁ = I₂ := by
    intro I₁ I₂ h1 h2
    have h1' : IsLIS π (I₁.image (π⁻¹ : Equiv.Perm (Fin n))) :=
      ⟨by have := (isIncSubseq_inv_image π⁻¹ I₁).mpr h1.1; simpa using this,
       by rw [Finset.card_image_of_injective _ (π⁻¹ : Equiv.Perm (Fin n)).injective, h1.2, lis_inv]⟩
    have h2' : IsLIS π (I₂.image (π⁻¹ : Equiv.Perm (Fin n))) :=
      ⟨by have := (isIncSubseq_inv_image π⁻¹ I₂).mpr h2.1; simpa using this,
       by rw [Finset.card_image_of_injective _ (π⁻¹ : Equiv.Perm (Fin n)).injective, h2.2, lis_inv]⟩
    have heq := huniq _ _ h1' h2'
    ext x
    have := Finset.ext_iff.mp heq (π⁻¹ x)
    simp only [mem_image, Equiv.apply_eq_iff_eq, exists_eq_right] at this
    exact this
  intro v hv1 hv2
  have hc_inv : IsCrossing π⁻¹ v :=
    hpos_int hsum_inv huniq_inv
      ((isCrossing_inv π p₁).mpr ⟨I, D₁, hI, hD₁, hp₁I, hp₁D₁⟩)
      ((isCrossing_inv π p₂).mpr ⟨I, D₂, hI, hD₂, hp₂I', hp₂D₂⟩)
      hv12 v hv1 hv2
  have hv_eq : π (π⁻¹ v) = v := by simp [Equiv.Perm.inv_def]
  exact (isCrossing_inv π (π⁻¹ v)).mp (hv_eq.symm ▸ hc_inv)

/-- Non-leftmost crossing point characterization: if `p` is a crossing point of `π` (with
`lis π + lds π = n + 1`) and `r < p` is another crossing point, then `p.val ≥ 1`, its immediate
left neighbor `q` (`q.val + 1 = p.val`) is ALSO a crossing point, and EITHER
`(π q).val + 1 = (π p).val` (increasing block, unique LIS) OR `(π p).val + 1 = (π q).val`
(decreasing block, unique LDS). -/
lemma nonleftmost_crossing_pred {m : ℕ} {π : Equiv.Perm (Fin (m + 2))}
    (hsum : lis π + lds π = m + 3) {p r : Fin (m + 2)}
    (hp : IsCrossing π p) (hr : IsCrossing π r) (hrp : r < p) :
    ∃ c : Fin (m + 1), c.succ = p ∧ IsCrossing π c.castSucc ∧
      (((π c.castSucc).val + 1 = (π p).val ∧ ∀ I₁ I₂, IsLIS π I₁ → IsLIS π I₂ → I₁ = I₂) ∨
       ((π p).val + 1 = (π c.castSucc).val ∧ ∀ D₁ D₂, IsLDS π D₁ → IsLDS π D₂ → D₁ = D₂)) := by
  have hp_pos : 0 < p.val := lt_of_le_of_lt (Nat.zero_le r.val) hrp
  let c : Fin (m + 1) := ⟨p.val - 1, by omega⟩
  have hc_succ : c.succ = p := by ext; simp [c]; omega
  have hrc : r ≤ c.castSucc := by
    change r.val ≤ p.val - 1; have : r.val < p.val := hrp; omega
  have hcp : c.castSucc < p := by change p.val - 1 < p.val; omega
  rcases hook_unique_lis_or_lds hsum with huniqI | huniqD
  · -- Increasing crossing block
    obtain ⟨_, hpos, _⟩ := crossing_interval_of_unique_lis hsum huniqI hr hp hrp
    have hc_cross : IsCrossing π c.castSucc := hpos c.castSucc hrc (le_of_lt hcp)
    obtain ⟨hv_lt, _, hval⟩ := crossing_interval_of_unique_lis hsum huniqI hc_cross hp hcp
    -- Show no value v lies strictly between π c.castSucc and π p
    have hv_adj : (π c.castSucc).val + 1 = (π p).val := by
      by_contra hne
      have hgap : (π c.castSucc).val + 1 < (π p).val := by
        have : (π c.castSucc).val < (π p).val := hv_lt; omega
      let v : Fin (m + 2) := ⟨(π c.castSucc).val + 1, by omega⟩
      have hv1 : π c.castSucc < v := by change (π c.castSucc).val < (π c.castSucc).val + 1; omega
      have hv2 : v < π p := hgap
      have hv_cross : IsCrossing π (π⁻¹ v) := hval v (le_of_lt hv1) (le_of_lt hv2)
      -- π⁻¹ v lies in the unique LIS I, so position order = value order
      obtain ⟨I1, _, hI1, _, h1, _⟩ := hc_cross
      obtain ⟨I2, _, hI2, _, h2, _⟩ := hp
      obtain ⟨I3, _, hI3, _, h3, _⟩ := hv_cross
      have e12 : I2 = I1 := huniqI I2 I1 hI2 hI1
      have e13 : I3 = I1 := huniqI I3 I1 hI3 hI1
      subst e12; subst e13
      have hpos1 : c.castSucc < π⁻¹ v := by
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt
        · have : v = π c.castSucc := by rw [← heq]; simp [Equiv.Perm.inv_def]
          exact ne_of_gt hv1 this
        · have hlt' := hI1.1 (π⁻¹ v) h3 c.castSucc h1 hlt
          simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hlt'
          exact lt_asymm hv1 hlt'
      have hpos2 : π⁻¹ v < p := by
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt
        · have : π p = v := by rw [heq]; simp [Equiv.Perm.inv_def]
          exact ne_of_lt hv2 this.symm
        · have hlt' := hI1.1 p h2 (π⁻¹ v) h3 hlt
          simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hlt'
          exact lt_asymm hv2 hlt'
      have h1' : p.val - 1 < (π⁻¹ v).val := hpos1
      have h2' : (π⁻¹ v).val < p.val := hpos2
      omega
    exact ⟨c, hc_succ, hc_cross, Or.inl ⟨hv_adj, huniqI⟩⟩
  · -- Decreasing crossing block: apply to revVal π
    have hsum' : lis (revVal π) + lds (revVal π) = m + 3 := by simp [lis_revVal, lds_revVal]; omega
    have huniqI' : ∀ I₁ I₂, IsLIS (revVal π) I₁ → IsLIS (revVal π) I₂ → I₁ = I₂ := by
      intro I₁ I₂ h1 h2
      exact huniqD I₁ I₂
        ⟨(isIncSubseq_revVal π I₁).mp h1.1, by simpa [lis_revVal] using h1.2⟩
        ⟨(isIncSubseq_revVal π I₂).mp h2.1, by simpa [lis_revVal] using h2.2⟩
    have hr' : IsCrossing (revVal π) r := (isCrossing_revVal π r).mpr hr
    have hp' : IsCrossing (revVal π) p := (isCrossing_revVal π p).mpr hp
    obtain ⟨_, hpos, _⟩ := crossing_interval_of_unique_lis hsum' huniqI' hr' hp' hrp
    have hc_cross' : IsCrossing (revVal π) c.castSucc := hpos c.castSucc hrc (le_of_lt hcp)
    have hc_cross : IsCrossing π c.castSucc := (isCrossing_revVal π c.castSucc).mp hc_cross'
    obtain ⟨hv_lt, _, hval⟩ := crossing_interval_of_unique_lis hsum' huniqI' hc_cross' hp' hcp
    have hv_adj' : (revVal π c.castSucc).val + 1 = (revVal π p).val := by
      by_contra hne
      have hgap : (revVal π c.castSucc).val + 1 < (revVal π p).val := by
        have : (revVal π c.castSucc).val < (revVal π p).val := hv_lt; omega
      let v : Fin (m + 2) := ⟨(revVal π c.castSucc).val + 1, by omega⟩
      have hv1 : revVal π c.castSucc < v := by
        change (revVal π c.castSucc).val < (revVal π c.castSucc).val + 1; omega
      have hv2 : v < revVal π p := hgap
      have hv_cross : IsCrossing (revVal π) ((revVal π)⁻¹ v) := hval v (le_of_lt hv1) (le_of_lt hv2)
      obtain ⟨I1, _, hI1, _, h1, _⟩ := hc_cross'
      obtain ⟨I2, _, hI2, _, h2, _⟩ := hp'
      obtain ⟨I3, _, hI3, _, h3, _⟩ := hv_cross
      have e12 : I2 = I1 := huniqI' I2 I1 hI2 hI1
      have e13 : I3 = I1 := huniqI' I3 I1 hI3 hI1
      subst e12; subst e13
      have hpos1 : c.castSucc < (revVal π)⁻¹ v := by
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt
        · have : v = revVal π c.castSucc := by rw [← heq]; simp [Equiv.Perm.inv_def]
          exact ne_of_gt hv1 this
        · have hlt' := hI1.1 ((revVal π)⁻¹ v) h3 c.castSucc h1 hlt
          simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hlt'
          exact lt_asymm hv1 hlt'
      have hpos2 : (revVal π)⁻¹ v < p := by
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt
        · have : revVal π p = v := by rw [heq]; simp [Equiv.Perm.inv_def]
          exact ne_of_lt hv2 this.symm
        · have hlt' := hI1.1 p h2 ((revVal π)⁻¹ v) h3 hlt
          simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hlt'
          exact lt_asymm hv2 hlt'
      have h1' : p.val - 1 < ((revVal π)⁻¹ v).val := hpos1
      have h2' : ((revVal π)⁻¹ v).val < p.val := hpos2
      omega
    have hv_adj : (π p).val + 1 = (π c.castSucc).val := by
      simp only [revVal_apply, Fin.val_rev] at hv_adj'
      have h1 := (π c.castSucc).isLt
      have h2 := (π p).isLt
      omega
    exact ⟨c, hc_succ, hc_cross, Or.inr ⟨hv_adj, huniqD⟩⟩

/-! ## 3. Orientation-Sensitive Contraction-Expansion Bijection and Strehl's Recurrence -/

/-- Increasing expansion of `(π', c)` inserts a new point immediately to the right and above `c`. -/
def expandInc {m : ℕ} (π' : Equiv.Perm (Fin (m + 1))) (c : Fin (m + 1)) :
    Equiv.Perm (Fin (m + 2)) :=
  ((finSuccEquiv' c.succ).trans (Equiv.optionCongr π')).trans (finSuccEquiv' (π' c).succ).symm

/-- Decreasing expansion of `(π', c)` swaps the two newly expanded adjacent values. -/
def expandDec {m : ℕ} (π' : Equiv.Perm (Fin (m + 1))) (c : Fin (m + 1)) :
    Equiv.Perm (Fin (m + 2)) :=
  (expandInc π' c).trans (Equiv.swap (π' c).castSucc (π' c).succ)

/-- Contract `π : Equiv.Perm (Fin (m + 2))` by deleting position `p` and value `π p`. -/
def contractAt {m : ℕ} (π : Equiv.Perm (Fin (m + 2))) (p : Fin (m + 2)) :
    Equiv.Perm (Fin (m + 1)) :=
  let e : Equiv.Perm (Option (Fin (m + 1))) :=
    ((finSuccEquiv' p).symm.trans π).trans (finSuccEquiv' (π p))
  have he_none : e none = none := by simp [e]
  have he_symm_none : e.symm none = none := by
    calc e.symm none = e.symm (e none) := by rw [he_none]
      _ = none := e.symm_apply_apply none
  have hsome_ne : ∀ i : Fin (m + 1), e (some i) ≠ none := fun i h =>
    Option.some_ne_none i (e.injective (h.trans he_none.symm))
  have hsymm_ne : ∀ j : Fin (m + 1), e.symm (some j) ≠ none := fun j h =>
    Option.some_ne_none j (e.symm.injective (h.trans he_symm_none.symm))
  { toFun := fun i => (e (some i)).get (Option.isSome_iff_ne_none.mpr (hsome_ne i))
    invFun := fun j => (e.symm (some j)).get (Option.isSome_iff_ne_none.mpr (hsymm_ne j))
    left_inv := fun i => by
      have h1 : some ((e (some i)).get (Option.isSome_iff_ne_none.mpr (hsome_ne i))) = e (some i) :=
        Option.some_get _
      have h2 : e.symm (some ((e (some i)).get (Option.isSome_iff_ne_none.mpr (hsome_ne i)))) = some i := by
        rw [h1, e.symm_apply_apply]
      exact Option.some.inj (by rw [Option.some_get, h2])
    right_inv := fun j => by
      have h1 : some ((e.symm (some j)).get (Option.isSome_iff_ne_none.mpr (hsymm_ne j))) = e.symm (some j) :=
        Option.some_get _
      have h2 : e (some ((e.symm (some j)).get (Option.isSome_iff_ne_none.mpr (hsymm_ne j)))) = some j := by
        rw [h1, e.apply_symm_apply]
      exact Option.some.inj (by rw [Option.some_get, h2]) }

/-- Decreasing contraction via value reversal. -/
def contractDec {m : ℕ} (π : Equiv.Perm (Fin (m + 2))) (p : Fin (m + 2)) :
    Equiv.Perm (Fin (m + 1)) :=
  revVal (contractAt (revVal π) p)

@[simp]
lemma expandInc_at_succ {m : ℕ} (π' : Equiv.Perm (Fin (m + 1))) (c : Fin (m + 1)) :
    expandInc π' c c.succ = (π' c).succ := by
  simp [expandInc]

@[simp]
lemma expandInc_succAbove {m : ℕ} (π' : Equiv.Perm (Fin (m + 1))) (c i : Fin (m + 1)) :
    expandInc π' c (c.succ.succAbove i) = (π' c).succ.succAbove (π' i) := by
  simp [expandInc]

lemma succAbove_self_eq_castSucc {m : ℕ} (c : Fin (m + 1)) :
    c.succ.succAbove c = c.castSucc := by
  rw [Fin.succAbove_of_castSucc_lt]
  exact Fin.castSucc_lt_succ

@[simp]
lemma expandInc_at_castSucc {m : ℕ} (π' : Equiv.Perm (Fin (m + 1))) (c : Fin (m + 1)) :
    expandInc π' c c.castSucc = (π' c).castSucc := by
  rw [← succAbove_self_eq_castSucc c, expandInc_succAbove, succAbove_self_eq_castSucc]

private lemma rev_succAbove_succ {m : ℕ} (v w : Fin (m + 1)) (hwv : w ≠ v) :
    Fin.rev (v.succ.succAbove w) = v.rev.succ.succAbove (Fin.rev w) := by
  ext
  rcases lt_or_gt_of_ne hwv with hwlt | hvlt
  · have h1 : w.castSucc < v.succ := by
      have : w.val < v.val := hwlt; simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
    have h2 : ¬ (Fin.rev w).castSucc < v.rev.succ := by
      have : w.val < v.val := hwlt
      have hw := w.isLt; have hv := v.isLt
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.val_rev]
      omega
    rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h2)]
    simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
    have hw := w.isLt; omega
  · have h1 : ¬ w.castSucc < v.succ := by
      have : v.val < w.val := hvlt; simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
    have h2 : (Fin.rev w).castSucc < v.rev.succ := by
      have : v.val < w.val := hvlt
      have hw := w.isLt; have hv := v.isLt
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.val_rev]
      omega
    rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h1), Fin.succAbove_of_castSucc_lt _ _ h2]
    simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
    have hw := w.isLt; omega

lemma revVal_expandDec {m : ℕ} (π' : Equiv.Perm (Fin (m + 1))) (c : Fin (m + 1)) :
    revVal (expandDec π' c) = expandInc (revVal π') c := by
  ext j
  refine Fin.succAboveCases c.succ ?_ ?_ j
  · simp only [revVal_apply, expandDec, Equiv.trans_apply, expandInc_at_succ,
      Equiv.swap_apply_right, Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
    have := (π' c).isLt; omega
  · intro i
    by_cases hic : i = c
    · subst hic
      simp only [revVal_apply, expandDec, Equiv.trans_apply, succAbove_self_eq_castSucc,
        expandInc_at_castSucc, Equiv.swap_apply_left, Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
      have := (π' i).isLt; omega
    · have hne1 : (π' c).succ.succAbove (π' i) ≠ (π' c).castSucc := by
        rw [← succAbove_self_eq_castSucc (π' c)]
        exact fun h => hic (π'.injective (Fin.succAbove_right_injective h))
      have hne2 : (π' c).succ.succAbove (π' i) ≠ (π' c).succ :=
        Fin.succAbove_ne _ _
      simp only [revVal_apply, expandDec, Equiv.trans_apply, expandInc_succAbove,
        Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      exact congrArg Fin.val (rev_succAbove_succ (π' c) (π' i) (fun h => hic (π'.injective h)))

lemma contractAt_expandInc {m : ℕ} (π' : Equiv.Perm (Fin (m + 1))) (c : Fin (m + 1)) :
    contractAt (expandInc π' c) c.succ = π' := by
  ext i
  have h1 : (finSuccEquiv' (expandInc π' c c.succ)) (expandInc π' c (c.succ.succAbove i)) = some (π' i) := by
    simp [expandInc]
  unfold contractAt
  dsimp only [Equiv.coe_fn_mk]
  have h2 : (((finSuccEquiv' c.succ).symm.trans (expandInc π' c)).trans
      (finSuccEquiv' (expandInc π' c c.succ))) (some i) = some (π' i) := by
    simp [expandInc]
  exact congrArg Fin.val (Option.some.inj (by rw [Option.some_get, h2]))

lemma contractDec_expandDec {m : ℕ} (π' : Equiv.Perm (Fin (m + 1))) (c : Fin (m + 1)) :
    contractDec (expandDec π' c) c.succ = π' := by
  unfold contractDec
  rw [revVal_expandDec, contractAt_expandInc, revVal_revVal]

lemma contractAt_succAbove {m : ℕ} (π : Equiv.Perm (Fin (m + 2))) (p : Fin (m + 2))
    (i : Fin (m + 1)) :
    (π p).succAbove (contractAt π p i) = π (p.succAbove i) := by
  have hget : some (contractAt π p i) = finSuccEquiv' (π p) (π (p.succAbove i)) := by
    unfold contractAt
    dsimp only [Equiv.coe_fn_mk]
    rw [Option.some_get]
    simp [finSuccEquiv']
  have h2 := congrArg (finSuccEquiv' (π p)).symm hget
  rw [Equiv.symm_apply_apply] at h2
  simpa [finSuccEquiv'] using h2

lemma expandInc_contractAt {m : ℕ} {π : Equiv.Perm (Fin (m + 2))} {c : Fin (m + 1)}
    (hadj : (π c.castSucc).val + 1 = (π c.succ).val) :
    expandInc (contractAt π c.succ) c = π := by
  have hvc : (contractAt π c.succ c).succ = π c.succ := by
    have h1 := contractAt_succAbove π c.succ c
    rw [succAbove_self_eq_castSucc c] at h1
    -- (π c.succ).succAbove (contractAt π c.succ c) = π c.castSucc, and (π c.castSucc).val + 1 = (π c.succ).val
    set w := contractAt π c.succ c
    have hlt : w.castSucc < π c.succ := by
      by_contra hge
      rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hge)] at h1
      have h1v : w.val + 1 = (π c.castSucc).val := congrArg Fin.val h1
      have h2v : (π c.succ).val ≤ w.val := not_lt.mp hge
      omega
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt] at h1
    ext
    have h1v : w.val = (π c.castSucc).val := congrArg Fin.val h1
    simp [Fin.val_succ, h1v, hadj]
  ext j
  refine Fin.succAboveCases c.succ ?_ ?_ j
  · rw [expandInc_at_succ, hvc]
  · intro i
    rw [expandInc_succAbove, hvc, contractAt_succAbove]

lemma expandDec_contractDec {m : ℕ} {π : Equiv.Perm (Fin (m + 2))} {c : Fin (m + 1)}
    (hadj : (π c.succ).val + 1 = (π c.castSucc).val) :
    expandDec (contractDec π c.succ) c = π := by
  have hadj' : (revVal π c.castSucc).val + 1 = (revVal π c.succ).val := by
    simp only [revVal_apply, Fin.val_rev]
    have h1 := (π c.castSucc).isLt; have h2 := (π c.succ).isLt; omega
  have h1 := expandInc_contractAt (π := revVal π) hadj'
  rw [← revVal_revVal (expandDec _ _), revVal_expandDec]
  unfold contractDec
  rw [revVal_revVal, h1, revVal_revVal]

/-- Order-relation preservation for `expandInc`: `c.succ.succAbove` strictly preserves order
with respect to BOTH `c.castSucc` and `c.succ`, and identically on values. -/
private lemma succAbove_succ_lt_iff {m : ℕ} (c i : Fin (m + 1)) :
    (c.succ.succAbove i < c.succ ↔ i ≤ c) ∧
    (c.succ < c.succ.succAbove i ↔ c < i) ∧
    (c.succ.succAbove i < c.castSucc ↔ i < c) ∧
    (c.castSucc < c.succ.succAbove i ↔ c < i) := by
  have h1 : c.succ.succAbove c = c.castSucc := succAbove_self_eq_castSucc c
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      by_contra hgt
      have hci : c < i := lt_of_not_ge hgt
      have hle : ¬ i.castSucc < c.succ := by
        have : c.val < i.val := hci; change ¬ (i.val < c.val + 1); omega
      rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hle)] at h
      have : i.val + 1 < c.val + 1 := h; have : c.val < i.val := hci; omega
    · intro h
      have hlt : i.castSucc < c.succ := by
        have : i.val ≤ c.val := h; change i.val < c.val + 1; omega
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
      exact hlt
  · constructor
    · intro h
      by_contra hle
      have hic : i ≤ c := not_lt.mp hle
      have hlt : i.castSucc < c.succ := by
        have : i.val ≤ c.val := hic; change i.val < c.val + 1; omega
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt] at h
      exact lt_asymm hlt h
    · intro h
      have hle : ¬ i.castSucc < c.succ := by
        have : c.val < i.val := h; change ¬ (i.val < c.val + 1); omega
      rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hle)]
      exact Fin.succ_lt_succ_iff.mpr h
  · rw [← h1]
    exact Fin.strictMono_succAbove c.succ |>.lt_iff_lt
  · rw [← h1]
    exact Fin.strictMono_succAbove c.succ |>.lt_iff_lt

/-- **Increasing Expansion Theorem:** If `(π', c)` is a marked crossing point of a hook
permutation of `Fin (m + 1)`, then `π := expandInc π' c` is a hook permutation of `Fin (m + 2)`
with `lis π = lis π' + 1`, `lds π = lds π'`, both `c.castSucc` and `c.succ` are crossing points
of `π` (so `c.succ` is non-leftmost), and `(π c.castSucc).val + 1 = (π c.succ).val`. -/
lemma expandInc_props {m : ℕ} {π' : Equiv.Perm (Fin (m + 1))} {c : Fin (m + 1)}
    (hsum' : lis π' + lds π' = m + 2) (hc : IsCrossing π' c) :
    lis (expandInc π' c) = lis π' + 1 ∧ lds (expandInc π' c) = lds π' ∧
    IsCrossing (expandInc π' c) c.castSucc ∧ IsCrossing (expandInc π' c) c.succ ∧
    (expandInc π' c c.castSucc).val + 1 = (expandInc π' c c.succ).val := by
  set π := expandInc π' c
  obtain ⟨I', D', hI', hD', hcI', hcD'⟩ := hc
  let f : Fin (m + 1) ↪o Fin (m + 2) := Fin.succAboveOrderEmb c.succ
  let g : Fin (m + 1) ↪o Fin (m + 2) := Fin.succAboveOrderEmb (π' c).succ
  have hπ_map : ∀ i, π (f i) = g (π' i) := fun i => expandInc_succAbove π' c i
  have hfc : f c = c.castSucc := succAbove_self_eq_castSucc c
  have hgc : g (π' c) = (π' c).castSucc := succAbove_self_eq_castSucc (π' c)
  -- Build increasing subsequence I of π of size lis π' + 1
  let I : Finset (Fin (m + 2)) := insert c.succ (I'.image f)
  have hcsucc_not_im : c.succ ∉ I'.image f := by
    intro h; rcases mem_image.mp h with ⟨i, _, hi⟩
    exact Fin.succAbove_ne c.succ i hi
  have hI_card : I.card = lis π' + 1 := by
    rw [Finset.card_insert_of_notMem hcsucc_not_im, Finset.card_image_of_injective _ f.injective, hI'.2]
  have hI_inc : IsIncSubseq π I := by
    intro x hx y hy hxy
    rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
    · exact (lt_irrefl _ hxy).elim
    · rcases mem_image.mp hy' with ⟨j, hj, rfl⟩
      have hcj : c < j := (succAbove_succ_lt_iff c j).2.1.mp hxy
      have hvcj : π' c < π' j := hI'.1 c hcI' j hj hcj
      rw [expandInc_at_succ, hπ_map j]
      exact (succAbove_succ_lt_iff (π' c) (π' j)).2.1.mpr hvcj
    · rcases mem_image.mp hx' with ⟨i, hi, rfl⟩
      have hic : i ≤ c := (succAbove_succ_lt_iff c i).1.mp hxy
      have hvic : π' i ≤ π' c := by
        rcases eq_or_lt_of_le hic with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (hI'.1 i hi c hcI' hlt)
      rw [hπ_map i, expandInc_at_succ]
      exact (succAbove_succ_lt_iff (π' c) (π' i)).1.mpr hvic
    · rcases mem_image.mp hx' with ⟨i, hi, rfl⟩
      rcases mem_image.mp hy' with ⟨j, hj, rfl⟩
      rw [hπ_map i, hπ_map j]
      exact g.lt_iff_lt.mpr (hI'.1 i hi j hj (f.lt_iff_lt.mp hxy))
  -- Build two decreasing subsequences Dq (through c.castSucc) and Dp (through c.succ) of size lds π'
  let Dq : Finset (Fin (m + 2)) := D'.image f
  have hDq_card : Dq.card = lds π' := by
    rw [Finset.card_image_of_injective _ f.injective, hD'.2]
  have hDq_dec : IsDecSubseq π Dq := by
    intro x hx y hy hxy
    rcases mem_image.mp hx with ⟨i, hi, rfl⟩
    rcases mem_image.mp hy with ⟨j, hj, rfl⟩
    rw [hπ_map i, hπ_map j]
    exact g.lt_iff_lt.mpr (hD'.1 i hi j hj (f.lt_iff_lt.mp hxy))
  let Dp : Finset (Fin (m + 2)) := insert c.succ ((D'.erase c).image f)
  have hcsucc_not_Dp : c.succ ∉ (D'.erase c).image f := by
    intro h; rcases mem_image.mp h with ⟨i, _, hi⟩
    exact Fin.succAbove_ne c.succ i hi
  have hDp_card : Dp.card = lds π' := by
    rw [Finset.card_insert_of_notMem hcsucc_not_Dp,
      Finset.card_image_of_injective _ f.injective, Finset.card_erase_of_mem hcD', hD'.2]
    have := lds_pos (Nat.succ_pos m) π'; omega
  have hDp_dec : IsDecSubseq π Dp := by
    intro x hx y hy hxy
    rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
    · exact (lt_irrefl _ hxy).elim
    · rcases mem_image.mp hy' with ⟨j, hj, rfl⟩
      have hcj : c < j := (succAbove_succ_lt_iff c j).2.1.mp hxy
      have hvjc : π' j < π' c := hD'.1 c hcD' j (mem_of_mem_erase hj) hcj
      rw [expandInc_at_succ, hπ_map j]
      exact (succAbove_succ_lt_iff (π' c) (π' j)).1.mpr (le_of_lt hvjc)
    · rcases mem_image.mp hx' with ⟨i, hi, rfl⟩
      have hic_le : i ≤ c := (succAbove_succ_lt_iff c i).1.mp hxy
      have hic : i < c := lt_of_le_of_ne hic_le (mem_erase.mp hi).1
      have hvci : π' c < π' i := hD'.1 i (mem_of_mem_erase hi) c hcD' hic
      rw [hπ_map i, expandInc_at_succ]
      exact (succAbove_succ_lt_iff (π' c) (π' i)).2.1.mpr hvci
    · rcases mem_image.mp hx' with ⟨i, hi, rfl⟩
      rcases mem_image.mp hy' with ⟨j, hj, rfl⟩
      rw [hπ_map i, hπ_map j]
      exact g.lt_iff_lt.mpr (hD'.1 i (mem_of_mem_erase hi) j (mem_of_mem_erase hj) (f.lt_iff_lt.mp hxy))
  have hlis_ge : lis π' + 1 ≤ lis π := hI_card ▸ card_le_lis hI_inc
  have hlds_ge : lds π' ≤ lds π := hDq_card ▸ card_le_lds hDq_dec
  have hsum_le : lis π + lds π ≤ m + 3 := lis_add_lds_le π
  have hlis_eq : lis π = lis π' + 1 := by omega
  have hlds_eq : lds π = lds π' := by omega
  have hI_lis : IsLIS π I := ⟨hI_inc, by omega⟩
  have hDq_lds : IsLDS π Dq := ⟨hDq_dec, by omega⟩
  have hDp_lds : IsLDS π Dp := ⟨hDp_dec, by omega⟩
  refine ⟨hlis_eq, hlds_eq, ?_, ?_, ?_⟩
  · exact ⟨I, Dq, hI_lis, hDq_lds,
      mem_insert_of_mem (hfc ▸ mem_image_of_mem f hcI'), hfc ▸ mem_image_of_mem f hcD'⟩
  · exact ⟨I, Dp, hI_lis, hDp_lds, mem_insert_self _ _, mem_insert_self _ _⟩
  · simp [π, expandInc_at_castSucc, expandInc_at_succ]

/-- **Decreasing Expansion Theorem** (deduced from `expandInc_props` by `revVal` symmetry). -/
lemma expandDec_props {m : ℕ} {π' : Equiv.Perm (Fin (m + 1))} {c : Fin (m + 1)}
    (hsum' : lis π' + lds π' = m + 2) (hc : IsCrossing π' c) :
    lis (expandDec π' c) = lis π' ∧ lds (expandDec π' c) = lds π' + 1 ∧
    IsCrossing (expandDec π' c) c.castSucc ∧ IsCrossing (expandDec π' c) c.succ ∧
    (expandDec π' c c.succ).val + 1 = (expandDec π' c c.castSucc).val := by
  have hsum_rev : lis (revVal π') + lds (revVal π') = m + 2 := by
    simp [lis_revVal, lds_revVal]; omega
  have hc_rev : IsCrossing (revVal π') c := (isCrossing_revVal π' c).mpr hc
  have h := expandInc_props hsum_rev hc_rev
  rw [← revVal_expandDec] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only [lis_revVal, lds_revVal, isCrossing_revVal] at h1 h2 h3 h4
  refine ⟨h2, h1, h3, h4, ?_⟩
  simp only [revVal_apply, Fin.val_rev] at h5
  have ha := (expandDec π' c c.castSucc).isLt; have hb := (expandDec π' c c.succ).isLt; omega

/-- **Increasing Contraction Theorem:** If `π` is a hook permutation of `Fin (m + 2)` with
adjacent increasing crossing points `c.castSucc, c.succ` and unique LIS, then
`π' := contractAt π c.succ` is a hook permutation of `Fin (m + 1)` with `lis π' = lis π - 1`,
`lds π' = lds π`, and `IsCrossing π' c`. -/
lemma contractAt_props {m : ℕ} {π : Equiv.Perm (Fin (m + 2))} {c : Fin (m + 1)}
    (hsum : lis π + lds π = m + 3)
    (huniqI : ∀ I₁ I₂, IsLIS π I₁ → IsLIS π I₂ → I₁ = I₂)
    (hc1 : IsCrossing π c.castSucc) (hc2 : IsCrossing π c.succ)
    (hadj : (π c.castSucc).val + 1 = (π c.succ).val) :
    lis (contractAt π c.succ) + 1 = lis π ∧ lds (contractAt π c.succ) = lds π ∧
      IsCrossing (contractAt π c.succ) c := by
  set π' := contractAt π c.succ
  have hexp : expandInc π' c = π := expandInc_contractAt hadj
  obtain ⟨I1, _, hI1, _, hqI1, _⟩ := hc1
  obtain ⟨I, Dp, hI, hDp, hpI, hpDp⟩ := hc2
  have hII1 : I1 = I := huniqI I1 I hI1 hI
  subst I1
  -- So both c.castSucc and c.succ are in I; and c.castSucc ∉ Dp (since I ∩ Dp = {c.succ})
  have hq_not_Dp : c.castSucc ∉ Dp := by
    intro hqDp
    have h2 : 2 ≤ (I ∩ Dp).card := by
      have hsub : ({c.castSucc, c.succ} : Finset (Fin (m + 2))) ⊆ I ∩ Dp := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx'
        · exact mem_inter.mpr ⟨hqI1, hqDp⟩
        · rw [mem_singleton] at hx'; subst hx'; exact mem_inter.mpr ⟨hpI, hpDp⟩
      have hne : c.castSucc ≠ c.succ := ne_of_lt Fin.castSucc_lt_succ
      calc 2 = ({c.castSucc, c.succ} : Finset _).card := (Finset.card_pair hne).symm
        _ ≤ (I ∩ Dp).card := Finset.card_le_card hsub
    have := (hook_union_eq_univ hsum hI hDp).2
    omega
  let f : Fin (m + 1) ↪o Fin (m + 2) := Fin.succAboveOrderEmb c.succ
  let g : Fin (m + 1) ↪o Fin (m + 2) := Fin.succAboveOrderEmb (π' c).succ
  have hπ_map : ∀ i, π (f i) = g (π' i) := fun i => by
    rw [← hexp]; exact expandInc_succAbove π' c i
  have hfc : f c = c.castSucc := succAbove_self_eq_castSucc c
  -- Preimage of I \ {c.succ} under f is an increasing subseq I' of π' of size lis π - 1 containing c
  let I' : Finset (Fin (m + 1)) := Finset.univ.filter fun i => f i ∈ I
  have hI'_inc : IsIncSubseq π' I' := by
    intro i hi j hj hij
    rw [mem_filter] at hi hj
    have hlt := hI.1 (f i) hi.2 (f j) hj.2 (f.lt_iff_lt.mpr hij)
    rw [hπ_map i, hπ_map j] at hlt
    exact g.lt_iff_lt.mp hlt
  have hI'_im : I'.image f = I.erase c.succ := by
    ext x
    simp only [I', mem_image, mem_filter, mem_univ, true_and, mem_erase]
    refine Fin.succAboveCases c.succ ?_ ?_ x
    · simp [f, Fin.succAbove_ne]
    · intro i
      constructor
      · rintro ⟨j, hj, hji⟩
        have : j = i := f.injective hji
        subst this
        exact ⟨Fin.succAbove_ne c.succ j, hj⟩
      · rintro ⟨_, hi⟩; exact ⟨i, hi, rfl⟩
  have hI'_card : I'.card + 1 = lis π := by
    have h1 : I'.card = (I.erase c.succ).card := by
      rw [← hI'_im, Finset.card_image_of_injective _ f.injective]
    rw [h1, Finset.card_erase_of_mem hpI, hI.2]
    have := lis_pos (Nat.succ_pos _) π; omega
  have hcI' : c ∈ I' := mem_filter.mpr ⟨mem_univ c, hfc ▸ hqI1⟩
  -- Build decreasing subseq D' of π' of size lds π containing c from Dp
  let D' : Finset (Fin (m + 1)) := insert c (Finset.univ.filter fun i => f i ∈ Dp)
  have hc_not_filt : c ∉ Finset.univ.filter fun i => f i ∈ Dp := by
    simp [hfc, hq_not_Dp]
  have hDf_im : (Finset.univ.filter fun i => f i ∈ Dp).image f = Dp.erase c.succ := by
    ext x
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_erase]
    refine Fin.succAboveCases c.succ ?_ ?_ x
    · simp [f, Fin.succAbove_ne]
    · intro i
      constructor
      · rintro ⟨j, hj, hji⟩
        have : j = i := f.injective hji
        subst this
        exact ⟨Fin.succAbove_ne c.succ j, hj⟩
      · rintro ⟨_, hi⟩; exact ⟨i, hi, rfl⟩
  have hD'_card : D'.card = lds π := by
    rw [Finset.card_insert_of_notMem hc_not_filt,
      ← Finset.card_image_of_injective _ f.injective, hDf_im,
      Finset.card_erase_of_mem hpDp, hDp.2]
    have := lds_pos (Nat.succ_pos _) π; omega
  have hD'_dec : IsDecSubseq π' D' := by
    intro i hi j hj hij
    rcases mem_insert.mp hi with hic | hi' <;> rcases mem_insert.mp hj with hjc | hj'
    · rw [hic, hjc] at hij; exact (lt_irrefl _ hij).elim
    · rw [hic] at hij ⊢
      rw [mem_filter] at hj'
      have hpos : c.succ < f j := (succAbove_succ_lt_iff c j).2.1.mpr hij
      have hval : π (f j) < π c.succ := hDp.1 c.succ hpDp (f j) hj'.2 hpos
      rw [hπ_map j, ← hexp, expandInc_at_succ] at hval
      have hle : π' j ≤ π' c := (succAbove_succ_lt_iff (π' c) (π' j)).1.mp hval
      exact lt_of_le_of_ne hle (fun h => ne_of_lt hij (π'.injective h).symm)
    · rw [hjc] at hij ⊢
      rw [mem_filter] at hi'
      have hpos : f i < c.succ := (succAbove_succ_lt_iff c i).1.mpr (le_of_lt hij)
      have hval : π c.succ < π (f i) := hDp.1 (f i) hi'.2 c.succ hpDp hpos
      rw [hπ_map i, ← hexp, expandInc_at_succ] at hval
      exact (succAbove_succ_lt_iff (π' c) (π' i)).2.1.mp hval
    · rw [mem_filter] at hi' hj'
      have hval := hDp.1 (f i) hi'.2 (f j) hj'.2 (f.lt_iff_lt.mpr hij)
      rw [hπ_map i, hπ_map j] at hval
      exact g.lt_iff_lt.mp hval
  -- Show lis π' ≤ lis π - 1 (no increasing subseq of π' has size ≥ lis π)
  have hlis_le : lis π' + 1 ≤ lis π := by
    by_contra hgt
    have hge : lis π ≤ lis π' := by omega
    obtain ⟨J', hJ'inc, hJ'card⟩ := exists_isLIS π'
    by_cases hcJ' : c ∈ J'
    · -- Expanding J' by c.succ gives inc subseq of π of size lis π' + 1 > lis π
      let J : Finset (Fin (m + 2)) := insert c.succ (J'.image f)
      have hcsucc_not : c.succ ∉ J'.image f := fun h => by
        rcases mem_image.mp h with ⟨i, _, hi⟩; exact Fin.succAbove_ne c.succ i hi
      have hJinc : IsIncSubseq π J := by
        intro x hx y hy hxy
        rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
        · exact (lt_irrefl _ hxy).elim
        · rcases mem_image.mp hy' with ⟨j, hj, rfl⟩
          have hcj : c < j := (succAbove_succ_lt_iff c j).2.1.mp hxy
          rw [hπ_map j, ← hexp, expandInc_at_succ]
          exact (succAbove_succ_lt_iff (π' c) (π' j)).2.1.mpr (hJ'inc c hcJ' j hj hcj)
        · rcases mem_image.mp hx' with ⟨i, hi, rfl⟩
          have hic : i ≤ c := (succAbove_succ_lt_iff c i).1.mp hxy
          have hvic : π' i ≤ π' c := by
            rcases eq_or_lt_of_le hic with rfl | hlt
            · exact le_rfl
            · exact le_of_lt (hJ'inc i hi c hcJ' hlt)
          rw [hπ_map i, ← hexp, expandInc_at_succ]
          exact (succAbove_succ_lt_iff (π' c) (π' i)).1.mpr hvic
        · rcases mem_image.mp hx' with ⟨i, hi, rfl⟩
          rcases mem_image.mp hy' with ⟨j, hj, rfl⟩
          rw [hπ_map i, hπ_map j]
          exact g.lt_iff_lt.mpr (hJ'inc i hi j hj (f.lt_iff_lt.mp hxy))
      have hJcard : J.card = lis π' + 1 := by
        rw [Finset.card_insert_of_notMem hcsucc_not,
          Finset.card_image_of_injective _ f.injective, hJ'card]
      have := card_le_lis hJinc
      omega
    · -- J' avoids c, so J'.image f is an inc subseq of π of size lis π' ≥ lis π avoiding c.succ!
      have hJinc : IsIncSubseq π (J'.image f) := by
        intro x hx y hy hxy
        rcases mem_image.mp hx with ⟨i, hi, rfl⟩
        rcases mem_image.mp hy with ⟨j, hj, rfl⟩
        rw [hπ_map i, hπ_map j]
        exact g.lt_iff_lt.mpr (hJ'inc i hi j hj (f.lt_iff_lt.mp hxy))
      have hJcard : (J'.image f).card = lis π' := by
        rw [Finset.card_image_of_injective _ f.injective, hJ'card]
      have hle := card_le_lis hJinc
      have heq_len : (J'.image f).card = lis π := by omega
      have hJ_eq_I : J'.image f = I := huniqI _ I ⟨hJinc, heq_len⟩ hI
      have hp_in : c.succ ∈ J'.image f := hJ_eq_I ▸ hpI
      rcases mem_image.mp hp_in with ⟨i, _, hi⟩
      exact Fin.succAbove_ne c.succ i hi
  have hlis_ge : I'.card ≤ lis π' := card_le_lis hI'_inc
  have hlds_ge : D'.card ≤ lds π' := card_le_lds hD'_dec
  have hsum_le' : lis π' + lds π' ≤ m + 2 := lis_add_lds_le π'
  have hlis_eq : lis π' + 1 = lis π := by omega
  have hlds_eq : lds π' = lds π := by omega
  refine ⟨hlis_eq, hlds_eq, I', D', ⟨hI'_inc, by omega⟩, ⟨hD'_dec, by omega⟩, hcI', mem_insert_self _ _⟩

/-- **Decreasing Contraction Theorem** (deduced from `contractAt_props` by `revVal` symmetry). -/
lemma contractDec_props {m : ℕ} {π : Equiv.Perm (Fin (m + 2))} {c : Fin (m + 1)}
    (hsum : lis π + lds π = m + 3)
    (huniqD : ∀ D₁ D₂, IsLDS π D₁ → IsLDS π D₂ → D₁ = D₂)
    (hc1 : IsCrossing π c.castSucc) (hc2 : IsCrossing π c.succ)
    (hadj : (π c.succ).val + 1 = (π c.castSucc).val) :
    lis (contractDec π c.succ) = lis π ∧ lds (contractDec π c.succ) + 1 = lds π ∧
      IsCrossing (contractDec π c.succ) c := by
  have hsum_rev : lis (revVal π) + lds (revVal π) = m + 3 := by simp [lis_revVal, lds_revVal]; omega
  have huniqI' : ∀ I₁ I₂, IsLIS (revVal π) I₁ → IsLIS (revVal π) I₂ → I₁ = I₂ := by
    intro I₁ I₂ h1 h2
    exact huniqD I₁ I₂
      ⟨(isIncSubseq_revVal π I₁).mp h1.1, by simpa [lis_revVal] using h1.2⟩
      ⟨(isIncSubseq_revVal π I₂).mp h2.1, by simpa [lis_revVal] using h2.2⟩
  have hadj' : (revVal π c.castSucc).val + 1 = (revVal π c.succ).val := by
    simp only [revVal_apply, Fin.val_rev]
    have h1 := (π c.castSucc).isLt; have h2 := (π c.succ).isLt; omega
  have h := contractAt_props hsum_rev huniqI'
    ((isCrossing_revVal π c.castSucc).mpr hc1)
    ((isCrossing_revVal π c.succ).mpr hc2) hadj'
  obtain ⟨h1, h2, h3⟩ := h
  simp only [lis_revVal, lds_revVal] at h1 h2
  refine ⟨?_, ?_, ?_⟩
  · simpa [contractDec, lis_revVal] using h2
  · simpa [contractDec, lds_revVal] using h1
  · exact (isCrossing_revVal _ c).mpr h3

/-! ## 4. Marked Crossing Counts and Strehl's Refined Recurrence (Proposition 2.4) -/

/-- Exact count `z_{n, k}` of pairs `(π, p)` where `π ∈ S_n` is hook-shaped (`lis + lds = n + 1`),
`lis π = k`, and `p` is a crossing point of `π` (defined as `0` for `n = 0`). -/
def markedCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, k =>
    (Finset.univ.filter fun x : Equiv.Perm (Fin (n + 1)) × Fin (n + 1) =>
      lis x.1 + lds x.1 = n + 2 ∧ lis x.1 = k ∧ IsCrossing x.1 x.2).card

/-- Non-leftmost crossing marks with increasing orientation (at length `m + 2`). -/
private def nonLeftIncMarks (m k : ℕ) : Finset (Equiv.Perm (Fin (m + 2)) × Fin (m + 2)) :=
  Finset.univ.filter fun x =>
    lis x.1 + lds x.1 = m + 3 ∧ lis x.1 = k ∧ IsCrossing x.1 x.2 ∧
    (∃ r : Fin (m + 2), IsCrossing x.1 r ∧ r < x.2) ∧
    (∃ c : Fin (m + 1), c.succ = x.2 ∧ (x.1 c.castSucc).val + 1 = (x.1 x.2).val)

/-- Non-leftmost crossing marks with decreasing orientation (at length `m + 2`). -/
private def nonLeftDecMarks (m k : ℕ) : Finset (Equiv.Perm (Fin (m + 2)) × Fin (m + 2)) :=
  Finset.univ.filter fun x =>
    lis x.1 + lds x.1 = m + 3 ∧ lis x.1 = k ∧ IsCrossing x.1 x.2 ∧
    (∃ r : Fin (m + 2), IsCrossing x.1 r ∧ r < x.2) ∧
    (∃ c : Fin (m + 1), c.succ = x.2 ∧ (x.1 x.2).val + 1 = (x.1 c.castSucc).val)

private lemma card_nonLeftIncMarks (m k : ℕ) (hk : 1 ≤ k) :
    (nonLeftIncMarks m k).card = markedCount (m + 1) (k - 1) := by
  unfold markedCount
  let T : Finset (Equiv.Perm (Fin (m + 1)) × Fin (m + 1)) :=
    Finset.univ.filter fun y => lis y.1 + lds y.1 = m + 2 ∧ lis y.1 = k - 1 ∧ IsCrossing y.1 y.2
  refine Finset.card_bij
    (fun x hx =>
      have hpos : 0 < x.2.val := by
        rcases (mem_filter.mp hx).2.2.2.2.2 with ⟨c, hc, _⟩; rw [← hc]; simp
      (contractAt x.1 x.2, ⟨x.2.val - 1, by omega⟩))
    ?_ ?_ ?_
  · intro ⟨π, p⟩ hx
    have hmem := (mem_filter.mp hx).2
    dsimp only at hmem
    rcases hmem with ⟨hsum, hlis, hp, ⟨r, hr, hrp⟩, ⟨c, hcp, hadj⟩⟩
    subst p
    obtain ⟨c', hc'eq, hc'cross, hor⟩ := nonleftmost_crossing_pred hsum hp hr hrp
    have hcc' : c' = c := Fin.succ_injective _ hc'eq
    subst c'
    have huniqI : ∀ I₁ I₂, IsLIS π I₁ → IsLIS π I₂ → I₁ = I₂ := by
      rcases hor with ⟨_, h⟩ | ⟨hdec, _⟩
      · exact h
      · omega
    obtain ⟨hlis', hlds', hc'⟩ := contractAt_props hsum huniqI hc'cross hp hadj
    have hfin : (⟨c.succ.val - 1, by omega⟩ : Fin (m + 1)) = c := by ext; simp
    simp only [mem_filter, mem_univ, true_and]
    rw [hfin]
    exact ⟨by omega, by omega, hc'⟩
  · intro ⟨π₁, p₁⟩ hx₁ ⟨π₂, p₂⟩ hx₂ heq
    have hm1 := (mem_filter.mp hx₁).2; dsimp only at hm1
    have hm2 := (mem_filter.mp hx₂).2; dsimp only at hm2
    rcases hm1 with ⟨_, _, _, _, ⟨c₁, h1, hadj₁⟩⟩
    rcases hm2 with ⟨_, _, _, _, ⟨c₂, h2, hadj₂⟩⟩
    subst p₁; subst p₂
    have hc_eq : c₁ = c₂ := by
      have hv := congrArg (fun z => z.2.val) heq
      ext; simpa using hv
    subst c₂
    have hcon : contractAt π₁ c₁.succ = contractAt π₂ c₁.succ := congrArg Prod.fst heq
    have hπ : π₁ = π₂ := by
      rw [← expandInc_contractAt hadj₁, ← expandInc_contractAt hadj₂, hcon]
    exact Prod.ext hπ rfl
  · intro ⟨π', c⟩ hy
    have hm := (mem_filter.mp hy).2; dsimp only at hm
    rcases hm with ⟨hsum', hlis', hc'⟩
    obtain ⟨hlis, hlds, hq, hp, hadj⟩ := expandInc_props hsum' hc'
    refine ⟨(expandInc π' c, c.succ), ?_, ?_⟩
    · simp only [nonLeftIncMarks, mem_filter, mem_univ, true_and]
      have hk_eq : lis π' + 1 = k := by
        have := lis_pos (Nat.succ_pos m) π'; omega
      refine ⟨by omega, by omega, hp, ⟨c.castSucc, hq, Fin.castSucc_lt_succ⟩, ⟨c, rfl, hadj⟩⟩
    · apply Prod.ext
      · exact contractAt_expandInc π' c
      · ext; simp

private lemma card_nonLeftDecMarks (m k : ℕ) :
    (nonLeftDecMarks m k).card = markedCount (m + 1) k := by
  unfold markedCount
  let T : Finset (Equiv.Perm (Fin (m + 1)) × Fin (m + 1)) :=
    Finset.univ.filter fun y => lis y.1 + lds y.1 = m + 2 ∧ lis y.1 = k ∧ IsCrossing y.1 y.2
  refine Finset.card_bij
    (fun x hx =>
      have hpos : 0 < x.2.val := by
        rcases (mem_filter.mp hx).2.2.2.2.2 with ⟨c, hc, _⟩; rw [← hc]; simp
      (contractDec x.1 x.2, ⟨x.2.val - 1, by omega⟩))
    ?_ ?_ ?_
  · intro ⟨π, p⟩ hx
    have hmem := (mem_filter.mp hx).2
    dsimp only at hmem
    rcases hmem with ⟨hsum, hlis, hp, ⟨r, hr, hrp⟩, ⟨c, hcp, hadj⟩⟩
    subst p
    obtain ⟨c', hc'eq, hc'cross, hor⟩ := nonleftmost_crossing_pred hsum hp hr hrp
    have hcc' : c' = c := Fin.succ_injective _ hc'eq
    subst c'
    have huniqD : ∀ D₁ D₂, IsLDS π D₁ → IsLDS π D₂ → D₁ = D₂ := by
      rcases hor with ⟨hinc, _⟩ | ⟨_, h⟩
      · omega
      · exact h
    obtain ⟨hlis', hlds', hc'⟩ := contractDec_props hsum huniqD hc'cross hp hadj
    have hfin : (⟨c.succ.val - 1, by omega⟩ : Fin (m + 1)) = c := by ext; simp
    simp only [mem_filter, mem_univ, true_and]
    rw [hfin]
    exact ⟨by omega, by omega, hc'⟩
  · intro ⟨π₁, p₁⟩ hx₁ ⟨π₂, p₂⟩ hx₂ heq
    have hm1 := (mem_filter.mp hx₁).2; dsimp only at hm1
    have hm2 := (mem_filter.mp hx₂).2; dsimp only at hm2
    rcases hm1 with ⟨_, _, _, _, ⟨c₁, h1, hadj₁⟩⟩
    rcases hm2 with ⟨_, _, _, _, ⟨c₂, h2, hadj₂⟩⟩
    subst p₁; subst p₂
    have hc_eq : c₁ = c₂ := by
      have hv := congrArg (fun z => z.2.val) heq
      ext; simpa using hv
    subst c₂
    have hcon : contractDec π₁ c₁.succ = contractDec π₂ c₁.succ := congrArg Prod.fst heq
    have hπ : π₁ = π₂ := by
      rw [← expandDec_contractDec hadj₁, ← expandDec_contractDec hadj₂, hcon]
    exact Prod.ext hπ rfl
  · intro ⟨π', c⟩ hy
    have hm := (mem_filter.mp hy).2; dsimp only at hm
    rcases hm with ⟨hsum', hlis', hc'⟩
    obtain ⟨hlis, hlds, hq, hp, hadj⟩ := expandDec_props hsum' hc'
    refine ⟨(expandDec π' c, c.succ), ?_, ?_⟩
    · simp only [nonLeftDecMarks, mem_filter, mem_univ, true_and]
      exact ⟨by omega, by omega, hp, ⟨c.castSucc, hq, Fin.castSucc_lt_succ⟩, ⟨c, rfl, hadj⟩⟩
    · apply Prod.ext
      · exact contractDec_expandDec π' c
      · ext; simp

/-- **Proposition 2.4 (Strehl's refined recurrence, coefficient form):**
For every `n ≥ 1` and `k ≥ 1`,
`markedCount n k = ((n - 1).choose (k - 1)) ^ 2 + markedCount (n - 1) k + markedCount (n - 1) (k - 1)`. -/
theorem markedCount_rec (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    markedCount n k =
      ((n - 1).choose (k - 1)) ^ 2 + markedCount (n - 1) k + markedCount (n - 1) (k - 1) := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      -- n = 1: markedCount 1 k = (0.choose (k - 1))^2 + 0 + 0
      simp only [Nat.add_sub_cancel, markedCount, add_zero]
      have hbij : (Finset.univ.filter fun x : Equiv.Perm (Fin 1) × Fin 1 =>
          lis x.1 + lds x.1 = 2 ∧ lis x.1 = k ∧ IsCrossing x.1 x.2).card =
          (Finset.univ.filter fun π : Equiv.Perm (Fin 1) =>
          lis π + lds π = 2 ∧ lis π = k).card := by
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro ⟨π, p⟩ hx
          rcases (mem_filter.mp hx).2 with ⟨h1, h2, _⟩
          exact mem_filter.mpr ⟨mem_univ _, h1, h2⟩
        · intro ⟨π₁, p₁⟩ _ ⟨π₂, p₂⟩ _ h
          exact Prod.ext h (Subsingleton.elim p₁ p₂)
        · intro π hπ
          rcases (mem_filter.mp hπ).2 with ⟨h1, h2⟩
          obtain ⟨p, hp⟩ := crossingSet_nonempty h1
          exact ⟨(π, p), mem_filter.mpr ⟨mem_univ _, h1, h2, (mem_filter.mp hp).2⟩, rfl⟩
      rw [hbij]
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simpa using card_hook_perms 0 j
    | succ m =>
      -- n = m + 2: partition all marks into leftmost ∪ nonLeftIncMarks ∪ nonLeftDecMarks
      simp only [Nat.add_sub_cancel]
      let All : Finset (Equiv.Perm (Fin (m + 2)) × Fin (m + 2)) :=
        Finset.univ.filter fun x =>
          lis x.1 + lds x.1 = m + 3 ∧ lis x.1 = k ∧ IsCrossing x.1 x.2
      let Left : Finset (Equiv.Perm (Fin (m + 2)) × Fin (m + 2)) :=
        Finset.univ.filter fun x =>
          lis x.1 + lds x.1 = m + 3 ∧ lis x.1 = k ∧ IsCrossing x.1 x.2 ∧
          ∀ r : Fin (m + 2), IsCrossing x.1 r → x.2 ≤ r
      have hLeft_card : Left.card = ((m + 1).choose (k - 1)) ^ 2 := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        rw [← card_hook_perms (m + 1) j]
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro ⟨π, p⟩ hx
          rcases (mem_filter.mp hx).2 with ⟨h1, h2, _, _⟩
          exact mem_filter.mpr ⟨mem_univ _, h1, h2⟩
        · intro ⟨π₁, p₁⟩ hx₁ ⟨π₂, p₂⟩ hx₂ hπ
          dsimp only at hπ
          subst hπ
          rcases (mem_filter.mp hx₁).2 with ⟨_, _, hp₁, hmin₁⟩
          rcases (mem_filter.mp hx₂).2 with ⟨_, _, hp₂, hmin₂⟩
          exact Prod.ext rfl (le_antisymm (hmin₁ p₂ hp₂) (hmin₂ p₁ hp₁))
        · intro π hπ
          rcases (mem_filter.mp hπ).2 with ⟨hsum, hlis⟩
          have hne := crossingSet_nonempty hsum
          let p := (crossingSet π).min' hne
          have hp : IsCrossing π p := (mem_filter.mp (Finset.min'_mem _ hne)).2
          have hmin : ∀ r, IsCrossing π r → p ≤ r := fun r hr =>
            Finset.min'_le _ r (mem_filter.mpr ⟨mem_univ r, hr⟩)
          exact ⟨(π, p), mem_filter.mpr ⟨mem_univ _, hsum, hlis, hp, hmin⟩, rfl⟩
      have hdisj_LD : Disjoint Left (nonLeftDecMarks m k) := by
        rw [Finset.disjoint_left]
        intro ⟨π, p⟩ hL hD
        rcases (mem_filter.mp hL).2 with ⟨_, _, _, hmin⟩
        rcases (mem_filter.mp hD).2 with ⟨_, _, _, ⟨r, hr, hrp⟩, _⟩
        exact not_lt_of_ge (hmin r hr) hrp
      have hdisj_LI : Disjoint Left (nonLeftIncMarks m k) := by
        rw [Finset.disjoint_left]
        intro ⟨π, p⟩ hL hI
        rcases (mem_filter.mp hL).2 with ⟨_, _, _, hmin⟩
        rcases (mem_filter.mp hI).2 with ⟨_, _, _, ⟨r, hr, hrp⟩, _⟩
        exact not_lt_of_ge (hmin r hr) hrp
      have hdisj_DI : Disjoint (nonLeftDecMarks m k) (nonLeftIncMarks m k) := by
        rw [Finset.disjoint_left]
        intro ⟨π, p⟩ hD hI
        rcases (mem_filter.mp hD).2 with ⟨_, _, _, _, ⟨c₁, rfl, h1⟩⟩
        rcases (mem_filter.mp hI).2 with ⟨_, _, _, _, ⟨c₂, hce, h2⟩⟩
        have : c₁ = c₂ := Fin.succ_injective _ hce.symm
        subst this; omega
      have hunion : All = Left ∪ nonLeftDecMarks m k ∪ nonLeftIncMarks m k := by
        ext ⟨π, p⟩
        simp only [All, Left, nonLeftDecMarks, nonLeftIncMarks, mem_union, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨hsum, hlis, hp⟩
          by_cases hmin : ∀ r, IsCrossing π r → p ≤ r
          · exact Or.inl (Or.inl ⟨hsum, hlis, hp, hmin⟩)
          · push Not at hmin
            obtain ⟨r, hr, hrp⟩ := hmin
            obtain ⟨c, rfl, _, hor⟩ := nonleftmost_crossing_pred hsum hp hr hrp
            rcases hor with ⟨hinc, _⟩ | ⟨hdec, _⟩
            · exact Or.inr ⟨hsum, hlis, hp, ⟨r, hr, hrp⟩, ⟨c, rfl, hinc⟩⟩
            · exact Or.inl (Or.inr ⟨hsum, hlis, hp, ⟨r, hr, hrp⟩, ⟨c, rfl, hdec⟩⟩)
        · rintro ((⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _, _⟩) | ⟨h1, h2, h3, _, _⟩) <;> exact ⟨h1, h2, h3⟩
      have hAll_card : markedCount (m + 2) k = All.card := rfl
      rw [hAll_card, hunion,
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_LI, hdisj_DI⟩),
        Finset.card_union_of_disjoint hdisj_LD,
        hLeft_card, card_nonLeftDecMarks m k, card_nonLeftIncMarks m k hk]

lemma markedCount_eq_zero_of_zero (n : ℕ) : markedCount n 0 = 0 := by
  cases n with
  | zero => rfl
  | succ m =>
    unfold markedCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨π, _⟩ _ h
    dsimp only at h
    have := lis_pos (Nat.succ_pos m) π
    omega

lemma markedCount_eq_zero_of_gt {n k : ℕ} (hk : n < k) : markedCount n k = 0 := by
  cases n with
  | zero => rfl
  | succ m =>
    unfold markedCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨π, _⟩ _ h
    dsimp only at h
    have := lis_le_n π
    omega

/-! ## 5. Monotone Two-Coloring Count and Proposition 2.5 -/

/-- Exact number of monotone two-colorings `(π, A)` with `A.card = k` is `(n.choose k) ^ 2`. -/
lemma card_two_colorings (n k : ℕ) :
    (Finset.univ.filter fun p : Equiv.Perm (Fin n) × Finset (Fin n) =>
      IsIncSubseq p.1 p.2 ∧ IsDecSubseq p.1 p.2ᶜ ∧ p.2.card = k).card = (n.choose k) ^ 2 := by
  let S : Finset (Equiv.Perm (Fin n) × Finset (Fin n)) :=
    Finset.univ.filter fun p => IsIncSubseq p.1 p.2 ∧ IsDecSubseq p.1 p.2ᶜ ∧ p.2.card = k
  let T : Finset (Finset (Fin n) × Finset (Fin n)) :=
    (Finset.univ : Finset (Fin n)).powersetCard k ×ˢ (Finset.univ : Finset (Fin n)).powersetCard k
  have hTcard : T.card = (n.choose k) ^ 2 := by
    simp [T, Finset.card_product, Finset.card_powersetCard, sq]
  rw [← hTcard]
  refine Finset.card_bij (fun p _ => (p.2, p.2.image p.1)) ?_ ?_ ?_
  · intro ⟨π, A⟩ hp
    rcases (mem_filter.mp hp).2 with ⟨_, _, hcard⟩
    simp only [T, mem_product, mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, hcard⟩,
      ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ π.injective, hcard]⟩⟩
  · intro ⟨π₁, A₁⟩ hp₁ ⟨π₂, A₂⟩ hp₂ heq
    rcases (mem_filter.mp hp₁).2 with ⟨hinc₁, hdec₁, _⟩
    rcases (mem_filter.mp hp₂).2 with ⟨hinc₂, hdec₂, _⟩
    have hA : A₁ = A₂ := congrArg Prod.fst heq
    subst hA
    have hV : A₁.image π₁ = A₁.image π₂ := congrArg Prod.snd heq
    have hVc : A₁ᶜ.image π₁ = A₁ᶜ.image π₂ := by
      ext y
      constructor
      · intro hy
        rcases mem_image.mp hy with ⟨x, hx, rfl⟩
        have hy_not : π₁ x ∉ A₁.image π₁ := fun h => by
          rcases mem_image.mp h with ⟨z, hz, hz'⟩
          exact (mem_compl.mp hx) (π₁.injective hz' ▸ hz)
        rw [hV] at hy_not
        refine mem_image.mpr ⟨π₂⁻¹ (π₁ x), mem_compl.mpr ?_, by simp [Equiv.Perm.inv_def]⟩
        intro hmem
        exact hy_not (mem_image.mpr ⟨π₂⁻¹ (π₁ x), hmem, by simp [Equiv.Perm.inv_def]⟩)
      · intro hy
        rcases mem_image.mp hy with ⟨x, hx, rfl⟩
        have hy_not : π₂ x ∉ A₁.image π₂ := fun h => by
          rcases mem_image.mp h with ⟨z, hz, hz'⟩
          exact (mem_compl.mp hx) (π₂.injective hz' ▸ hz)
        rw [← hV] at hy_not
        refine mem_image.mpr ⟨π₁⁻¹ (π₂ x), mem_compl.mpr ?_, by simp [Equiv.Perm.inv_def]⟩
        intro hmem
        exact hy_not (mem_image.mpr ⟨π₁⁻¹ (π₂ x), hmem, by simp [Equiv.Perm.inv_def]⟩)
    -- Two strictly increasing bijections A₁ → V agree, and two strictly decreasing bijections A₁ᶜ → Vᶜ agree
    have hπeq : π₁ = π₂ := by
      ext i
      by_cases hi : i ∈ A₁
      · -- Compare rank in A₁.image π₁ = A₁.image π₂
        have hlt_card : ∀ (π : Equiv.Perm (Fin n)), IsIncSubseq π A₁ →
            ((A₁.image π).filter (· < π i)).card = (A₁.filter (· < i)).card := by
          intro π hinc
          have hfilt : (A₁.image π).filter (· < π i) = (A₁.filter (· < i)).image π := by
            ext v
            simp only [mem_filter, mem_image]
            constructor
            · rintro ⟨⟨a, ha, rfl⟩, hlt⟩
              refine ⟨a, ⟨ha, ?_⟩, rfl⟩
              by_contra hge
              rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hia
              · exact lt_irrefl _ hlt
              · exact lt_asymm hlt (hinc i hi a ha hia)
            · rintro ⟨a, ⟨ha, hai⟩, rfl⟩
              exact ⟨⟨a, ha, rfl⟩, hinc a ha i hi hai⟩
          rw [hfilt, Finset.card_image_of_injective _ π.injective]
        have hc1 := hlt_card π₁ hinc₁
        have hc2 := hlt_card π₂ hinc₂
        rw [hV] at hc1
        have hce : ((A₁.image π₂).filter (· < π₁ i)).card = ((A₁.image π₂).filter (· < π₂ i)).card :=
          hc1.trans hc2.symm
        have hm1 : π₁ i ∈ A₁.image π₂ := hV ▸ mem_image_of_mem π₁ hi
        have hm2 : π₂ i ∈ A₁.image π₂ := mem_image_of_mem π₂ hi
        have hval_eq : π₁ i = π₂ i := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hss : (A₁.image π₂).filter (· < π₁ i) ⊂ (A₁.image π₂).filter (· < π₂ i) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, lt_trans (mem_filter.mp hz).2 hlt⟩, ?_⟩
              intro h; have : π₁ i ∈ (A₁.image π₂).filter (· < π₁ i) := h ▸ mem_filter.mpr ⟨hm1, hlt⟩
              exact lt_irrefl _ (mem_filter.mp this).2
            exact ne_of_lt (Finset.card_lt_card hss) hce
          · have hss : (A₁.image π₂).filter (· < π₂ i) ⊂ (A₁.image π₂).filter (· < π₁ i) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, lt_trans (mem_filter.mp hz).2 hgt⟩, ?_⟩
              intro h; have : π₂ i ∈ (A₁.image π₂).filter (· < π₂ i) := h ▸ mem_filter.mpr ⟨hm2, hgt⟩
              exact lt_irrefl _ (mem_filter.mp this).2
            exact ne_of_gt (Finset.card_lt_card hss) hce
        exact congrArg Fin.val hval_eq
      · have hic : i ∈ A₁ᶜ := mem_compl.mpr hi
        have hgt_card : ∀ (π : Equiv.Perm (Fin n)), IsDecSubseq π A₁ᶜ →
            ((A₁ᶜ.image π).filter (π i < ·)).card = (A₁ᶜ.filter (· < i)).card := by
          intro π hdec
          have hfilt : (A₁ᶜ.image π).filter (π i < ·) = (A₁ᶜ.filter (· < i)).image π := by
            ext v
            simp only [mem_filter, mem_image]
            constructor
            · rintro ⟨⟨a, ha, rfl⟩, hgt⟩
              refine ⟨a, ⟨ha, ?_⟩, rfl⟩
              by_contra hge
              rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hia
              · exact lt_irrefl _ hgt
              · exact lt_asymm hgt (hdec i hic a ha hia)
            · rintro ⟨a, ⟨ha, hai⟩, rfl⟩
              exact ⟨⟨a, ha, rfl⟩, hdec a ha i hic hai⟩
          rw [hfilt, Finset.card_image_of_injective _ π.injective]
        have hc1 := hgt_card π₁ hdec₁
        have hc2 := hgt_card π₂ hdec₂
        rw [hVc] at hc1
        have hce : ((A₁ᶜ.image π₂).filter (π₁ i < ·)).card = ((A₁ᶜ.image π₂).filter (π₂ i < ·)).card :=
          hc1.trans hc2.symm
        have hm1 : π₁ i ∈ A₁ᶜ.image π₂ := hVc ▸ mem_image_of_mem π₁ hic
        have hm2 : π₂ i ∈ A₁ᶜ.image π₂ := mem_image_of_mem π₂ hic
        have hval_eq : π₁ i = π₂ i := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hss : (A₁ᶜ.image π₂).filter (π₂ i < ·) ⊂ (A₁ᶜ.image π₂).filter (π₁ i < ·) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, lt_trans hlt (mem_filter.mp hz).2⟩, ?_⟩
              intro h; have : π₂ i ∈ (A₁ᶜ.image π₂).filter (π₂ i < ·) := h ▸ mem_filter.mpr ⟨hm2, hlt⟩
              exact lt_irrefl _ (mem_filter.mp this).2
            exact ne_of_gt (Finset.card_lt_card hss) hce
          · have hss : (A₁ᶜ.image π₂).filter (π₁ i < ·) ⊂ (A₁ᶜ.image π₂).filter (π₂ i < ·) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, lt_trans hgt (mem_filter.mp hz).2⟩, ?_⟩
              intro h; have : π₁ i ∈ (A₁ᶜ.image π₂).filter (π₁ i < ·) := h ▸ mem_filter.mpr ⟨hm1, hgt⟩
              exact lt_irrefl _ (mem_filter.mp this).2
            exact ne_of_lt (Finset.card_lt_card hss) hce
        exact congrArg Fin.val hval_eq
    exact Prod.ext hπeq rfl
  · -- Surjectivity: build π from (P, V) via orderEmbOfFin on P → V and reversed on Pᶜ → Vᶜ
    rintro ⟨P, V⟩ hPV
    simp only [T, mem_product, mem_powersetCard] at hPV
    rcases hPV with ⟨⟨_, hPcard⟩, ⟨_, hVcard⟩⟩
    have hPccard : Pᶜ.card = n - k := by
      have : P.card + Pᶜ.card = n := by rw [Finset.card_add_card_compl, Fintype.card_fin]
      omega
    have hVccard : Vᶜ.card = n - k := by
      have : V.card + Vᶜ.card = n := by rw [Finset.card_add_card_compl, Fintype.card_fin]
      omega
    let eP : Fin k ≃o {x : Fin n // x ∈ P} := P.orderIsoOfFin hPcard
    let eV : Fin k ≃o {x : Fin n // x ∈ V} := V.orderIsoOfFin hVcard
    let ePc : Fin (n - k) ≃o {x : Fin n // x ∈ Pᶜ} := Pᶜ.orderIsoOfFin hPccard
    let eVc : Fin (n - k) ≃o {x : Fin n // x ∈ Vᶜ} := Vᶜ.orderIsoOfFin hVccard
    let splitP : Fin n ≃ {x : Fin n // x ∈ P} ⊕ {x : Fin n // x ∈ Pᶜ} :=
      { toFun := fun i => if h : i ∈ P then Sum.inl ⟨i, h⟩ else Sum.inr ⟨i, mem_compl.mpr h⟩
        invFun := Sum.elim Subtype.val Subtype.val
        left_inv := fun i => by by_cases h : i ∈ P <;> simp [h]
        right_inv := fun s => by
          cases s with
          | inl a => simp [a.2]
          | inr b => simp [mem_compl.mp b.2] }
    let splitV : Fin n ≃ {x : Fin n // x ∈ V} ⊕ {x : Fin n // x ∈ Vᶜ} :=
      { toFun := fun i => if h : i ∈ V then Sum.inl ⟨i, h⟩ else Sum.inr ⟨i, mem_compl.mpr h⟩
        invFun := Sum.elim Subtype.val Subtype.val
        left_inv := fun i => by by_cases h : i ∈ V <;> simp [h]
        right_inv := fun s => by
          cases s with
          | inl a => simp [a.2]
          | inr b => simp [mem_compl.mp b.2] }
    let fPos : {x : Fin n // x ∈ P} ≃ {x : Fin n // x ∈ V} :=
      eP.symm.toEquiv.trans eV.toEquiv
    let fNeg : {x : Fin n // x ∈ Pᶜ} ≃ {x : Fin n // x ∈ Vᶜ} :=
      (ePc.symm.toEquiv.trans Fin.revPerm).trans eVc.toEquiv
    let π : Equiv.Perm (Fin n) :=
      (splitP.trans (Equiv.sumCongr fPos fNeg)).trans splitV.symm
    have hπ_in : ∀ i (hi : i ∈ P), π i = (eV (eP.symm ⟨i, hi⟩)).1 := by
      intro i hi; simp [π, splitP, splitV, fPos, hi]
    have hπ_out : ∀ i (hi : i ∈ Pᶜ), π i = (eVc (Fin.rev (ePc.symm ⟨i, hi⟩))).1 := by
      intro i hi; simp [π, splitP, splitV, fNeg, mem_compl.mp hi]
    have hinc : IsIncSubseq π P := by
      intro i hi j hj hij
      rw [hπ_in i hi, hπ_in j hj]
      have h1 : (⟨i, hi⟩ : {x // x ∈ P}) < ⟨j, hj⟩ := hij
      exact eV.lt_iff_lt.mpr (eP.symm.lt_iff_lt.mpr h1)
    have hdec : IsDecSubseq π Pᶜ := by
      intro i hi j hj hij
      rw [hπ_out i hi, hπ_out j hj]
      have h1 : (⟨i, hi⟩ : {x // x ∈ Pᶜ}) < ⟨j, hj⟩ := hij
      exact eVc.lt_iff_lt.mpr (Fin.rev_lt_rev.mpr (ePc.symm.lt_iff_lt.mpr h1))
    have him : P.image π = V := by
      ext v
      simp only [mem_image]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rw [hπ_in i hi]; exact (eV _).2
      · intro hv
        let a := eP (eV.symm ⟨v, hv⟩)
        refine ⟨a.1, a.2, ?_⟩
        rw [hπ_in a.1 a.2]
        simp [a]
    refine ⟨(π, P), mem_filter.mpr ⟨mem_univ _, hinc, hdec, hPcard⟩, Prod.ext rfl him⟩

/-- **Proposition 2.5 (Exact Two-Coloring Subtraction Identity in `ℕ`):**
For every `n ≥ 1` and `1 ≤ k ≤ n`,
`(n.choose k) ^ 2 = skewMergedLisCount n k + ((n - 1).choose k) ^ 2 + 2 * markedCount (n - 1) k`. -/
theorem two_coloring_identity (n k : ℕ) (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (n.choose k) ^ 2 =
      skewMergedLisCount n k + ((n - 1).choose k) ^ 2 + 2 * markedCount (n - 1) k := by
  rw [← card_two_colorings n k]
  let All : Finset (Equiv.Perm (Fin n) × Finset (Fin n)) :=
    Finset.univ.filter fun p => IsIncSubseq p.1 p.2 ∧ IsDecSubseq p.1 p.2ᶜ ∧ p.2.card = k
  -- Helper predicate: A is the canonical LIS of π (unique if k+d=n, or contains min crossing pt if k+d=n+1)
  let isCanonLIS (π : Equiv.Perm (Fin n)) (A : Finset (Fin n)) : Prop :=
    lis π = k ∧ (lis π + lds π = n ∨
      (lis π + lds π = n + 1 ∧ ∀ hne : (crossingSet π).Nonempty, (crossingSet π).min' hne ∈ A))
  let isCanonLDS (π : Equiv.Perm (Fin n)) (A : Finset (Fin n)) : Prop :=
    lis π = k + 1 ∧ lis π + lds π = n + 1 ∧
      ∀ hne : (crossingSet π).Nonempty, (crossingSet π).min' hne ∈ Aᶜ
  let isExtraLIS (π : Equiv.Perm (Fin n)) (A : Finset (Fin n)) : Prop :=
    lis π = k ∧ lis π + lds π = n + 1 ∧
      ∃ hne : (crossingSet π).Nonempty, (crossingSet π).min' hne ∉ A
  let isExtraLDS (π : Equiv.Perm (Fin n)) (A : Finset (Fin n)) : Prop :=
    lis π = k + 1 ∧ lis π + lds π = n + 1 ∧
      ∃ hne : (crossingSet π).Nonempty, (crossingSet π).min' hne ∉ Aᶜ
  classical
  let P1 := All.filter fun p => isCanonLIS p.1 p.2
  let P2 := All.filter fun p => isCanonLDS p.1 p.2
  let P3 := All.filter fun p => isExtraLIS p.1 p.2
  let P4 := All.filter fun p => isExtraLDS p.1 p.2
  -- 1. P1, P2, P3, P4 are pairwise disjoint and cover All
  have hcover : All = P1 ∪ P2 ∪ P3 ∪ P4 := by
    ext ⟨π, A⟩
    simp only [P1, P2, P3, P4, mem_union, mem_filter]
    constructor
    · intro hmem
      have hm := (mem_filter.mp hmem).2; dsimp only at hm
      rcases hm with ⟨hA, hAc, hcard⟩
      have hsm : IsSkewMerged π := (isSkewMerged_iff_hasMonotonePartition π).mpr ⟨A, hA, hAc⟩
      have hleA : k ≤ lis π := hcard ▸ card_le_lis hA
      have hleAc : n - k ≤ lds π := by
        have htot : A.card + Aᶜ.card = n := by rw [Finset.card_add_card_compl, Fintype.card_fin]
        have := card_le_lds hAc; omega
      rcases skewMerged_sum_eq_n_or_succ hsm with hsum | hsum
      · have hlis : lis π = k := by omega
        exact Or.inl (Or.inl (Or.inl ⟨hmem, hlis, Or.inl hsum⟩))
      · have hne := crossingSet_nonempty hsum
        have hcases : lis π = k ∨ lis π = k + 1 := by omega
        rcases hcases with hlis | hlis
        · by_cases hmin : (crossingSet π).min' hne ∈ A
          · exact Or.inl (Or.inl (Or.inl ⟨hmem, hlis, Or.inr ⟨hsum, fun _ => hmin⟩⟩))
          · exact Or.inl (Or.inr ⟨hmem, hlis, hsum, ⟨hne, hmin⟩⟩)
        · by_cases hmin : (crossingSet π).min' hne ∈ Aᶜ
          · exact Or.inl (Or.inl (Or.inr ⟨hmem, hlis, hsum, fun _ => hmin⟩))
          · exact Or.inr ⟨hmem, hlis, hsum, ⟨hne, hmin⟩⟩
    · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd12 : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]; intro ⟨π, A⟩ h1 h2
    have a := (mem_filter.mp h1).2.1; have b := (mem_filter.mp h2).2.1; dsimp only at a b; omega
  have hd13 : Disjoint P1 P3 := by
    rw [Finset.disjoint_left]; intro ⟨π, A⟩ h1 h3
    have h1' := (mem_filter.mp h1).2; have h3' := (mem_filter.mp h3).2; dsimp only at h1' h3'
    rcases h1' with ⟨_, hsum | ⟨_, hmin⟩⟩
    · have := h3'.2.1; omega
    · rcases h3'.2.2 with ⟨hne, hnot⟩
      exact hnot (hmin hne)
  have hd14 : Disjoint P1 P4 := by
    rw [Finset.disjoint_left]; intro ⟨π, A⟩ h1 h4
    have a := (mem_filter.mp h1).2.1; have b := (mem_filter.mp h4).2.1; dsimp only at a b; omega
  have hd23 : Disjoint P2 P3 := by
    rw [Finset.disjoint_left]; intro ⟨π, A⟩ h2 h3
    have a := (mem_filter.mp h2).2.1; have b := (mem_filter.mp h3).2.1; dsimp only at a b; omega
  have hd24 : Disjoint P2 P4 := by
    rw [Finset.disjoint_left]; intro ⟨π, A⟩ h2 h4
    have h2' := (mem_filter.mp h2).2; have h4' := (mem_filter.mp h4).2; dsimp only at h2' h4'
    rcases h4'.2.2 with ⟨hne, hnot⟩
    exact hnot (h2'.2.2 hne)
  have hd34 : Disjoint P3 P4 := by
    rw [Finset.disjoint_left]; intro ⟨π, A⟩ h3 h4
    have a := (mem_filter.mp h3).2.1; have b := (mem_filter.mp h4).2.1; dsimp only at a b; omega
  -- 2. Card P1 = skewMergedLisCount n k
  have hP1 : P1.card = skewMergedLisCount n k := by
    unfold skewMergedLisCount
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro ⟨π, A⟩ hp
      have hm := (mem_filter.mp (mem_filter.mp hp).1).2; dsimp only at hm
      rcases hm with ⟨hA, hAc, _⟩
      have hlis := (mem_filter.mp hp).2.1; dsimp only at hlis
      exact mem_filter.mpr ⟨mem_univ _, (isSkewMerged_iff_hasMonotonePartition π).mpr ⟨A, hA, hAc⟩, hlis⟩
    · intro ⟨π₁, A₁⟩ hp₁ ⟨π₂, A₂⟩ hp₂ hπ
      dsimp only at hπ; subst hπ
      have hm1 := (mem_filter.mp (mem_filter.mp hp₁).1).2; dsimp only at hm1
      have hm2 := (mem_filter.mp (mem_filter.mp hp₂).1).2; dsimp only at hm2
      have hp1' := (mem_filter.mp hp₁).2; dsimp only at hp1'
      have hp2' := (mem_filter.mp hp₂).2; dsimp only at hp2'
      rcases hm1 with ⟨hA₁, hAc₁, hcard₁⟩
      rcases hm2 with ⟨hA₂, hAc₂, hcard₂⟩
      rcases hp1' with ⟨hlis, hsum | ⟨hsum, hmin₁⟩⟩
      · exact Prod.ext rfl (unique_partition_of_sum_eq_n hsum hA₁ hAc₁ hA₂ hAc₂).2
      · rcases hp2' with ⟨_, hsum' | ⟨_, hmin₂⟩⟩
        · omega
        · have hne := crossingSet_nonempty hsum
          set p₀ := (crossingSet π₁).min' hne
          obtain ⟨I₀, D₀, hI₀, hD₀, hp₀I, hp₀D⟩ := (mem_filter.mp (Finset.min'_mem _ hne)).2
          have hI₁ : IsLIS π₁ A₁ := ⟨hA₁, by omega⟩
          have hI₂ : IsLIS π₁ A₂ := ⟨hA₂, by omega⟩
          have e1 := (crossing_unique_pair hsum hI₁ hD₀ ⟨hmin₁ hne, hp₀D⟩ hI₀ hD₀ ⟨hp₀I, hp₀D⟩).1
          have e2 := (crossing_unique_pair hsum hI₂ hD₀ ⟨hmin₂ hne, hp₀D⟩ hI₀ hD₀ ⟨hp₀I, hp₀D⟩).1
          exact Prod.ext rfl (e1.trans e2.symm)
    · intro π hπ
      rcases (mem_filter.mp hπ).2 with ⟨hsm, hlis⟩
      rcases skewMerged_sum_eq_n_or_succ hsm with hsum | hsum
      · obtain ⟨A, hA, hAc⟩ := (isSkewMerged_iff_hasMonotonePartition π).mp hsm
        have hcard := (unique_partition_of_sum_eq_n hsum hA hAc hA hAc).1
        refine ⟨(π, A), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hA, hAc, by dsimp only; omega⟩,
          hlis, Or.inl hsum⟩, rfl⟩
      · have hne := crossingSet_nonempty hsum
        set p₀ := (crossingSet π).min' hne
        obtain ⟨I₀, D₀, hI₀, hD₀, hp₀I, _⟩ := (mem_filter.mp (Finset.min'_mem _ hne)).2
        have hIc_dec : IsDecSubseq π I₀ᶜ := isDecSubseq_subset hD₀.1 fun x hx => by
          have hxU : x ∈ I₀ ∪ D₀ := (hook_union_eq_univ hsum hI₀ hD₀).1 ▸ mem_univ x
          rcases mem_union.mp hxU with h | h
          · exact ((mem_compl.mp hx) h).elim
          · exact h
        have hI₀card : I₀.card = k := by rw [hI₀.2, hlis]
        refine ⟨(π, I₀), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hI₀.1, hIc_dec, hI₀card⟩,
          hlis, Or.inr ⟨hsum, fun _ => hp₀I⟩⟩, rfl⟩
  -- 3. Card P2 = ((n - 1).choose k) ^ 2
  have hP2 : P2.card = ((n - 1).choose k) ^ 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [← card_hook_perms m k]
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro ⟨π, A⟩ hp
      have hp' := (mem_filter.mp hp).2; dsimp only at hp'
      rcases hp' with ⟨hlis, hsum, _⟩
      exact mem_filter.mpr ⟨mem_univ _, by omega, hlis⟩
    · intro ⟨π₁, A₁⟩ hp₁ ⟨π₂, A₂⟩ hp₂ hπ
      dsimp only at hπ; subst hπ
      have hm1 := (mem_filter.mp (mem_filter.mp hp₁).1).2; dsimp only at hm1
      have hm2 := (mem_filter.mp (mem_filter.mp hp₂).1).2; dsimp only at hm2
      have hp1' := (mem_filter.mp hp₁).2; dsimp only at hp1'
      have hp2' := (mem_filter.mp hp₂).2; dsimp only at hp2'
      rcases hm1 with ⟨_, hAc₁, hcard₁⟩
      rcases hm2 with ⟨_, hAc₂, hcard₂⟩
      rcases hp1' with ⟨hlis, hsum, hmin₁⟩
      rcases hp2' with ⟨_, _, hmin₂⟩
      have hne := crossingSet_nonempty hsum
      set p₀ := (crossingSet π₁).min' hne
      obtain ⟨I₀, D₀, hI₀, hD₀, hp₀I, hp₀D⟩ := (mem_filter.mp (Finset.min'_mem _ hne)).2
      have hD₁ : IsLDS π₁ A₁ᶜ := ⟨hAc₁, by
        have htot : A₁.card + A₁ᶜ.card = m + 1 := by rw [Finset.card_add_card_compl, Fintype.card_fin]
        omega⟩
      have hD₂ : IsLDS π₁ A₂ᶜ := ⟨hAc₂, by
        have htot : A₂.card + A₂ᶜ.card = m + 1 := by rw [Finset.card_add_card_compl, Fintype.card_fin]
        omega⟩
      have e1 := (crossing_unique_pair hsum hI₀ hD₁ ⟨hp₀I, hmin₁ hne⟩ hI₀ hD₀ ⟨hp₀I, hp₀D⟩).2
      have e2 := (crossing_unique_pair hsum hI₀ hD₂ ⟨hp₀I, hmin₂ hne⟩ hI₀ hD₀ ⟨hp₀I, hp₀D⟩).2
      exact Prod.ext rfl (compl_injective (e1.trans e2.symm))
    · intro π hπ
      rcases (mem_filter.mp hπ).2 with ⟨hsum, hlis⟩
      have hne := crossingSet_nonempty hsum
      set p₀ := (crossingSet π).min' hne
      obtain ⟨I₀, D₀, hI₀, hD₀, _, hp₀D⟩ := (mem_filter.mp (Finset.min'_mem _ hne)).2
      have hDc_inc : IsIncSubseq π D₀ᶜ := isIncSubseq_subset hI₀.1 fun x hx => by
        have hxU : x ∈ I₀ ∪ D₀ := (hook_union_eq_univ hsum hI₀ hD₀).1 ▸ mem_univ x
        rcases mem_union.mp hxU with h | h
        · exact h
        · exact ((mem_compl.mp hx) h).elim
      have hDc_card : D₀ᶜ.card = k := by
        have htot : D₀.card + D₀ᶜ.card = m + 1 := by rw [Finset.card_add_card_compl, Fintype.card_fin]
        rw [hD₀.2] at htot; omega
      refine ⟨(π, D₀ᶜ), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hDc_inc,
        by simpa [compl_compl] using hD₀.1, hDc_card⟩, hlis, by omega,
        fun _ => by simpa [compl_compl] using hp₀D⟩, rfl⟩
  -- 4. Card P3 = markedCount (n - 1) k  AND  Card P4 = markedCount (n - 1) k
  have hP3 : P3.card = markedCount (n - 1) k := by
    cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        -- n = 1: P3 is empty (unique point 0 must be in A since A.card = k = 1)
        simp only [Nat.add_sub_cancel, markedCount]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ⟨π, A⟩ hmem hP
        have hm := (mem_filter.mp hmem).2; dsimp only at hm hP
        rcases hm with ⟨_, _, hcard⟩
        rcases hP.2.2 with ⟨hne, hnot⟩
        have hAuniv : A = Finset.univ := Finset.eq_univ_of_card A (by simp; omega)
        exact hnot (hAuniv ▸ mem_univ _)
      | succ m =>
        simp only [Nat.add_sub_cancel]
        rw [← card_nonLeftDecMarks m k]
        -- Bijection between P3 and nonLeftDecMarks m k
        have hex_p : ∀ x ∈ P3, ∃ p : Fin (m + 2),
            IsCrossing x.1 p ∧ (∃ r, IsCrossing x.1 r ∧ r < p) ∧
            (∃ c : Fin (m + 1), c.succ = p ∧ (x.1 p).val + 1 = (x.1 c.castSucc).val) ∧
            ∀ D, IsLDS x.1 D → x.2 ∩ D = {p} := by
          intro ⟨π, A⟩ hx
          have hm := (mem_filter.mp (mem_filter.mp hx).1).2
          have hP := (mem_filter.mp hx).2
          dsimp only at hm hP
          rcases hm with ⟨hA, hAc, hcard⟩
          rcases hP with ⟨hlis, hsum, hne, hp₀_not⟩
          set p₀ := (crossingSet π).min' hne
          have hp₀ : IsCrossing π p₀ := (mem_filter.mp (Finset.min'_mem _ hne)).2
          obtain ⟨I₀, D₀, hI₀, hD₀, hp₀I, hp₀D⟩ := (mem_filter.mp (Finset.min'_mem _ hne)).2
          have hI : IsLIS π A := ⟨hA, by omega⟩
          have hIne : A ≠ I₀ := fun h => hp₀_not (h ▸ hp₀I)
          have huniqD : ∀ D₁ D₂, IsLDS π D₁ → IsLDS π D₂ → D₁ = D₂ := by
            rcases hook_unique_lis_or_lds hsum with huniqI | huniqD
            · exact (hIne (huniqI A I₀ hI hI₀)).elim
            · exact huniqD
          obtain ⟨_, hC⟩ := hook_union_eq_univ hsum hI hD₀
          obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hC
          have hp_mem : p ∈ A ∩ D₀ := hp_eq ▸ mem_singleton_self p
          have hp_cross : IsCrossing π p := ⟨A, D₀, hI, hD₀, (mem_inter.mp hp_mem).1, (mem_inter.mp hp_mem).2⟩
          have hp₀_le : p₀ ≤ p := Finset.min'_le _ p (mem_filter.mpr ⟨mem_univ p, hp_cross⟩)
          have hp₀_lt : p₀ < p := lt_of_le_of_ne hp₀_le (fun h => hp₀_not (h ▸ (mem_inter.mp hp_mem).1))
          obtain ⟨c, hc_eq, _, hor⟩ := nonleftmost_crossing_pred hsum hp_cross hp₀ hp₀_lt
          have hdec_adj : (π p).val + 1 = (π c.castSucc).val := by
            rcases hor with ⟨_, huniqI⟩ | ⟨hdec, _⟩
            · exact (hIne (huniqI A I₀ hI hI₀)).elim
            · exact hdec
          refine ⟨p, hp_cross, ⟨p₀, hp₀, hp₀_lt⟩, ⟨c, hc_eq, hdec_adj⟩, fun D hD => ?_⟩
          rw [huniqD D D₀ hD hD₀, hp_eq]
        refine Finset.card_bij (fun x hx => (x.1, Classical.choose (hex_p x hx))) ?_ ?_ ?_
        · intro ⟨π, A⟩ hx
          have hspec := Classical.choose_spec (hex_p (π, A) hx)
          have hP := (mem_filter.mp hx).2; dsimp only at hP
          rcases hP with ⟨hlis, hsum, _, _⟩
          simp only [nonLeftDecMarks, mem_filter, mem_univ, true_and]
          exact ⟨hsum, hlis, hspec.1, hspec.2.1, hspec.2.2.1⟩
        · intro ⟨π₁, A₁⟩ hx₁ ⟨π₂, A₂⟩ hx₂ heq
          have hπ : π₁ = π₂ := congrArg Prod.fst heq
          subst π₂
          have hp : Classical.choose (hex_p (π₁, A₁) hx₁) = Classical.choose (hex_p (π₁, A₂) hx₂) :=
            congrArg Prod.snd heq
          set p := Classical.choose (hex_p (π₁, A₁) hx₁)
          have h1 := Classical.choose_spec (hex_p (π₁, A₁) hx₁)
          have h2 := Classical.choose_spec (hex_p (π₁, A₂) hx₂)
          have hm1 := (mem_filter.mp (mem_filter.mp hx₁).1).2; dsimp only at hm1
          have hm2 := (mem_filter.mp (mem_filter.mp hx₂).1).2; dsimp only at hm2
          have hP1' := (mem_filter.mp hx₁).2; dsimp only at hP1'
          rcases hm1 with ⟨hA₁, _, hcard₁⟩
          rcases hm2 with ⟨hA₂, _, hcard₂⟩
          rcases hP1' with ⟨hlis, hsum, _, _⟩
          obtain ⟨D, hD⟩ := exists_isLDS π₁
          have hm1' : p ∈ A₁ ∩ D := by rw [h1.2.2.2 D hD]; exact mem_singleton_self p
          have hm2' : p ∈ A₂ ∩ D := by rw [h2.2.2.2 D hD, ← hp]; exact mem_singleton_self p
          have hIeq := (crossing_unique_pair hsum ⟨hA₁, by omega⟩ hD (mem_inter.mp hm1')
            ⟨hA₂, by omega⟩ hD (mem_inter.mp hm2')).1
          exact Prod.ext rfl hIeq
        · intro ⟨π, p⟩ hy
          have hmy := (mem_filter.mp hy).2; dsimp only at hmy
          rcases hmy with ⟨hsum, hlis, hp, ⟨r, hr, hrp⟩, ⟨c, hcp, hdec⟩⟩
          subst p
          obtain ⟨c', hc'eq, _, hor⟩ := nonleftmost_crossing_pred hsum hp hr hrp
          have hcc' : c' = c := Fin.succ_injective _ hc'eq
          subst c'
          have huniqD : ∀ D₁ D₂, IsLDS π D₁ → IsLDS π D₂ → D₁ = D₂ := by
            rcases hor with ⟨hinc, _⟩ | ⟨_, h⟩
            · omega
            · exact h
          obtain ⟨I, D, hI, hD, hpI, hpD⟩ := hp
          have hIc_dec : IsDecSubseq π Iᶜ := isDecSubseq_subset hD.1 fun x hx => by
            have hxU : x ∈ I ∪ D := (hook_union_eq_univ hsum hI hD).1 ▸ mem_univ x
            rcases mem_union.mp hxU with h | h
            · exact ((mem_compl.mp hx) h).elim
            · exact h
          have hne := crossingSet_nonempty hsum
          set p₀ := (crossingSet π).min' hne
          have hp₀_lt : p₀ < c.succ :=
            lt_of_le_of_lt (Finset.min'_le _ r (mem_filter.mpr ⟨mem_univ r, hr⟩)) hrp
          have hp₀_cross : IsCrossing π p₀ := (mem_filter.mp (Finset.min'_mem _ hne)).2
          have hp₀_in_D : p₀ ∈ D := by
            obtain ⟨_, D₀, _, hD₀, _, hp₀D₀⟩ := hp₀_cross
            rwa [huniqD D D₀ hD hD₀]
          have hp₀_not_I : p₀ ∉ I := by
            intro hp₀I
            have hinter : I ∩ D = {c.succ} := by
              obtain ⟨q, hq⟩ := Finset.card_eq_one.mp (hook_union_eq_univ hsum hI hD).2
              have hmem : c.succ ∈ I ∩ D := mem_inter.mpr ⟨hpI, hpD⟩
              rw [hq, mem_singleton] at hmem; rw [hq, hmem]
            have : p₀ ∈ I ∩ D := mem_inter.mpr ⟨hp₀I, hp₀_in_D⟩
            rw [hinter, mem_singleton] at this
            exact ne_of_lt hp₀_lt this
          have hIcard : I.card = k := by rw [hI.2, hlis]
          have hmemP3 : (π, I) ∈ P3 :=
            mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hI.1, hIc_dec, hIcard⟩,
              hlis, hsum, ⟨hne, hp₀_not_I⟩⟩
          refine ⟨(π, I), hmemP3, Prod.ext rfl ?_⟩
          have hspec := Classical.choose_spec (hex_p (π, I) hmemP3)
          have h1 := hspec.2.2.2 D hD
          have h2 : c.succ ∈ I ∩ D := mem_inter.mpr ⟨hpI, hpD⟩
          rw [h1, mem_singleton] at h2
          exact h2.symm
  have hP4 : P4.card = markedCount (n - 1) k := by
    cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        simp only [Nat.add_sub_cancel, markedCount]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ⟨π, _⟩ _ hP
        dsimp only at hP
        have := lis_le_n π; have := hP.1; omega
      | succ m =>
        simp only [Nat.add_sub_cancel]
        have hstep : markedCount (m + 1) k = (nonLeftIncMarks m (k + 1)).card := by
          rw [card_nonLeftIncMarks m (k + 1) (by omega)]; simp
        rw [hstep]
        have hex_p : ∀ x ∈ P4, ∃ p : Fin (m + 2),
            IsCrossing x.1 p ∧ (∃ r, IsCrossing x.1 r ∧ r < p) ∧
            (∃ c : Fin (m + 1), c.succ = p ∧ (x.1 c.castSucc).val + 1 = (x.1 p).val) ∧
            ∀ I, IsLIS x.1 I → I ∩ x.2ᶜ = {p} := by
          intro ⟨π, A⟩ hx
          have hm := (mem_filter.mp (mem_filter.mp hx).1).2
          have hP := (mem_filter.mp hx).2
          dsimp only at hm hP
          rcases hm with ⟨hA, hAc, hcard⟩
          rcases hP with ⟨hlis, hsum, hne, hp₀_not⟩
          set p₀ := (crossingSet π).min' hne
          have hp₀ : IsCrossing π p₀ := (mem_filter.mp (Finset.min'_mem _ hne)).2
          obtain ⟨I₀, D₀, hI₀, hD₀, hp₀I, hp₀D⟩ := (mem_filter.mp (Finset.min'_mem _ hne)).2
          have hD : IsLDS π Aᶜ := ⟨hAc, by
            have htot : A.card + Aᶜ.card = m + 2 := by rw [Finset.card_add_card_compl, Fintype.card_fin]
            omega⟩
          have hDne : Aᶜ ≠ D₀ := fun h => hp₀_not (h ▸ hp₀D)
          have huniqI : ∀ I₁ I₂, IsLIS π I₁ → IsLIS π I₂ → I₁ = I₂ := by
            rcases hook_unique_lis_or_lds hsum with huniqI | huniqD
            · exact huniqI
            · exact (hDne (huniqD Aᶜ D₀ hD hD₀)).elim
          obtain ⟨_, hC⟩ := hook_union_eq_univ hsum hI₀ hD
          obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hC
          have hp_mem : p ∈ I₀ ∩ Aᶜ := hp_eq ▸ mem_singleton_self p
          have hp_cross : IsCrossing π p := ⟨I₀, Aᶜ, hI₀, hD, (mem_inter.mp hp_mem).1, (mem_inter.mp hp_mem).2⟩
          have hp₀_le : p₀ ≤ p := Finset.min'_le _ p (mem_filter.mpr ⟨mem_univ p, hp_cross⟩)
          have hp₀_lt : p₀ < p := lt_of_le_of_ne hp₀_le (fun h => hp₀_not (h ▸ (mem_inter.mp hp_mem).2))
          obtain ⟨c, hc_eq, _, hor⟩ := nonleftmost_crossing_pred hsum hp_cross hp₀ hp₀_lt
          have hinc_adj : (π c.castSucc).val + 1 = (π p).val := by
            rcases hor with ⟨hinc, _⟩ | ⟨_, huniqD⟩
            · exact hinc
            · exact (hDne (huniqD Aᶜ D₀ hD hD₀)).elim
          refine ⟨p, hp_cross, ⟨p₀, hp₀, hp₀_lt⟩, ⟨c, hc_eq, hinc_adj⟩, fun I hI => ?_⟩
          rw [huniqI I I₀ hI hI₀, hp_eq]
        refine Finset.card_bij (fun x hx => (x.1, Classical.choose (hex_p x hx))) ?_ ?_ ?_
        · intro ⟨π, A⟩ hx
          have hspec := Classical.choose_spec (hex_p (π, A) hx)
          have hP := (mem_filter.mp hx).2; dsimp only at hP
          rcases hP with ⟨hlis, hsum, _, _⟩
          simp only [nonLeftIncMarks, mem_filter, mem_univ, true_and]
          exact ⟨hsum, hlis, hspec.1, hspec.2.1, hspec.2.2.1⟩
        · intro ⟨π₁, A₁⟩ hx₁ ⟨π₂, A₂⟩ hx₂ heq
          have hπ : π₁ = π₂ := congrArg Prod.fst heq
          subst π₂
          have hp : Classical.choose (hex_p (π₁, A₁) hx₁) = Classical.choose (hex_p (π₁, A₂) hx₂) :=
            congrArg Prod.snd heq
          set p := Classical.choose (hex_p (π₁, A₁) hx₁)
          have h1 := Classical.choose_spec (hex_p (π₁, A₁) hx₁)
          have h2 := Classical.choose_spec (hex_p (π₁, A₂) hx₂)
          have hm1 := (mem_filter.mp (mem_filter.mp hx₁).1).2; dsimp only at hm1
          have hm2 := (mem_filter.mp (mem_filter.mp hx₂).1).2; dsimp only at hm2
          have hP1' := (mem_filter.mp hx₁).2; dsimp only at hP1'
          rcases hm1 with ⟨_, hAc₁, hcard₁⟩
          rcases hm2 with ⟨_, hAc₂, hcard₂⟩
          rcases hP1' with ⟨hlis, hsum, _, _⟩
          obtain ⟨I, hI⟩ := exists_isLIS π₁
          have hD₁ : IsLDS π₁ A₁ᶜ := ⟨hAc₁, by
            have htot : A₁.card + A₁ᶜ.card = m + 2 := by rw [Finset.card_add_card_compl, Fintype.card_fin]
            omega⟩
          have hD₂ : IsLDS π₁ A₂ᶜ := ⟨hAc₂, by
            have htot : A₂.card + A₂ᶜ.card = m + 2 := by rw [Finset.card_add_card_compl, Fintype.card_fin]
            omega⟩
          have hm1' : p ∈ I ∩ A₁ᶜ := by rw [h1.2.2.2 I hI]; exact mem_singleton_self p
          have hm2' : p ∈ I ∩ A₂ᶜ := by rw [h2.2.2.2 I hI, ← hp]; exact mem_singleton_self p
          have hDeq := (crossing_unique_pair hsum hI hD₁ (mem_inter.mp hm1')
            hI hD₂ (mem_inter.mp hm2')).2
          exact Prod.ext rfl (compl_injective hDeq)
        · intro ⟨π, p⟩ hy
          have hmy := (mem_filter.mp hy).2; dsimp only at hmy
          rcases hmy with ⟨hsum, hlis, hp, ⟨r, hr, hrp⟩, ⟨c, hcp, hinc⟩⟩
          subst p
          obtain ⟨c', hc'eq, _, hor⟩ := nonleftmost_crossing_pred hsum hp hr hrp
          have hcc' : c' = c := Fin.succ_injective _ hc'eq
          subst c'
          have huniqI : ∀ I₁ I₂, IsLIS π I₁ → IsLIS π I₂ → I₁ = I₂ := by
            rcases hor with ⟨_, h⟩ | ⟨hdec, _⟩
            · exact h
            · omega
          obtain ⟨I, D, hI, hD, hpI, hpD⟩ := hp
          have hDc_inc : IsIncSubseq π Dᶜ := isIncSubseq_subset hI.1 fun x hx => by
            have hxU : x ∈ I ∪ D := (hook_union_eq_univ hsum hI hD).1 ▸ mem_univ x
            rcases mem_union.mp hxU with h | h
            · exact h
            · exact ((mem_compl.mp hx) h).elim
          have hDc_card : Dᶜ.card = k := by
            have htot : D.card + Dᶜ.card = m + 2 := by rw [Finset.card_add_card_compl, Fintype.card_fin]
            rw [hD.2] at htot; omega
          have hne := crossingSet_nonempty hsum
          set p₀ := (crossingSet π).min' hne
          have hp₀_lt : p₀ < c.succ :=
            lt_of_le_of_lt (Finset.min'_le _ r (mem_filter.mpr ⟨mem_univ r, hr⟩)) hrp
          have hp₀_cross : IsCrossing π p₀ := (mem_filter.mp (Finset.min'_mem _ hne)).2
          have hp₀_in_I : p₀ ∈ I := by
            obtain ⟨I₀, _, hI₀, _, hp₀I₀, _⟩ := hp₀_cross
            rwa [huniqI I I₀ hI hI₀]
          have hp₀_not_D : p₀ ∉ D := by
            intro hp₀D
            have hinter : I ∩ D = {c.succ} := by
              obtain ⟨q, hq⟩ := Finset.card_eq_one.mp (hook_union_eq_univ hsum hI hD).2
              have hmem : c.succ ∈ I ∩ D := mem_inter.mpr ⟨hpI, hpD⟩
              rw [hq, mem_singleton] at hmem; rw [hq, hmem]
            have : p₀ ∈ I ∩ D := mem_inter.mpr ⟨hp₀_in_I, hp₀D⟩
            rw [hinter, mem_singleton] at this
            exact ne_of_lt hp₀_lt this
          have hmemP4 : (π, Dᶜ) ∈ P4 :=
            mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hDc_inc,
              by simpa [compl_compl] using hD.1, hDc_card⟩,
              hlis, hsum, ⟨hne, by simpa [compl_compl] using hp₀_not_D⟩⟩
          refine ⟨(π, Dᶜ), hmemP4, Prod.ext rfl ?_⟩
          have hspec := Classical.choose_spec (hex_p (π, Dᶜ) hmemP4)
          have h1 := hspec.2.2.2 I hI
          simp only [compl_compl] at h1
          have h2 : c.succ ∈ I ∩ D := mem_inter.mpr ⟨hpI, hpD⟩
          rw [h1, mem_singleton] at h2
          simpa using h2.symm
  -- Combine all 4 disjoint pieces
  have hcard_All : All.card = P1.card + P2.card + P3.card + P4.card := by
    rw [hcover,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hd14, hd24⟩, hd34⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
      Finset.card_union_of_disjoint hd12]
  rw [hcard_All, hP1, hP2, hP3, hP4]
  ring

/-! ## 6. Theorem 1.1: Exact Double Sum and One-Step Generating-Polynomial Recurrence -/

/-- Generating polynomial `Z_n(x) = ∑_{k=1}^n markedCount n k * x^{k - 1}` (with `Z_0 = 0`). -/
noncomputable def markedPoly (R : Type*) [Semiring R] : ℕ → Polynomial R
  | 0 => 0
  | n + 1 => ∑ k ∈ Finset.Icc 1 (n + 1), Polynomial.C (markedCount (n + 1) k : R) * Polynomial.X ^ (k - 1)

@[simp]
lemma markedPoly_coeff (R : Type*) [Semiring R] (n j : ℕ) :
    (markedPoly R n).coeff j = (markedCount n (j + 1) : R) := by
  cases n with
  | zero => simp [markedPoly, markedCount]
  | succ m =>
    simp only [markedPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hjm : j ≤ m
    · rw [Finset.sum_eq_single (j + 1)]
      · simp
      · intro k hk hne
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have : j ≠ k - 1 := by omega
        simp [this]
      · intro hnot
        exfalso; apply hnot; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rw [Finset.sum_eq_zero]
      · simp [markedCount_eq_zero_of_gt (by omega : m + 1 < j + 1)]
      · intro k hk
        have hkm : k ≤ m + 1 := (Finset.mem_Icc.mp hk).2
        have : j ≠ k - 1 := by omega
        simp [this]

/-- Strehl's refined recurrence in polynomial form:
`Z_n(x) = H_{n - 1}(x) + (1 + x) Z_{n - 1}(x)` for all `n ≥ 1`. -/
theorem markedPoly_rec (R : Type*) [CommSemiring R] (n : ℕ) (hn : 1 ≤ n) :
    markedPoly R n = hookPoly R (n - 1) + (1 + Polynomial.X) * markedPoly R (n - 1) := by
  ext j
  simp only [Polynomial.coeff_add, one_add_mul, markedPoly_coeff, hookPoly_coeff]
  cases j with
  | zero =>
    simp only [Polynomial.coeff_X_mul_zero, add_zero]
    have h := markedCount_rec n 1 hn (by omega)
    simp only [Nat.sub_self, markedCount_eq_zero_of_zero, add_zero] at h
    have hcast := congrArg (Nat.cast (R := R)) h
    push_cast at hcast ⊢
    exact hcast
  | succ j =>
    rw [Polynomial.coeff_X_mul, markedPoly_coeff]
    have h := markedCount_rec n (j + 2) hn (by omega)
    simp only [show j + 2 - 1 = j + 1 by omega] at h
    have hcast := congrArg (Nat.cast (R := R)) h
    push_cast at hcast ⊢
    rw [hcast]; ring

/-- Closed-form iterated expression for `Z_n(x)`:
`Z_n(x) = ∑_{m=0}^{n-1} (1 + x)^{n - 1 - m} H_m(x)`. -/
lemma markedPoly_iterated (R : Type*) [CommSemiring R] (n : ℕ) :
    markedPoly R n = ∑ m ∈ Finset.range n, (1 + Polynomial.X) ^ (n - 1 - m) * hookPoly R m := by
  induction n with
  | zero => simp [markedPoly]
  | succ n ih =>
    rw [markedPoly_rec R (n + 1) (Nat.succ_pos n), Nat.add_sub_cancel, ih,
      Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro m hm
    have hmn : m < n := Finset.mem_range.mp hm
    rw [← mul_assoc, ← pow_succ', show n - 1 - m + 1 = n - m by omega]

/-- Exact double-sum formula for `markedCount (n - 1) k` (`n ≥ 1`, `1 ≤ k ≤ n`). -/
lemma markedCount_double_sum (n k : ℕ) (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    markedCount (n - 1) k =
      ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range (n - k),
        ((n - 2 - i - j).choose (k - 1 - i)) * ((i + j).choose i) ^ 2 := by
  have hpoly := congrArg (fun P : Polynomial ℕ => P.coeff (k - 1)) (markedPoly_iterated ℕ (n - 1))
  rw [markedPoly_coeff, Nat.cast_id, show k - 1 + 1 = k by omega] at hpoly
  rw [hpoly, Polynomial.finsetSum_coeff]
  -- Extract coeff (k - 1) of (1 + X)^(n - 2 - m) * H_m(X)
  have hterm : ∀ m ∈ Finset.range (n - 1),
      (((1 + Polynomial.X : Polynomial ℕ) ^ (n - 1 - 1 - m)) * hookPoly ℕ m).coeff (k - 1) =
        ∑ i ∈ Finset.range (m + 1),
          (if i ≤ k - 1 then (n - 2 - m).choose (k - 1 - i) * (m.choose i) ^ 2 else 0) := by
    intro m _
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hpow : ∀ r, ((1 + Polynomial.X : Polynomial ℕ) ^ (n - 2 - m)).coeff r =
        (n - 2 - m).choose r := by
      intro r
      rw [add_comm, Polynomial.coeff_X_add_one_pow]; simp
    have hsum1 : ∑ a ∈ Finset.range (k - 1 + 1),
        ((1 + Polynomial.X : Polynomial ℕ) ^ (n - 1 - 1 - m)).coeff (k - 1 - a) *
          (hookPoly ℕ m).coeff a =
        ∑ a ∈ Finset.range (k - 1 + 1),
          (n - 2 - m).choose (k - 1 - a) * (m.choose a) ^ 2 := by
      apply Finset.sum_congr rfl
      intro a _
      rw [show n - 1 - 1 - m = n - 2 - m by omega, hpow, hookPoly_coeff, Nat.cast_id]
    have hswap : ∑ x ∈ Finset.range (k - 1 + 1),
        ((1 + Polynomial.X : Polynomial ℕ) ^ (n - 1 - 1 - m)).coeff x *
          (hookPoly ℕ m).coeff (k - 1 - x) =
        ∑ a ∈ Finset.range (k - 1 + 1),
          ((1 + Polynomial.X : Polynomial ℕ) ^ (n - 1 - 1 - m)).coeff (k - 1 - a) *
            (hookPoly ℕ m).coeff a := by
      rw [← Finset.sum_range_reflect (fun a =>
        ((1 + Polynomial.X : Polynomial ℕ) ^ (n - 1 - 1 - m)).coeff (k - 1 - a) *
          (hookPoly ℕ m).coeff a) (k - 1 + 1)]
      apply Finset.sum_congr rfl
      intro x hx
      have hxk : x ≤ k - 1 := by simp only [Finset.mem_range] at hx; omega
      rw [show k - 1 + 1 - 1 - x = k - 1 - x by omega, show k - 1 - (k - 1 - x) = x by omega]
    rw [hswap, hsum1]
    -- Restrict/extend sum between range k and range (m + 1)
    have h1 : ∑ a ∈ Finset.range (k - 1 + 1), (n - 2 - m).choose (k - 1 - a) * (m.choose a) ^ 2 =
        ∑ a ∈ Finset.range (max k (m + 1)),
          if a ≤ k - 1 then (n - 2 - m).choose (k - 1 - a) * (m.choose a) ^ 2 else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    have h2 : ∑ i ∈ Finset.range (m + 1),
          (if i ≤ k - 1 then (n - 2 - m).choose (k - 1 - i) * (m.choose i) ^ 2 else 0) =
        ∑ i ∈ Finset.range (max k (m + 1)),
          if i ≤ k - 1 then (n - 2 - m).choose (k - 1 - i) * (m.choose i) ^ 2 else 0 := by
      apply Finset.sum_subset (Finset.range_mono (le_max_right k (m + 1)))
      intro i _ hnot
      simp only [Finset.mem_range, not_lt] at hnot
      split_ifs with hi
      · rw [Nat.choose_eq_zero_of_lt (by omega : m < i)]; simp
      · rfl
    rw [h1, h2]
  rw [Finset.sum_congr rfl hterm]
  -- Reindex (m, i) with 0 ≤ i ≤ m ≤ n - 2, i < k, m - i < n - k to (i, j) with m = i + j
  rw [Finset.sum_sigma', Finset.sum_sigma']
  have hfilt_eq :
      ∑ p ∈ (Finset.range (n - 1)).sigma (fun m => Finset.range (m + 1)),
        (if p.2 ≤ k - 1 then (n - 2 - p.1).choose (k - 1 - p.2) * (p.1.choose p.2) ^ 2 else 0) =
      ∑ p ∈ ((Finset.range (n - 1)).sigma (fun m => Finset.range (m + 1))).filter
        (fun p => p.2 < k ∧ p.1 - p.2 < n - k),
        (n - 2 - p.1).choose (k - 1 - p.2) * (p.1.choose p.2) ^ 2 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ⟨m, i⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    dsimp only
    split_ifs with h1 h2 h2
    · rfl
    · have hgt : n - 2 - m < k - 1 - i := by omega
      rw [Nat.choose_eq_zero_of_lt hgt]; simp
    · omega
    · rfl
  rw [hfilt_eq]
  refine Finset.sum_nbij'
    (fun p => ⟨p.2, p.1 - p.2⟩)
    (fun q => ⟨q.1 + q.2, q.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro ⟨m, i⟩ hp
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · intro ⟨i, j⟩ hq
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hq ⊢
    omega
  · intro ⟨m, i⟩ hp
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hp
    refine Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)
  · intro ⟨i, j⟩ _
    refine Sigma.ext rfl (heq_of_eq (by dsimp only; omega))
  · intro ⟨m, i⟩ hp
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hp
    dsimp only
    have h1 : i + (m - i) = m := by omega
    have h2 : n - 2 - i - (m - i) = n - 2 - m := by omega
    rw [h1, h2]

/-- **Proposition 2.5 in generating-polynomial form:**
For every `n ≥ 1` over any commutative ring `R`,
`L_n(x) = H_n(x) - H_{n - 1}(x) - 2 x Z_{n - 1}(x)`. -/
theorem lisPoly_eq_sub (R : Type*) [CommRing R] (n : ℕ) (hn : 1 ≤ n) :
    lisPoly R n =
      hookPoly R n - hookPoly R (n - 1) - 2 * Polynomial.X * markedPoly R (n - 1) := by
  ext k
  rw [lisPoly_coeff_eq R hn k]
  simp only [Polynomial.coeff_sub, hookPoly_coeff, mul_assoc, Polynomial.coeff_ofNat_mul]
  cases k with
  | zero =>
    simp [skewMergedLisCount_eq_zero_of_zero hn]
  | succ j =>
    rw [Polynomial.coeff_X_mul, markedPoly_coeff]
    by_cases hjn : j + 1 ≤ n
    · have h := two_coloring_identity n (j + 1) hn (by omega) hjn
      have hcast := congrArg (Nat.cast (R := R)) h
      push_cast at hcast ⊢
      linear_combination -hcast
    · have hgt : n < j + 1 := by omega
      have hgt1 : n - 1 < j + 1 := by omega
      rw [skewMergedLisCount_eq_zero_of_gt hgt,
        Nat.choose_eq_zero_of_lt hgt, Nat.choose_eq_zero_of_lt hgt1,
        markedCount_eq_zero_of_gt hgt1]
      simp

/-- **Theorem 1.1 (Part A, exact closed-form double sum in `ℕ`):**
For every `n ≥ 1` and `1 ≤ k ≤ n`,
`skewMergedLisCount n k + C(n - 1, k)^2 + 2 * ∑_{i=0}^{k-1} ∑_{j=0}^{n-k-1} C(n - 2 - i - j, k - 1 - i) C(i + j, i)^2 = C(n, k)^2`. -/
theorem skewMergedLisCount_formula_nat (n k : ℕ) (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    skewMergedLisCount n k + ((n - 1).choose k) ^ 2 +
      2 * ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range (n - k),
        ((n - 2 - i - j).choose (k - 1 - i)) * ((i + j).choose i) ^ 2 =
      (n.choose k) ^ 2 := by
  rw [← markedCount_double_sum n k hn hk1 hkn]
  exact (two_coloring_identity n k hn hk1 hkn).symm

/-- **Theorem 1.1 (Part A, exact closed-form double sum in `ℤ`):**
For every `n ≥ 1` and `1 ≤ k ≤ n`,
`s_{n,k} = C(n, k)^2 - C(n - 1, k)^2 - 2 * ∑_{i=0}^{k-1} ∑_{j=0}^{n-k-1} C(n - 2 - i - j, k - 1 - i) C(i + j, i)^2`. -/
theorem skewMergedLisCount_formula_int (n k : ℕ) (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (skewMergedLisCount n k : ℤ) =
      ((n.choose k : ℤ) ^ 2) - (((n - 1).choose k : ℤ) ^ 2) -
        2 * ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range (n - k),
          (((n - 2 - i - j).choose (k - 1 - i) : ℤ) * (((i + j).choose i : ℤ) ^ 2)) := by
  have h := skewMergedLisCount_formula_nat n k hn hk1 hkn
  have hcast := congrArg (Nat.cast (R := ℤ)) h
  push_cast at hcast
  linarith

/-- **Theorem 1.1 (Part B, one-step generating-polynomial recurrence):**
For every `n ≥ 2` over any commutative ring `R`,
`L_n(x) - (1 + x) L_{n - 1}(x) = H_n(x) - (2 + x) H_{n - 1}(x) + (1 - x) H_{n - 2}(x)`. -/
theorem lisPoly_recurrence (R : Type*) [CommRing R] (n : ℕ) (hn : 2 ≤ n) :
    lisPoly R n - (1 + Polynomial.X) * lisPoly R (n - 1) =
      hookPoly R n - (2 + Polynomial.X) * hookPoly R (n - 1) +
        (1 - Polynomial.X) * hookPoly R (n - 2) := by
  have h1 := lisPoly_eq_sub R n (by omega)
  have h2 := lisPoly_eq_sub R (n - 1) (by omega)
  have hZ := markedPoly_rec R (n - 1) (by omega)
  rw [show n - 1 - 1 = n - 2 by omega] at h2 hZ
  rw [h1, h2, hZ]
  ring

end SkewMergedLIS
