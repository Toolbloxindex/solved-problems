import OMAStatements.S_mo_136499

-- Partial sums of partitions
-- Credit to @Toolbloxindex

open scoped BigOperators
open Equiv Equiv.Perm Finset OMA.S_mo_136499

namespace OMA.Mo136499

-- Lift a submultiset through a map while retaining the original multiplicities.
private lemma submap {α β : Type*} (f : α → β) (s : Multiset α) :
    ∀ b ≤ s.map f, ∃ t ≤ s, t.map f = b := by
  classical
  induction s using Multiset.induction_on with
  | empty =>
      intro b h
      simp only [Multiset.map_zero, le_zero_iff] at h
      exact ⟨0, le_rfl, by simp [h]⟩
  | cons a s ih =>
      intro b h
      by_cases ha : f a ∈ b
      · have hb := Multiset.cons_erase ha
        have h' : b.erase (f a) ≤ s.map f := by
          rwa [Multiset.map_cons, ← hb, Multiset.cons_le_cons_iff] at h
        obtain ⟨t, ht, he⟩ := ih _ h'
        refine ⟨a ::ₘ t, Multiset.cons_le_cons a ht, ?_⟩
        rw [Multiset.map_cons, he, hb]
      · have h' : b ≤ s.map f := by
          rw [Multiset.le_iff_count] at h ⊢
          intro x
          by_cases hx : x = f a
          · subst x
            simp [Multiset.count_eq_zero.mpr ha]
          · simpa [Multiset.map_cons, Multiset.count_cons, hx, Ne.symm hx] using h x
        obtain ⟨t, ht, he⟩ := ih _ h'
        exact ⟨t, ht.trans (Multiset.le_cons_self _ _), he⟩

private def fixed {n : ℕ} (σ : Perm (Fin n)) : Finset (Fin n) :=
  univ \ σ.support

private lemma mem_fixed {n : ℕ} (σ : Perm (Fin n)) (x : Fin n) :
    x ∈ fixed σ ↔ σ x = x := by simp [fixed, Perm.mem_support]

private lemma card_fixed {n : ℕ} (σ : Perm (Fin n)) :
    (fixed σ).card = n - σ.cycleType.sum := by
  rw [fixed, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, Perm.sum_cycleType]

private def fullPartition {n : ℕ} (σ : Perm (Fin n)) : Nat.Partition n where
  parts := σ.cycleType + Multiset.replicate (n - σ.cycleType.sum) 1
  parts_pos := by
    intro k hk
    rcases Multiset.mem_add.mp hk with hk | hk
    · exact lt_of_lt_of_le (by decide) (Perm.two_le_of_mem_cycleType hk)
    · have := Multiset.eq_of_mem_replicate hk
      omega
  parts_sum := by
    have h : σ.cycleType.sum ≤ n := by
      simpa [Perm.sum_cycleType] using Finset.card_le_univ σ.support
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    omega

-- Each nontrivial cycle and each fixed point contributes one block.
private def indices {n : ℕ} (σ : Perm (Fin n)) :
    Finset (Perm (Fin n) ⊕ Fin n) :=
  σ.cycleFactorsFinset.disjSum (fixed σ)

private def block {n : ℕ} : Perm (Fin n) ⊕ Fin n → Finset (Fin n)
  | .inl ρ => ρ.support
  | .inr x => {x}

private lemma index_parts {n : ℕ} (σ : Perm (Fin n)) :
    (indices σ).val.map (fun i => (block i).card) = (fullPartition σ).parts := by
  rw [indices, Finset.val_disjSum, Multiset.disjSum, Multiset.map_add, Multiset.map_map, Multiset.map_map]
  change σ.cycleType + (fixed σ).val.map (Function.const (Fin n) (1 : ℕ)) = _
  rw [Multiset.map_const, ← Finset.card_def, card_fixed]
  rfl

private lemma block_closed {n : ℕ} {σ : Perm (Fin n)}
    {i : Perm (Fin n) ⊕ Fin n} (hi : i ∈ indices σ) {x : Fin n}
    (hx : x ∈ block i) : σ x ∈ block i := by
  cases i with
  | inl ρ =>
      have hρ : ρ ∈ σ.cycleFactorsFinset := by simpa [indices] using hi
      change x ∈ ρ.support at hx
      change σ x ∈ ρ.support
      rw [← (Perm.mem_cycleFactorsFinset_iff.mp hρ).2 x hx]
      simpa using hx
  | inr y =>
      have hy : y ∈ fixed σ := by simpa [indices] using hi
      simp only [block, Finset.mem_singleton] at hx ⊢
      simpa [hx] using (mem_fixed σ y).mp hy

private lemma blocks_disjoint {n : ℕ} (σ : Perm (Fin n)) :
    (↑(indices σ) : Set (Perm (Fin n) ⊕ Fin n)).PairwiseDisjoint block := by
  intro i hi j hj hij
  change i ∈ indices σ at hi
  change j ∈ indices σ at hj
  cases i with
  | inl ρ =>
      have hρ : ρ ∈ σ.cycleFactorsFinset := by simpa [indices] using hi
      cases j with
      | inl τ =>
          have hτ : τ ∈ σ.cycleFactorsFinset := by simpa [indices] using hj
          exact Perm.disjoint_iff_disjoint_support.mp
            (σ.cycleFactorsFinset_pairwise_disjoint hρ hτ (fun e => hij (congrArg Sum.inl e)))
      | inr y =>
          have hy : y ∈ fixed σ := by simpa [indices] using hj
          apply Finset.disjoint_left.mpr
          intro x hx hxy
          simp only [block, Finset.mem_singleton] at hxy
          subst x
          have hr := (Perm.mem_cycleFactorsFinset_iff.mp hρ).2 y hx
          exact (Perm.mem_support.mp hx) (hr.trans ((mem_fixed σ y).mp hy))
  | inr x =>
      have hx : x ∈ fixed σ := by simpa [indices] using hi
      cases j with
      | inl τ =>
          have hτ : τ ∈ σ.cycleFactorsFinset := by simpa [indices] using hj
          apply Finset.disjoint_left.mpr
          intro y hy hyτ
          simp only [block, Finset.mem_singleton] at hy
          subst y
          have ht := (Perm.mem_cycleFactorsFinset_iff.mp hτ).2 x hyτ
          exact (Perm.mem_support.mp hyτ) (ht.trans ((mem_fixed σ x).mp hx))
      | inr y =>
          apply Finset.disjoint_left.mpr
          intro z hx' hy'
          simp only [block, Finset.mem_singleton] at hx' hy'
          exact hij (congrArg Sum.inr (hx'.symm.trans hy'))

private lemma sameCycle_mem {n : ℕ} {σ : Perm (Fin n)} {a : Finset (Fin n)}
    (ha : a.image σ = a) {x y : Fin n} (hx : x ∈ a)
    (hxy : σ.SameCycle x y) : y ∈ a := by
  have hf : ∀ z ∈ a, σ z ∈ a := fun z hz => ha ▸ Finset.mem_image_of_mem σ hz
  have hb : ∀ z ∈ a, σ⁻¹ z ∈ a := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (ha.symm ▸ hz)
    simpa using hw
  obtain ⟨k, rfl⟩ := hxy
  induction k using Int.induction_on with
  | zero => simpa
  | succ k ih =>
      rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]
      exact hf _ ih
  | pred k ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg, zpow_one, Perm.mul_apply]
      exact hb _ ih

private lemma block_union_card {n : ℕ} {σ : Perm (Fin n)}
    {s : Finset (Perm (Fin n) ⊕ Fin n)} (hs : s ⊆ indices σ) :
    (s.biUnion block).card = (s.val.map (fun i => (block i).card)).sum := by
  rw [Finset.card_biUnion (fun _ hi _ hj h => blocks_disjoint σ (hs hi) (hs hj) h)]
  rfl

-- An invariant set consists of whole blocks.
private lemma invariant_card_iff {n : ℕ} (σ : Perm (Fin n)) (k : ℕ) :
    (∃ a : Finset (Fin n), a.image σ = a ∧ a.card = k) ↔
      ∃ b : Multiset ℕ, b ≤ (fullPartition σ).parts ∧ b.sum = k := by
  classical
  constructor
  · rintro ⟨a, ha, rfl⟩
    let s := (indices σ).filter (fun i => block i ⊆ a)
    have hs : s ⊆ indices σ := Finset.filter_subset _ _
    have hu : s.biUnion block = a := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
        exact (Finset.mem_filter.mp hi).2 hxi
      · intro hx
        by_cases hm : x ∈ σ.support
        · apply Finset.mem_biUnion.mpr
          refine ⟨Sum.inl (σ.cycleOf x), Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
          · simpa [indices] using Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hm
          · intro y hy
            exact sameCycle_mem ha hx (Perm.mem_support_cycleOf_iff.mp hy).1
          · exact Perm.mem_support_cycleOf_iff.mpr ⟨Perm.SameCycle.refl _ _, hm⟩
        · apply Finset.mem_biUnion.mpr
          refine ⟨Sum.inr x, Finset.mem_filter.mpr ⟨?_, ?_⟩, by simp [block]⟩
          · simp [indices, fixed, hm]
          · simpa [block] using hx
    refine ⟨s.val.map (fun i => (block i).card), ?_, ?_⟩
    · rw [← index_parts σ]
      exact Multiset.map_le_map (Finset.val_le_iff.mpr hs)
    · rw [← block_union_card hs, hu]
  · rintro ⟨b, hb, rfl⟩
    rw [← index_parts σ] at hb
    obtain ⟨t, ht, he⟩ := submap _ _ _ hb
    let s : Finset (Perm (Fin n) ⊕ Fin n) :=
      ⟨t, Multiset.nodup_of_le ht (indices σ).nodup⟩
    have hs : s ⊆ indices σ := Finset.val_le_iff.mp ht
    refine ⟨s.biUnion block, ?_, (block_union_card hs).trans (congrArg Multiset.sum he)⟩
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨i, hi, hyi⟩ := Finset.mem_biUnion.mp hy
      exact Finset.mem_biUnion.mpr ⟨i, hi, block_closed (hs hi) hyi⟩
    · rw [Finset.card_image_of_injective _ σ.injective]

private lemma share_iff {n : ℕ} (σ τ : Perm (Fin n)) :
    ShareFixedSize σ τ ↔ ShareSubsum (fullPartition σ) (fullPartition τ) := by
  constructor
  · rintro ⟨a, b, ha, hb, hpos, hlt, he⟩
    obtain ⟨x, hx, hxa⟩ := (invariant_card_iff σ a.card).mp ⟨a, ha, rfl⟩
    obtain ⟨y, hy, hyb⟩ := (invariant_card_iff τ b.card).mp ⟨b, hb, rfl⟩
    exact ⟨x, y, hx, hy, hxa ▸ hpos, hxa ▸ hlt, hxa.trans (he.trans hyb.symm)⟩
  · rintro ⟨x, y, hx, hy, hpos, hlt, he⟩
    obtain ⟨a, ha, hax⟩ := (invariant_card_iff σ x.sum).mpr ⟨x, hx, rfl⟩
    obtain ⟨b, hb, hby⟩ := (invariant_card_iff τ y.sum).mpr ⟨y, hy, rfl⟩
    exact ⟨a, b, ha, hb, hax ▸ hpos, hax ▸ hlt, hax.trans (he.trans hby.symm)⟩


private def denom {n : ℕ} (p : Nat.Partition n) : ℕ :=
  ∏ k ∈ p.parts.toFinset, k ^ p.parts.count k * (p.parts.count k).factorial

private lemma denom_partition {n : ℕ} (σ : Perm (Fin n)) :
    denom (fullPartition σ) =
      (n - σ.cycleType.sum).factorial * σ.cycleType.prod *
        ∏ j ∈ σ.cycleType.toFinset, (σ.cycleType.count j).factorial := by
  let m := σ.cycleType
  let r := n - m.sum
  let a := m + Multiset.replicate r 1
  let f := fun j : ℕ => j ^ a.count j * (a.count j).factorial
  have hnot : 1 ∉ m := fun h => by
    have := Perm.two_le_of_mem_cycleType h
    omega
  have h1 : f 1 = r.factorial := by
    simp [f, a, Multiset.count_add, Multiset.count_eq_zero.mpr hnot, Multiset.count_replicate]
  have hprod :
      (∏ j ∈ m.toFinset, f j) = m.prod * ∏ j ∈ m.toFinset, (m.count j).factorial := by
    rw [Finset.prod_multiset_count m, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    have hj1 : j ≠ 1 := fun e => hnot (e ▸ Multiset.mem_toFinset.mp hj)
    simp [f, a, Multiset.count_add, Multiset.count_replicate, Ne.symm hj1]
  change (∏ j ∈ a.toFinset, f j) = r.factorial * m.prod * _
  calc
    _ = ∏ j ∈ insert 1 m.toFinset, f j := by
      apply Finset.prod_subset
      · intro j hj
        rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp hj) with h | h
        · exact Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr h)
        · exact Finset.mem_insert.mpr (Or.inl (Multiset.eq_of_mem_replicate h))
      · intro j _ hj
        have hzero : a.count j = 0 := Multiset.count_eq_zero.mpr (by simpa using hj)
        simp [f, hzero]
    _ = _ := by
      rw [Finset.prod_insert (fun h => hnot (Multiset.mem_toFinset.mp h)), h1, hprod, mul_assoc]

private lemma partition_surj (n : ℕ) :
    Function.Surjective (fullPartition (n := n)) := by
  intro p
  let m := p.parts.filter (fun j => j ≠ 1)
  have he : p.parts = m + Multiset.replicate (p.parts.count 1) 1 := by
    apply Multiset.ext.mpr
    intro j
    by_cases hj : j = 1
    · subst j
      simp [m, Multiset.count_add]
    · simp [m, Multiset.count_add, Multiset.count_replicate, hj, Ne.symm hj]
  have hsum : m.sum + p.parts.count 1 = n := by
    conv_rhs => rw [← p.parts_sum, he, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
  have hle : m.sum ≤ n := by omega
  have hparts : ∀ j ∈ m, 2 ≤ j := by
    intro j hj
    have hh := Multiset.mem_filter.mp hj
    have hp := p.parts_pos hh.1
    omega
  obtain ⟨σ, hσ⟩ : ∃ σ : Perm (Fin n), σ.cycleType = m := by
    have hc := Perm.card_of_cycleType_mul_eq (Fin n) m
    rw [Fintype.card_fin, if_pos ⟨hle, hparts⟩] at hc
    by_contra! h
    have hz : (Finset.univ.filter fun σ : Perm (Fin n) => σ.cycleType = m).card = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro σ hσ
      exact h σ (Finset.mem_filter.mp hσ).2
    rw [hz, zero_mul] at hc
    exact (Nat.factorial_ne_zero n) hc.symm
  refine ⟨σ, Nat.Partition.ext ?_⟩
  change σ.cycleType + Multiset.replicate (n - σ.cycleType.sum) 1 = p.parts
  rw [hσ, show n - m.sum = p.parts.count 1 by omega]
  exact he.symm

private lemma partition_filter {n : ℕ} (σ : Perm (Fin n)) :
    (fullPartition σ).parts.filter (fun j => j ≠ 1) = σ.cycleType := by
  apply Multiset.ext.mpr
  intro j
  by_cases hj : j = 1
  · subst j
    have hnot : 1 ∉ σ.cycleType := fun h => by
      have := Perm.two_le_of_mem_cycleType h
      omega
    simp [Multiset.count_eq_zero.mpr hnot]
  · simp [fullPartition, Multiset.count_add, Multiset.count_replicate,
      hj, Ne.symm hj]

-- The conjugacy-class count gives the probability of a full cycle type.
private lemma weight_eq_card {n : ℕ} (p : Nat.Partition n) :
    cycleTypeWeight p = (Nat.card {σ : Perm (Fin n) // fullPartition σ = p} : ℚ) /
      (n.factorial : ℚ) := by
  obtain ⟨σ, rfl⟩ := partition_surj n p
  have htypes (τ : Perm (Fin n)) :
      fullPartition τ = fullPartition σ ↔ IsConj σ τ := by
    rw [Perm.isConj_iff_cycleType_eq, eq_comm (a := σ.cycleType)]
    constructor
    · intro h
      have hh := congrArg (fun p : Nat.Partition n => p.parts.filter (fun j => j ≠ 1)) h
      simpa only [partition_filter] using hh
    · intro h
      apply Nat.Partition.ext
      simp [fullPartition, h]
  have hcard : Nat.card {τ : Perm (Fin n) // fullPartition τ = fullPartition σ} =
      Nat.card {τ : Perm (Fin n) // IsConj σ τ} :=
    Nat.card_congr (Equiv.subtypeEquivRight htypes)
  have hm := Perm.card_isConj_mul_eq σ
  rw [Fintype.card_fin, ← denom_partition σ] at hm
  change Nat.card {τ : Perm (Fin n) // IsConj σ τ} * denom (fullPartition σ) =
    n.factorial at hm
  rw [← hcard] at hm
  have hmQ : (Nat.card {τ : Perm (Fin n) // fullPartition τ = fullPartition σ} : ℚ) *
      (denom (fullPartition σ) : ℚ) = (n.factorial : ℚ) := by exact_mod_cast hm
  have hn : (n.factorial : ℚ) ≠ 0 := by positivity
  have hd : (denom (fullPartition σ) : ℚ) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hmQ
    exact hn hmQ.symm
  change 1 / (denom (fullPartition σ) : ℚ) = _
  exact (div_eq_div_iff hd hn).mpr (by simpa [mul_comm] using hmQ.symm)

private lemma sum_partition_fibers {α β : Type*} [Fintype α] [Fintype β]
    (g : α → β) (f : β → ℚ) :
    ∑ x, f (g x) = ∑ p, (Nat.card {x // g x = p} : ℚ) * f p := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ g (fun x => f (g x))]
  apply Finset.sum_congr rfl
  intro p _
  calc
    _ = ∑ _x ∈ Finset.univ.filter (fun x => g x = p), f p := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]

end OMA.Mo136499

open OMA.Mo136499

theorem OMA.solution : type_of% @OMA.S_mo_136499.main := by
  classical
  intro n hn
  let count (p : Nat.Partition n) : ℚ :=
    Nat.card {σ : Perm (Fin n) // fullPartition σ = p}
  let good (p q : Nat.Partition n) : ℚ := if ShareSubsum p q then 0 else 1
  have hcount :
      (Nat.card {pair : Perm (Fin n) × Perm (Fin n) //
        ¬ ShareFixedSize pair.1 pair.2} : ℚ) =
      ∑ σ : Perm (Fin n), ∑ τ : Perm (Fin n), if ShareFixedSize σ τ then 0 else 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum,
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    by_cases h : ShareFixedSize σ τ <;> simp [h]
  have hg (σ τ : Perm (Fin n)) :
      (if ShareFixedSize σ τ then (0 : ℚ) else 1) = good (fullPartition σ) (fullPartition τ) := by
    simp [good, share_iff σ τ]
  have hgroup :
      (∑ σ : Perm (Fin n), ∑ τ : Perm (Fin n), good (fullPartition σ) (fullPartition τ)) =
        ∑ p : Nat.Partition n, ∑ q : Nat.Partition n, count p * (count q * good p q) := by
    rw [sum_partition_fibers (fullPartition (n := n))
      (fun p => ∑ τ : Perm (Fin n), good p (fullPartition τ))]
    apply Finset.sum_congr rfl
    intro p _
    rw [sum_partition_fibers (fullPartition (n := n)) (good p), Finset.mul_sum]
  rw [hcount]
  simp_rw [hg]
  rw [hgroup, Finset.sum_div]
  unfold partitionProbability
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : ShareSubsum p q <;>
    simp [good, h, count, weight_eq_card, pow_two, div_mul_div_comm]
