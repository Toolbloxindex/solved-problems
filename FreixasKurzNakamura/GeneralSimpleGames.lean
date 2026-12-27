module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.Tutte
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Linarith
public import FreixasKurzNakamura.CompleteUpperBound

/-!
# General Simple Games: Exact `ν = n - 2` Threshold, First Separation at `t = 7`, and Dedekind Bounds

This module formalizes Section 5 (Theorems 1.2 and 1.3) of the paper:
- Exact kernel-verified Dedekind numbers `dedekindNum 2 = 6` and `dedekindNum 3 = 20`.
- `theorem1_3a_dedekind_upper_bound`: `t ≤ D(2r) - 1 + 2r` for every vetoer-free simple game
  with `ν = n - r`.
- `dedekindGame` and `theorem1_3b_dedekind_family`: Explicit vetoer-free, null-player-free
  non-complete simple game `G_S(n, t, r)` achieving `numTypes = t` and `ν = n - r` for all
  `r ≥ 2`, `2r + 1 ≤ t ≤ D(r) - 1 + r`, and `n ≥ t`.
- `theorem1_2a_nu_n_minus_2_bound`: Every vetoer-free simple game on `n ≥ 4` players with
  `ν = n - 2` satisfies `t ≤ 7` (Case A via Hall's Marriage Theorem; Case B via `SimpleGraph.tutte`).
- `theorem1_2c_first_separation_t7`: Exact first separation `NakC(n, 7) = n - 3 < n - 2 = NakS(n, 7)`.
- `theorem1_2d_exact_NakS_8_to_22`: Exact determination `NakS(n, t) = n - 3` for all `8 ≤ t ≤ 22`.
- `theorem1_3c_double_log_bounds`: Explicit double-logarithmic bounds on `n - NakS(n, t)` for
  all `t ≥ 16`.
-/

@[expose] public section

namespace FreixasKurzNakamura

open Finset

-- ============================================================================
-- 1. Kernel-Verified Exact Dedekind Numbers `D(2) = 6` and `D(3) = 20`
-- ============================================================================

/-- Bitmask encoding of a subset `S ⊆ Fin k` as an integer in `0 .. 2^k - 1`. -/
def subMask {k : ℕ} (S : Finset (Fin k)) : ℕ :=
  ∑ i ∈ S, 2 ^ i.val

lemma subMask_lt {k : ℕ} (S : Finset (Fin k)) : subMask S < 2 ^ k := by
  unfold subMask
  have hle : ∑ i ∈ S, 2 ^ i.val ≤ ∑ i : Fin k, 2 ^ i.val :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ S)
  have hsum : ∑ i : Fin k, 2 ^ i.val = 2 ^ k - 1 := by
    have hnb : ∑ i : Fin k, 2 ^ i.val = ∑ j ∈ Finset.range k, 2 ^ j := by
      refine Finset.sum_nbij (fun i : Fin k => i.val) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_coe.mpr (Finset.mem_range.mpr i.isLt)
      · intro i _ j _ hij; exact Fin.ext hij
      · intro j hj; exact ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [hnb, sum_two_pow_range]
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  omega

/-- Decode a bitmask `a < 2^k` back into a subset of `Fin k`. -/
def maskToSub (k a : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun i : Fin k => a.testBit i.val

lemma subMask_maskToSub (k a : ℕ) (ha : a < 2 ^ k) : subMask (maskToSub k a) = a := by
  unfold subMask maskToSub
  have hnb : ∑ i ∈ Finset.univ.filter (fun i : Fin k => a.testBit i.val), 2 ^ i.val =
      ∑ j ∈ (Finset.range k).filter (fun j => a.testBit j), 2 ^ j := by
    refine Finset.sum_nbij (fun i : Fin k => i.val) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, hi⟩)
    · intro i _ j _ hij; exact Fin.ext hij
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj
      exact ⟨⟨j, hj.1⟩, by simp [hj.2], rfl⟩
    · intro _ _; rfl
  rw [hnb]
  exact sum_two_pow_filter_testBit k a ha

/-- Bit `b` of a sum of distinct powers of `2` is `true` iff `b` lies in the index set. -/
lemma testBit_sum_two_pow (S : Finset ℕ) (b : ℕ) :
    (∑ a ∈ S, 2 ^ a).testBit b = decide (b ∈ S) := by
  let Slt := S.filter (· < b)
  let Sge := S.filter (b ≤ ·)
  let Sgt := S.filter (b < ·)
  have hSlt_sum : ∑ a ∈ Slt, 2 ^ a < 2 ^ b := by
    have hsub : Slt ⊆ Finset.range b := fun a ha =>
      Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
    have hle := Finset.sum_le_sum_of_subset (f := fun a => 2 ^ a) hsub
    rw [sum_two_pow_range] at hle
    have hpos : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    omega
  have hSgt_dvd : 2 ^ (b + 1) ∣ ∑ a ∈ Sgt, 2 ^ a := by
    refine Finset.dvd_sum fun a ha => ?_
    have hba : b + 1 ≤ a := (Finset.mem_filter.mp ha).2
    exact Nat.pow_dvd_pow 2 hba
  rcases hSgt_dvd with ⟨q, hq⟩
  have h2b_pos : 0 < 2 ^ b := Nat.two_pow_pos b
  have hsplit1 : ∑ a ∈ S, 2 ^ a = ∑ a ∈ Slt, 2 ^ a + ∑ a ∈ Sge, 2 ^ a := by
    have hdisj : Disjoint Slt Sge := Finset.disjoint_left.mpr fun a h1 h2 =>
      (Finset.mem_filter.mp h1).2.not_ge (Finset.mem_filter.mp h2).2
    have hunion : S = Slt ∪ Sge := by
      ext a; simp only [Slt, Sge, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro ha; rcases lt_or_ge a b with h | h <;> [exact Or.inl ⟨ha, h⟩; exact Or.inr ⟨ha, h⟩]
      · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
    rw [hunion, Finset.sum_union hdisj]
  have htest_def : ∀ n : ℕ, n.testBit b = decide ((n / 2 ^ b) % 2 = 1) := by
    intro n
    apply Bool.eq_iff_iff.mpr
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
  rw [htest_def, hsplit1]
  by_cases hbS : b ∈ S
  · have hSge_eq : Sge = insert b Sgt := by
      ext a; simp only [Sge, Sgt, Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro ⟨ha, hba⟩
        rcases eq_or_lt_of_le hba with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨ha, hlt⟩
      · rintro (rfl | ⟨ha, hlt⟩)
        · exact ⟨hbS, le_rfl⟩
        · exact ⟨ha, le_of_lt hlt⟩
    have hb_not_Sgt : b ∉ Sgt := by simp [Sgt]
    rw [hSge_eq, Finset.sum_insert hb_not_Sgt, hq, Nat.pow_succ]
    have hdiv : (∑ a ∈ Slt, 2 ^ a + (2 ^ b + 2 ^ b * 2 * q)) / 2 ^ b = 1 + 2 * q := by
      have hrearr : ∑ a ∈ Slt, 2 ^ a + (2 ^ b + 2 ^ b * 2 * q) =
          ∑ a ∈ Slt, 2 ^ a + 2 ^ b * (1 + 2 * q) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
      rw [hrearr, Nat.add_mul_div_left _ _ h2b_pos, Nat.div_eq_of_lt hSlt_sum, Nat.zero_add]
    rw [hdiv]
    simp [hbS]
  · have hSge_eq : Sge = Sgt := by
      ext a; simp only [Sge, Sgt, Finset.mem_filter]
      constructor
      · rintro ⟨ha, hba⟩
        refine ⟨ha, lt_of_le_of_ne hba (fun h => hbS (h ▸ ha))⟩
      · rintro ⟨ha, hlt⟩; exact ⟨ha, le_of_lt hlt⟩
    rw [hSge_eq, hq, Nat.pow_succ]
    have hdiv : (∑ a ∈ Slt, 2 ^ a + 2 ^ b * 2 * q) / 2 ^ b = 2 * q := by
      rw [Nat.mul_assoc, Nat.add_mul_div_left _ _ h2b_pos, Nat.div_eq_of_lt hSlt_sum, Nat.zero_add]
    rw [hdiv]
    simp [hbS]

lemma maskToSub_subMask {k : ℕ} (S : Finset (Fin k)) : maskToSub k (subMask S) = S := by
  ext i
  rw [maskToSub, Finset.mem_filter, and_iff_right (Finset.mem_univ i)]
  have h1 : subMask S = ∑ a ∈ S.image Fin.val, 2 ^ a := by
    unfold subMask
    rw [Finset.sum_image (fun x _ y _ h => Fin.ext h)]
  rw [h1, testBit_sum_two_pow]
  simp only [decide_eq_true_eq, Finset.mem_image]
  exact ⟨fun ⟨x, hx, hxi⟩ => Fin.ext hxi ▸ hx, fun hi => ⟨i, hi, rfl⟩⟩

/-- Boolean checker for whether a family bitmask `m < 2^(2^k)` represents a downward-closed
family on `Fin k` (checking single-bit removals `a ↦ a - 2^i`). -/
def isLowerMask (k m : ℕ) : Bool :=
  (List.range (2 ^ k)).all fun a =>
    !(m.testBit a) || (List.range k).all fun i => !(a.testBit i) || m.testBit (a - 2 ^ i)

lemma dedekindNum_eq_card_filter_isLowerMask (k : ℕ) :
    dedekindNum k = ((Finset.range (2 ^ (2 ^ k))).filter (fun m => isLowerMask k m = true)).card := by
  classical
  let famMask : Finset (Finset (Fin k)) → ℕ := fun F => ∑ S ∈ F, 2 ^ (subMask S)
  let maskToFam : ℕ → Finset (Finset (Fin k)) := fun m =>
    Finset.univ.filter fun S : Finset (Fin k) => m.testBit (subMask S)
  have hsubMask_inj : Function.Injective (subMask (k := k)) := fun S T h => by
    have := congrArg (maskToSub k) h
    rwa [maskToSub_subMask, maskToSub_subMask] at this
  have hfam_lt : ∀ F : Finset (Finset (Fin k)), famMask F < 2 ^ (2 ^ k) := by
    intro F
    unfold famMask
    have h1 : ∑ S ∈ F, 2 ^ subMask S = ∑ a ∈ F.image subMask, 2 ^ a := by
      rw [Finset.sum_image (fun x _ y _ h => hsubMask_inj h)]
    rw [h1]
    have hsub : F.image subMask ⊆ Finset.range (2 ^ k) := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨S, -, rfl⟩
      exact Finset.mem_range.mpr (subMask_lt S)
    have hle := Finset.sum_le_sum_of_subset (f := fun a => 2 ^ a) hsub
    rw [sum_two_pow_range] at hle
    have hpos : 1 ≤ 2 ^ (2 ^ k) := Nat.one_le_two_pow
    omega
  have hbit_fam : ∀ (F : Finset (Finset (Fin k))) (a : ℕ), a < 2 ^ k →
      (famMask F).testBit a = decide (maskToSub k a ∈ F) := by
    intro F a ha
    have h1 : famMask F = ∑ x ∈ F.image subMask, 2 ^ x := by
      unfold famMask
      rw [Finset.sum_image (fun x _ y _ h => hsubMask_inj h)]
    rw [h1, testBit_sum_two_pow]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Finset.mem_image]
    constructor
    · rintro ⟨S, hSF, rfl⟩
      rwa [maskToSub_subMask]
    · intro hmem
      exact ⟨maskToSub k a, hmem, subMask_maskToSub k a ha⟩
  have hfam_inv : ∀ F : Finset (Finset (Fin k)), maskToFam (famMask F) = F := by
    intro F
    ext S
    simp only [maskToFam, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hbit_fam F (subMask S) (subMask_lt S), maskToSub_subMask]
    simp
  have hmask_inv : ∀ m : ℕ, m < 2 ^ (2 ^ k) → famMask (maskToFam m) = m := by
    intro m hm
    unfold famMask maskToFam
    have hnb : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => m.testBit (subMask S)),
        2 ^ subMask S =
        ∑ a ∈ (Finset.range (2 ^ k)).filter (fun a => m.testBit a), 2 ^ a := by
      refine Finset.sum_nbij subMask ?_ ?_ ?_ ?_
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (subMask_lt S), hS⟩)
      · intro S _ T _ hST; exact hsubMask_inj hST
      · intro a ha
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha
        exact ⟨maskToSub k a, by simp [subMask_maskToSub k a ha.1, ha.2], subMask_maskToSub k a ha.1⟩
      · intro _ _; rfl
    rw [hnb]
    exact sum_two_pow_filter_testBit (2 ^ k) m hm
  have hsubMask_erase : ∀ (S : Finset (Fin k)) (i : Fin k), i ∈ S →
      subMask (S.erase i) = subMask S - 2 ^ i.val := by
    intro S i hi
    unfold subMask
    have h1 := Finset.add_sum_erase S (fun x : Fin k => 2 ^ x.val) hi
    omega
  unfold dedekindNum
  refine Finset.card_nbij' famMask maskToFam ?_ ?_ ?_ ?_
  · intro F hF
    rw [Finset.mem_coe, Finset.mem_filter] at hF
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    refine ⟨hfam_lt F, ?_⟩
    simp only [isLowerMask, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
    intro a ha
    cases hma : (famMask F).testBit a with
    | false => exact Or.inl rfl
    | true =>
      right
      intro i hi
      cases hai : a.testBit i with
      | false => exact Or.inl rfl
      | true =>
        right
        have hS : maskToSub k a ∈ F := by
          have := hbit_fam F a ha
          rw [hma] at this
          exact of_decide_eq_true this.symm
        let fi : Fin k := ⟨i, hi⟩
        have hfi_mem : fi ∈ maskToSub k a := by
          simp [maskToSub, fi, hai]
        have hS' : (maskToSub k a).erase fi ∈ F := hF.2 (Finset.erase_subset fi _) hS
        have hmask_eq : subMask ((maskToSub k a).erase fi) = a - 2 ^ i := by
          rw [hsubMask_erase _ fi hfi_mem, subMask_maskToSub k a ha]
        have hbit' := hbit_fam F (a - 2 ^ i) (lt_of_le_of_lt (Nat.sub_le a (2 ^ i)) ha)
        have hdec : maskToSub k (a - 2 ^ i) = (maskToSub k a).erase fi := by
          rw [← hmask_eq, maskToSub_subMask]
        rw [hdec] at hbit'
        simp [hbit', hS']
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hlow := hm.2
    simp only [isLowerMask, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at hlow
    have herase : ∀ (A : Finset (Fin k)) (i : Fin k), i ∈ A → A ∈ maskToFam m →
        A.erase i ∈ maskToFam m := by
      intro A i hi hA
      simp only [maskToFam, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
      have h1 := hlow (subMask A) (subMask_lt A)
      rcases h1 with hfalse | h2
      · rw [hA] at hfalse; exact absurd hfalse (by decide)
      · have h3 := h2 i.val i.isLt
        have hbitA : (subMask A).testBit i.val = true := by
          have hmem : i ∈ maskToSub k (subMask A) := by rwa [maskToSub_subMask]
          simpa [maskToSub] using hmem
        rcases h3 with hfalse | hok
        · rw [hbitA] at hfalse; exact absurd hfalse (by decide)
        · rwa [hsubMask_erase A i hi]
    intro A B hBA hA
    suffices ∀ d : ℕ, ∀ A B : Finset (Fin k), B ⊆ A → (A \ B).card = d →
        A ∈ maskToFam m → B ∈ maskToFam m from this (A \ B).card A B hBA rfl hA
    intro d
    induction d with
    | zero =>
      intro A B hBA hd hA
      have hempty : A \ B = ∅ := Finset.card_eq_zero.mp hd
      have hEq : A = B := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hempty) hBA
      rwa [← hEq]
    | succ d ih =>
      intro A B hBA hd hA
      have hne : (A \ B).Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨i, hi⟩
      rcases Finset.mem_sdiff.mp hi with ⟨hiA, hiB⟩
      have hBA' : B ⊆ A.erase i := fun x hx =>
        Finset.mem_erase.mpr ⟨fun h => hiB (h ▸ hx), hBA hx⟩
      have hsdiff : A.erase i \ B = (A \ B).erase i := by
        ext x; simp [and_assoc]
      have hd' : (A.erase i \ B).card = d := by
        rw [hsdiff, Finset.card_erase_of_mem hi, hd]
        omega
      exact ih (A.erase i) B hBA' hd' (herase A i hiA hA)
  · intro F _; exact hfam_inv F
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm
    exact hmask_inv m hm.1

/-- Exact kernel-verified value `D(2) = 6`. -/
lemma dedekindNum_two : dedekindNum 2 = 6 := by
  rw [dedekindNum_eq_card_filter_isLowerMask 2]
  decide

/-- Fast specialized lower-set predicate on `Fin 3` (`8` subsets, `12` covering edges)
equivalent to `isLowerMask 3`. -/
private def isLowerMask3 (m : ℕ) : Bool :=
  (!(m.testBit 1) || m.testBit 0) &&
  (!(m.testBit 2) || m.testBit 0) &&
  (!(m.testBit 4) || m.testBit 0) &&
  (!(m.testBit 3) || (m.testBit 1 && m.testBit 2)) &&
  (!(m.testBit 5) || (m.testBit 1 && m.testBit 4)) &&
  (!(m.testBit 6) || (m.testBit 2 && m.testBit 4)) &&
  (!(m.testBit 7) || (m.testBit 3 && m.testBit 5 && m.testBit 6))

private lemma isLowerMask_three_eq (m : ℕ) : isLowerMask 3 m = isLowerMask3 m := by
  apply Bool.eq_iff_iff.mpr
  simp only [isLowerMask, isLowerMask3, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h
    have hstep : ∀ a i : ℕ, a < 8 → i < 3 → a.testBit i = true →
        m.testBit a = false ∨ m.testBit (a - 2 ^ i) = true := by
      intro a i ha hi hai
      rcases h a ha with hf | ht
      · exact Or.inl hf
      · rcases ht i hi with hf' | ht'
        · rw [hai] at hf'; exact absurd hf' (by decide)
        · exact Or.inr ht'
    have h10 := hstep 1 0 (by decide) (by decide) (by decide)
    have h20 := hstep 2 1 (by decide) (by decide) (by decide)
    have h40 := hstep 4 2 (by decide) (by decide) (by decide)
    have h32 := hstep 3 0 (by decide) (by decide) (by decide)
    have h31 := hstep 3 1 (by decide) (by decide) (by decide)
    have h54 := hstep 5 0 (by decide) (by decide) (by decide)
    have h51 := hstep 5 2 (by decide) (by decide) (by decide)
    have h64 := hstep 6 1 (by decide) (by decide) (by decide)
    have h62 := hstep 6 2 (by decide) (by decide) (by decide)
    have h76 := hstep 7 0 (by decide) (by decide) (by decide)
    have h75 := hstep 7 1 (by decide) (by decide) (by decide)
    have h73 := hstep 7 2 (by decide) (by decide) (by decide)
    simp only [Nat.reducePow, Nat.reduceSub] at h10 h20 h40 h32 h31 h54 h51 h64 h62 h76 h75 h73
    have h3 : m.testBit 3 = false ∨ m.testBit 1 = true ∧ m.testBit 2 = true := by
      rcases h31 with hf | ht1
      · exact Or.inl hf
      · rcases h32 with hf | ht2
        · exact Or.inl hf
        · exact Or.inr ⟨ht1, ht2⟩
    have h5 : m.testBit 5 = false ∨ m.testBit 1 = true ∧ m.testBit 4 = true := by
      rcases h51 with hf | ht1
      · exact Or.inl hf
      · rcases h54 with hf | ht4
        · exact Or.inl hf
        · exact Or.inr ⟨ht1, ht4⟩
    have h6 : m.testBit 6 = false ∨ m.testBit 2 = true ∧ m.testBit 4 = true := by
      rcases h62 with hf | ht2
      · exact Or.inl hf
      · rcases h64 with hf | ht4
        · exact Or.inl hf
        · exact Or.inr ⟨ht2, ht4⟩
    have h7 : m.testBit 7 = false ∨ (m.testBit 3 = true ∧ m.testBit 5 = true) ∧ m.testBit 6 = true := by
      rcases h73 with hf | ht3
      · exact Or.inl hf
      · rcases h75 with hf | ht5
        · exact Or.inl hf
        · rcases h76 with hf | ht6
          · exact Or.inl hf
          · exact Or.inr ⟨⟨ht3, ht5⟩, ht6⟩
    exact ⟨⟨⟨⟨⟨⟨h10, h20⟩, h40⟩, h3⟩, h5⟩, h6⟩, h7⟩
  · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h4⟩, h3⟩, h5⟩, h6⟩, h7⟩ a ha
    have h8 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
    rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · right; intro i _; left; simp
    · rcases h1 with hf | ht
      · exact Or.inl hf
      · right; intro i hi
        have h3i : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases h3i with rfl | rfl | rfl
        · exact Or.inr ht
        · left; decide
        · left; decide
    · rcases h2 with hf | ht
      · exact Or.inl hf
      · right; intro i hi
        have h3i : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases h3i with rfl | rfl | rfl
        · left; decide
        · exact Or.inr ht
        · left; decide
    · rcases h3 with hf | ⟨ht1, ht2⟩
      · exact Or.inl hf
      · right; intro i hi
        have h3i : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases h3i with rfl | rfl | rfl
        · exact Or.inr ht2
        · exact Or.inr ht1
        · left; decide
    · rcases h4 with hf | ht
      · exact Or.inl hf
      · right; intro i hi
        have h3i : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases h3i with rfl | rfl | rfl
        · left; decide
        · left; decide
        · exact Or.inr ht
    · rcases h5 with hf | ⟨ht1, ht4⟩
      · exact Or.inl hf
      · right; intro i hi
        have h3i : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases h3i with rfl | rfl | rfl
        · exact Or.inr ht4
        · left; decide
        · exact Or.inr ht1
    · rcases h6 with hf | ⟨ht2, ht4⟩
      · exact Or.inl hf
      · right; intro i hi
        have h3i : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases h3i with rfl | rfl | rfl
        · left; decide
        · exact Or.inr ht4
        · exact Or.inr ht2
    · rcases h7 with hf | ⟨⟨ht3, ht5⟩, ht6⟩
      · exact Or.inl hf
      · right; intro i hi
        have h3i : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases h3i with rfl | rfl | rfl
        · exact Or.inr ht6
        · exact Or.inr ht5
        · exact Or.inr ht3

/-- Exact kernel-verified value `D(3) = 20`. -/
lemma dedekindNum_three : dedekindNum 3 = 20 := by
  rw [dedekindNum_eq_card_filter_isLowerMask 3]
  have hEq : (Finset.range (2 ^ (2 ^ 3))).filter (fun m => isLowerMask 3 m = true) =
      (Finset.range 256).filter (fun m => isLowerMask3 m = true) := by
    ext m
    simp [isLowerMask_three_eq]
  rw [hEq]
  decide

-- ============================================================================
-- 2. Link-Family Bound and Theorem 1.3(a) (`t ≤ D(2r) - 1 + 2r`)
-- ============================================================================

/-- Reusable link-family bound: if no pair inside `Uᶜ` is omissible in a vetoer-free game `G`,
then `G.numTypes ≤ dedekindNum U.card - 1 + U.card`. -/
lemma numTypes_le_dedekind_of_compl_pair_free {n : ℕ} (G : SimpleGame n) (hvf : G.IsVetoerFree)
    (U : Finset (Fin n))
    (hfree : ∀ x y : Fin n, x ∉ U → y ∉ U → x ≠ y → ¬ G.omissible {x, y}) :
    G.numTypes ≤ dedekindNum U.card - 1 + U.card := by
  classical
  have hsing := G.isVetoerFree_iff_omissible_singleton.mp hvf
  let link : Fin n → Finset (Finset (Fin n)) := fun h =>
    U.powerset.filter fun A => G.omissible (insert h A)
  have hlink_eq : ∀ h₁ h₂ : Fin n, h₁ ∉ U → h₂ ∉ U → link h₁ = link h₂ → G.DesirEquiv h₁ h₂ := by
    intro h₁ h₂ hh₁ hh₂ heq
    rw [lemma2_2_desirEquiv_iff_omissible]
    intro C hh₁C hh₂C
    by_cases hCU : ∃ x ∈ C, x ∉ U
    · rcases hCU with ⟨x, hxC, hxU⟩
      have hnot1 : ¬ G.omissible (insert h₁ C) := fun ho =>
        hfree x h₁ hxU hh₁ (fun h => hh₁C (h ▸ hxC)) (G.omissible_mono (by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_insert_of_mem hxC
          · exact Finset.mem_insert_self _ _) ho)
      have hnot2 : ¬ G.omissible (insert h₂ C) := fun ho =>
        hfree x h₂ hxU hh₂ (fun h => hh₂C (h ▸ hxC)) (G.omissible_mono (by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_insert_of_mem hxC
          · exact Finset.mem_insert_self _ _) ho)
      exact ⟨fun h => absurd h hnot1, fun h => absurd h hnot2⟩
    · push Not at hCU
      have hsub : C ⊆ U := fun x hx => hCU x hx
      have hmem := Finset.ext_iff.mp heq C
      simp only [link, Finset.mem_filter, Finset.mem_powerset, hsub, true_and] at hmem
      exact hmem
  have hsub_img : Uᶜ.image link ⊆ (lowerSetsFinset U).erase ∅ := by
    intro F hF
    rcases Finset.mem_image.mp hF with ⟨h, -, rfl⟩
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · intro hempty
      have h0 : (∅ : Finset (Fin n)) ∈ link h :=
        Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simpa using hsing h⟩
      rw [hempty] at h0
      exact Finset.notMem_empty _ h0
    · rw [mem_lowerSetsFinset]
      refine ⟨fun A hA => Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1, ?_⟩
      intro A B hBA hA
      rcases Finset.mem_filter.mp hA with ⟨hAU, hoA⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (hBA.trans (Finset.mem_powerset.mp hAU)),
         G.omissible_mono (Finset.insert_subset_insert h hBA) hoA⟩
  have h0_mem : (∅ : Finset (Finset (Fin n))) ∈ lowerSetsFinset U := by
    rw [mem_lowerSetsFinset]
    exact ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ _ _ h => absurd h (Finset.notMem_empty _)⟩
  calc
    G.numTypes ≤ (Uᶜ.image link).card + U.card :=
      G.numTypes_le_card_add_image_compl U link hlink_eq
    _ ≤ ((lowerSetsFinset U).erase ∅).card + U.card := by gcongr
    _ = dedekindNum U.card - 1 + U.card := by
      rw [Finset.card_erase_of_mem h0_mem, card_lowerSetsFinset]

/-- **Theorem 1.3(a):** General Dedekind upper bound `t ≤ D(2r) - 1 + 2r` for every vetoer-free
simple game with Nakamura number `n - r`. -/
theorem theorem1_3a_dedekind_upper_bound {n r : ℕ} (hn : 2 ≤ n) (hr : r ≤ n)
    (G : SimpleGame n) (hvf : G.IsVetoerFree)
    (hnak : G.nakamuraNum = ((n - r : ℕ) : ℕ∞)) :
    G.numTypes ≤ dedekindNum (2 * r) - 1 + 2 * r := by
  classical
  have _ := hn
  let Valid : Finset (Finset (Finset (Fin n))) :=
    Finset.univ.filter fun P =>
      (∀ C ∈ P, G.omissible C ∧ 2 ≤ C.card) ∧
      (P : Set (Finset (Fin n))).PairwiseDisjoint id
  have hEmpty : (∅ : Finset (Finset (Fin n))) ∈ Valid := by
    simp [Valid]
  obtain ⟨P, hPvalid, hPmax⟩ := Finset.exists_max_image Valid Finset.card ⟨∅, hEmpty⟩
  rcases (Finset.mem_filter.mp hPvalid).2 with ⟨hPo, hPdisj⟩
  let U : Finset (Fin n) := P.biUnion id
  have hU_card : U.card = ∑ C ∈ P, C.card :=
    Finset.card_biUnion (fun A hA B hB hAB => hPdisj hA hB hAB)
  have hU_le_2diff : U.card + 2 * P.card ≤ 2 * U.card := by
    have h2 : ∑ C ∈ P, (C.card + 2) ≤ ∑ C ∈ P, (2 * C.card) :=
      Finset.sum_le_sum fun C hC => by have := (hPo C hC).2; omega
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, ← hU_card] at h2
    omega
  have hle_nak := nakamuraNum_le_of_disjoint_omissible_family G hvf P
    (fun C hC => (hPo C hC).1) hPdisj
  rw [hnak, Finset.card_compl, Fintype.card_fin] at hle_nak
  have hnat : n - r ≤ P.card + (n - U.card) := Nat.cast_le.mp hle_nak
  have hU_le_n : U.card ≤ n := by simpa using Finset.card_le_univ U
  have hU_le_2r : U.card ≤ 2 * r := by omega
  -- Maximality of `P` implies `Uᶜ` contains no omissible pair.
  have hfree : ∀ x y : Fin n, x ∉ U → y ∉ U → x ≠ y → ¬ G.omissible {x, y} := by
    intro x y hxU hyU hxy hoxy
    have hnotMem : ({x, y} : Finset (Fin n)) ∉ P := by
      intro hmem
      exact hxU (Finset.mem_biUnion.mpr ⟨{x, y}, hmem, by simp⟩)
    have hdisj_xy : ∀ C ∈ P, Disjoint ({x, y} : Finset (Fin n)) C := by
      intro C hC
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
      rcases hz1 with rfl | rfl
      · exact hxU (Finset.mem_biUnion.mpr ⟨C, hC, hz2⟩)
      · exact hyU (Finset.mem_biUnion.mpr ⟨C, hC, hz2⟩)
    have hinsValid : insert ({x, y} : Finset (Fin n)) P ∈ Valid := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro C hC
        simp only [Finset.mem_insert] at hC
        rcases hC with rfl | hCP
        · exact ⟨hoxy, by rw [Finset.card_pair hxy]⟩
        · exact hPo C hCP
      · intro A hA B hB hAB
        simp only [Finset.mem_coe, Finset.mem_insert] at hA hB
        rcases hA with rfl | hAP <;> rcases hB with rfl | hBP
        · exact absurd rfl hAB
        · exact hdisj_xy B hBP
        · exact (hdisj_xy A hAP).symm
        · exact hPdisj hAP hBP hAB
    have hle := hPmax (insert {x, y} P) hinsValid
    rw [Finset.card_insert_of_notMem hnotMem] at hle
    omega
  have hbound := numTypes_le_dedekind_of_compl_pair_free G hvf U hfree
  have hmono := dedekindNum_mono hU_le_2r
  have h1 := one_le_dedekindNum U.card
  omega

-- ============================================================================
-- 3. Explicit Dedekind Simple Game Family `G_S(n, t, r)` (Theorem 1.3(b))
-- ============================================================================

/-- Ground core set `V = {i : Fin n | i.val < r}` of size `r` inside `Fin n`. -/
def dedekindCoreSet (n r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => i.val < r

lemma card_dedekindCoreSet {n r : ℕ} (hrn : r ≤ n) : (dedekindCoreSet n r).card = r := by
  have hbij : dedekindCoreSet n r =
      (Finset.univ : Finset (Fin r)).map ⟨Fin.castLE hrn, Fin.castLE_injective hrn⟩ := by
    ext x
    simp only [dedekindCoreSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hx; exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
    · rintro ⟨y, rfl⟩; exact y.isLt
  rw [hbij, Finset.card_map, Finset.card_fin]

/-- Singleton lower set `{∅, {v_j}}` for `j < r`. -/
def singLowerSet {n r : ℕ} (hrn : r ≤ n) (j : Fin r) : Finset (Finset (Fin n)) :=
  {∅, {⟨j.val, lt_of_lt_of_le j.isLt hrn⟩}}

/-- Extra nonempty lower sets on `V` outside the `r + 1` core lower sets. -/
noncomputable def dedekindExtraFams (n r : ℕ) (hrn : r ≤ n) :
    Finset (Finset (Finset (Fin n))) :=
  let V := dedekindCoreSet n r
  let Dplus := (lowerSetsFinset V).erase ∅
  let core := (Finset.univ : Finset (Fin r)).image (singLowerSet hrn) ∪ {V.powerset}
  Dplus \ core

lemma card_dedekindExtraFams {n r : ℕ} (hr : 2 ≤ r) (hrn : r ≤ n) :
    (dedekindExtraFams n r hrn).card = dedekindNum r - 1 - (r + 1) := by
  classical
  set V := dedekindCoreSet n r
  have hVcard : V.card = r := card_dedekindCoreSet hrn
  have h0_mem : (∅ : Finset (Finset (Fin n))) ∈ lowerSetsFinset V := by
    rw [mem_lowerSetsFinset]
    exact ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ _ _ h => absurd h (Finset.notMem_empty _)⟩
  have hDcard : ((lowerSetsFinset V).erase ∅).card = dedekindNum r - 1 := by
    rw [Finset.card_erase_of_mem h0_mem, card_lowerSetsFinset, hVcard]
  have hsing_mem : ∀ j : Fin r, singLowerSet hrn j ∈ (lowerSetsFinset V).erase ∅ := by
    intro j
    refine Finset.mem_erase.mpr ⟨by simp [singLowerSet], ?_⟩
    rw [mem_lowerSetsFinset]
    refine ⟨?_, ?_⟩
    · intro A hA
      simp only [singLowerSet, Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl
      · exact Finset.empty_subset _
      · intro x hx
        simp only [Finset.mem_singleton] at hx
        subst hx
        simp [V, dedekindCoreSet, j.isLt]
    · intro A B hBA hA
      simp only [singLowerSet, Finset.mem_insert, Finset.mem_singleton] at hA ⊢
      rcases hA with rfl | rfl
      · exact Or.inl (Finset.subset_empty.mp hBA)
      · exact Finset.subset_singleton_iff.mp hBA
  have hfull_mem : V.powerset ∈ (lowerSetsFinset V).erase ∅ := by
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · intro hempty
      have h0 : (∅ : Finset (Fin n)) ∈ V.powerset := Finset.empty_mem_powerset V
      rw [hempty] at h0
      exact Finset.notMem_empty _ h0
    · rw [mem_lowerSetsFinset]
      exact ⟨fun A hA => Finset.mem_powerset.mp hA,
        fun A B hBA hA => Finset.mem_powerset.mpr (hBA.trans (Finset.mem_powerset.mp hA))⟩
  have hfull_ne_sing : ∀ j : Fin r, V.powerset ≠ singLowerSet hrn j := by
    intro j heq
    have hV_in : V ∈ singLowerSet hrn j := heq ▸ Finset.mem_powerset_self V
    simp only [singLowerSet, Finset.mem_insert, Finset.mem_singleton] at hV_in
    rcases hV_in with hV0 | hV1
    · rw [hV0] at hVcard; simp at hVcard; omega
    · rw [hV1] at hVcard; simp at hVcard; omega
  have hsing_inj : Function.Injective (singLowerSet hrn) := by
    intro i j hij
    have hmem : ({⟨i.val, lt_of_lt_of_le i.isLt hrn⟩} : Finset (Fin n)) ∈ singLowerSet hrn j := by
      rw [← hij]; simp [singLowerSet]
    simp only [singLowerSet, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h0 | h1
    · exact absurd h0 (Finset.singleton_nonempty _).ne_empty
    · have hv := Finset.singleton_injective h1
      exact Fin.ext (Fin.mk.inj hv)
  have hcore_sub : (Finset.univ : Finset (Fin r)).image (singLowerSet hrn) ∪ {V.powerset} ⊆
      (lowerSetsFinset V).erase ∅ := by
    intro F hF
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hF
    rcases hF with ⟨j, rfl⟩ | rfl
    · exact hsing_mem j
    · exact hfull_mem
  have hdisj : Disjoint ((Finset.univ : Finset (Fin r)).image (singLowerSet hrn)) {V.powerset} := by
    rw [Finset.disjoint_singleton_right]
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨j, -, hj⟩
    exact hfull_ne_sing j hj.symm
  have hcore_card : ((Finset.univ : Finset (Fin r)).image (singLowerSet hrn) ∪ {V.powerset}).card =
      r + 1 := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hsing_inj,
      Finset.card_fin, Finset.card_singleton]
  unfold dedekindExtraFams
  rw [Finset.card_sdiff_of_subset hcore_sub, hDcard, hcore_card]

/-- Family `F_h` assigned to each heavy player `h` (`r ≤ h.val`) in `G_S(n, t, r)`. -/
noncomputable def dedekindFamAt (n t r : ℕ) (hr : 2 ≤ r)
    (ht1 : 2 * r + 1 ≤ t) (ht2 : t ≤ dedekindNum r - 1 + r) (hnt : t ≤ n)
    (h : Fin n) : Finset (Finset (Fin n)) :=
  have hrn : r ≤ n := by omega
  if h1 : h.val < 2 * r then singLowerSet hrn ⟨h.val - r, by omega⟩
  else if h2 : h.val < t - 1 then
    let e := (Fintype.equivFinOfCardEq (Fintype.card_coe (dedekindExtraFams n r hrn))).symm
    (e ⟨h.val - 2 * r, by rw [card_dedekindExtraFams hr hrn]; omega⟩).1
  else (dedekindCoreSet n r).powerset

lemma dedekindFamAt_mem_Dplus (n t r : ℕ) (hr : 2 ≤ r)
    (ht1 : 2 * r + 1 ≤ t) (ht2 : t ≤ dedekindNum r - 1 + r) (hnt : t ≤ n)
    (h : Fin n) :
    dedekindFamAt n t r hr ht1 ht2 hnt h ∈ (lowerSetsFinset (dedekindCoreSet n r)).erase ∅ := by
  have hrn : r ≤ n := by omega
  unfold dedekindFamAt
  split_ifs with h1 h2
  · refine Finset.mem_erase.mpr ⟨by simp [singLowerSet], ?_⟩
    rw [mem_lowerSetsFinset]
    refine ⟨?_, ?_⟩
    · intro A hA
      simp only [singLowerSet, Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl
      · exact Finset.empty_subset _
      · intro x hx
        simp only [Finset.mem_singleton] at hx
        subst hx
        simp [dedekindCoreSet]; omega
    · intro A B hBA hA
      simp only [singLowerSet, Finset.mem_insert, Finset.mem_singleton] at hA ⊢
      rcases hA with rfl | rfl
      · exact Or.inl (Finset.subset_empty.mp hBA)
      · exact Finset.subset_singleton_iff.mp hBA
  · let e := (Fintype.equivFinOfCardEq (Fintype.card_coe (dedekindExtraFams n r hrn))).symm
    have hmem := (e ⟨h.val - 2 * r, by rw [card_dedekindExtraFams hr hrn]; omega⟩).2
    exact (Finset.mem_sdiff.mp hmem).1
  · refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · intro hempty
      have h0 : (∅ : Finset (Fin n)) ∈ (dedekindCoreSet n r).powerset := Finset.empty_mem_powerset _
      rw [hempty] at h0
      exact Finset.notMem_empty _ h0
    · rw [mem_lowerSetsFinset]
      exact ⟨fun A hA => Finset.mem_powerset.mp hA,
        fun A B hBA hA => Finset.mem_powerset.mpr (hBA.trans (Finset.mem_powerset.mp hA))⟩

lemma dedekindFamAt_empty_mem (n t r : ℕ) (hr : 2 ≤ r)
    (ht1 : 2 * r + 1 ≤ t) (ht2 : t ≤ dedekindNum r - 1 + r) (hnt : t ≤ n)
    (h : Fin n) : ∅ ∈ dedekindFamAt n t r hr ht1 ht2 hnt h := by
  have hmem := dedekindFamAt_mem_Dplus n t r hr ht1 ht2 hnt h
  rcases Finset.mem_erase.mp hmem with ⟨hne, hlow⟩
  have hlow' := (mem_lowerSetsFinset _ _).mp hlow
  rcases Finset.ne_empty_iff_nonempty.mp hne with ⟨A, hA⟩
  exact hlow'.2 (Finset.empty_subset A) hA

/-- Explicit Dedekind simple game `G_S(n, t, r)` (Definition 5.1). -/
noncomputable def dedekindGame (n t r : ℕ) (hr : 2 ≤ r)
    (ht1 : 2 * r + 1 ≤ t) (ht2 : t ≤ dedekindNum r - 1 + r) (hnt : t ≤ n) : SimpleGame n :=
  let V := dedekindCoreSet n r
  let H := Vᶜ
  let O : Finset (Fin n) → Prop := fun C =>
    C ⊆ V ∨ ∃ h : Fin n, h ∈ H ∧ C ∩ H = {h} ∧ C.erase h ∈ dedekindFamAt n t r hr ht1 ht2 hnt h
  SimpleGame.ofOmissible O
    (Or.inl (Finset.empty_subset _))
    (by
      rintro (hsub | ⟨h, _, hcap, _⟩)
      · have hle := Finset.card_le_card hsub
        rw [Finset.card_univ, Fintype.card_fin, card_dedekindCoreSet (by omega)] at hle
        omega
      · have hHcard : H.card = n - r := by
          have h1 := Finset.card_add_card_compl V
          rw [Fintype.card_fin, card_dedekindCoreSet (by omega)] at h1
          change Vᶜ.card = n - r
          omega
        have hEq : Finset.univ ∩ H = H := Finset.univ_inter H
        rw [hEq] at hcap
        have h1 := congrArg Finset.card hcap
        rw [hHcard, Finset.card_singleton] at h1
        omega)
    (by
      intro B C hBC hC
      rcases hC with hsub | ⟨h, hhH, hcap, hfam⟩
      · exact Or.inl (hBC.trans hsub)
      · by_cases hhB : h ∈ B
        · right
          refine ⟨h, hhH, ?_, ?_⟩
          · ext x
            simp only [Finset.mem_inter, Finset.mem_singleton]
            constructor
            · rintro ⟨hxB, hxH⟩
              have hxC : x ∈ C ∩ H := Finset.mem_inter.mpr ⟨hBC hxB, hxH⟩
              rw [hcap] at hxC
              exact Finset.mem_singleton.mp hxC
            · rintro rfl; exact ⟨hhB, hhH⟩
          · have hlow := (mem_lowerSetsFinset _ _).mp
              (Finset.mem_erase.mp (dedekindFamAt_mem_Dplus n t r hr ht1 ht2 hnt h)).2
            exact hlow.2 (Finset.erase_subset_erase h hBC) hfam
        · left
          intro x hxB
          by_contra hxV
          have hxH : x ∈ H := Finset.mem_compl.mpr hxV
          have hxC : x ∈ C ∩ H := Finset.mem_inter.mpr ⟨hBC hxB, hxH⟩
          rw [hcap, Finset.mem_singleton] at hxC
          exact hhB (hxC ▸ hxB))

lemma dedekindGame_properties (n t r : ℕ) (hr : 2 ≤ r)
    (ht1 : 2 * r + 1 ≤ t) (ht2 : t ≤ dedekindNum r - 1 + r) (hnt : t ≤ n) :
    let G := dedekindGame n t r hr ht1 ht2 hnt
    G.IsVetoerFree ∧ G.IsNullFree ∧ G.numTypes = t ∧
    G.nakamuraNum = ((n - r : ℕ) : ℕ∞) ∧ ¬ G.IsComplete := by
  classical
  have hrn : r ≤ n := by omega
  let G := dedekindGame n t r hr ht1 ht2 hnt
  let V := dedekindCoreSet n r
  let H := Vᶜ
  have hVcard : V.card = r := card_dedekindCoreSet hrn
  have hHcard : H.card = n - r := by
    have h1 := Finset.card_add_card_compl V
    rw [Fintype.card_fin, hVcard] at h1
    change Vᶜ.card = n - r
    omega
  have hmemH : ∀ x : Fin n, x ∈ H ↔ r ≤ x.val := by
    intro x; simp [H, V, dedekindCoreSet]
  have hmemV : ∀ x : Fin n, x ∈ V ↔ x.val < r := by
    intro x; simp [V, dedekindCoreSet]
  have hom_iff : ∀ C : Finset (Fin n), G.omissible C ↔
      C ⊆ V ∨ ∃ h : Fin n, h ∈ H ∧ C ∩ H = {h} ∧
        C.erase h ∈ dedekindFamAt n t r hr ht1 ht2 hnt h := by
    intro C
    unfold G dedekindGame
    exact SimpleGame.ofOmissible_omissible _ _ _ _ C
  have hno_two_H : ∀ C : Finset (Fin n), G.omissible C → (C ∩ H).card ≤ 1 := by
    intro C hC
    rcases (hom_iff C).mp hC with hsub | ⟨h, _, hcap, _⟩
    · have hdisj : C ∩ H = ∅ := by
        ext x; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
        intro hxC hxH
        exact Finset.mem_compl.mp hxH (hsub hxC)
      rw [hdisj]; simp
    · rw [hcap, Finset.card_singleton]
  have hno_pair_H : ∀ h₁ h₂ : Fin n, h₁ ∈ H → h₂ ∈ H → h₁ ≠ h₂ → ¬ G.omissible {h₁, h₂} := by
    intro h₁ h₂ hh₁ hh₂ hne ho
    have hle := hno_two_H {h₁, h₂} ho
    have hEq : ({h₁, h₂} : Finset (Fin n)) ∩ H = {h₁, h₂} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact And.left
      · rintro (rfl | rfl) <;> simp [hh₁, hh₂]
    rw [hEq, Finset.card_pair hne] at hle
    omega
  have hfam_sing : ∀ j : Fin r,
      dedekindFamAt n t r hr ht1 ht2 hnt ⟨r + j.val, by omega⟩ = singLowerSet hrn j := by
    intro j
    unfold dedekindFamAt
    have h1 : (⟨r + j.val, by omega⟩ : Fin n).val < 2 * r := by simp; omega
    simp only [h1, ↓reduceDIte]
    congr 1
    exact Fin.ext (by simp)
  have hfam_full : ∀ h : Fin n, t - 1 ≤ h.val →
      dedekindFamAt n t r hr ht1 ht2 hnt h = V.powerset := by
    intro h hh
    unfold dedekindFamAt
    have h1 : ¬ (h.val < 2 * r) := by omega
    have h2 : ¬ (h.val < t - 1) := by omega
    simp [h1, h2, V]
  have hom_insert_H : ∀ (h : Fin n) (A : Finset (Fin n)), h ∈ H → A ⊆ V →
      (G.omissible (insert h A) ↔ A ∈ dedekindFamAt n t r hr ht1 ht2 hnt h) := by
    intro h A hhH hAV
    have hhA : h ∉ A := fun hm => Finset.mem_compl.mp hhH (hAV hm)
    have hcap : insert h A ∩ H = {h} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hxA, hxH⟩
        · rfl
        · exact absurd (hAV hxA) (Finset.mem_compl.mp hxH)
      · rintro rfl; exact ⟨Or.inl rfl, hhH⟩
    rw [hom_iff]
    constructor
    · rintro (hsub | ⟨h', _, hcap', hfam⟩)
      · exact absurd (hsub (Finset.mem_insert_self h A)) (Finset.mem_compl.mp hhH)
      · have heq : h' = h := by
          have : h' ∈ ({h} : Finset (Fin n)) := hcap ▸ hcap' ▸ Finset.mem_singleton_self h'
          exact Finset.mem_singleton.mp this
        subst heq
        rwa [Finset.erase_insert hhA] at hfam
    · intro hfam
      right
      refine ⟨h, hhH, hcap, ?_⟩
      rwa [Finset.erase_insert hhA]
  -- 1. Vetoer-free
  have hvf : G.IsVetoerFree := by
    rw [SimpleGame.isVetoerFree_iff_omissible_singleton]
    intro x
    by_cases hxV : x ∈ V
    · exact (hom_iff {x}).mpr (Or.inl (Finset.singleton_subset_iff.mpr hxV))
    · have hxH : x ∈ H := Finset.mem_compl.mpr hxV
      exact (hom_insert_H x ∅ hxH (Finset.empty_subset _)).mpr
        (dedekindFamAt_empty_mem n t r hr ht1 ht2 hnt x)
  -- 2. Null-player-free
  have hnf : G.IsNullFree := by
    rw [lemma2_2_isNullFree_iff_omissible]
    intro x
    by_cases hxH : x ∈ H
    · let y : Fin n := if x.val = r then ⟨r + 1, by omega⟩ else ⟨r, by omega⟩
      have hyH : y ∈ H := by
        rw [hmemH]; by_cases hx : x.val = r <;> simp [y, hx]
      have hxy : x ≠ y := by
        intro h; have hv := congrArg Fin.val h
        by_cases hx : x.val = r
        · simp [y, hx] at hv
        · simp [y, hx] at hv
      refine ⟨{y}, by simp [hxy], (G.isVetoerFree_iff_omissible_singleton.mp hvf) y, ?_⟩
      exact hno_pair_H x y hxH hyH hxy
    · have hxV : x ∈ V := by simpa [H] using hxH
      have hxr : x.val < r := (hmemV x).mp hxV
      let k : Fin r := if x.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hkx : k.val ≠ x.val := by
        by_cases hx0 : x.val = 0
        · simp [k, hx0]
        · simp [k, hx0]; exact Ne.symm hx0
      let hk : Fin n := ⟨r + k.val, by omega⟩
      have hhkH : hk ∈ H := (hmemH hk).mpr (by simp [hk])
      have hx_ne_hk : x ≠ hk := by
        intro h; have hv := congrArg Fin.val h; simp [hk] at hv; omega
      refine ⟨{hk}, by simp [hx_ne_hk], (G.isVetoerFree_iff_omissible_singleton.mp hvf) hk, ?_⟩
      rw [Finset.pair_comm x hk]
      intro ho
      have hmem := (hom_insert_H hk {x} hhkH (Finset.singleton_subset_iff.mpr hxV)).mp ho
      rw [hfam_sing k] at hmem
      simp only [singLowerSet, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h0 | h1
      · exact (Finset.singleton_nonempty x).ne_empty h0
      · have hv := congrArg Fin.val (Finset.singleton_injective h1)
        exact hkx hv.symm
  -- 3. Exact type count `t`
  have hfam_inj_lt : ∀ i j : Fin n, r ≤ i.val → r ≤ j.val → i.val < t → j.val < t →
      dedekindFamAt n t r hr ht1 ht2 hnt i = dedekindFamAt n t r hr ht1 ht2 hnt j → i = j := by
    intro i j hiH hjH hit hjt heq
    have hVcard' : V.card = r := hVcard
    have hfull_ne_sing : ∀ a : Fin r, V.powerset ≠ singLowerSet hrn a := by
      intro a hEq
      have hVin : V ∈ singLowerSet hrn a := hEq ▸ Finset.mem_powerset_self V
      simp only [singLowerSet, Finset.mem_insert, Finset.mem_singleton] at hVin
      rcases hVin with h0 | h1
      · rw [h0] at hVcard'; simp at hVcard'; omega
      · rw [h1] at hVcard'; simp at hVcard'; omega
    unfold dedekindFamAt at heq
    split_ifs at heq with h1 h2 h3 h4 h5 h6
    · have hmem : ({⟨i.val - r, by omega⟩} : Finset (Fin n)) ∈
          singLowerSet hrn ⟨j.val - r, by omega⟩ := by
        rw [← heq]; simp [singLowerSet]
      simp only [singLowerSet, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h0 | h1'
      · exact absurd h0 (Finset.singleton_nonempty _).ne_empty
      · have hv := congrArg Fin.val (Finset.singleton_injective h1')
        exact Fin.ext (by simp at hv; omega)
    · exfalso
      let e := (Fintype.equivFinOfCardEq (Fintype.card_coe (dedekindExtraFams n r hrn))).symm
      have hmem := (e ⟨j.val - 2 * r, by rw [card_dedekindExtraFams hr hrn]; omega⟩).2
      have hnot := (Finset.mem_sdiff.mp hmem).2
      apply hnot
      rw [← heq]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨⟨i.val - r, by omega⟩, Finset.mem_univ _, rfl⟩)
    · exact absurd heq.symm (hfull_ne_sing _)
    · exfalso
      let e := (Fintype.equivFinOfCardEq (Fintype.card_coe (dedekindExtraFams n r hrn))).symm
      have hmem := (e ⟨i.val - 2 * r, by rw [card_dedekindExtraFams hr hrn]; omega⟩).2
      have hnot := (Finset.mem_sdiff.mp hmem).2
      apply hnot
      rw [heq]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨⟨j.val - r, by omega⟩, Finset.mem_univ _, rfl⟩)
    · let e := (Fintype.equivFinOfCardEq (Fintype.card_coe (dedekindExtraFams n r hrn))).symm
      have hsub : e ⟨i.val - 2 * r, by rw [card_dedekindExtraFams hr hrn]; omega⟩ =
          e ⟨j.val - 2 * r, by rw [card_dedekindExtraFams hr hrn]; omega⟩ := Subtype.ext heq
      have hidx := Fin.mk.inj (e.injective hsub)
      exact Fin.ext (by omega)
    · exfalso
      let e := (Fintype.equivFinOfCardEq (Fintype.card_coe (dedekindExtraFams n r hrn))).symm
      have hmem := (e ⟨i.val - 2 * r, by rw [card_dedekindExtraFams hr hrn]; omega⟩).2
      have hnot := (Finset.mem_sdiff.mp hmem).2
      apply hnot
      rw [heq]
      exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    · exact absurd heq (hfull_ne_sing _)
    · exfalso
      let e := (Fintype.equivFinOfCardEq (Fintype.card_coe (dedekindExtraFams n r hrn))).symm
      have hmem := (e ⟨j.val - 2 * r, by rw [card_dedekindExtraFams hr hrn]; omega⟩).2
      have hnot := (Finset.mem_sdiff.mp hmem).2
      apply hnot
      rw [← heq]
      exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    · exact Fin.ext (by omega)
  let tag : Fin n → Fin n ⊕ Finset (Finset (Fin n)) := fun i =>
    if i.val < r then Sum.inl i else Sum.inr (dedekindFamAt n t r hr ht1 ht2 hnt i)
  have htag_iff : ∀ i j : Fin n, G.DesirEquiv i j ↔ tag i = tag j := by
    intro i j
    have hsep_HV : ∀ (h v : Fin n), h ∈ H → v ∈ V → ¬ G.DesirEquiv h v := by
      intro h v hhH hvV heq
      have hvr : v.val < r := (hmemV v).mp hvV
      let h' : Fin n :=
        if h.val < t - 1 then ⟨t - 1, by omega⟩
        else if htn : t < n then
          if h.val = t - 1 then ⟨t, htn⟩ else ⟨t - 1, by omega⟩
        else ⟨r + v.val, by omega⟩
      have hh'H : h' ∈ H := by
        rw [hmemH]
        by_cases h1 : h.val < t - 1
        · simp [h', h1]; omega
        · by_cases h2 : t < n
          · by_cases h3 : h.val = t - 1 <;> simp [h', h2, h3] <;> omega
          · simp [h', h1, h2]
      have hh'_ne_h : h' ≠ h := by
        intro hEq; have hv := congrArg Fin.val hEq
        by_cases h1 : h.val < t - 1
        · simp [h', h1] at hv; omega
        · by_cases h2 : t < n
          · by_cases h3 : h.val = t - 1
            · simp [h', h2, h3] at hv; omega
            · simp [h', h1, h2, h3] at hv; exact h3 hv.symm
          · simp [h', h1, h2] at hv; omega
      have hh'_ne_v : h' ≠ v := by
        intro hEq; have := (hmemH h').mp hh'H; rw [hEq] at this; omega
      have ho_hv : G.omissible {h', v} := by
        rw [hom_insert_H h' {v} hh'H (Finset.singleton_subset_iff.mpr hvV)]
        by_cases h1 : h.val < t - 1
        · have hge : t - 1 ≤ h'.val := by simp [h', h1]
          rw [hfam_full h' hge]
          exact Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hvV)
        · by_cases h2 : t < n
          · have hge : t - 1 ≤ h'.val := by
              by_cases h3 : h.val = t - 1
              · simp [h', h2, h3]
              · simp [h', h1, h2, h3]
            rw [hfam_full h' hge]
            exact Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hvV)
          · have hEq' : h' = ⟨r + v.val, by omega⟩ := by simp [h', h1, h2]
            rw [hEq', hfam_sing ⟨v.val, hvr⟩]
            simp [singLowerSet]
      have hiff := (lemma2_2_desirEquiv_iff_omissible G h v).mp heq {h'}
        (by simp [hh'_ne_h.symm]) (by simp [hh'_ne_v.symm])
      have ho_hh' : G.omissible {h, h'} := hiff.mpr (Finset.pair_comm h' v ▸ ho_hv)
      exact hno_pair_H h h' hhH hh'H hh'_ne_h.symm ho_hh'
    constructor
    · intro heq
      by_cases hi : i.val < r <;> by_cases hj : j.val < r
      · simp only [tag, hi, hj, ↓reduceIte, Sum.inl.injEq]
        by_contra hij
        let hi_h : Fin n := ⟨r + i.val, by omega⟩
        have hhiH : hi_h ∈ H := (hmemH hi_h).mpr (by simp [hi_h])
        have hne_i : hi_h ≠ i := by intro h; have := congrArg Fin.val h; simp [hi_h] at this; omega
        have hne_j : hi_h ≠ j := by intro h; have := congrArg Fin.val h; simp [hi_h] at this; omega
        have hiff := (lemma2_2_desirEquiv_iff_omissible G i j).mp heq {hi_h}
          (by simp [hne_i.symm]) (by simp [hne_j.symm])
        have ho_i : G.omissible {hi_h, i} := by
          rw [hom_insert_H hi_h {i} hhiH (Finset.singleton_subset_iff.mpr ((hmemV i).mpr hi))]
          rw [hfam_sing ⟨i.val, hi⟩]
          simp [singLowerSet]
        have ho_j : G.omissible {hi_h, j} := by
          rw [Finset.pair_comm hi_h j]
          exact hiff.mp (Finset.pair_comm hi_h i ▸ ho_i)
        have hmem_j := (hom_insert_H hi_h {j} hhiH (Finset.singleton_subset_iff.mpr ((hmemV j).mpr hj))).mp ho_j
        rw [hfam_sing ⟨i.val, hi⟩] at hmem_j
        simp only [singLowerSet, Finset.mem_insert, Finset.mem_singleton] at hmem_j
        rcases hmem_j with h0 | h1
        · exact (Finset.singleton_nonempty j).ne_empty h0
        · exact hij (Fin.ext (congrArg Fin.val (Finset.singleton_injective h1)).symm)
      · exact absurd (G.desirSetoid.symm heq) (hsep_HV j i ((hmemH j).mpr (by omega)) ((hmemV i).mpr hi))
      · exact absurd heq (hsep_HV i j ((hmemH i).mpr (by omega)) ((hmemV j).mpr hj))
      · simp only [tag, hi, hj, ↓reduceIte, Sum.inr.injEq]
        ext A
        by_cases hAV : A ⊆ V
        · have hiA : i ∉ A := fun hm => (by omega : ¬ (i.val < r)) ((hmemV i).mp (hAV hm))
          have hjA : j ∉ A := fun hm => (by omega : ¬ (j.val < r)) ((hmemV j).mp (hAV hm))
          rw [← hom_insert_H i A ((hmemH i).mpr (by omega)) hAV,
              ← hom_insert_H j A ((hmemH j).mpr (by omega)) hAV]
          exact (lemma2_2_desirEquiv_iff_omissible G i j).mp heq A hiA hjA
        · have hnot1 : A ∉ dedekindFamAt n t r hr ht1 ht2 hnt i := fun hm =>
            hAV (((mem_lowerSetsFinset V _).mp (Finset.mem_erase.mp
              (dedekindFamAt_mem_Dplus n t r hr ht1 ht2 hnt i)).2).1 A hm)
          have hnot2 : A ∉ dedekindFamAt n t r hr ht1 ht2 hnt j := fun hm =>
            hAV (((mem_lowerSetsFinset V _).mp (Finset.mem_erase.mp
              (dedekindFamAt_mem_Dplus n t r hr ht1 ht2 hnt j)).2).1 A hm)
          simp [hnot1, hnot2]
    · intro htag
      by_cases hi : i.val < r <;> by_cases hj : j.val < r
      · simp only [tag, hi, hj, ↓reduceIte, Sum.inl.injEq] at htag
        subst htag; exact G.desirSetoid.refl _
      · simp [tag, hi, hj] at htag
      · simp [tag, hi, hj] at htag
      · simp only [tag, hi, hj, ↓reduceIte, Sum.inr.injEq] at htag
        rw [lemma2_2_desirEquiv_iff_omissible]
        intro C hiC hjC
        by_cases hCH : ∃ x ∈ C, x ∈ H
        · rcases hCH with ⟨x, hxC, hxH⟩
          have hnot1 : ¬ G.omissible (insert i C) := fun ho =>
            hno_pair_H i x ((hmemH i).mpr (by omega)) hxH (fun h => hiC (h ▸ hxC))
              (G.omissible_mono (by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact Finset.mem_insert_self _ _
                · exact Finset.mem_insert_of_mem hxC) ho)
          have hnot2 : ¬ G.omissible (insert j C) := fun ho =>
            hno_pair_H j x ((hmemH j).mpr (by omega)) hxH (fun h => hjC (h ▸ hxC))
              (G.omissible_mono (by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact Finset.mem_insert_self _ _
                · exact Finset.mem_insert_of_mem hxC) ho)
          exact ⟨fun h => absurd h hnot1, fun h => absurd h hnot2⟩
        · push Not at hCH
          have hCV : C ⊆ V := fun x hx => by
            have := hCH x hx
            simpa [H] using this
          rw [hom_insert_H i C ((hmemH i).mpr (by omega)) hCV,
              hom_insert_H j C ((hmemH j).mpr (by omega)) hCV, htag]
  have htypes : G.numTypes = t := by
    rw [G.numTypes_eq_card_image tag htag_iff]
    let T : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < t
    have himg : Finset.univ.image tag = T.image tag := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, T, Finset.mem_filter]
      constructor
      · rintro ⟨i, rfl⟩
        by_cases hi : i.val < t
        · exact ⟨i, hi, rfl⟩
        · refine ⟨⟨t - 1, by omega⟩, by simp; omega, ?_⟩
          have h1 : ¬ ((⟨t - 1, by omega⟩ : Fin n).val < r) := by simp; omega
          have h2 : ¬ (i.val < r) := by omega
          simp only [tag, h1, h2, ↓reduceIte, Sum.inr.injEq]
          rw [hfam_full ⟨t - 1, by omega⟩ (by simp), hfam_full i (by omega)]
      · rintro ⟨i, -, rfl⟩; exact ⟨i, rfl⟩
    rw [himg, Finset.card_image_of_injOn]
    · have hbij : T = (Finset.univ : Finset (Fin t)).map ⟨Fin.castLE hnt, Fin.castLE_injective hnt⟩ := by
        ext x
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · intro hx; exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
        · rintro ⟨y, rfl⟩; exact y.isLt
      rw [hbij, Finset.card_map, Finset.card_fin]
    · intro i hi j hj heq
      have hit := (Finset.mem_filter.mp hi).2
      have hjt := (Finset.mem_filter.mp hj).2
      by_cases hir : i.val < r <;> by_cases hjr : j.val < r
      · simp only [tag, hir, hjr, ↓reduceIte, Sum.inl.injEq] at heq; exact heq
      · simp [tag, hir, hjr] at heq
      · simp [tag, hir, hjr] at heq
      · simp only [tag, hir, hjr, ↓reduceIte, Sum.inr.injEq] at heq
        exact hfam_inj_lt i j (by omega) (by omega) hit hjt heq
  -- 4. Exact Nakamura number `n - r`
  have hnak : G.nakamuraNum = ((n - r : ℕ) : ℕ∞) := by
    apply le_antisymm
    · let hstar : Fin n := ⟨t - 1, by omega⟩
      have hhstarH : hstar ∈ H := (hmemH hstar).mpr (by simp [hstar]; omega)
      have hhstar_notV : hstar ∉ V := Finset.mem_compl.mp hhstarH
      have hoC : G.omissible (insert hstar V) := by
        rw [hom_insert_H hstar V hhstarH (Finset.Subset.refl V), hfam_full hstar (by simp [hstar])]
        exact Finset.mem_powerset_self V
      have hle := nakamuraNum_le_of_omissible G hvf (insert hstar V) hoC
      rw [Finset.card_insert_of_notMem hhstar_notV, hVcard] at hle
      have hEq : 1 + (n - (r + 1)) = n - r := by omega
      rwa [hEq] at hle
    · by_contra hlt
      push Not at hlt
      have hle_nat : G.nakamuraNum ≤ ((n - r - 1 : ℕ) : ℕ∞) := by
        obtain ⟨k, _, _, hk⟩ := G.exists_nakamuraNum_eq hvf
        rw [hk] at hlt ⊢
        exact Nat.cast_le.mpr (by have := Nat.cast_lt.mp hlt; omega)
      rcases (lemma2_1_omissible_partition G hvf (n - r - 1)).mp hle_nat with ⟨f, hfo, _, hfcov⟩
      have hex_bin : ∀ h : {x : Fin n // x ∈ H}, ∃ j : Fin (n - r - 1), h.1 ∈ f j := by
        intro h
        have hmem : h.1 ∈ Finset.univ.biUnion f := by rw [hfcov]; exact Finset.mem_univ _
        rcases Finset.mem_biUnion.mp hmem with ⟨j, -, hj⟩
        exact ⟨j, hj⟩
      let binOf : {x : Fin n // x ∈ H} → Fin (n - r - 1) := fun h => (hex_bin h).choose
      have hinj : Function.Injective binOf := by
        intro h₁ h₂ heq
        by_contra hne
        have hne_val : h₁.1 ≠ h₂.1 := fun hv => hne (Subtype.ext hv)
        have hm₁ : h₁.1 ∈ f (binOf h₁) := (hex_bin h₁).choose_spec
        have hm₂ : h₂.1 ∈ f (binOf h₁) := heq ▸ (hex_bin h₂).choose_spec
        have hsub : ({h₁.1, h₂.1} : Finset (Fin n)) ⊆ f (binOf h₁) := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        exact hno_pair_H h₁.1 h₂.1 h₁.2 h₂.2 hne_val (G.omissible_mono hsub (hfo (binOf h₁)))
      have hcard_le := Fintype.card_le_of_injective binOf hinj
      rw [Fintype.card_coe, hHcard, Fintype.card_fin] at hcard_le
      omega
  -- 5. Non-complete: `h₀ = ⟨r, _⟩` and `h₁ = ⟨r + 1, _⟩` are incomparable.
  have hnc : ¬ G.IsComplete := by
    intro hc
    let h₀ : Fin n := ⟨r, by omega⟩
    let h₁ : Fin n := ⟨r + 1, by omega⟩
    let v₀ : Fin n := ⟨0, by omega⟩
    let v₁ : Fin n := ⟨1, by omega⟩
    have hh₀H : h₀ ∈ H := (hmemH h₀).mpr (by simp [h₀])
    have hh₁H : h₁ ∈ H := (hmemH h₁).mpr (by simp [h₁])
    have hv₀V : v₀ ∈ V := (hmemV v₀).mpr (by simp [v₀]; omega)
    have hv₁V : v₁ ∈ V := (hmemV v₁).mpr (by simp [v₁]; omega)
    rcases hc h₀ h₁ with hd01 | hd10
    · have h0 := (lemma2_2_desirable_iff_omissible G h₀ h₁).mp hd01 {v₀}
        (by simp [h₀, v₀]; omega)
        (by simp [h₁, v₀])
      have ho0 : G.omissible {h₀, v₀} := by
        rw [hom_insert_H h₀ {v₀} hh₀H (Finset.singleton_subset_iff.mpr hv₀V)]
        have hEq : h₀ = ⟨r + (⟨0, by omega⟩ : Fin r).val, by omega⟩ := Fin.ext (by simp [h₀])
        rw [hEq, hfam_sing ⟨0, by omega⟩]
        simp [singLowerSet, v₀]
      have ho1 := (hom_insert_H h₁ {v₀} hh₁H (Finset.singleton_subset_iff.mpr hv₀V)).mp (h0 ho0)
      have hEq1 : h₁ = ⟨r + (⟨1, by omega⟩ : Fin r).val, by omega⟩ := Fin.ext (by simp [h₁])
      rw [hEq1, hfam_sing ⟨1, by omega⟩] at ho1
      simp only [singLowerSet, Finset.mem_insert, Finset.mem_singleton] at ho1
      rcases ho1 with h0' | h1'
      · exact (Finset.singleton_nonempty v₀).ne_empty h0'
      · have hv := congrArg Fin.val (Finset.singleton_injective h1')
        simp [v₀] at hv
    · have h1 := (lemma2_2_desirable_iff_omissible G h₁ h₀).mp hd10 {v₁}
        (by simp [h₁, v₁]; omega)
        (by simp [h₀, v₁]; omega)
      have ho1 : G.omissible {h₁, v₁} := by
        rw [hom_insert_H h₁ {v₁} hh₁H (Finset.singleton_subset_iff.mpr hv₁V)]
        have hEq1 : h₁ = ⟨r + (⟨1, by omega⟩ : Fin r).val, by omega⟩ := Fin.ext (by simp [h₁])
        rw [hEq1, hfam_sing ⟨1, by omega⟩]
        simp [singLowerSet, v₁]
      have ho0 := (hom_insert_H h₀ {v₁} hh₀H (Finset.singleton_subset_iff.mpr hv₁V)).mp (h1 ho1)
      have hEq0 : h₀ = ⟨r + (⟨0, by omega⟩ : Fin r).val, by omega⟩ := Fin.ext (by simp [h₀])
      rw [hEq0, hfam_sing ⟨0, by omega⟩] at ho0
      simp only [singLowerSet, Finset.mem_insert, Finset.mem_singleton] at ho0
      rcases ho0 with h0' | h1'
      · exact (Finset.singleton_nonempty v₁).ne_empty h0'
      · have hv := congrArg Fin.val (Finset.singleton_injective h1')
        simp [v₁] at hv
  exact ⟨hvf, hnf, htypes, hnak, hnc⟩

/-- **Theorem 1.3(b):** Explicit Dedekind family `G_S(n, t, r)` achieving `ν = n - r` and
`numTypes = t` for every `r ≥ 2`, `2r + 1 ≤ t ≤ D(r) - 1 + r`, and `n ≥ t`. -/
theorem theorem1_3b_dedekind_family (n t r : ℕ) (hr : 2 ≤ r)
    (ht1 : 2 * r + 1 ≤ t) (ht2 : t ≤ dedekindNum r - 1 + r) (hnt : t ≤ n) :
    ∃ G : SimpleGame n,
      G.IsVetoerFree ∧ G.IsNullFree ∧ G.numTypes = t ∧
      G.nakamuraNum = ((n - r : ℕ) : ℕ∞) := by
  have h := dedekindGame_properties n t r hr ht1 ht2 hnt
  exact ⟨dedekindGame n t r hr ht1 ht2 hnt, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

-- ============================================================================
-- 4. Exact `ν = n - 2` Upper Bound `t ≤ 7` (Hall + Tutte, Theorem 1.2(a))
-- ============================================================================

/-- Pair graph of a simple game: edges are omissible pairs `{x, y}`. -/
def pairGraph {n : ℕ} (G : SimpleGame n) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ G.omissible {x, y}
  symm := ⟨fun x y h => ⟨h.1.symm, Finset.pair_comm x y ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Join of `Gpair` with `m` universal dummy vertices (`Fin n ⊕ Fin m`). -/
private def joinComplete {n : ℕ} (Gpair : SimpleGraph (Fin n)) (m : ℕ) :
    SimpleGraph (Fin n ⊕ Fin m) where
  Adj
    | Sum.inl x, Sum.inl y => Gpair.Adj x y
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | Sum.inr i, Sum.inr j => i ≠ j
  symm := ⟨by
    rintro (x | i) (y | j) h
    · exact Gpair.adj_symm h
    · trivial
    · trivial
    · exact h.symm⟩
  loopless := ⟨by
    rintro (x | i) h
    · exact Gpair.loopless.irrefl x h
    · exact h rfl⟩

/-- In a pair-determined simple game (`∀ C, G.omissible C → C.card ≤ 2`), any two non-adjacent
vertices with identical neighborhoods in `pairGraph G` are desirability-equivalent. -/
private lemma desirEquiv_of_same_neighbors {n : ℕ} (G : SimpleGame n) (hvf : G.IsVetoerFree)
    (hcard2 : ∀ C : Finset (Fin n), G.omissible C → C.card ≤ 2)
    {x y : Fin n} (hxy : x ≠ y)
    (hnbr : ∀ z : Fin n, z ≠ x → z ≠ y → (G.omissible {x, z} ↔ G.omissible {y, z})) :
    G.DesirEquiv x y := by
  have _ := hxy
  have hsing := G.isVetoerFree_iff_omissible_singleton.mp hvf
  rw [lemma2_2_desirEquiv_iff_omissible]
  intro C hxC hyC
  by_cases hC0 : C = ∅
  · subst hC0; simp [hsing]
  · by_cases hC1 : C.card = 1
    · rcases Finset.card_eq_one.mp hC1 with ⟨z, rfl⟩
      have hzx : z ≠ x := fun h => hxC (by simp [h])
      have hzy : z ≠ y := fun h => hyC (by simp [h])
      exact hnbr z hzx hzy
    · have hCge2 : 2 ≤ C.card := by
        have := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hC0); omega
      constructor <;> intro ho <;> exfalso
      · have hle := hcard2 _ ho; rw [Finset.card_insert_of_notMem hxC] at hle; omega
      · have hle := hcard2 _ ho; rw [Finset.card_insert_of_notMem hyC] at hle; omega

/-- Helper for Case B (`|S| = 0`): an isolated connected component `C` of size `2` or `3` in a
pair-determined graph always contains two distinct equivalent vertices. -/
private lemma exists_equiv_pair_in_small_component {n : ℕ} (G : SimpleGame n) (hvf : G.IsVetoerFree)
    (hcard2 : ∀ C : Finset (Fin n), G.omissible C → C.card ≤ 2)
    (K : Finset (Fin n)) (hKcard : K.card = 2 ∨ K.card = 3)
    (hKclosed : ∀ x ∈ K, ∀ z : Fin n, z ∉ K → ¬ G.omissible {x, z}) :
    ∃ a b : Fin n, a ∈ K ∧ b ∈ K ∧ a ≠ b ∧ G.DesirEquiv a b := by
  rcases hKcard with h2 | h3
  · rcases Finset.card_eq_two.mp h2 with ⟨a, b, hab, rfl⟩
    refine ⟨a, b, by simp, by simp, hab, desirEquiv_of_same_neighbors G hvf hcard2 hab ?_⟩
    intro z hza hzb
    have hzK : z ∉ ({a, b} : Finset (Fin n)) := by simp [hza, hzb]
    exact ⟨fun h => absurd h (hKclosed a (by simp) z hzK),
      fun h => absurd h (hKclosed b (by simp) z hzK)⟩
  · rcases Finset.card_eq_three.mp h3 with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have hmk : ∀ u v w : Fin n, u ∈ ({a, b, c} : Finset (Fin n)) →
        v ∈ ({a, b, c} : Finset (Fin n)) →
        u ≠ v → u ≠ w → v ≠ w → ({a, b, c} : Finset (Fin n)) = {u, v, w} →
        (G.omissible {u, w} ↔ G.omissible {v, w}) →
        ∃ x y : Fin n, x ∈ ({a, b, c} : Finset (Fin n)) ∧ y ∈ ({a, b, c} : Finset (Fin n)) ∧
          x ≠ y ∧ G.DesirEquiv x y := by
      intro u v w hu hv huv _ _ hEq hiff
      refine ⟨u, v, hu, hv, huv, desirEquiv_of_same_neighbors G hvf hcard2 huv ?_⟩
      intro z hzu hzv
      by_cases hzw : z = w
      · subst hzw; exact hiff
      · have hzK : z ∉ ({a, b, c} : Finset (Fin n)) := by
          rw [hEq]; simp [hzu, hzv, hzw]
        exact ⟨fun h => absurd h (hKclosed u hu z hzK),
          fun h => absurd h (hKclosed v hv z hzK)⟩
    by_cases h1 : G.omissible {a, b} <;> by_cases h2 : G.omissible {a, c} <;>
      by_cases h3 : G.omissible {b, c}
    · exact hmk a b c (by simp) (by simp) hab hac hbc rfl (by tauto)
    · exact hmk b c a (by simp) (by simp) hbc hab.symm hac.symm (by ext x; simp; tauto)
        (by rw [Finset.pair_comm b a, Finset.pair_comm c a]; tauto)
    · exact hmk a c b (by simp) (by simp) hac hab hbc.symm (by ext x; simp; tauto)
        (by rw [Finset.pair_comm c b]; tauto)
    · exact hmk a b c (by simp) (by simp) hab hac hbc rfl (by tauto)
    · exact hmk a b c (by simp) (by simp) hab hac hbc rfl (by tauto)
    · exact hmk a c b (by simp) (by simp) hac hab hbc.symm (by ext x; simp; tauto)
        (by rw [Finset.pair_comm c b]; tauto)
    · exact hmk b c a (by simp) (by simp) hbc hab.symm hac.symm (by ext x; simp; tauto)
        (by rw [Finset.pair_comm b a, Finset.pair_comm c a]; tauto)
    · exact hmk a b c (by simp) (by simp) hab hac hbc rfl (by tauto)

/-- **Theorem 1.2(a):** Every vetoer-free simple game on `n ≥ 4` players with `ν = n - 2`
has at most `7` player equivalence classes (proved via Hall's Marriage Theorem and
Mathlib's `SimpleGraph.tutte`). -/
theorem theorem1_2a_nu_n_minus_2_bound {n : ℕ} (hn : 4 ≤ n)
    (G : SimpleGame n) (hvf : G.IsVetoerFree)
    (hnak : G.nakamuraNum = ((n - 2 : ℕ) : ℕ∞)) :
    G.numTypes ≤ 7 := by
  classical
  -- Basic structural prohibitions from `ν = n - 2`.
  have hcard3 : ∀ C : Finset (Fin n), G.omissible C → C.card ≤ 3 := by
    intro C hC
    by_contra hgt
    have hle := nakamuraNum_le_of_omissible G hvf C hC
    rw [hnak] at hle
    have hnat : n - 2 ≤ 1 + (n - C.card) := Nat.cast_le.mp hle
    have hCle : C.card ≤ n := by simpa using Finset.card_le_univ C
    omega
  have hno_triple_pair : ∀ T P : Finset (Fin n), T.card = 3 → P.card = 2 →
      Disjoint T P → G.omissible T → ¬ G.omissible P := by
    intro T P hT hP hdisj hoT hoP
    have hne : T ≠ P := fun h => by rw [h] at hT; omega
    have hle := nakamuraNum_le_of_two_disjoint_omissible G hvf T P hoT hoP hdisj hne
    rw [hnak, hT, hP] at hle
    have hnat : n - 2 ≤ 2 + (n - (3 + 2)) := Nat.cast_le.mp hle
    have h5 : 5 ≤ n := by
      have hsub : (T ∪ P).card ≤ n := by simpa using Finset.card_le_univ (T ∪ P)
      rw [Finset.card_union_of_disjoint hdisj, hT, hP] at hsub
      exact hsub
    omega
  have hno_three_pairs : ∀ P₁ P₂ P₃ : Finset (Fin n),
      P₁.card = 2 → P₂.card = 2 → P₃.card = 2 →
      Disjoint P₁ P₂ → Disjoint P₁ P₃ → Disjoint P₂ P₃ →
      G.omissible P₁ → G.omissible P₂ → ¬ G.omissible P₃ := by
    intro P₁ P₂ P₃ h1 h2 h3 hd12 hd13 hd23 ho1 ho2 ho3
    have hne12 : P₁ ≠ P₂ := fun h => by
      subst h
      have hne : P₁.Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨x, hx⟩
      exact Finset.disjoint_left.mp hd12 hx hx
    have hne13 : P₁ ≠ P₃ := fun h => by
      subst h
      have hne : P₁.Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨x, hx⟩
      exact Finset.disjoint_left.mp hd13 hx hx
    have hne23 : P₂ ≠ P₃ := fun h => by
      subst h
      have hne : P₂.Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨x, hx⟩
      exact Finset.disjoint_left.mp hd23 hx hx
    have hle := nakamuraNum_le_of_three_disjoint_omissible G hvf P₁ P₂ P₃
      ho1 ho2 ho3 hd12 hd13 hd23 hne12 hne13 hne23
    rw [hnak, h1, h2, h3] at hle
    have hnat : n - 2 ≤ 3 + (n - (2 + 2 + 2)) := Nat.cast_le.mp hle
    have h6 : 6 ≤ n := by
      have hsub : (P₁ ∪ P₂ ∪ P₃).card ≤ n := by simpa using Finset.card_le_univ (P₁ ∪ P₂ ∪ P₃)
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
        Finset.card_union_of_disjoint hd12, h1, h2, h3] at hsub
      exact hsub
    omega
  -- Split into Case A (`∃ T₀, #T₀ = 3 ∧ G.omissible T₀`) vs Case B (no omissible triple).
  by_cases hA : ∃ T₀ : Finset (Fin n), T₀.card = 3 ∧ G.omissible T₀
  · -- Case A: Apply Hall's Marriage Theorem to the bipartite graph between `T₀` and `R = T₀ᶜ`.
    rcases hA with ⟨T₀, hT₀card, hT₀om⟩
    let R : Finset (Fin n) := T₀ᶜ
    have hR_pair_free : ∀ x y : Fin n, x ∈ R → y ∈ R → x ≠ y → ¬ G.omissible {x, y} := by
      intro x y hx hy hxy ho
      apply hno_triple_pair T₀ {x, y} hT₀card (Finset.card_pair hxy) _ hT₀om ho
      rw [Finset.disjoint_right]
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_compl.mp hx
      · exact Finset.mem_compl.mp hy
    let nb : {x : Fin n // x ∈ T₀} → Finset (Fin n) := fun x =>
      R.filter fun y => G.omissible {x.1, y}
    have hno_matching : ¬ ∃ f : {x : Fin n // x ∈ T₀} → Fin n,
        Function.Injective f ∧ ∀ x, f x ∈ nb x := by
      rintro ⟨f, hfinj, hfmem⟩
      rcases Finset.card_eq_three.mp hT₀card with ⟨a, b, c, hab, hac, hbc, hT₀eq⟩
      let ha : {x : Fin n // x ∈ T₀} := ⟨a, hT₀eq ▸ by simp⟩
      let hb : {x : Fin n // x ∈ T₀} := ⟨b, hT₀eq ▸ by simp⟩
      let hc : {x : Fin n // x ∈ T₀} := ⟨c, hT₀eq ▸ by simp⟩
      have hfaR : f ha ∈ R := (Finset.mem_filter.mp (hfmem ha)).1
      have hfbR : f hb ∈ R := (Finset.mem_filter.mp (hfmem hb)).1
      have hfcR : f hc ∈ R := (Finset.mem_filter.mp (hfmem hc)).1
      have hfaO : G.omissible {a, f ha} := (Finset.mem_filter.mp (hfmem ha)).2
      have hfbO : G.omissible {b, f hb} := (Finset.mem_filter.mp (hfmem hb)).2
      have hfcO : G.omissible {c, f hc} := (Finset.mem_filter.mp (hfmem hc)).2
      have hne_TR : ∀ u : Fin n, u ∈ T₀ → ∀ v : Fin n, v ∈ R → u ≠ v :=
        fun u hu v hv heq => Finset.mem_compl.mp hv (heq ▸ hu)
      have hfab : f ha ≠ f hb := fun h => hab (congrArg Subtype.val (hfinj h))
      have hfac : f ha ≠ f hc := fun h => hac (congrArg Subtype.val (hfinj h))
      have hfbc : f hb ≠ f hc := fun h => hbc (congrArg Subtype.val (hfinj h))
      exact hno_three_pairs {a, f ha} {b, f hb} {c, f hc}
        (Finset.card_pair (hne_TR a ha.2 (f ha) hfaR))
        (Finset.card_pair (hne_TR b hb.2 (f hb) hfbR))
        (Finset.card_pair (hne_TR c hc.2 (f hc) hfcR))
        (disjoint_pair_pair hab (hne_TR a ha.2 (f hb) hfbR)
          (hne_TR b hb.2 (f ha) hfaR).symm hfab)
        (disjoint_pair_pair hac (hne_TR a ha.2 (f hc) hfcR)
          (hne_TR c hc.2 (f ha) hfaR).symm hfac)
        (disjoint_pair_pair hbc (hne_TR b hb.2 (f hc) hfcR)
          (hne_TR c hc.2 (f hb) hfbR).symm hfbc)
        hfaO hfbO hfcO
    rw [← Finset.all_card_le_biUnion_card_iff_existsInjective'] at hno_matching
    push Not at hno_matching
    rcases hno_matching with ⟨W, hWlt⟩
    have hWle3 : W.card ≤ 3 := by
      have := Finset.card_le_univ W
      rw [Fintype.card_coe, hT₀card] at this
      exact this
    have hWcases : W.card = 1 ∨ W.card = 2 ∨ W.card = 3 := by omega
    rcases hWcases with hW1 | hW2 | hW3
    · -- `|W| = 1`: `W = {c}` has no neighbor in `R`, so `U = T₀ \ {c}` (size 2) has pair-free complement.
      rcases Finset.card_eq_one.mp hW1 with ⟨c, rfl⟩
      have hnb_empty : nb c = ∅ := by
        rw [Finset.singleton_biUnion] at hWlt
        exact Finset.card_eq_zero.mp (by omega)
      let U : Finset (Fin n) := T₀.erase c.1
      have hUcard : U.card = 2 := by rw [Finset.card_erase_of_mem c.2, hT₀card]
      have hUfree : ∀ x y : Fin n, x ∉ U → y ∉ U → x ≠ y → ¬ G.omissible {x, y} := by
        intro x y hx hy hxy ho
        have hx' : x = c.1 ∨ x ∈ R := by
          by_cases hxT : x ∈ T₀
          · left
            by_contra hne
            exact hx (Finset.mem_erase.mpr ⟨hne, hxT⟩)
          · exact Or.inr (Finset.mem_compl.mpr hxT)
        have hy' : y = c.1 ∨ y ∈ R := by
          by_cases hyT : y ∈ T₀
          · left
            by_contra hne
            exact hy (Finset.mem_erase.mpr ⟨hne, hyT⟩)
          · exact Or.inr (Finset.mem_compl.mpr hyT)
        rcases hx' with rfl | hxR <;> rcases hy' with rfl | hyR
        · exact hxy rfl
        · have : y ∈ nb c := Finset.mem_filter.mpr ⟨hyR, ho⟩
          rw [hnb_empty] at this
          exact Finset.notMem_empty _ this
        · have : x ∈ nb c := Finset.mem_filter.mpr ⟨hxR, Finset.pair_comm x c.1 ▸ ho⟩
          rw [hnb_empty] at this
          exact Finset.notMem_empty _ this
        · exact hR_pair_free x y hxR hyR hxy ho
      have hbound := numTypes_le_dedekind_of_compl_pair_free G hvf U hUfree
      rw [hUcard, dedekindNum_two] at hbound
      omega
    · -- `|W| = 2`: `|N_B(W)| ≤ 1`, leaving a single vertex `a ∈ T₀ \ W`, so `R'` has ≤ 2 classes.
      have hnb_le1 : (W.biUnion nb).card ≤ 1 := by omega
      let Wval : Finset (Fin n) := W.image Subtype.val
      have hWval_sub : Wval ⊆ T₀ := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨y, -, rfl⟩; exact y.2
      have hWval_card : Wval.card = 2 := by
        rw [Finset.card_image_of_injective W Subtype.val_injective, hW2]
      have hdiff_card : (T₀ \ Wval).card = 1 := by
        rw [Finset.card_sdiff_of_subset hWval_sub, hT₀card, hWval_card]
      rcases Finset.card_eq_one.mp hdiff_card with ⟨a, haEq⟩
      let U : Finset (Fin n) := T₀ ∪ W.biUnion nb
      have hUcard : U.card ≤ 4 := by
        change (T₀ ∪ W.biUnion nb).card ≤ 4
        have := Finset.card_union_le T₀ (W.biUnion nb)
        omega
      let tag : Fin n → Bool := fun x => decide (G.omissible {x, a})
      have hsing := G.isVetoerFree_iff_omissible_singleton.mp hvf
      have htag : ∀ x y : Fin n, x ∉ U → y ∉ U → tag x = tag y → G.DesirEquiv x y := by
        intro x y hxU hyU hxy
        have hxR : x ∈ R := Finset.mem_compl.mpr (fun h => hxU (Finset.mem_union_left _ h))
        have hyR : y ∈ R := Finset.mem_compl.mpr (fun h => hyU (Finset.mem_union_left _ h))
        have hxN : x ∉ W.biUnion nb := fun h => hxU (Finset.mem_union_right _ h)
        have hyN : y ∉ W.biUnion nb := fun h => hyU (Finset.mem_union_right _ h)
        have hno_z : ∀ u : Fin n, u ∈ R → u ∉ W.biUnion nb → ∀ z : Fin n, z ≠ u → z ≠ a →
            ¬ G.omissible {u, z} := by
          intro u huR huN z hzu hza ho
          by_cases hzT : z ∈ T₀
          · have hzW : z ∈ Wval := by
              by_contra hnot
              have hmem : z ∈ T₀ \ Wval := Finset.mem_sdiff.mpr ⟨hzT, hnot⟩
              rw [haEq, Finset.mem_singleton] at hmem
              exact hza hmem
            rcases Finset.mem_image.mp hzW with ⟨w, hwW, rfl⟩
            exact huN (Finset.mem_biUnion.mpr ⟨w, hwW,
              Finset.mem_filter.mpr ⟨huR, Finset.pair_comm u w.1 ▸ ho⟩⟩)
          · exact hR_pair_free u z huR (Finset.mem_compl.mpr hzT) hzu.symm ho
        have hiff_a : G.omissible {x, a} ↔ G.omissible {y, a} := by
          have := congrArg (· = true) hxy
          simpa [tag] using this
        rw [lemma2_2_desirEquiv_iff_omissible]
        intro C hxC hyC
        by_cases hC0 : C = ∅
        · subst hC0; simp [hsing]
        · by_cases hCa : C = {a}
          · subst hCa; exact hiff_a
          · have hex_z : ∃ z ∈ C, z ≠ a := by
              by_contra hno; push Not at hno
              rcases Finset.ne_empty_iff_nonempty.mp hC0 with ⟨z₀, hz₀⟩
              have hEq : C = {a} := by
                ext z; simp only [Finset.mem_singleton]
                exact ⟨hno z, fun h => h ▸ (hno z₀ hz₀ ▸ hz₀)⟩
              exact hCa hEq
            rcases hex_z with ⟨z, hzC, hza⟩
            have hzx : z ≠ x := fun h => hxC (h ▸ hzC)
            have hzy : z ≠ y := fun h => hyC (h ▸ hzC)
            constructor <;> intro ho <;> exfalso
            · exact hno_z x hxR hxN z hzx hza (G.omissible_mono (by
                intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with rfl | rfl
                · exact Finset.mem_insert_self _ _
                · exact Finset.mem_insert_of_mem hzC) ho)
            · exact hno_z y hyR hyN z hzy hza (G.omissible_mono (by
                intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with rfl | rfl
                · exact Finset.mem_insert_self _ _
                · exact Finset.mem_insert_of_mem hzC) ho)
      have hle := G.numTypes_le_card_add_image_compl U tag htag
      have himg : (Uᶜ.image tag).card ≤ 2 := by
        calc (Uᶜ.image tag).card ≤ (Finset.univ : Finset Bool).card :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = 2 := by decide
      omega
    · -- `|W| = 3`: `W = univ`, `|N_B(T₀)| ≤ 2`, so every vertex outside `T₀ ∪ N_B(T₀)` is isolated.
      have hnb_le2 : (W.biUnion nb).card ≤ 2 := by omega
      have hWuniv : W = Finset.univ := Finset.eq_univ_of_card W (by rw [Fintype.card_coe, hT₀card, hW3])
      let U : Finset (Fin n) := T₀ ∪ W.biUnion nb
      have hUcard : U.card ≤ 5 := by
        change (T₀ ∪ W.biUnion nb).card ≤ 5
        have := Finset.card_union_le T₀ (W.biUnion nb)
        omega
      have hsing := G.isVetoerFree_iff_omissible_singleton.mp hvf
      have htag : ∀ x y : Fin n, x ∉ U → y ∉ U → (0 : Fin 1) = (0 : Fin 1) → G.DesirEquiv x y := by
        intro x y hxU hyU _
        have hxR : x ∈ R := Finset.mem_compl.mpr (fun h => hxU (Finset.mem_union_left _ h))
        have hyR : y ∈ R := Finset.mem_compl.mpr (fun h => hyU (Finset.mem_union_left _ h))
        have hxN : x ∉ W.biUnion nb := fun h => hxU (Finset.mem_union_right _ h)
        have hyN : y ∉ W.biUnion nb := fun h => hyU (Finset.mem_union_right _ h)
        have hiso : ∀ u : Fin n, u ∈ R → u ∉ W.biUnion nb → ∀ z : Fin n, z ≠ u →
            ¬ G.omissible {u, z} := by
          intro u huR huN z hzu ho
          by_cases hzT : z ∈ T₀
          · exact huN (Finset.mem_biUnion.mpr ⟨⟨z, hzT⟩, hWuniv ▸ Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨huR, Finset.pair_comm u z ▸ ho⟩⟩)
          · exact hR_pair_free u z huR (Finset.mem_compl.mpr hzT) hzu.symm ho
        rw [lemma2_2_desirEquiv_iff_omissible]
        intro C hxC hyC
        by_cases hC0 : C = ∅
        · subst hC0; simp [hsing]
        · rcases Finset.ne_empty_iff_nonempty.mp hC0 with ⟨z, hzC⟩
          have hzx : z ≠ x := fun h => hxC (h ▸ hzC)
          have hzy : z ≠ y := fun h => hyC (h ▸ hzC)
          constructor <;> intro ho <;> exfalso
          · exact hiso x hxR hxN z hzx (G.omissible_mono (by
              intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem hzC) ho)
          · exact hiso y hyR hyN z hzy (G.omissible_mono (by
              intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem hzC) ho)
      have hle := G.numTypes_le_card_add_image_compl U (fun _ : Fin n => (0 : Fin 1)) htag
      have himg : (Uᶜ.image (fun _ : Fin n => (0 : Fin 1))).card ≤ 1 := by
        calc (Uᶜ.image (fun _ : Fin n => (0 : Fin 1))).card ≤ (Finset.univ : Finset (Fin 1)).card :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = 1 := Finset.card_fin 1
      omega
  · -- Case B: No omissible triple (`∀ C, G.omissible C → C.card ≤ 2`).
    push Not at hA
    have hcard2 : ∀ C : Finset (Fin n), G.omissible C → C.card ≤ 2 := by
      intro C hC
      have h3 := hcard3 C hC
      by_contra hgt
      exact hA C (by omega) hC
    by_cases hn5 : n ≤ 5
    · exact G.numTypes_le_n.trans (by omega)
    have hn6 : 6 ≤ n := by omega
    let Gpair := pairGraph G
    let Gplus : SimpleGraph (Fin n ⊕ Fin (n - 6)) := joinComplete Gpair (n - 6)
    -- Step B1: `Gplus` has no perfect matching (else `Gpair` has 3 disjoint edges).
    have hno_pm : ¬ ∃ M : Gplus.Subgraph, M.IsPerfectMatching := by
      rintro ⟨M, hMmatch, hMspan⟩
      have hpartner : ∀ v : Fin n ⊕ Fin (n - 6), ∃! w, M.Adj v w :=
        fun v => hMmatch (hMspan v)
      let p : Fin n ⊕ Fin (n - 6) → Fin n ⊕ Fin (n - 6) := fun v => (hpartner v).choose
      have hp_adj : ∀ v, M.Adj v (p v) := fun v => (hpartner v).choose_spec.1
      have hp_inv : ∀ v, p (p v) = v := fun v =>
        ((hpartner (p v)).choose_spec.2 v (M.adj_symm (hp_adj v))).symm
      have hp_ne : ∀ v, p v ≠ v := fun v h => by
        have hadj := hp_adj v
        rw [h] at hadj
        exact Gplus.loopless.irrefl v (M.adj_sub hadj)
      let A : Finset (Fin n) := Finset.univ.filter fun x : Fin n =>
        ∃ y : Fin n, p (Sum.inl x) = Sum.inl y
      have hAc_le : Aᶜ.card ≤ n - 6 := by
        have hq : ∀ x : {x : Fin n // x ∈ Aᶜ}, ∃ j : Fin (n - 6), p (Sum.inl x.1) = Sum.inr j := by
          intro x
          cases hpx : p (Sum.inl x.1) with
          | inl y =>
            exfalso
            have hxA : x.1 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hpx⟩
            exact Finset.mem_compl.mp x.2 hxA
          | inr j => exact ⟨j, rfl⟩
        let q : {x : Fin n // x ∈ Aᶜ} → Fin (n - 6) := fun x => (hq x).choose
        have hq_inj : Function.Injective q := by
          intro x₁ x₂ heq
          have h1 : p (Sum.inl x₁.1) = p (Sum.inl x₂.1) := by
            rw [(hq x₁).choose_spec, (hq x₂).choose_spec]
            exact congrArg Sum.inr heq
          have h2 := congrArg p h1
          rw [hp_inv, hp_inv] at h2
          exact Subtype.ext (Sum.inl.inj h2)
        have hle := Fintype.card_le_of_injective q hq_inj
        rw [Fintype.card_coe, Fintype.card_fin] at hle
        exact hle
      have hA_ge6 : 6 ≤ A.card := by
        have := Finset.card_add_card_compl A
        rw [Fintype.card_fin] at this
        omega
      have hpA : ∀ x : Fin n, x ∈ A → ∃ y ∈ A, x ≠ y ∧ G.omissible {x, y} ∧
          p (Sum.inl x) = Sum.inl y ∧ p (Sum.inl y) = Sum.inl x := by
        intro x hxA
        rcases (Finset.mem_filter.mp hxA).2 with ⟨y, hpx⟩
        have hpy : p (Sum.inl y) = Sum.inl x := by rw [← hpx, hp_inv]
        have hyA : y ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hpy⟩
        have hadj : Gpair.Adj x y := by
          have := M.adj_sub (hp_adj (Sum.inl x))
          rwa [hpx] at this
        exact ⟨y, hyA, hadj.1, hadj.2, hpx, hpy⟩
      -- Greedily extract 3 pairwise disjoint edges from `A`.
      rcases Finset.card_pos.mp (by omega : 0 < A.card) with ⟨x₁, hx₁A⟩
      rcases hpA x₁ hx₁A with ⟨y₁, hy₁A, hne1, ho1, hp1x, hp1y⟩
      have hA2_pos : 0 < (A \ {x₁, y₁}).card := by
        have := Finset.card_sdiff_add_card_inter A {x₁, y₁}
        have hle : (A ∩ {x₁, y₁}).card ≤ 2 :=
          (Finset.card_le_card Finset.inter_subset_right).trans (by rw [Finset.card_pair hne1])
        omega
      rcases Finset.card_pos.mp hA2_pos with ⟨x₂, hx₂⟩
      rcases Finset.mem_sdiff.mp hx₂ with ⟨hx₂A, hx₂_not1⟩
      rcases hpA x₂ hx₂A with ⟨y₂, hy₂A, hne2, ho2, hp2x, hp2y⟩
      have hy₂_not1 : y₂ ∉ ({x₁, y₁} : Finset (Fin n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx₂_not1 ⊢
        refine ⟨fun h => ?_, fun h => ?_⟩
        · subst h; rw [hp1x] at hp2y; exact hx₂_not1.2 (Sum.inl.inj hp2y).symm
        · subst h; rw [hp1y] at hp2y; exact hx₂_not1.1 (Sum.inl.inj hp2y).symm
      have hA3_pos : 0 < (A \ {x₁, y₁, x₂, y₂}).card := by
        have := Finset.card_sdiff_add_card_inter A {x₁, y₁, x₂, y₂}
        have hle : (A ∩ {x₁, y₁, x₂, y₂}).card ≤ 4 := by
          refine (Finset.card_le_card Finset.inter_subset_right).trans ?_
          calc ({x₁, y₁, x₂, y₂} : Finset (Fin n)).card
              ≤ ({y₁, x₂, y₂} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({x₂, y₂} : Finset (Fin n)).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
            _ ≤ 2 + 1 + 1 := by rw [Finset.card_pair hne2]
            _ = 4 := rfl
        omega
      rcases Finset.card_pos.mp hA3_pos with ⟨x₃, hx₃⟩
      rcases Finset.mem_sdiff.mp hx₃ with ⟨hx₃A, hx₃_not12⟩
      rcases hpA x₃ hx₃A with ⟨y₃, _, hne3, ho3, _, hp3y⟩
      have hy₃_not12 : y₃ ∉ ({x₁, y₁, x₂, y₂} : Finset (Fin n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx₃_not12 ⊢
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
        · subst h; rw [hp1x] at hp3y; exact hx₃_not12.2.1 (Sum.inl.inj hp3y).symm
        · subst h; rw [hp1y] at hp3y; exact hx₃_not12.1 (Sum.inl.inj hp3y).symm
        · subst h; rw [hp2x] at hp3y; exact hx₃_not12.2.2.2 (Sum.inl.inj hp3y).symm
        · subst h; rw [hp2y] at hp3y; exact hx₃_not12.2.2.1 (Sum.inl.inj hp3y).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx₂_not1 hy₂_not1 hx₃_not12 hy₃_not12
      exact hno_three_pairs {x₁, y₁} {x₂, y₂} {x₃, y₃}
        (Finset.card_pair hne1) (Finset.card_pair hne2) (Finset.card_pair hne3)
        (disjoint_pair_pair (Ne.symm hx₂_not1.1) (Ne.symm hy₂_not1.1)
          (Ne.symm hx₂_not1.2) (Ne.symm hy₂_not1.2))
        (disjoint_pair_pair (Ne.symm hx₃_not12.1) (Ne.symm hy₃_not12.1)
          (Ne.symm hx₃_not12.2.1) (Ne.symm hy₃_not12.2.1))
        (disjoint_pair_pair (Ne.symm hx₃_not12.2.2.1) (Ne.symm hy₃_not12.2.2.1)
          (Ne.symm hx₃_not12.2.2.2) (Ne.symm hy₃_not12.2.2.2))
        ho1 ho2 ho3
    -- Step B2: Apply `SimpleGraph.tutte` to get a Tutte violator `U`.
    rw [SimpleGraph.tutte] at hno_pm
    push Not at hno_pm
    rcases hno_pm with ⟨U, hUviol⟩
    let Hsub := (⊤ : Gplus.Subgraph).deleteVerts U
    let H := Hsub.coe
    change U.ncard < H.oddComponents.ncard at hUviol
    have hHverts_card : Nat.card Hsub.verts = (2 * n - 6) - U.ncard := by
      have hUle : U.ncard ≤ 2 * n - 6 := by
        have h1 : U.ncard ≤ Nat.card (Fin n ⊕ Fin (n - 6)) := by
          rw [← Set.ncard_univ]
          exact Set.ncard_le_ncard (Set.subset_univ U)
        rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h1
        omega
      have hEq : Hsub.verts = Uᶜ := by
        ext v; simp [Hsub]
      rw [hEq, Nat.card_coe_set_eq]
      have hadd := Set.ncard_add_ncard_compl U
      rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hadd
      omega
    -- Step B3: Parity gives `U.ncard + 2 ≤ H.oddComponents.ncard`.
    have hodd_iff : Odd H.oddComponents.ncard ↔ Odd U.ncard := by
      rw [SimpleGraph.odd_ncard_oddComponents, hHverts_card]
      have hUle : U.ncard ≤ 2 * n - 6 := by
        have h1 : U.ncard ≤ Nat.card (Fin n ⊕ Fin (n - 6)) := by
          rw [← Set.ncard_univ]; exact Set.ncard_le_ncard (Set.subset_univ U)
        rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h1
        omega
      simp only [Nat.odd_iff]
      omega
    have hviol2 : U.ncard + 2 ≤ H.oddComponents.ncard := by
      by_contra hlt
      have hEq1 : H.oddComponents.ncard = U.ncard + 1 := by omega
      have : Odd (U.ncard + 1) ↔ Odd U.ncard := by rwa [← hEq1]
      simp only [Nat.odd_iff] at this
      omega
    -- Step B4: Every universal dummy vertex `Sum.inr j` must belong to `U`.
    have hinr_in_U : ∀ j : Fin (n - 6), Sum.inr j ∈ U := by
      intro j
      by_contra hjU
      have hjH : Sum.inr j ∈ Hsub.verts := by simp [Hsub, hjU]
      let w : Hsub.verts := ⟨Sum.inr j, hjH⟩
      have hreach : ∀ v : Hsub.verts, H.Reachable v w := by
        intro v
        by_cases hvw : v = w
        · rw [hvw]
        · refine SimpleGraph.Adj.reachable ?_
          have hne : v.1 ≠ Sum.inr j := fun h => hvw (Subtype.ext h)
          have hadjG : Gplus.Adj v.1 (Sum.inr j) := by
            cases hv1 : v.1 with
            | inl x => trivial
            | inr i => exact fun h => hne (by rw [hv1, h])
          exact ⟨v.2, w.2, hadjG⟩
      have hsubsing : Subsingleton H.ConnectedComponent := by
        refine ⟨fun c₁ c₂ => ?_⟩
        induction c₁ using SimpleGraph.ConnectedComponent.ind with
        | _ v₁ =>
          induction c₂ using SimpleGraph.ConnectedComponent.ind with
          | _ v₂ =>
            exact SimpleGraph.ConnectedComponent.sound ((hreach v₁).trans (hreach v₂).symm)
      have hle1 : H.oddComponents.ncard ≤ 1 := by
        calc H.oddComponents.ncard ≤ Nat.card H.ConnectedComponent := by
              rw [← Set.ncard_univ]
              exact Set.ncard_le_ncard (Set.subset_univ _)
          _ ≤ 1 := by
              rw [Nat.card_eq_fintype_card]
              exact Fintype.card_le_one_iff_subsingleton.mpr hsubsing
      omega
    -- Step B5: Extract `S = {x : Fin n | Sum.inl x ∈ U}` and derive the component-excess sum `≤ 4 - 2|S|`.
    let S : Finset (Fin n) := Finset.univ.filter fun x : Fin n => Sum.inl x ∈ U
    have hUcard_eq : U.ncard = S.card + (n - 6) := by
      let Ufin : Finset (Fin n ⊕ Fin (n - 6)) := U.toFinset
      have hUeq : Ufin = S.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          (Finset.univ : Finset (Fin (n - 6))).map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext v
        cases v with
        | inl x => simp [Ufin, S]
        | inr j => simp [Ufin, hinr_in_U j]
      have hdisj : Disjoint (S.map ⟨Sum.inl, Sum.inl_injective⟩)
          ((Finset.univ : Finset (Fin (n - 6))).map ⟨Sum.inr, Sum.inr_injective⟩) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        rcases Finset.mem_map.mp hv1 with ⟨_, -, rfl⟩
        rcases Finset.mem_map.mp hv2 with ⟨_, -, h⟩
        simp only [Function.Embedding.coeFn_mk] at h
        cases h
      rw [Set.ncard_eq_toFinset_card', show U.toFinset = Ufin from rfl, hUeq,
        Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, Finset.card_fin]
    have hHcard_eq : Fintype.card Hsub.verts = n - S.card := by
      have h1 := hHverts_card
      rw [Nat.card_eq_fintype_card, hUcard_eq] at h1
      have hSle : S.card ≤ n := by simpa using Finset.card_le_univ S
      omega
    have hsum_comps : ∑ C : H.ConnectedComponent, C.supp.ncard = n - S.card := by
      have h1 : (Finset.univ : Finset Hsub.verts) =
          (Finset.univ : Finset H.ConnectedComponent).biUnion fun C => C.supp.toFinset := by
        ext v
        simp only [Finset.mem_univ, Finset.mem_biUnion, Set.mem_toFinset, true_and, true_iff]
        exact ⟨H.connectedComponentMk v, rfl⟩
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset H.ConnectedComponent)
          (fun C : H.ConnectedComponent => C.supp.toFinset) := fun C₁ _ C₂ _ hne =>
        Set.disjoint_toFinset.mpr (SimpleGraph.pairwise_disjoint_supp_connectedComponent H hne)
      have hcard := congrArg Finset.card h1
      rw [Finset.card_univ, hHcard_eq, Finset.card_biUnion hdisj] at hcard
      rw [hcard]
      exact Finset.sum_congr rfl fun C _ => Set.ncard_eq_toFinset_card' C.supp
    let excess : H.ConnectedComponent → ℕ := fun C =>
      if Odd C.supp.ncard then C.supp.ncard - 1 else C.supp.ncard
    have hodd_count : H.oddComponents.ncard =
        (Finset.univ.filter fun C : H.ConnectedComponent => Odd C.supp.ncard).card := by
      rw [Set.ncard_eq_toFinset_card']
      congr 1
      ext C
      simp [SimpleGraph.oddComponents]
    have hexcess_sum : (∑ C : H.ConnectedComponent, excess C) + H.oddComponents.ncard = n - S.card := by
      rw [hodd_count, ← hsum_comps]
      have hsplit : ∑ C : H.ConnectedComponent, C.supp.ncard =
          ∑ C : H.ConnectedComponent, (excess C + if Odd C.supp.ncard then 1 else 0) := by
        refine Finset.sum_congr rfl fun C _ => ?_
        dsimp only [excess]
        split_ifs with hodd
        · have hpos : 1 ≤ C.supp.ncard := (Set.ncard_pos (Set.toFinite C.supp)).mpr C.nonempty_supp
          omega
        · omega
      rw [hsplit, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
    have hsum_excess_le : (∑ C : H.ConnectedComponent, excess C) + 2 * S.card ≤ 4 := by
      have hSle : S.card ≤ n := by simpa using Finset.card_le_univ S
      omega
    -- Properties of `excess C` and nontrivial components (`2 ≤ C.supp.ncard`).
    have hexcess_ge2 : ∀ C : H.ConnectedComponent, 2 ≤ C.supp.ncard → 2 ≤ excess C := by
      intro C hC2
      dsimp only [excess]
      split_ifs with hodd
      · rcases hodd with ⟨k, hk⟩; omega
      · exact hC2
    have hcard_le_excess_add_one : ∀ C : H.ConnectedComponent, C.supp.ncard ≤ excess C + 1 := by
      intro C; dsimp only [excess]; split_ifs <;> omega
    -- Map every vertex `x ∈ Sᶜ` to its vertex in `Hsub.verts`.
    have hinl_in_H : ∀ x : Fin n, x ∉ S → Sum.inl x ∈ Hsub.verts := by
      intro x hxS
      have : Sum.inl x ∉ U := by simpa [S] using hxS
      simp [Hsub, this]
    -- Component vertex projection back to `Finset (Fin n)`.
    let compFinset : H.ConnectedComponent → Finset (Fin n) := fun C =>
      Finset.univ.filter fun x : Fin n => ∃ hx : Sum.inl x ∈ Hsub.verts, ⟨Sum.inl x, hx⟩ ∈ C.supp
    have hcomp_card : ∀ C : H.ConnectedComponent, (compFinset C).card = C.supp.ncard := by
      intro C
      rw [Set.ncard_eq_toFinset_card']
      refine Finset.card_nbij (fun x : Fin n =>
          if hx : Sum.inl x ∈ Hsub.verts then ⟨Sum.inl x, hx⟩ else C.nonempty_supp.some) ?_ ?_ ?_
      · intro x hx
        simp only [compFinset, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases hx with ⟨hxH, hxC⟩
        simp [hxH, hxC]
      · intro x hx y hy hxy
        rcases (Finset.mem_filter.mp hx).2 with ⟨hxH, _⟩
        rcases (Finset.mem_filter.mp hy).2 with ⟨hyH, _⟩
        simp only [hxH, hyH, ↓reduceDIte, Subtype.mk.injEq, Sum.inl.injEq] at hxy
        exact hxy
      · intro v hv
        rw [Finset.mem_coe, Set.mem_toFinset] at hv
        cases hv1 : v.1 with
        | inr j =>
          exfalso
          have hmem := v.2
          simp only [Hsub, SimpleGraph.Subgraph.deleteVerts_verts] at hmem
          exact hmem.2 (hv1 ▸ hinr_in_U j)
        | inl x =>
          have hxH : Sum.inl x ∈ Hsub.verts := hv1 ▸ v.2
          have hvEq : (⟨Sum.inl x, hxH⟩ : Hsub.verts) = v := Subtype.ext hv1.symm
          refine ⟨x, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxH, hvEq.symm ▸ hv⟩), ?_⟩
          simp [hxH, hvEq]
    have hcomp_closed : ∀ C : H.ConnectedComponent, ∀ x ∈ compFinset C, ∀ y : Fin n,
        y ∉ S → y ∉ compFinset C → ¬ G.omissible {x, y} := by
      intro C x hxC y hyS hyC ho
      rcases (Finset.mem_filter.mp hxC).2 with ⟨hxH, hxSupp⟩
      have hyH : Sum.inl y ∈ Hsub.verts := hinl_in_H y hyS
      have hxy : x ≠ y := fun h => hyC (h ▸ hxC)
      have hadj : H.Adj ⟨Sum.inl x, hxH⟩ ⟨Sum.inl y, hyH⟩ := ⟨hxH, hyH, ⟨hxy, ho⟩⟩
      have hreach : H.Reachable ⟨Sum.inl x, hxH⟩ ⟨Sum.inl y, hyH⟩ := hadj.reachable
      have hySupp : ⟨Sum.inl y, hyH⟩ ∈ C.supp := by
        have hxEq : H.connectedComponentMk ⟨Sum.inl x, hxH⟩ = C := hxSupp
        change H.connectedComponentMk ⟨Sum.inl y, hyH⟩ = C
        rw [← hxEq]
        exact SimpleGraph.ConnectedComponent.sound hreach.symm
      exact hyC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyH, hySupp⟩)
    let Nontriv : Finset H.ConnectedComponent := Finset.univ.filter fun C => 2 ≤ C.supp.ncard
    let Vnt : Finset (Fin n) := Nontriv.biUnion compFinset
    -- Every vertex outside `S ∪ Vnt` has NO neighbor outside `S`!
    have hiso_no_nbr : ∀ x : Fin n, x ∉ S ∪ Vnt → ∀ z : Fin n, z ∉ S → z ≠ x →
        ¬ G.omissible {x, z} := by
      intro x hxU z hzS hzx ho
      have hxS : x ∉ S := fun h => hxU (Finset.mem_union_left _ h)
      have hxVnt : x ∉ Vnt := fun h => hxU (Finset.mem_union_right _ h)
      have hxH : Sum.inl x ∈ Hsub.verts := hinl_in_H x hxS
      have hzH : Sum.inl z ∈ Hsub.verts := hinl_in_H z hzS
      let Cx := H.connectedComponentMk ⟨Sum.inl x, hxH⟩
      have hxCx : ⟨Sum.inl x, hxH⟩ ∈ Cx.supp := rfl
      have hadj : H.Adj ⟨Sum.inl x, hxH⟩ ⟨Sum.inl z, hzH⟩ := ⟨hxH, hzH, ⟨hzx.symm, ho⟩⟩
      have hzCx : ⟨Sum.inl z, hzH⟩ ∈ Cx.supp :=
        SimpleGraph.ConnectedComponent.sound hadj.reachable.symm
      have h2 : 2 ≤ Cx.supp.ncard := by
        have hsub : ({⟨Sum.inl x, hxH⟩, ⟨Sum.inl z, hzH⟩} : Finset Hsub.verts) ⊆ Cx.supp.toFinset := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl <;> simp [hxCx, hzCx]
        have hne : (⟨Sum.inl x, hxH⟩ : Hsub.verts) ≠ ⟨Sum.inl z, hzH⟩ := fun h =>
          hzx (Sum.inl.inj (congrArg Subtype.val h)).symm
        have hle := Finset.card_le_card hsub
        rw [Finset.card_pair hne, ← Set.ncard_eq_toFinset_card'] at hle
        exact hle
      exact hxVnt (Finset.mem_biUnion.mpr ⟨Cx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxH, hxCx⟩⟩)
    -- Two vertices outside `S ∪ Vnt` with the same neighborhood inside `S` are equivalent!
    have hiso_equiv : ∀ x y : Fin n, x ∉ S ∪ Vnt → y ∉ S ∪ Vnt →
        (S.filter fun s => G.omissible {x, s}) = (S.filter fun s => G.omissible {y, s}) →
        G.DesirEquiv x y := by
      intro x y hxU hyU hnbr
      by_cases hxy : x = y
      · subst hxy; exact G.desirSetoid.refl _
      apply desirEquiv_of_same_neighbors G hvf hcard2 hxy
      intro z hzx hzy
      by_cases hzS : z ∈ S
      · have hmem := Finset.ext_iff.mp hnbr z
        simpa [hzS] using hmem
      · exact ⟨fun h => absurd h (hiso_no_nbr x hxU z hzS hzx),
          fun h => absurd h (hiso_no_nbr y hyU z hzS hzy)⟩
    have hVnt_card_le : Vnt.card ≤ ∑ C ∈ Nontriv, C.supp.ncard := by
      calc Vnt.card ≤ ∑ C ∈ Nontriv, (compFinset C).card := Finset.card_biUnion_le
        _ = ∑ C ∈ Nontriv, C.supp.ncard := Finset.sum_congr rfl fun C _ => hcomp_card C
    have hNontriv_sum_excess : ∑ C ∈ Nontriv, excess C ≤ ∑ C : H.ConnectedComponent, excess C :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ Nontriv)
    have hNontriv_card : 2 * Nontriv.card ≤ ∑ C ∈ Nontriv, excess C := by
      have h2 := Finset.sum_le_sum fun C (hC : C ∈ Nontriv) =>
        hexcess_ge2 C (Finset.mem_filter.mp hC).2
      rw [Finset.sum_const, smul_eq_mul] at h2
      omega
    -- Inspect the three possible values `S.card ∈ {0, 1, 2}`.
    have hScases : S.card = 2 ∨ S.card = 1 ∨ S.card = 0 := by omega
    rcases hScases with hS2 | hS1 | hS0
    · -- `|S| = 2`: `Nontriv = ∅`, so `Vnt = ∅` and `numTypes ≤ 2^2 + 2 = 6 ≤ 7`.
      have hNt0 : Nontriv = ∅ := Finset.card_eq_zero.mp (by omega)
      have hVnt0 : Vnt = ∅ := by simp [Vnt, hNt0]
      let f : Fin n → Finset (Fin n) := fun x => S.filter fun s => G.omissible {x, s}
      have hle := G.numTypes_le_card_add_image_compl S f fun x y hx hy heq =>
        hiso_equiv x y (by simpa [hVnt0] using hx) (by simpa [hVnt0] using hy) heq
      have himg : (Sᶜ.image f).card ≤ 2 ^ S.card := by
        calc (Sᶜ.image f).card ≤ S.powerset.card := Finset.card_le_card fun A hA => by
              rcases Finset.mem_image.mp hA with ⟨x, -, rfl⟩
              exact Finset.mem_powerset.mpr (Finset.filter_subset _ S)
          _ = 2 ^ S.card := Finset.card_powerset S
      rw [hS2] at hle himg
      omega
    · -- `|S| = 1`: `Nontriv.card ≤ 1` and `Vnt.card ≤ 3`, so `numTypes ≤ 2^1 + (1 + 3) = 6 ≤ 7`.
      have hNt_le1 : Nontriv.card ≤ 1 := by omega
      have hVnt_le3 : Vnt.card ≤ 3 := by
        have hsum_le : ∑ C ∈ Nontriv, C.supp.ncard ≤ ∑ C ∈ Nontriv, (excess C + 1) :=
          Finset.sum_le_sum fun C _ => hcard_le_excess_add_one C
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum_le
        omega
      let U := S ∪ Vnt
      let f : Fin n → Finset (Fin n) := fun x => S.filter fun s => G.omissible {x, s}
      have hle := G.numTypes_le_card_add_image_compl U f hiso_equiv
      have himg : (Uᶜ.image f).card ≤ 2 ^ S.card := by
        calc (Uᶜ.image f).card ≤ S.powerset.card := Finset.card_le_card fun A hA => by
              rcases Finset.mem_image.mp hA with ⟨x, -, rfl⟩
              exact Finset.mem_powerset.mpr (Finset.filter_subset _ S)
          _ = 2 ^ S.card := Finset.card_powerset S
      have hUle : U.card ≤ S.card + Vnt.card := Finset.card_union_le S Vnt
      rw [hS1] at himg hUle
      omega
    · -- `|S| = 0`: `S = ∅`, `Nontriv.card ≤ 2`.
      have hSempty : S = ∅ := Finset.card_eq_zero.mp hS0
      have hNt_le2 : Nontriv.card ≤ 2 := by omega
      by_cases hNt1 : Nontriv.card ≤ 1
      · -- At most 1 nontrivial component of size `≤ 5`, plus isolates (`≤ 1` class) ⇒ `t ≤ 6`.
        have hVnt_le5 : Vnt.card ≤ 5 := by
          have hsum_le : ∑ C ∈ Nontriv, C.supp.ncard ≤ ∑ C ∈ Nontriv, (excess C + 1) :=
            Finset.sum_le_sum fun C _ => hcard_le_excess_add_one C
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum_le
          omega
        have hle := G.numTypes_le_card_add_image_compl Vnt (fun _ : Fin n => (0 : Fin 1))
          fun x y hx hy _ => hiso_equiv x y (by simpa [hSempty] using hx)
            (by simpa [hSempty] using hy) (by simp [hSempty])
        have himg : (Vntᶜ.image (fun _ : Fin n => (0 : Fin 1))).card ≤ 1 :=
          (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
        omega
      · -- Exactly 2 nontrivial components `C₁, C₂`, each of size `2` or `3`.
        have hNt2 : Nontriv.card = 2 := by omega
        rcases Finset.card_eq_two.mp hNt2 with ⟨C₁, C₂, hC12, hNtEq⟩
        have hC1_mem : C₁ ∈ Nontriv := hNtEq ▸ by simp
        have hC2_mem : C₂ ∈ Nontriv := hNtEq ▸ by simp
        have hex12 : excess C₁ + excess C₂ ≤ 4 := by
          have hsum := Finset.sum_pair hC12 (f := excess)
          rw [← hNtEq] at hsum
          omega
        have hex1_ge : 2 ≤ excess C₁ := hexcess_ge2 C₁ (Finset.mem_filter.mp hC1_mem).2
        have hex2_ge : 2 ≤ excess C₂ := hexcess_ge2 C₂ (Finset.mem_filter.mp hC2_mem).2
        have hcard1 : (compFinset C₁).card = 2 ∨ (compFinset C₁).card = 3 := by
          rw [hcomp_card]
          have := (Finset.mem_filter.mp hC1_mem).2
          have := hcard_le_excess_add_one C₁
          omega
        have hcard2' : (compFinset C₂).card = 2 ∨ (compFinset C₂).card = 3 := by
          rw [hcomp_card]
          have := (Finset.mem_filter.mp hC2_mem).2
          have := hcard_le_excess_add_one C₂
          omega
        obtain ⟨a₁, b₁, ha₁, hb₁, hab₁, heq₁⟩ := exists_equiv_pair_in_small_component G hvf hcard2
          (compFinset C₁) hcard1 (fun x hx z hz => hcomp_closed C₁ x hx z (by simp [hSempty]) hz)
        obtain ⟨a₂, b₂, ha₂, hb₂, hab₂, heq₂⟩ := exists_equiv_pair_in_small_component G hvf hcard2
          (compFinset C₂) hcard2' (fun x hx z hz => hcomp_closed C₂ x hx z (by simp [hSempty]) hz)
        have hdisj12 : Disjoint (compFinset C₁) (compFinset C₂) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rcases (Finset.mem_filter.mp hx1).2 with ⟨hxH, hxC1⟩
          rcases (Finset.mem_filter.mp hx2).2 with ⟨_, hxC2⟩
          have hne := SimpleGraph.pairwise_disjoint_supp_connectedComponent H hC12
          exact Set.disjoint_left.mp hne hxC1 hxC2
        have hb1_ne_b2 : b₁ ≠ b₂ := fun h => Finset.disjoint_left.mp hdisj12 hb₁ (h ▸ hb₂)
        have hb1_ne_a2 : b₁ ≠ a₂ := fun h => Finset.disjoint_left.mp hdisj12 hb₁ (h ▸ ha₂)
        have hb2_ne_a1 : b₂ ≠ a₁ := fun h => Finset.disjoint_left.mp hdisj12 (h ▸ ha₁) hb₂
        -- Map `b₁ ↦ a₁`, `b₂ ↦ a₂`, every other `x ∈ Vnt` to `some x`, and all isolates to `none`.
        let f : Fin n → Option (Fin n) := fun x =>
          if x ∉ Vnt then none
          else if x = b₁ then some a₁
          else if x = b₂ then some a₂
          else some x
        have hf_some : ∀ x u : Fin n, f x = some u → G.DesirEquiv x u := by
          intro x u hfx
          dsimp only [f] at hfx
          by_cases hxV : x ∉ Vnt
          · simp [hxV] at hfx
          · simp only [hxV, ↓reduceIte] at hfx
            by_cases hx1 : x = b₁
            · simp only [hx1, ↓reduceIte, Option.some.injEq] at hfx
              rw [hx1, ← hfx]; exact G.desirSetoid.symm heq₁
            · simp only [hx1, ↓reduceIte] at hfx
              by_cases hx2 : x = b₂
              · simp only [hx2, ↓reduceIte, Option.some.injEq] at hfx
                rw [hx2, ← hfx]; exact G.desirSetoid.symm heq₂
              · simp only [hx2, ↓reduceIte, Option.some.injEq] at hfx
                rw [← hfx]; exact G.desirSetoid.refl _
        have hf_none : ∀ x : Fin n, f x = none → x ∉ Vnt := by
          intro x hfx hxV
          have hnot : ¬ (x ∉ Vnt) := not_not.mpr hxV
          dsimp only [f] at hfx
          rw [ite_eq_right hnot] at hfx
          split_ifs at hfx
        have hf : ∀ x y : Fin n, f x = f y → G.DesirEquiv x y := by
          intro x y hxy
          cases hfx : f x with
          | none =>
            have hfy : f y = none := hxy.symm.trans hfx
            exact hiso_equiv x y (by simpa [hSempty] using hf_none x hfx)
              (by simpa [hSempty] using hf_none y hfy) (by simp [hSempty])
          | some u =>
            have hfy : f y = some u := hxy.symm.trans hfx
            exact G.desirSetoid.trans (hf_some x u hfx) (G.desirSetoid.symm (hf_some y u hfy))
        have hVnt_eq : Vnt = compFinset C₁ ∪ compFinset C₂ := by
          ext x; simp [Vnt, hNtEq]
        have himg_sub : Finset.univ.image f ⊆
            insert none (((Vnt.erase b₁).erase b₂).image some) := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨x, -, rfl⟩
          by_cases hxV : x ∉ Vnt
          · simp [f, hxV]
          · push Not at hxV
            simp only [f, hxV, not_true_eq_false, ↓reduceIte, Finset.mem_insert, Finset.mem_image,
              Finset.mem_erase]
            right
            split_ifs with hx1 hx2
            · exact ⟨a₁, ⟨hb2_ne_a1.symm, hab₁, hVnt_eq ▸ Finset.mem_union_left _ ha₁⟩, rfl⟩
            · exact ⟨a₂, ⟨hab₂, hb1_ne_a2.symm, hVnt_eq ▸ Finset.mem_union_right _ ha₂⟩, rfl⟩
            · exact ⟨x, ⟨hx2, hx1, hxV⟩, rfl⟩
        have hb1V : b₁ ∈ Vnt := hVnt_eq ▸ Finset.mem_union_left _ hb₁
        have hb2V : b₂ ∈ Vnt.erase b₁ :=
          Finset.mem_erase.mpr ⟨hb1_ne_b2.symm, hVnt_eq ▸ Finset.mem_union_right _ hb₂⟩
        have hVnt_card : Vnt.card ≤ 6 := by
          rw [hVnt_eq, Finset.card_union_of_disjoint hdisj12]
          omega
        calc
          G.numTypes ≤ (Finset.univ.image f).card := G.numTypes_le_card_image f hf
          _ ≤ (insert none (((Vnt.erase b₁).erase b₂).image some)).card := Finset.card_le_card himg_sub
          _ ≤ (((Vnt.erase b₁).erase b₂).image some).card + 1 := Finset.card_insert_le _ _
          _ ≤ ((Vnt.erase b₁).erase b₂).card + 1 := by gcongr; exact Finset.card_image_le
          _ = Vnt.card - 2 + 1 := by
            rw [Finset.card_erase_of_mem hb2V, Finset.card_erase_of_mem hb1V]
            omega
          _ ≤ 7 := by omega

-- ============================================================================
-- 5. First Separation at `t = 7` and Exact `NakS` for `5 ≤ t ≤ 22`
-- ============================================================================

/-- **Theorem 1.2(b):** For `t ∈ {5, 6}` and `n ≥ t`, all three classes coincide at `n - 2`. -/
theorem theorem1_2b_exact_NakS_5_6 (n t : ℕ) (ht5 : 5 ≤ t) (ht6 : t ≤ 6) (hnt : t ≤ n) :
    (∀ G : SimpleGame n, G.IsVetoerFree → G.numTypes = t →
      G.nakamuraNum ≤ ((n - 2 : ℕ) : ℕ∞)) ∧
    (∃ G : SimpleGame n, G.IsWeighted ∧ G.IsVetoerFree ∧ G.IsNullFree ∧ G.numTypes = t ∧
      G.nakamuraNum = ((n - 2 : ℕ) : ℕ∞)) := by
  constructor
  · intro G hvf htypes
    obtain ⟨k, _, hkn, hnak⟩ := G.exists_nakamuraNum_eq hvf
    by_contra hgt
    push Not at hgt
    rw [hnak] at hgt
    have hk_gt : n - 2 < k := Nat.cast_lt.mp hgt
    have hk_cases : k = n ∨ k = n - 1 := by omega
    rcases hk_cases with rfl | rfl
    · have h1 := (lemma2_3_r_le_one (by omega) G hvf).1 hnak; omega
    · have h1 := (lemma2_3_r_le_one (by omega) G hvf).2 hnak; omega
  · have hr := nakThreshold_eq_two_of_five_six ht5 ht6
    have h := theorem1_1b_binary_weight_family n t ht5 hnt
    rw [hr] at h
    exact ⟨binaryWeightGame n t ht5 hnt, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- **Theorem 1.2(c):** First strict separation between complete and general simple games at `t = 7`:
`NakT(n, 7) = NakC(n, 7) = n - 3 < n - 2 = NakS(n, 7)` for every `n ≥ 7`. -/
theorem theorem1_2c_first_separation_t7 (n : ℕ) (hn : 7 ≤ n) :
    (∀ G : SimpleGame n, G.IsComplete → G.IsVetoerFree → G.numTypes = 7 →
      G.nakamuraNum ≤ ((n - 3 : ℕ) : ℕ∞)) ∧
    (∃ G : SimpleGame n, G.IsVetoerFree ∧ G.IsNullFree ∧ G.numTypes = 7 ∧
      G.nakamuraNum = ((n - 2 : ℕ) : ℕ∞)) := by
  constructor
  · have h := (theorem1_1c_exact_weighted_and_complete n 7 (by omega) hn).1
    have hr := nakThreshold_eq_three_of_seven_to_eleven (t := 7) (by omega) (by omega)
    simpa [hr] using h
  · exact theorem1_3b_dedekind_family n 7 2 (by omega) (by omega)
      (by rw [dedekindNum_two]) hn

/-- **Theorem 1.2(d):** Exact determination `NakS(n, t) = n - 3` for all `8 ≤ t ≤ 22` and `n ≥ t`. -/
theorem theorem1_2d_exact_NakS_8_to_22 (n t : ℕ) (ht8 : 8 ≤ t) (ht22 : t ≤ 22) (hnt : t ≤ n) :
    (∀ G : SimpleGame n, G.IsVetoerFree → G.numTypes = t →
      G.nakamuraNum ≤ ((n - 3 : ℕ) : ℕ∞)) ∧
    (∃ G : SimpleGame n, G.IsVetoerFree ∧ G.IsNullFree ∧ G.numTypes = t ∧
      G.nakamuraNum = ((n - 3 : ℕ) : ℕ∞)) := by
  constructor
  · intro G hvf htypes
    obtain ⟨k, _, hkn, hnak⟩ := G.exists_nakamuraNum_eq hvf
    by_contra hgt
    push Not at hgt
    rw [hnak] at hgt
    have hk_gt : n - 3 < k := Nat.cast_lt.mp hgt
    have hk_cases : k = n ∨ k = n - 1 ∨ k = n - 2 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · have h1 := (lemma2_3_r_le_one (by omega) G hvf).1 hnak; omega
    · have h1 := (lemma2_3_r_le_one (by omega) G hvf).2 hnak; omega
    · have h1 := theorem1_2a_nu_n_minus_2_bound (by omega) G hvf hnak; omega
  · exact theorem1_3b_dedekind_family n t 3 (by omega) (by omega)
      (by rw [dedekindNum_three]; omega) hnt

-- ============================================================================
-- 6. Double-Logarithmic Asymptotics for `t ≥ 16` (Theorem 1.3(c), Zero Calculus)
-- ============================================================================

/-- Middle-layer antichain lower bound: `2 ^ C(k, k/2) ≤ D(k)`. -/
lemma two_pow_choose_le_dedekindNum (k : ℕ) : 2 ^ (k.choose (k / 2)) ≤ dedekindNum k := by
  classical
  let M : Finset (Finset (Fin k)) := (Finset.univ : Finset (Fin k)).powersetCard (k / 2)
  have hMcard : M.card = k.choose (k / 2) := by simp [M]
  let down : Finset (Finset (Fin k)) → Finset (Finset (Fin k)) := fun A =>
    Finset.univ.filter fun B : Finset (Fin k) => ∃ S ∈ A, B ⊆ S
  have hmaps : ∀ A ∈ M.powerset,
      down A ∈ Finset.univ.filter fun F : Finset (Finset (Fin k)) =>
        ∀ ⦃X Y : Finset (Fin k)⦄, Y ⊆ X → X ∈ F → Y ∈ F := by
    intro A _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun X Y hYX hX => ?_⟩
    rcases (Finset.mem_filter.mp hX).2 with ⟨S, hSA, hXS⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, S, hSA, hYX.trans hXS⟩
  have hinj : Set.InjOn down (M.powerset : Set (Finset (Finset (Fin k)))) := by
    intro A₁ hA₁ A₂ hA₂ heq
    have hA₁M : A₁ ⊆ M := Finset.mem_powerset.mp hA₁
    have hA₂M : A₂ ⊆ M := Finset.mem_powerset.mp hA₂
    ext S
    constructor
    · intro hS
      have hSin : S ∈ down A₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, S, hS, Subset.rfl⟩
      rw [heq] at hSin
      rcases (Finset.mem_filter.mp hSin).2 with ⟨T, hTA₂, hST⟩
      have hScard : S.card = k / 2 := (Finset.mem_powersetCard.mp (hA₁M hS)).2
      have hTcard : T.card = k / 2 := (Finset.mem_powersetCard.mp (hA₂M hTA₂)).2
      have hEq : S = T := Finset.eq_of_subset_of_card_le hST (by omega)
      rwa [hEq]
    · intro hS
      have hSin : S ∈ down A₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, S, hS, Subset.rfl⟩
      rw [← heq] at hSin
      rcases (Finset.mem_filter.mp hSin).2 with ⟨T, hTA₁, hST⟩
      have hScard : S.card = k / 2 := (Finset.mem_powersetCard.mp (hA₂M hS)).2
      have hTcard : T.card = k / 2 := (Finset.mem_powersetCard.mp (hA₁M hTA₁)).2
      have hEq : S = T := Finset.eq_of_subset_of_card_le hST (by omega)
      rwa [hEq]
  unfold dedekindNum
  calc
    2 ^ (k.choose (k / 2)) = M.powerset.card := by rw [Finset.card_powerset, hMcard]
    _ = (M.powerset.image down).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ.filter fun F : Finset (Finset (Fin k)) =>
          ∀ ⦃A B : Finset (Fin k)⦄, B ⊆ A → A ∈ F → B ∈ F).card := by
        refine Finset.card_le_card fun F hF => ?_
        rcases Finset.mem_image.mp hF with ⟨A, hA, rfl⟩
        exact hmaps A hA

/-- Binomial middle-layer average bound: `2^k ≤ (k + 1) * C(k, k/2)`. -/
lemma two_pow_le_succ_mul_choose_middle (k : ℕ) :
    2 ^ k ≤ (k + 1) * k.choose (k / 2) := by
  calc
    2 ^ k = ∑ j ∈ Finset.range (k + 1), k.choose j := (Nat.sum_range_choose k).symm
    _ ≤ ∑ _j ∈ Finset.range (k + 1), k.choose (k / 2) :=
        Finset.sum_le_sum fun j _ => Nat.choose_le_middle j k
    _ = (k + 1) * k.choose (k / 2) := by simp

/-- Pure algebraic inequality (zero calculus): `x ≥ 2 → x ≤ 2 ^ (x - 1)`. -/
private lemma real_le_two_rpow_sub_one {x : ℝ} (hx : 2 ≤ x) : x ≤ (2 : ℝ) ^ (x - 1) := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have h1 : (2 : ℝ) ^ (x - 1) = 2 * Real.exp ((x - 2) * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsplit : Real.log 2 * (x - 1) = Real.log 2 + (x - 2) * Real.log 2 := by ring
    rw [hsplit, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hexp := Real.add_one_le_exp ((x - 2) * Real.log 2)
  have hmul : (x - 2) * (1 / 2) ≤ (x - 2) * Real.log 2 :=
    mul_le_mul_of_nonneg_left (le_of_lt hlog2) (by linarith)
  linarith

/-- Pure algebraic inequality: `y ≥ 4 → y ≤ 2 ^ (y / 2)`. -/
private lemma real_le_two_rpow_half {y : ℝ} (hy : 4 ≤ y) : y ≤ (2 : ℝ) ^ (y / 2) := by
  have h1 := real_le_two_rpow_sub_one (x := y / 2) (by linarith)
  have h2 : (2 : ℝ) ^ (y / 2) = 2 * (2 : ℝ) ^ (y / 2 - 1) := by
    have hEq : y / 2 = 1 + (y / 2 - 1) := by ring
    conv_lhs => rw [hEq, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  linarith

/-- Pure algebraic inequality: `y ≥ 4 → 2 * y + 5 ≤ 2 ^ y`. -/
private lemma real_two_mul_add_five_le_two_rpow {y : ℝ} (hy : 4 ≤ y) :
    2 * y + 5 ≤ (2 : ℝ) ^ y := by
  have hhalf := real_le_two_rpow_half hy
  have hsq : (2 : ℝ) ^ y = (2 : ℝ) ^ (y / 2) * (2 : ℝ) ^ (y / 2) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (y / 2) := by linarith
  have hprod : 4 * y ≤ (2 : ℝ) ^ (y / 2) * (2 : ℝ) ^ (y / 2) :=
    mul_le_mul h4 hhalf (by linarith) (by linarith)
  linarith

/-- **Theorem 1.3(c):** Explicit double-logarithmic bounds on `n - NakS(n, t)` for all `t ≥ 16`. -/
theorem theorem1_3c_double_log_bounds (n t : ℕ) (ht : 16 ≤ t) (hnt : t ≤ n)
    (r : ℕ) (hopt_ub : ∀ G : SimpleGame n, G.IsVetoerFree → G.numTypes = t →
      G.nakamuraNum ≤ ((n - r : ℕ) : ℕ∞))
    (hopt_ach : ∃ G : SimpleGame n, G.IsVetoerFree ∧ G.numTypes = t ∧
      G.nakamuraNum = ((n - r : ℕ) : ℕ∞)) :
    (1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 t) - 1 / 2 < (r : ℝ) ∧
    (r : ℝ) ≤ (Nat.ceil (Real.logb 2 (Real.logb 2 t) +
      Real.logb 2 (Real.logb 2 (Real.logb 2 t))) + 2 : ℕ) := by
  have h2_gt1 : (1 : ℝ) < 2 := by norm_num
  have ht_real_ge16 : (16 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
  set L : ℝ := Real.logb 2 (t : ℝ)
  have hL_ge4 : 4 ≤ L := by
    rw [show (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℝ)) by
      rw [Real.logb_rpow (by norm_num) (by norm_num)]]
    exact (Real.logb_le_logb h2_gt1 (by norm_num) ht_pos).mpr (by norm_num; linarith)
  have hL_pos : 0 < L := by linarith
  set u : ℝ := Real.logb 2 L
  have hu_ge2 : 2 ≤ u := by
    rw [show (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℝ)) by
      rw [Real.logb_rpow (by norm_num) (by norm_num)]]
    exact (Real.logb_le_logb h2_gt1 (by norm_num) hL_pos).mpr (by norm_num; linarith)
  have hu_pos : 0 < u := by linarith
  constructor
  · -- Lower bound: `t ≤ D(2r) - 1 + 2r < 2^(2^(2r+1))` ⇒ `(1/2) log₂ log₂ t - 1/2 < r`.
    rcases hopt_ach with ⟨G, hvf, htypes, hnak⟩
    have hrn : r ≤ n := by
      by_contra hgt
      have h0 : n - r = 0 := by omega
      rw [h0] at hnak
      have h2 := G.two_le_nakamuraNum
      rw [hnak] at h2
      have : 2 ≤ 0 := Nat.cast_le.mp h2
      omega
    have hub := theorem1_3a_dedekind_upper_bound (by omega) hrn G hvf hnak
    rw [htypes] at hub
    have hDle := dedekindNum_le_two_pow_two_pow (2 * r)
    have hr_pos : 1 ≤ r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      subst hr0
      simp at hub hDle
      omega
    have h2r_lt : 2 * r < 2 ^ (2 ^ (2 * r)) := by
      have h1 : 2 * r < 2 ^ (2 * r) := Nat.lt_two_pow_self
      have h2 : 2 ^ (2 * r) < 2 ^ (2 ^ (2 * r)) := Nat.lt_two_pow_self
      omega
    have hpow_ge4 : 4 ≤ 2 ^ (2 * r) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (2 * r) := Nat.pow_le_pow_right (by omega) (by omega)
    have ht_lt_nat : t < 2 ^ (2 ^ (2 * r + 1)) := by
      have hstep1 : t < 2 ^ (2 ^ (2 * r) + 1) := by
        rw [Nat.pow_succ]
        omega
      have hexp : 2 ^ (2 * r) + 1 < 2 ^ (2 * r + 1) := by
        rw [Nat.pow_succ]
        omega
      exact hstep1.trans (Nat.pow_lt_pow_right (by omega) hexp)
    have ht_lt_real : (t : ℝ) < (2 : ℝ) ^ ((2 : ℝ) ^ ((2 * r + 1 : ℕ) : ℝ)) := by
      have hcast : ((2 ^ (2 ^ (2 * r + 1)) : ℕ) : ℝ) =
          (2 : ℝ) ^ ((2 : ℝ) ^ ((2 * r + 1 : ℕ) : ℝ)) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (2 ^ (2 * r + 1)),
          Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (2 * r + 1)]
      rw [← hcast]
      exact_mod_cast ht_lt_nat
    have hL_lt : L < (2 : ℝ) ^ ((2 * r + 1 : ℕ) : ℝ) := by
      have h1 := (Real.logb_lt_logb_iff h2_gt1 ht_pos
        (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)).mpr ht_lt_real
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h1
    have hu_lt : u < ((2 * r + 1 : ℕ) : ℝ) := by
      have h1 := (Real.logb_lt_logb_iff h2_gt1 hL_pos
        (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)).mpr hL_lt
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h1
    push_cast at hu_lt
    linarith
  · -- Upper bound: construct `G_S(n, t, r₀)` at `r₀ = ⌈u + log₂ u⌉ + 2`.
    let r₀ : ℕ := Nat.ceil (u + Real.logb 2 u) + 2
    have hlogu_ge1 : 1 ≤ Real.logb 2 u := by
      rw [show (1 : ℝ) = Real.logb 2 2 by rw [Real.logb_self_eq_one h2_gt1]]
      exact (Real.logb_le_logb h2_gt1 (by norm_num) hu_pos).mpr hu_ge2
    have hr₀_ge5 : 5 ≤ r₀ := by
      have hceil_ge3_real : (3 : ℝ) ≤ (Nat.ceil (u + Real.logb 2 u) : ℝ) :=
        le_trans (by linarith) (Nat.le_ceil (u + Real.logb 2 u))
      have hceil_ge3 : 3 ≤ Nat.ceil (u + Real.logb 2 u) := by exact_mod_cast hceil_ge3_real
      omega
    have hlogu_le : Real.logb 2 u ≤ u - 1 :=
      (Real.logb_le_iff_le_rpow h2_gt1 hu_pos).mpr (real_le_two_rpow_sub_one hu_ge2)
    have hr₀_lt_real : (r₀ : ℝ) < 2 * u + 2 := by
      have hceil_lt : (Nat.ceil (u + Real.logb 2 u) : ℝ) < (u + Real.logb 2 u) + 1 :=
        Nat.ceil_lt_add_one (by linarith)
      have hr₀_cast : (r₀ : ℝ) = (Nat.ceil (u + Real.logb 2 u) : ℝ) + 2 := by
        simp [r₀]
      linarith
    have hu_le_half : u ≤ L / 2 :=
      (Real.logb_le_iff_le_rpow h2_gt1 hL_pos).mpr (real_le_two_rpow_half hL_ge4)
    have h2r0_add1_le_t : 2 * r₀ + 1 ≤ t := by
      have ht_eq : (2 : ℝ) ^ L = (t : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) ht_pos
      have hreal : ((2 * r₀ + 1 : ℕ) : ℝ) ≤ (t : ℝ) := by
        have hstep := real_two_mul_add_five_le_two_rpow hL_ge4
        push_cast
        linarith
      exact_mod_cast hreal
    -- Lower bound `t ≤ D(r₀) - 1 + r₀` via the middle layer `C(r₀, r₀/2)`.
    have hchoose_gt_L : L < (r₀.choose (r₀ / 2) : ℝ) := by
      have hr₀_ge_real : u + Real.logb 2 u + 2 ≤ (r₀ : ℝ) := by
        have hceil := Nat.le_ceil (u + Real.logb 2 u)
        have hr₀_cast : (r₀ : ℝ) = (Nat.ceil (u + Real.logb 2 u) : ℝ) + 2 := by simp [r₀]
        linarith
      have h4Lu : 4 * L * u ≤ ((2 ^ r₀ : ℕ) : ℝ) := by
        have hpow_eq : (2 : ℝ) ^ (u + Real.logb 2 u + 2) = 4 * L * u := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            Real.rpow_logb (by norm_num) (by norm_num) hL_pos,
            Real.rpow_logb (by norm_num) (by norm_num) hu_pos]
          norm_num
          ring
        rw [← hpow_eq, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (le_of_lt h2_gt1) hr₀_ge_real
      have havg : ((2 ^ r₀ : ℕ) : ℝ) ≤ ((r₀ + 1 : ℕ) : ℝ) * (r₀.choose (r₀ / 2) : ℝ) := by
        exact_mod_cast two_pow_le_succ_mul_choose_middle r₀
      have hdenom_lt : ((r₀ + 1 : ℕ) : ℝ) < 4 * u := by
        push_cast
        linarith
      have hchoose_pos : (0 : ℝ) < (r₀.choose (r₀ / 2) : ℝ) := by
        exact_mod_cast Nat.choose_pos (Nat.div_le_self r₀ 2)
      have hstrict : 4 * L * u < (4 * u) * (r₀.choose (r₀ / 2) : ℝ) := by
        have h1 := mul_lt_mul_of_pos_right hdenom_lt hchoose_pos
        linarith
      nlinarith
    have ht_le_D : t ≤ dedekindNum r₀ - 1 + r₀ := by
      have ht_eq : (t : ℝ) = (2 : ℝ) ^ L := (Real.rpow_logb (by norm_num) (by norm_num) ht_pos).symm
      have hlt_pow : (t : ℝ) < ((2 ^ (r₀.choose (r₀ / 2)) : ℕ) : ℝ) := by
        rw [ht_eq, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
        exact Real.rpow_lt_rpow_of_exponent_lt h2_gt1 hchoose_gt_L
      have ht_lt_pow_nat : t < 2 ^ (r₀.choose (r₀ / 2)) := by exact_mod_cast hlt_pow
      have hDge := two_pow_choose_le_dedekindNum r₀
      omega
    obtain ⟨G, hvfG, _, htypesG, hnakG⟩ :=
      theorem1_3b_dedekind_family n t r₀ (by omega) h2r0_add1_le_t ht_le_D hnt
    have hubG := hopt_ub G hvfG htypesG
    rw [hnakG] at hubG
    have hnat_le : n - r₀ ≤ n - r := Nat.cast_le.mp hubG
    have hr_le_r0 : r ≤ r₀ := by omega
    exact_mod_cast hr_le_r0

end FreixasKurzNakamura
