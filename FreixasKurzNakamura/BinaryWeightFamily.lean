module

public import FreixasKurzNakamura.BinPacking

/-!
# Explicit Binary-Weight Voting Game Family `W(n, t)` and Disproof of Conjecture 1

This module formalizes Section 3 (Definition 3.1, Lemma 3.2, Propositions 3.3 and 3.4,
and Theorem 1.1(b)) of the paper, constructing for every `t ≥ 5` and `n ≥ t` an explicit
vetoer-free, null-player-free weighted voting game `binaryWeightGame n t ht hnt` with
exactly `t` player equivalence classes and Nakamura number `n - nakThreshold t`, thereby
disproving Conjecture 1 of Josep Freixas and Sascha Kurz (*Social Choice and Welfare*
52(4), 2019, 607-634; `arXiv:1711.06611v3`) for every `t ≥ 5` and `n ≥ t`.
-/

@[expose] public section

namespace FreixasKurzNakamura

open Finset

/-- Geometric sum `∑_{j < r} 2^j = 2^r - 1`. -/
lemma sum_two_pow_range (r : ℕ) : ∑ j ∈ Finset.range r, 2 ^ j = 2 ^ r - 1 := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

/-- Binary expansion identity: `∑_{j < r, bit j of s is 1} 2^j = s` for every `s < 2^r`. -/
lemma sum_two_pow_filter_testBit (r : ℕ) :
    ∀ s : ℕ, s < 2 ^ r → ∑ j ∈ (Finset.range r).filter (fun j => s.testBit j), 2 ^ j = s := by
  induction r with
  | zero =>
    intro s hs
    simp only [Nat.pow_zero] at hs
    have hs0 : s = 0 := by omega
    subst hs0
    simp
  | succ k ih =>
    intro s hs
    have hdiv : s / 2 < 2 ^ k := by
      rw [Nat.pow_succ] at hs
      omega
    have hih := ih (s / 2) hdiv
    have hbit_succ : ∀ j : ℕ, s.testBit (j + 1) = (s / 2).testBit j := by
      intro j
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.div_div_eq_div_mul,
        Nat.mul_comm]
    let S := (Finset.range (k + 1)).filter (fun j => s.testBit j)
    let Spos := ((Finset.range k).filter (fun j => (s / 2).testBit j)).map
      ⟨Nat.succ, Nat.succ_injective⟩
    have hSpos_sum : ∑ j ∈ Spos, 2 ^ j = 2 * (s / 2) := by
      rw [Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, Nat.pow_succ, Nat.mul_comm _ 2, ← Finset.mul_sum, hih]
    have h0_notMem : 0 ∉ Spos := by
      simp [Spos]
    by_cases hodd : s % 2 = 1
    · have hS_eq : S = insert 0 Spos := by
        ext j
        cases j with
        | zero =>
          simp [S, Spos, hodd]
        | succ m =>
          simp [S, Spos, hbit_succ]
      change ∑ j ∈ S, 2 ^ j = s
      rw [hS_eq, Finset.sum_insert h0_notMem, hSpos_sum]
      omega
    · have hS_eq : S = Spos := by
        ext j
        cases j with
        | zero =>
          simp [S, Spos, hodd]
        | succ m =>
          simp [S, Spos, hbit_succ]
      change ∑ j ∈ S, 2 ^ j = s
      rw [hS_eq, hSpos_sum]
      omega

/-- Elementary bound `k + 1 ≤ 2 ^ (k - 1)` for all `k ≥ 3`. -/
private lemma add_one_le_two_pow_pred {k : ℕ} (hk : 3 ≤ k) : k + 1 ≤ 2 ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
    rw [hsub, Nat.pow_succ]
    omega

/-- Parameter feasibility for `W(n, t)` when `t ≥ 5`: `2 ≤ r`, `2 * r + 1 ≤ t`, `t ≤ 2 ^ r + r`. -/
lemma binaryWeight_params {t : ℕ} (ht : 5 ≤ t) :
    2 ≤ nakThreshold t ∧ 2 * nakThreshold t + 1 ≤ t ∧ t ≤ 2 ^ nakThreshold t + nakThreshold t := by
  have hr2 : 2 ≤ nakThreshold t := two_le_nakThreshold (by omega)
  have hle : t ≤ 2 ^ nakThreshold t + nakThreshold t := le_two_pow_add_nakThreshold t
  refine ⟨hr2, ?_, hle⟩
  by_cases hreq : nakThreshold t = 2
  · omega
  · have hr3 : 3 ≤ nakThreshold t := by omega
    have hlt : 2 ^ (nakThreshold t - 1) + (nakThreshold t - 1) < t :=
      lt_of_lt_nakThreshold (by omega)
    have hpow := add_one_le_two_pow_pred hr3
    omega

/-- Remaining shift indices in `{0, ..., 2^r - 2} \ {1, 2, ..., 2^(r-1)}`. -/
def extraShifts (r : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ r - 1)) \ ((Finset.range r).image (fun j => 2 ^ j))

lemma two_pow_eq_two_mul_pred {r : ℕ} (hr : 1 ≤ r) :
    2 ^ r = 2 * 2 ^ (r - 1) := by
  have hr' : r = (r - 1) + 1 := by omega
  conv_lhs => rw [hr', Nat.pow_succ, Nat.mul_comm]

lemma two_pow_lt_two_pow_sub_one {r j : ℕ} (hr : 2 ≤ r) (hj : j < r) :
    2 ^ j < 2 ^ r - 1 := by
  have h1 : 2 ^ j ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 2 ≤ 2 ^ (r - 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 := two_pow_eq_two_mul_pred (r := r) (by omega)
  omega

lemma card_extraShifts {r : ℕ} (hr : 2 ≤ r) :
    (extraShifts r).card = 2 ^ r - 1 - r := by
  unfold extraShifts
  have hsub : (Finset.range r).image (fun j => 2 ^ j) ⊆ Finset.range (2 ^ r - 1) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    exact Finset.mem_range.mpr (two_pow_lt_two_pow_sub_one hr (Finset.mem_range.mp hj))
  have hinj : Set.InjOn (fun j : ℕ => 2 ^ j) (Finset.range r : Set ℕ) := by
    intro a _ b _ hab
    exact Nat.pow_right_injective (by omega : 2 ≤ 2) hab
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_range, Finset.card_image_of_injOn hinj,
    Finset.card_range]

/-- Auxiliary equivalence indexing `extraShifts r` by `Fin (2^r - 1 - r)`. -/
noncomputable def extraShiftAt {r : ℕ} (hr : 2 ≤ r) (k : ℕ) (hk : k < 2 ^ r - 1 - r) : ℕ :=
  let e : Fin (extraShifts r).card ≃ {s : ℕ // s ∈ extraShifts r} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (extraShifts r))).symm
  (e ⟨k, by rw [card_extraShifts hr]; exact hk⟩).1

lemma extraShiftAt_mem {r : ℕ} (hr : 2 ≤ r) {k : ℕ} (hk : k < 2 ^ r - 1 - r) :
    extraShiftAt hr k hk ∈ extraShifts r := by
  unfold extraShiftAt
  exact ((Fintype.equivFinOfCardEq (Fintype.card_coe (extraShifts r))).symm
    ⟨k, by rw [card_extraShifts hr]; exact hk⟩).2

lemma extraShiftAt_inj {r : ℕ} (hr : 2 ≤ r) {k₁ k₂ : ℕ}
    (hk₁ : k₁ < 2 ^ r - 1 - r) (hk₂ : k₂ < 2 ^ r - 1 - r)
    (heq : extraShiftAt hr k₁ hk₁ = extraShiftAt hr k₂ hk₂) : k₁ = k₂ := by
  unfold extraShiftAt at heq
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe (extraShifts r))).symm
  have hsub : e ⟨k₁, by rw [card_extraShifts hr]; exact hk₁⟩ =
      e ⟨k₂, by rw [card_extraShifts hr]; exact hk₂⟩ := Subtype.ext heq
  exact Fin.mk.inj (e.injective hsub)

/-- Explicit shift `s(i) < 2^r` for every heavy player `i` (`r ≤ i.val`) in `W(n, t)`. -/
noncomputable def binaryShift (n t : ℕ) (ht : 5 ≤ t) (i : Fin n) : ℕ :=
  if h1 : i.val < 2 * nakThreshold t then 2 ^ (i.val - nakThreshold t)
  else if h2 : i.val < t - 1 then
    extraShiftAt (binaryWeight_params ht).1 (i.val - 2 * nakThreshold t) (by
      have hp := binaryWeight_params ht
      omega)
  else 2 ^ nakThreshold t - 1

/-- Explicit weights `w : Fin n → ℕ` for the binary-weight game `W(n, t)`.
- Players `0 .. r - 1`: light weights `1, 2, ..., 2^(r-1)`.
- Players `r .. 2r - 1`: core heavy weights `Δ - 1, Δ - 2, ..., Δ - 2^(r-1)`.
- Players `2r .. t - 2`: extra heavy weights `Δ - s` (`s ∈ extraShifts r`).
- Players `t - 1 .. n - 1`: `n - t + 1` copies of `Δ - (2^r - 1)`. -/
noncomputable def binaryWeights (n t : ℕ) (ht : 5 ≤ t) (i : Fin n) : ℕ :=
  if i.val < nakThreshold t then 2 ^ i.val
  else 3 * 2 ^ nakThreshold t - binaryShift n t ht i

lemma binaryShift_lt_two_pow (n t : ℕ) (ht : 5 ≤ t) (i : Fin n) (hi : nakThreshold t ≤ i.val) :
    binaryShift n t ht i < 2 ^ nakThreshold t := by
  have hp := binaryWeight_params ht
  unfold binaryShift
  split_ifs with h1 h2
  · have hlt : i.val - nakThreshold t < nakThreshold t := by omega
    have := two_pow_lt_two_pow_sub_one hp.1 hlt
    omega
  · have hmem := extraShiftAt_mem hp.1 (k := i.val - 2 * nakThreshold t) (by omega)
    have hlt := Finset.mem_range.mp (Finset.mem_sdiff.mp hmem).1
    omega
  · have hpos : 1 ≤ 2 ^ nakThreshold t := Nat.one_le_two_pow
    omega

lemma binaryWeights_light (n t : ℕ) (ht : 5 ≤ t) (i : Fin n) (hi : i.val < nakThreshold t) :
    binaryWeights n t ht i = 2 ^ i.val := by
  simp [binaryWeights, hi]

lemma binaryWeights_heavy (n t : ℕ) (ht : 5 ≤ t) (i : Fin n) (hi : nakThreshold t ≤ i.val) :
    binaryWeights n t ht i = 3 * 2 ^ nakThreshold t - binaryShift n t ht i := by
  have hnot : ¬ (i.val < nakThreshold t) := by omega
  simp [binaryWeights, hnot]

/-- Every heavy player has weight strictly above `Δ / 2` (in fact `≥ 2 * 2^r + 1`) and `≤ Δ`. -/
lemma binaryWeights_heavy_bounds (n t : ℕ) (ht : 5 ≤ t) (i : Fin n)
    (hi : nakThreshold t ≤ i.val) :
    2 * 2 ^ nakThreshold t + 1 ≤ binaryWeights n t ht i ∧
    binaryWeights n t ht i ≤ 3 * 2 ^ nakThreshold t := by
  rw [binaryWeights_heavy n t ht i hi]
  have hs := binaryShift_lt_two_pow n t ht i hi
  omega

/-- Every light player has weight `1 ≤ w i ≤ 2^(r-1) < Δ / 2`. -/
lemma binaryWeights_light_bounds (n t : ℕ) (ht : 5 ≤ t) (i : Fin n)
    (hi : i.val < nakThreshold t) :
    1 ≤ binaryWeights n t ht i ∧ binaryWeights n t ht i ≤ 2 ^ (nakThreshold t - 1) := by
  rw [binaryWeights_light n t ht i hi]
  exact ⟨Nat.one_le_two_pow, Nat.pow_le_pow_right (by omega) (by omega)⟩

/-- Total weight strictly exceeds `Δ = 3 * 2^r`, so the quota `q = ∑ w - Δ` is positive. -/
lemma binaryWeights_slack_lt_sum (n t : ℕ) (ht : 5 ≤ t) (hnt : t ≤ n) :
    3 * 2 ^ nakThreshold t < ∑ i : Fin n, binaryWeights n t ht i := by
  have hp := binaryWeight_params ht
  let i₁ : Fin n := ⟨nakThreshold t, by omega⟩
  let i₂ : Fin n := ⟨nakThreshold t + 1, by omega⟩
  have hne : i₁ ≠ i₂ := by
    intro h
    have hv := congrArg Fin.val h
    simp [i₁, i₂] at hv
  have h1 := (binaryWeights_heavy_bounds n t ht i₁ (by simp [i₁])).1
  have h2 := (binaryWeights_heavy_bounds n t ht i₂ (by simp [i₂])).1
  have hsub : ({i₁, i₂} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset (f := binaryWeights n t ht) hsub
  rw [Finset.sum_pair hne] at hle
  omega

/-- The explicit binary-weight voting game `W(n, t)` for all `t ≥ 5, n ≥ t` (Definition 3.1). -/
noncomputable def binaryWeightGame (n t : ℕ) (ht : 5 ≤ t) (hnt : t ≤ n) : SimpleGame n :=
  weightedGameNat
    ((∑ i : Fin n, binaryWeights n t ht i) - 3 * 2 ^ nakThreshold t)
    (binaryWeights n t ht)
    (by
      have := binaryWeights_slack_lt_sum n t ht hnt
      omega)
    (Nat.sub_le _ _)

lemma binaryWeightGame_slack (n t : ℕ) (ht : 5 ≤ t) (hnt : t ≤ n) :
    (∑ i : Fin n, binaryWeights n t ht i) -
      ((∑ i : Fin n, binaryWeights n t ht i) - 3 * 2 ^ nakThreshold t) =
      3 * 2 ^ nakThreshold t := by
  have := binaryWeights_slack_lt_sum n t ht hnt
  omega

/-- **Lemma 3.2(b):** `W(n, t)` is weighted, vetoer-free, and null-player-free. -/
lemma binaryWeightGame_weighted_vf_nf (n t : ℕ) (ht : 5 ≤ t) (hnt : t ≤ n) :
    let G := binaryWeightGame n t ht hnt
    G.IsWeighted ∧ G.IsVetoerFree ∧ G.IsNullFree := by
  have hp := binaryWeight_params ht
  have hslack := binaryWeightGame_slack n t ht hnt
  refine ⟨by unfold binaryWeightGame; exact weightedGameNat_isWeighted _ _ _ _, ?_, ?_⟩
  · unfold binaryWeightGame
    rw [weightedGameNat_isVetoerFree_iff]
    intro i
    rw [hslack]
    by_cases hi : i.val < nakThreshold t
    · have hb := (binaryWeights_light_bounds n t ht i hi).2
      have hpow : 2 ^ (nakThreshold t - 1) ≤ 2 ^ nakThreshold t :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · exact (binaryWeights_heavy_bounds n t ht i (by omega)).2
  · unfold binaryWeightGame
    refine (lemma2_2_weightedNat_isNullFree_iff _ _ _ _).mpr ?_
    intro i
    rw [hslack]
    by_cases hi : nakThreshold t ≤ i.val
    · -- Heavy player: pair with another heavy player (`|H| ≥ 3`).
      let j : Fin n :=
        if i.val = nakThreshold t then ⟨nakThreshold t + 1, by omega⟩
        else ⟨nakThreshold t, by omega⟩
      have hji : j ≠ i := by
        intro h
        have hv := congrArg Fin.val h
        by_cases hir : i.val = nakThreshold t
        · simp [j, hir] at hv
        · simp [j, hir] at hv
          exact hir hv.symm
      have hjH : nakThreshold t ≤ j.val := by
        by_cases hir : i.val = nakThreshold t <;> simp [j, hir]
      have hbi := binaryWeights_heavy_bounds n t ht i hi
      have hbj := binaryWeights_heavy_bounds n t ht j hjH
      refine ⟨{j}, by simp [hji.symm], ?_, ?_⟩
      · simp [hbj.2]
      · simp only [Finset.sum_singleton]
        omega
    · -- Light player `i.val < nakThreshold t`.
      by_cases hi0 : i.val = 0
      · -- Lightest player `ℓ_1` (weight 1): use `C = {h_2, ℓ_2}` of total weight `Δ`.
        let h2 : Fin n := ⟨nakThreshold t + 1, by omega⟩
        let l2 : Fin n := ⟨1, by omega⟩
        have hne_hl : h2 ≠ l2 := by
          intro h
          have hv := congrArg Fin.val h
          simp [h2, l2] at hv
          omega
        have hi_not : i ∉ ({h2, l2} : Finset (Fin n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          constructor <;> intro h <;> have hv := congrArg Fin.val h <;> simp [h2, l2] at hv <;> omega
        have hwh2 : binaryWeights n t ht h2 = 3 * 2 ^ nakThreshold t - 2 := by
          rw [binaryWeights_heavy n t ht h2 (by simp [h2])]
          have hlt : h2.val < 2 * nakThreshold t := by simp [h2]; omega
          have hsub : h2.val - nakThreshold t = 1 := by simp [h2]
          simp [binaryShift, hlt, hsub]
        have hwl2 : binaryWeights n t ht l2 = 2 := by
          rw [binaryWeights_light n t ht l2 (by simp [l2]; omega)]
          simp [l2]
        have hwi : binaryWeights n t ht i = 1 := by
          rw [binaryWeights_light n t ht i (by omega), hi0]
          simp
        have hpos : 4 ≤ 2 ^ nakThreshold t := by
          calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ nakThreshold t := Nat.pow_le_pow_right (by omega) hp.1
        refine ⟨{h2, l2}, hi_not, ?_, ?_⟩
        · rw [Finset.sum_pair hne_hl, hwh2, hwl2]; omega
        · rw [Finset.sum_pair hne_hl, hwh2, hwl2, hwi]; omega
      · -- Light player `i.val ≥ 1` (weight `≥ 2`): use `C = {h_1}` of weight `Δ - 1`.
        let h1 : Fin n := ⟨nakThreshold t, by omega⟩
        have hi_not : i ∉ ({h1} : Finset (Fin n)) := by
          simp only [Finset.mem_singleton]
          intro h
          have hv := congrArg Fin.val h
          simp [h1] at hv
          omega
        have hwh1 : binaryWeights n t ht h1 = 3 * 2 ^ nakThreshold t - 1 := by
          rw [binaryWeights_heavy n t ht h1 (by simp [h1])]
          have hlt : h1.val < 2 * nakThreshold t := by simp [h1]; omega
          have hsub : h1.val - nakThreshold t = 0 := by simp [h1]
          simp [binaryShift, hlt, hsub]
        have hwi : 2 ≤ binaryWeights n t ht i := by
          rw [binaryWeights_light n t ht i (by omega)]
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ i.val := Nat.pow_le_pow_right (by omega) (by omega)
        have hpos : 1 ≤ 2 ^ nakThreshold t := Nat.one_le_two_pow
        refine ⟨{h1}, hi_not, ?_, ?_⟩
        · simp [hwh1]
        · simp only [Finset.sum_singleton, hwh1]
          omega

/-- Distinct player indices below `t` have strictly distinct weights in `W(n, t)`. -/
lemma binaryWeights_inj_lt_t (n t : ℕ) (ht : 5 ≤ t) (i j : Fin n)
    (hi : i.val < t) (hj : j.val < t)
    (heq : binaryWeights n t ht i = binaryWeights n t ht j) : i = j := by
  have hp := binaryWeight_params ht
  have hsep : ∀ a b : Fin n, a.val < nakThreshold t → nakThreshold t ≤ b.val →
      binaryWeights n t ht a ≠ binaryWeights n t ht b := by
    intro a b ha hb hEq
    have hba := (binaryWeights_light_bounds n t ht a ha).2
    have hbb := (binaryWeights_heavy_bounds n t ht b hb).1
    have hpow : 2 ^ (nakThreshold t - 1) ≤ 2 ^ nakThreshold t :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  by_cases hir : i.val < nakThreshold t <;> by_cases hjr : j.val < nakThreshold t
  · rw [binaryWeights_light n t ht i hir, binaryWeights_light n t ht j hjr] at heq
    exact Fin.ext (Nat.pow_right_injective (by omega : 2 ≤ 2) heq)
  · exact absurd heq (hsep i j hir (by omega))
  · exact absurd heq.symm (hsep j i hjr (by omega))
  · rw [binaryWeights_heavy n t ht i (by omega), binaryWeights_heavy n t ht j (by omega)] at heq
    have hsi := binaryShift_lt_two_pow n t ht i (by omega)
    have hsj := binaryShift_lt_two_pow n t ht j (by omega)
    have hshift : binaryShift n t ht i = binaryShift n t ht j := by omega
    unfold binaryShift at hshift
    split_ifs at hshift with h1 h2 h3 h4 h5 h6
    · have hsub := Nat.pow_right_injective (by omega : 2 ≤ 2) hshift
      exact Fin.ext (by omega)
    · exfalso
      have hmem := extraShiftAt_mem hp.1 (k := j.val - 2 * nakThreshold t) (by omega)
      have hnot := (Finset.mem_sdiff.mp hmem).2
      apply hnot
      rw [← hshift]
      exact Finset.mem_image.mpr ⟨i.val - nakThreshold t, Finset.mem_range.mpr (by omega), rfl⟩
    · exfalso
      have hlt := two_pow_lt_two_pow_sub_one hp.1 (j := i.val - nakThreshold t) (by omega)
      omega
    · exfalso
      have hmem := extraShiftAt_mem hp.1 (k := i.val - 2 * nakThreshold t) (by omega)
      have hnot := (Finset.mem_sdiff.mp hmem).2
      apply hnot
      rw [hshift]
      exact Finset.mem_image.mpr ⟨j.val - nakThreshold t, Finset.mem_range.mpr (by omega), rfl⟩
    · have hsub := extraShiftAt_inj hp.1
        (k₁ := i.val - 2 * nakThreshold t) (k₂ := j.val - 2 * nakThreshold t)
        (by omega) (by omega) hshift
      exact Fin.ext (by omega)
    · exfalso
      have hmem := extraShiftAt_mem hp.1 (k := i.val - 2 * nakThreshold t) (by omega)
      have hlt := Finset.mem_range.mp (Finset.mem_sdiff.mp hmem).1
      omega
    · exfalso
      have hlt := two_pow_lt_two_pow_sub_one hp.1 (j := j.val - nakThreshold t) (by omega)
      omega
    · exfalso
      have hmem := extraShiftAt_mem hp.1 (k := j.val - 2 * nakThreshold t) (by omega)
      have hlt := Finset.mem_range.mp (Finset.mem_sdiff.mp hmem).1
      omega
    · exact Fin.ext (by omega)

/-- **Proposition 3.3:** `W(n, t)` has exactly `t` player equivalence classes. -/
lemma binaryWeightGame_numTypes (n t : ℕ) (ht : 5 ≤ t) (hnt : t ≤ n) :
    (binaryWeightGame n t ht hnt).numTypes = t := by
  have hp := binaryWeight_params ht
  have hslack := binaryWeightGame_slack n t ht hnt
  have hsep_lt : ∀ i j : Fin n, binaryWeights n t ht j < binaryWeights n t ht i →
      ¬ (binaryWeightGame n t ht hnt).DesirEquiv i j := by
    intro i j hlt
    by_cases hiH : nakThreshold t ≤ i.val
    · by_cases hjH : nakThreshold t ≤ j.val
      · -- Case 2: Both heavy, `w_j < w_i`, i.e., `s_i < s_j < 2^r`. Use binary expansion of `s_j`.
        let sj := binaryShift n t ht j
        have hsj_lt : sj < 2 ^ nakThreshold t := binaryShift_lt_two_pow n t ht j hjH
        let C : Finset (Fin n) :=
          Finset.univ.filter fun x : Fin n => x.val < nakThreshold t ∧ sj.testBit x.val
        have hiC : i ∉ C := by simp [C]; omega
        have hjC : j ∉ C := by simp [C]; omega
        have hsumC : ∑ x ∈ C, binaryWeights n t ht x = sj := by
          have h1 : ∑ x ∈ C, binaryWeights n t ht x = ∑ x ∈ C, 2 ^ x.val :=
            Finset.sum_congr rfl fun x hx => binaryWeights_light n t ht x (Finset.mem_filter.mp hx).2.1
          rw [h1]
          have h2 : ∑ x ∈ C, 2 ^ x.val =
              ∑ k ∈ (Finset.range (nakThreshold t)).filter (fun k => sj.testBit k), 2 ^ k := by
            refine Finset.sum_nbij (fun x : Fin n => x.val) ?_ ?_ ?_ ?_
            · intro x hx
              simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hx
              simp [Finset.mem_filter, Finset.mem_range, hx.1, hx.2]
            · intro x _ y _ hxy
              exact Fin.ext hxy
            · intro k hk
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
              exact ⟨⟨k, by omega⟩, by simp [C, hk.1, hk.2], rfl⟩
            · intro _ _; rfl
          rw [h2]
          exact sum_two_pow_filter_testBit (nakThreshold t) sj hsj_lt
        have hwj : binaryWeights n t ht j = 3 * 2 ^ nakThreshold t - sj :=
          binaryWeights_heavy n t ht j hjH
        unfold binaryWeightGame
        apply lemma2_2_weightedNat_not_desirEquiv _ _ _ _ C hiC hjC
        · rw [hslack, hsumC, hwj]; omega
        · rw [hslack, hsumC]; omega
      · -- Case 1: `i` heavy, `j` light.
        have hjL : j.val < nakThreshold t := by omega
        have hbj := binaryWeights_light_bounds n t ht j hjL
        have hbi := binaryWeights_heavy_bounds n t ht i hiH
        let hstar : Fin n :=
          if i.val < t - 1 then ⟨t - 1, by omega⟩
          else if ht_lt : t < n then
            if i.val = t - 1 then ⟨t, ht_lt⟩ else ⟨t - 1, by omega⟩
          else ⟨2 * nakThreshold t - 1, by omega⟩
        have hstar_ne_i : hstar ≠ i := by
          intro h
          have hv := congrArg Fin.val h
          by_cases h1 : i.val < t - 1
          · simp [hstar, h1] at hv; omega
          · by_cases h2 : t < n
            · by_cases h3 : i.val = t - 1
              · simp [hstar, h2, h3] at hv; omega
              · simp [hstar, h1, h2, h3] at hv; exact h3 hv.symm
            · simp [hstar, h1, h2] at hv; omega
        have hstar_ne_j : hstar ≠ j := by
          intro h
          have hv := congrArg Fin.val h
          by_cases h1 : i.val < t - 1
          · simp [hstar, h1] at hv; omega
          · by_cases h2 : t < n
            · by_cases h3 : i.val = t - 1
              · simp [hstar, h2, h3] at hv; omega
              · simp [hstar, h1, h2, h3] at hv; omega
            · simp [hstar, h1, h2] at hv; omega
        have hstar_H : nakThreshold t ≤ hstar.val := by
          by_cases h1 : i.val < t - 1
          · simp [hstar, h1]; omega
          · by_cases h2 : t < n
            · by_cases h3 : i.val = t - 1
              · simp [hstar, h2, h3]; omega
              · simp [hstar, h1, h2, h3]; omega
            · simp [hstar, h1, h2]; omega
        have hstar_w_le : binaryWeights n t ht hstar + 2 ^ (nakThreshold t - 1) ≤
            3 * 2 ^ nakThreshold t := by
          rw [binaryWeights_heavy n t ht hstar hstar_H]
          have hpow := two_pow_eq_two_mul_pred (r := nakThreshold t) (by omega)
          have h2 : 2 ≤ 2 ^ (nakThreshold t - 1) := by
            calc 2 = 2 ^ 1 := rfl
              _ ≤ 2 ^ (nakThreshold t - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          by_cases h1 : i.val < t - 1
          · have hsh : binaryShift n t ht hstar = 2 ^ nakThreshold t - 1 := by
              have hge1 : ¬ (hstar.val < 2 * nakThreshold t) := by simp [hstar, h1]; omega
              have hge2 : ¬ (hstar.val < t - 1) := by simp [hstar, h1]
              simp [binaryShift, hge1, hge2]
            rw [hsh]; omega
          · by_cases h2n : t < n
            · have hsh : binaryShift n t ht hstar = 2 ^ nakThreshold t - 1 := by
                by_cases h3 : i.val = t - 1
                · have hge1 : ¬ (hstar.val < 2 * nakThreshold t) := by
                    simp [hstar, h2n, h3]; omega
                  have hge2 : ¬ (hstar.val < t - 1) := by simp [hstar, h2n, h3]
                  simp [binaryShift, hge1, hge2]
                · have hge1 : ¬ (hstar.val < 2 * nakThreshold t) := by
                    simp [hstar, h1, h2n, h3]; omega
                  have hge2 : ¬ (hstar.val < t - 1) := by simp [hstar, h1, h2n, h3]
                  simp [binaryShift, hge1, hge2]
              rw [hsh]; omega
            · have hsh : binaryShift n t ht hstar = 2 ^ (nakThreshold t - 1) := by
                have hlt1 : hstar.val < 2 * nakThreshold t := by simp [hstar, h1, h2n]; omega
                have hsub : hstar.val - nakThreshold t = nakThreshold t - 1 := by
                  simp [hstar, h1, h2n]; omega
                simp [binaryShift, hlt1, hsub]
              rw [hsh]; omega
        have hstar_lb := (binaryWeights_heavy_bounds n t ht hstar hstar_H).1
        unfold binaryWeightGame
        apply lemma2_2_weightedNat_not_desirEquiv _ _ _ _ {hstar}
          (by simp [hstar_ne_i.symm]) (by simp [hstar_ne_j.symm])
        · rw [hslack, Finset.sum_singleton]; omega
        · rw [hslack, Finset.sum_singleton]; omega
    · -- `i` is light (`i.val < r`); since `w_j < w_i`, `j` must also be light (`j.val < i.val < r`).
      have hiL : i.val < nakThreshold t := by omega
      have hjL : j.val < nakThreshold t := by
        by_contra hge
        have hbi := (binaryWeights_light_bounds n t ht i hiL).2
        have hbj := (binaryWeights_heavy_bounds n t ht j (by omega)).1
        have hpow : 2 ^ (nakThreshold t - 1) ≤ 2 ^ nakThreshold t :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega
      -- Case 3: Both light, `w_j = 2^j < w_i = 2^i`. Use `C = {h_{2^j}}` at index `r + j.val`.
      let hcore : Fin n := ⟨nakThreshold t + j.val, by omega⟩
      have hne_i : hcore ≠ i := by
        intro h; have hv := congrArg Fin.val h; simp [hcore] at hv; omega
      have hne_j : hcore ≠ j := by
        intro h; have hv := congrArg Fin.val h; simp [hcore] at hv; omega
      have hwhc : binaryWeights n t ht hcore = 3 * 2 ^ nakThreshold t - 2 ^ j.val := by
        rw [binaryWeights_heavy n t ht hcore (by simp [hcore])]
        have hlt1 : hcore.val < 2 * nakThreshold t := by simp [hcore]; omega
        have hsub : hcore.val - nakThreshold t = j.val := by simp [hcore]
        simp [binaryShift, hlt1, hsub]
      have hwj : binaryWeights n t ht j = 2 ^ j.val := binaryWeights_light n t ht j hjL
      have h2le : 2 ^ j.val ≤ 3 * 2 ^ nakThreshold t := by
        have : 2 ^ j.val ≤ 2 ^ nakThreshold t := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      unfold binaryWeightGame
      apply lemma2_2_weightedNat_not_desirEquiv _ _ _ _ {hcore}
        (by simp [hne_i.symm]) (by simp [hne_j.symm])
      · rw [hslack, Finset.sum_singleton, hwhc, hwj]; omega
      · rw [hslack, Finset.sum_singleton, hwhc]; omega
  have hiff : ∀ i j : Fin n,
      (binaryWeightGame n t ht hnt).DesirEquiv i j ↔
        binaryWeights n t ht i = binaryWeights n t ht j := by
    intro i j
    constructor
    · intro heq
      rcases lt_trichotomy (binaryWeights n t ht i) (binaryWeights n t ht j) with hlt | he | hgt
      · exact absurd ((binaryWeightGame n t ht hnt).desirSetoid.symm heq) (hsep_lt j i hlt)
      · exact he
      · exact absurd heq (hsep_lt i j hgt)
    · unfold binaryWeightGame
      exact lemma2_2_weightedNat_desirEquiv_of_eq _ _ _ _
  rw [(binaryWeightGame n t ht hnt).numTypes_eq_card_image (binaryWeights n t ht) hiff]
  let T : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < t
  have himg : Finset.univ.image (binaryWeights n t ht) = T.image (binaryWeights n t ht) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, T, Finset.mem_filter]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : i.val < t
      · exact ⟨i, hi, rfl⟩
      · refine ⟨⟨t - 1, by omega⟩, by simp; omega, ?_⟩
        rw [binaryWeights_heavy n t ht ⟨t - 1, by omega⟩ (by simp; omega),
          binaryWeights_heavy n t ht i (by omega)]
        have h1 : ¬ (t - 1 < 2 * nakThreshold t) := by omega
        have h3 : ¬ (i.val < 2 * nakThreshold t) := by omega
        have h4 : ¬ (i.val < t - 1) := by omega
        simp [binaryShift, h1, h3, h4]
    · rintro ⟨i, -, rfl⟩
      exact ⟨i, rfl⟩
  rw [himg, Finset.card_image_of_injOn]
  · have hTcard : T.card = t := by
      have hbij : T = (Finset.univ : Finset (Fin t)).map ⟨Fin.castLE hnt, Fin.castLE_injective hnt⟩ := by
        ext x
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · intro hx; exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
        · rintro ⟨y, rfl⟩; exact y.isLt
      rw [hbij, Finset.card_map, Finset.card_fin]
    exact hTcard
  · intro i hi j hj heq
    exact binaryWeights_inj_lt_t n t ht i j
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 heq

/-- **Proposition 3.4:** Exact Nakamura number `ν(W(n, t)) = n - r(t)`. -/
lemma binaryWeightGame_nakamuraNum (n t : ℕ) (ht : 5 ≤ t) (hnt : t ≤ n) :
    (binaryWeightGame n t ht hnt).nakamuraNum = ((n - nakThreshold t : ℕ) : ℕ∞) := by
  have hp := binaryWeight_params ht
  have hvf := (binaryWeightGame_weighted_vf_nf n t ht hnt).2.1
  have hslack := binaryWeightGame_slack n t ht hnt
  apply le_antisymm
  · -- Upper bound: pack `{t - 1} ∪ L` into one omissible coalition of size `r + 1`.
    let L : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < nakThreshold t
    let hstar : Fin n := ⟨t - 1, by omega⟩
    have hhstar_notMem : hstar ∉ L := by simp [L, hstar]; omega
    have hLcard : L.card = nakThreshold t := by
      have hbij : L = (Finset.univ : Finset (Fin (nakThreshold t))).map
          ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩ := by
        ext x
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · intro hx; exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
        · rintro ⟨y, rfl⟩; exact y.isLt
      rw [hbij, Finset.card_map, Finset.card_fin]
    have hsumL : ∑ i ∈ L, binaryWeights n t ht i = 2 ^ nakThreshold t - 1 := by
      have h1 : ∑ i ∈ L, binaryWeights n t ht i = ∑ i ∈ L, 2 ^ i.val :=
        Finset.sum_congr rfl fun i hi => binaryWeights_light n t ht i (Finset.mem_filter.mp hi).2
      rw [h1]
      have h2 : ∑ i ∈ L, 2 ^ i.val = ∑ j ∈ Finset.range (nakThreshold t), 2 ^ j := by
        refine Finset.sum_nbij (fun i : Fin n => i.val) ?_ ?_ ?_ ?_
        · intro i hi
          simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_coe.mpr (Finset.mem_range.mpr hi)
        · intro i _ j _ hij; exact Fin.ext hij
        · intro j hj
          have hjr : j < nakThreshold t := Finset.mem_range.mp hj
          exact ⟨⟨j, by omega⟩, by simp [L, hjr], rfl⟩
        · intro _ _; rfl
      rw [h2]
      exact sum_two_pow_range (nakThreshold t)
    have hwhstar : binaryWeights n t ht hstar =
        3 * 2 ^ nakThreshold t - (2 ^ nakThreshold t - 1) := by
      rw [binaryWeights_heavy n t ht hstar (by simp [hstar]; omega)]
      have h1 : ¬ (hstar.val < 2 * nakThreshold t) := by simp [hstar]; omega
      have h2 : ¬ (hstar.val < t - 1) := by simp [hstar]
      simp [binaryShift, h1, h2]
    have hoC : (binaryWeightGame n t ht hnt).omissible (insert hstar L) := by
      unfold binaryWeightGame
      rw [weightedGameNat_omissible_iff, hslack, Finset.sum_insert hhstar_notMem, hwhstar, hsumL]
      have : 1 ≤ 2 ^ nakThreshold t := Nat.one_le_two_pow
      omega
    have hle := nakamuraNum_le_of_omissible _ hvf (insert hstar L) hoC
    rw [Finset.card_insert_of_notMem hhstar_notMem, hLcard] at hle
    have hEq : 1 + (n - (nakThreshold t + 1)) = n - nakThreshold t := by omega
    rwa [hEq] at hle
  · -- Lower bound: the `n - r` heavy players all have weight `> Δ / 2`, so no two share a bin.
    by_contra hlt
    push Not at hlt
    have hle_nat : (binaryWeightGame n t ht hnt).nakamuraNum ≤
        ((n - nakThreshold t - 1 : ℕ) : ℕ∞) := by
      obtain ⟨k, _, _, hk⟩ := (binaryWeightGame n t ht hnt).exists_nakamuraNum_eq hvf
      rw [hk] at hlt ⊢
      have hlt_nat : k < n - nakThreshold t := Nat.cast_lt.mp hlt
      exact Nat.cast_le.mpr (by omega)
    rcases (lemma2_1_omissible_partition _ hvf (n - nakThreshold t - 1)).mp hle_nat with
      ⟨f, hfo, _, hfcov⟩
    let H : Finset (Fin n) := Finset.univ.filter fun i : Fin n => nakThreshold t ≤ i.val
    have hHcard : H.card = n - nakThreshold t := by
      have hL : Hᶜ = Finset.univ.filter fun i : Fin n => i.val < nakThreshold t := by
        ext i; simp [H]
      have hLc : (Finset.univ.filter fun i : Fin n => i.val < nakThreshold t).card =
          nakThreshold t := by
        have hbij : (Finset.univ.filter fun i : Fin n => i.val < nakThreshold t) =
            (Finset.univ : Finset (Fin (nakThreshold t))).map
              ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩ := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          constructor
          · intro hx; exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
          · rintro ⟨y, rfl⟩; exact y.isLt
        rw [hbij, Finset.card_map, Finset.card_fin]
      have hsum := Finset.card_add_card_compl H
      rw [Fintype.card_fin, hL, hLc] at hsum
      omega
    have hex_bin : ∀ h : {i : Fin n // i ∈ H}, ∃ j : Fin (n - nakThreshold t - 1), h.1 ∈ f j := by
      intro h
      have hmem : h.1 ∈ Finset.univ.biUnion f := by rw [hfcov]; exact Finset.mem_univ _
      rcases Finset.mem_biUnion.mp hmem with ⟨j, -, hj⟩
      exact ⟨j, hj⟩
    let binOf : {i : Fin n // i ∈ H} → Fin (n - nakThreshold t - 1) := fun h => (hex_bin h).choose
    have hinj : Function.Injective binOf := by
      intro h₁ h₂ heq
      by_contra hne
      have hne_val : h₁.1 ≠ h₂.1 := fun hv => hne (Subtype.ext hv)
      have hm₁ : h₁.1 ∈ f (binOf h₁) := (hex_bin h₁).choose_spec
      have hm₂ : h₂.1 ∈ f (binOf h₁) := heq ▸ (hex_bin h₂).choose_spec
      have hsub : ({h₁.1, h₂.1} : Finset (Fin n)) ⊆ f (binOf h₁) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hsum_le : binaryWeights n t ht h₁.1 + binaryWeights n t ht h₂.1 ≤
          ∑ x ∈ f (binOf h₁), binaryWeights n t ht x := by
        rw [← Finset.sum_pair hne_val]
        exact Finset.sum_le_sum_of_subset hsub
      have hcap : ∑ x ∈ f (binOf h₁), binaryWeights n t ht x ≤ 3 * 2 ^ nakThreshold t := by
        have ho := hfo (binOf h₁)
        unfold binaryWeightGame at ho
        rw [weightedGameNat_omissible_iff, hslack] at ho
        exact ho
      have hb₁ := (binaryWeights_heavy_bounds n t ht h₁.1 (Finset.mem_filter.mp h₁.2).2).1
      have hb₂ := (binaryWeights_heavy_bounds n t ht h₂.1 (Finset.mem_filter.mp h₂.2).2).1
      omega
    have hcard_le := Fintype.card_le_of_injective binOf hinj
    rw [Fintype.card_coe, hHcard, Fintype.card_fin] at hcard_le
    omega

/-- **Theorem 1.1(b):** For every `t ≥ 5` and every `n ≥ t`, the explicit binary-weight voting
game `W(n, t)` is weighted, vetoer-free, null-player-free, has exactly `t` player types,
and achieves `ν(W(n, t)) = n - r(t)`. -/
theorem theorem1_1b_binary_weight_family (n t : ℕ) (ht : 5 ≤ t) (hnt : t ≤ n) :
    let G := binaryWeightGame n t ht hnt
    G.IsWeighted ∧ G.IsVetoerFree ∧ G.IsNullFree ∧
    G.numTypes = t ∧ G.nakamuraNum = ((n - nakThreshold t : ℕ) : ℕ∞) := by
  have h1 := binaryWeightGame_weighted_vf_nf n t ht hnt
  exact ⟨h1.1, h1.2.1, h1.2.2,
    binaryWeightGame_numTypes n t ht hnt,
    binaryWeightGame_nakamuraNum n t ht hnt⟩

/-- **Exponential Disproof of Conjecture 1 of Freixas and Kurz (2019):**
For every `t ≥ 5` and every `n ≥ t`, there exists a vetoer-free, null-player-free weighted
voting game on `n` players with `t` types whose Nakamura number strictly exceeds `n - t + 2`
(in fact equals `n - r(t) = n - log₂ t + O(1)`). -/
theorem disproof_conjecture1 (n t : ℕ) (ht : 5 ≤ t) (hnt : t ≤ n) :
    ∃ G : SimpleGame n,
      G.IsWeighted ∧ G.IsVetoerFree ∧ G.IsNullFree ∧ G.numTypes = t ∧
      ((n - t + 2 : ℕ) : ℕ∞) < G.nakamuraNum := by
  have h := theorem1_1b_binary_weight_family n t ht hnt
  refine ⟨binaryWeightGame n t ht hnt, h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  rw [h.2.2.2.2]
  have hlt := nakThreshold_add_two_lt ht
  exact Nat.cast_lt.mpr (by omega)

end FreixasKurzNakamura
