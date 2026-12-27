module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import RandomizedMakespan1913.ODEFlow
public import RandomizedMakespan1913.Reduction

@[expose] public section

namespace RandomizedMakespan1913

open scoped Classical

/-!
# Section 3: Threshold Crossings, Variable-Omitted-Excess Potential, and Starting Bound

Formalizes the threshold-crossing framework, the variable-omitted-excess potential
`potF`, the single-step interlacing inequality (`eq:step`), the noncritical lower
bound (`eq:noncrit`), the Chebyshev prefix-excess interpolation (`eq:interp`),
Lemma 3.1 (`lem_start`), and the convexity elimination lemma (`lem_conv_elim`).
-/

noncomputable section

/-- Number of machines whose load is strictly below threshold `z`. -/
def nonfullCount {m : ℕ} (z : ℝ) (a : Fin m → ℝ) : ℕ :=
  (Finset.univ.filter (fun j : Fin m => a j < z)).card

/-- Sum of loads of all nonfull machines (`a j < z`). -/
def nonfullSum {m : ℕ} (z : ℝ) (a : Fin m → ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin m => a j < z), a j

/-- Mean load of the nonfull machines (defined as `0` when all machines are full). -/
def nonfullMean {m : ℕ} (z : ℝ) (a : Fin m → ℝ) : ℝ :=
  nonfullSum z a / (nonfullCount z a : ℝ)

lemma nonfullCount_le {m : ℕ} (z : ℝ) (a : Fin m → ℝ) : nonfullCount z a ≤ m := by
  unfold nonfullCount
  calc (Finset.univ.filter (fun j : Fin m => a j < z)).card
      ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = m := by simp

lemma nonfullCount_zero_vec {m : ℕ} {z : ℝ} (hz : 0 < z) :
    nonfullCount z (fun _ : Fin m => (0 : ℝ)) = m := by
  unfold nonfullCount
  have : Finset.univ.filter (fun _ : Fin m => (0 : ℝ) < z) = Finset.univ :=
    Finset.filter_true_of_mem (fun _ _ => hz)
  rw [this, Finset.card_univ, Fintype.card_fin]

lemma nonfullCount_eq_zero_of_min_ge {m : ℕ} (hm : 0 < m) {z : ℝ} {a : Fin m → ℝ}
    (hmin : z ≤ vecMinLoad hm a) : nonfullCount z a = 0 := by
  unfold nonfullCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _
  exact not_lt.mpr (hmin.trans (vecMinLoad_le hm a j))

lemma nonfullCount_anti {m : ℕ} (z : ℝ) {a b : Fin m → ℝ} (hab : ∀ j, a j ≤ b j) :
    nonfullCount z b ≤ nonfullCount z a := by
  unfold nonfullCount
  refine Finset.card_le_card (fun j hj => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact lt_of_le_of_lt (hab j) hj

lemma nonfullCount_update {m : ℕ} (z : ℝ) (a : Fin m → ℝ) (idx : Fin m) {p : ℝ} (hp : 0 < p) :
    let a' := Function.update a idx (a idx + p)
    (a idx < z ∧ z ≤ a idx + p → nonfullCount z a' + 1 = nonfullCount z a) ∧
    (¬ (a idx < z ∧ z ≤ a idx + p) → nonfullCount z a' = nonfullCount z a) := by
  intro a'
  let S := Finset.univ.filter (fun j : Fin m => a j < z)
  let S' := Finset.univ.filter (fun j : Fin m => a' j < z)
  constructor
  · rintro ⟨h1, h2⟩
    have hmem : idx ∈ S := by simp [S, h1]
    have hS' : S' = S.erase idx := by
      ext j
      simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, a']
      by_cases hj : j = idx
      · subst hj; simp [not_lt.mpr h2]
      · simp [hj]
    unfold nonfullCount
    change S'.card + 1 = S.card
    rw [hS', Finset.card_erase_add_one hmem]
  · intro hnot
    have hS' : S' = S := by
      ext j
      simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, a']
      by_cases hj : j = idx
      · subst hj
        simp only [Function.update_self]
        constructor
        · intro hlt; linarith
        · intro hlt; by_contra hge; push Not at hge; exact hnot ⟨hlt, hge⟩
      · simp [hj]
    unfold nonfullCount
    exact congrArg Finset.card hS'

/-- Relation between `nonfullCount` and `sortedLoads`: the first `c` sorted loads are `< z`
and the remaining `m - c` sorted loads are `≥ z`. -/
lemma sortedLoads_lt_iff_lt_nonfullCount {m : ℕ} (z : ℝ) (a : Fin m → ℝ) (i : Fin m) :
    sortedLoads a i < z ↔ i.1 < nonfullCount z a := by
  set c := nonfullCount z a
  have hS_eq : Finset.univ.filter (fun r : Fin m => sortedLoads a r < z) =
      Finset.univ.filter (fun r : Fin m => r.1 < c) := by
    have hcard : (Finset.univ.filter (fun r : Fin m => sortedLoads a r < z)).card = c := by
      dsimp only [c, nonfullCount]
      refine Finset.card_bij (fun r _ => Tuple.sort a r)
        (fun r hr => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hr)
        (fun r₁ _ r₂ _ h => (Tuple.sort a).injective h)
        (fun j hj => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨(Tuple.sort a).symm j, ?_, Equiv.apply_symm_apply _ _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [sortedLoads] using hj⟩
    -- The set `{r | sortedLoads a r < z}` is a downward-closed subset of `Fin m` of card `c`, hence `{r | r < c}`!
    have hdown : ∀ r₁ r₂ : Fin m, r₁ ≤ r₂ → sortedLoads a r₂ < z → sortedLoads a r₁ < z :=
      fun r₁ r₂ hle hlt => lt_of_le_of_lt (sortedLoads_monotone a hle) hlt
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hlt
      by_contra hge
      push Not at hge
      have hsub : Finset.univ.filter (fun k : Fin m => k.1 < r.1 + 1) ⊆
          Finset.univ.filter (fun k : Fin m => sortedLoads a k < z) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact hdown k r (show k ≤ r by change k.1 ≤ r.1; omega) hlt
      have hle := Finset.card_le_card hsub
      rw [hcard] at hle
      have hcard_lt : (Finset.univ.filter (fun k : Fin m => k.1 < r.1 + 1)).card = r.1 + 1 := by
        have : Finset.univ.filter (fun k : Fin m => k.1 < r.1 + 1) =
            (Finset.range (r.1 + 1)).attach.map ⟨fun ⟨n, hn⟩ => ⟨n, by have := Finset.mem_range.mp hn; omega⟩,
              fun ⟨x, _⟩ ⟨y, _⟩ h => by simp at h; exact Subtype.ext h⟩ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          · intro hk; exact ⟨k.1, hk, Fin.ext rfl⟩
          · rintro ⟨n, hn, hEq⟩; rw [← hEq]; exact hn
        rw [this, Finset.card_map, Finset.card_attach, Finset.card_range]
      omega
    · intro hlt
      by_contra hge
      push Not at hge
      have hsub : Finset.univ.filter (fun k : Fin m => sortedLoads a k < z) ⊆
          Finset.univ.filter (fun k : Fin m => k.1 < r.1) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        by_contra hkge
        push Not at hkge
        have := sortedLoads_monotone a (show r ≤ k from hkge)
        linarith
      have hle := Finset.card_le_card hsub
      rw [hcard] at hle
      have hcard_lt : (Finset.univ.filter (fun k : Fin m => k.1 < r.1)).card = r.1 := by
        have : Finset.univ.filter (fun k : Fin m => k.1 < r.1) =
            (Finset.range r.1).attach.map ⟨fun ⟨n, hn⟩ => ⟨n, lt_trans (Finset.mem_range.mp hn) r.2⟩,
              fun ⟨x, _⟩ ⟨y, _⟩ h => by simp at h; exact Subtype.ext h⟩ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          · intro hk; exact ⟨k.1, hk, Fin.ext rfl⟩
          · rintro ⟨n, hn, hEq⟩; rw [← hEq]; exact hn
        rw [this, Finset.card_map, Finset.card_attach, Finset.card_range]
      omega
  have := Finset.ext_iff.mp hS_eq i
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using this

lemma ge_of_nonfullCount_le {m : ℕ} (z : ℝ) (a : Fin m → ℝ) (i : Fin m)
    (h : nonfullCount z a ≤ i.1) : z ≤ sortedLoads a i := by
  by_contra hlt
  push Not at hlt
  have := (sortedLoads_lt_iff_lt_nonfullCount z a i).mp hlt
  omega

lemma nonfullSum_eq_sorted_sum {m : ℕ} (z : ℝ) (a : Fin m → ℝ) :
    nonfullSum z a =
      ∑ i : Fin (nonfullCount z a), sortedLoads a ⟨i.1, lt_of_lt_of_le i.2 (nonfullCount_le z a)⟩ := by
  unfold nonfullSum
  symm
  refine Finset.sum_nbij (fun i : Fin (nonfullCount z a) => Tuple.sort a ⟨i.1, lt_of_lt_of_le i.2 (nonfullCount_le z a)⟩)
    (fun i _ => ?_)
    (fun x _ y _ h => Fin.ext (by
      have h' := (Tuple.sort a).injective h
      exact congrArg (Fin.val : Fin m → ℕ) h'))
    (fun j hj => ?_)
    (fun _ _ => rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (sortedLoads_lt_iff_lt_nonfullCount z a _).mpr i.2
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    let r := (Tuple.sort a).symm j
    have hr : r.1 < nonfullCount z a := by
      rw [← sortedLoads_lt_iff_lt_nonfullCount z a r]
      simpa [sortedLoads, r] using hj
    refine ⟨⟨r.1, hr⟩, Finset.mem_univ _, ?_⟩
    simp [r]

lemma nonfullMean_eq_bottomMean {m : ℕ} (bm : ℕ) (hbm : bm ≤ m) (z : ℝ) (a : Fin m → ℝ)
    (hc : nonfullCount z a = bm) :
    nonfullMean z a = bottomMean bm hbm a := by
  unfold nonfullMean bottomMean
  rw [nonfullSum_eq_sorted_sum]
  congr 1
  · refine Finset.sum_nbij (fun i : Fin (nonfullCount z a) => (⟨i.1, by omega⟩ : Fin bm))
      (fun _ _ => Finset.mem_univ _)
      (fun x _ y _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun k _ => ⟨⟨k.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ => rfl)
  · rw [hc]

/-- When `nonfullCount z a ≤ bm`, a single step of `schedChoice bm h2bm ρ` cannot decrease
the nonfull mean (as long as at least one nonfull machine remains afterward). -/
lemma nonfullMean_step_mono {m : ℕ} (bm : ℕ) (h2bm : 2 * bm < m) (ρ : ℝ)
    (z : ℝ) (a : Fin m → ℝ) {p : ℝ} (hp : 0 < p) (cap : ℝ)
    (hle : nonfullCount z a ≤ bm)
    (hpos' : 1 ≤ nonfullCount z (Function.update a (schedChoice bm h2bm ρ a p cap)
      (a (schedChoice bm h2bm ρ a p cap) + p))) :
    nonfullMean z a ≤
      nonfullMean z (Function.update a (schedChoice bm h2bm ρ a p cap)
        (a (schedChoice bm h2bm ρ a p cap) + p)) := by
  let idx := schedChoice bm h2bm ρ a p cap
  let a' := Function.update a idx (a idx + p)
  change 1 ≤ nonfullCount z a' at hpos'
  change nonfullMean z a ≤ nonfullMean z a'
  have hpos : 1 ≤ nonfullCount z a :=
    hpos'.trans (nonfullCount_anti z (fun j => by
      dsimp only [a']
      by_cases h : j = idx
      · subst h; simp [le_of_lt hp]
      · simp [h]))
  -- Case split on whether idx = π bm or idx = π 0
  by_cases hcond : isCritical bm h2bm ρ a ∧ sortedLoads a ⟨bm, by omega⟩ + p ≤ cap
  · -- Placed on rank bm+1, which is already full (≥ z)!
    have hidx_eq : idx = Tuple.sort a ⟨bm, by omega⟩ := by
      simp only [idx, schedChoice, hcond, and_self, ↓reduceIte]
    have hfull : z ≤ a idx := by
      rw [hidx_eq]
      exact ge_of_nonfullCount_le z a ⟨bm, by omega⟩ hle
    have hnot_cross : ¬ (a idx < z ∧ z ≤ a idx + p) := fun h => not_lt.mpr hfull h.1
    have hcnt : nonfullCount z a' = nonfullCount z a := (nonfullCount_update z a idx hp).2 hnot_cross
    have hsum : nonfullSum z a' = nonfullSum z a := by
      unfold nonfullSum
      have hfilt : Finset.univ.filter (fun j : Fin m => a' j < z) =
          Finset.univ.filter (fun j : Fin m => a j < z) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, a']
        by_cases hj : j = idx
        · subst hj; simp only [Function.update_self]; constructor <;> intro h <;> linarith
        · simp [hj]
      rw [hfilt]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hne : j ≠ idx := fun h => by subst h; linarith
      simp [a', hne]
    unfold nonfullMean
    rw [hcnt, hsum]
  · -- Placed on rank 1 (minimum load machine!)
    have hidx_eq : idx = Tuple.sort a ⟨0, by omega⟩ := by
      simp only [idx, schedChoice, hcond, ↓reduceIte]
    have hmin_idx : ∀ j : Fin m, a idx ≤ a j := by
      intro j
      rw [hidx_eq]
      have hmono := sortedLoads_monotone a (show (⟨0, by omega⟩ : Fin m) ≤ (Tuple.sort a).symm j from Nat.zero_le _)
      simpa [sortedLoads] using hmono
    have hidx_lt : a idx < z := by
      rw [hidx_eq]
      exact (sortedLoads_lt_iff_lt_nonfullCount z a ⟨0, by omega⟩).mpr (by dsimp; omega)
    by_cases hcross : z ≤ a idx + p
    · -- Crossing at rank 1: minimum nonfull machine leaves the nonfull set!
      have hcnt : nonfullCount z a' + 1 = nonfullCount z a :=
        (nonfullCount_update z a idx hp).1 ⟨hidx_lt, hcross⟩
      have hS_idx : idx ∈ Finset.univ.filter (fun j : Fin m => a j < z) := by simp [hidx_lt]
      have hsum : nonfullSum z a' + a idx = nonfullSum z a := by
        unfold nonfullSum
        have hfilt : Finset.univ.filter (fun j : Fin m => a' j < z) =
            (Finset.univ.filter (fun j : Fin m => a j < z)).erase idx := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, a']
          by_cases hj : j = idx
          · subst hj; simp [not_lt.mpr hcross]
          · simp [hj]
        rw [hfilt]
        have hcongr : ∑ j ∈ (Finset.univ.filter (fun j : Fin m => a j < z)).erase idx, a' j =
            ∑ j ∈ (Finset.univ.filter (fun j : Fin m => a j < z)).erase idx, a j := by
          refine Finset.sum_congr rfl (fun j hj => ?_)
          simp [a', (Finset.mem_erase.mp hj).1]
        rw [hcongr, Finset.sum_erase_add _ _ hS_idx]
      have ha_le_mean : (nonfullCount z a : ℝ) * a idx ≤ nonfullSum z a := by
        unfold nonfullSum nonfullCount
        calc ((Finset.univ.filter (fun j : Fin m => a j < z)).card : ℝ) * a idx
            = ∑ _j ∈ Finset.univ.filter (fun j : Fin m => a j < z), a idx := by simp
          _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m => a j < z), a j :=
              Finset.sum_le_sum (fun j _ => hmin_idx j)
      have hc_pos : (0 : ℝ) < nonfullCount z a := by positivity
      have hc'_pos : (0 : ℝ) < nonfullCount z a' := by positivity
      have hcnt_r : (nonfullCount z a' : ℝ) + 1 = (nonfullCount z a : ℝ) := by exact_mod_cast hcnt
      unfold nonfullMean
      rw [div_le_div_iff₀ hc_pos hc'_pos]
      have hsub : nonfullSum z a' = nonfullSum z a - a idx := by linarith
      have hc' : (nonfullCount z a' : ℝ) = (nonfullCount z a : ℝ) - 1 := by linarith
      have hdiff : nonfullSum z a' * (nonfullCount z a : ℝ) - nonfullSum z a * (nonfullCount z a' : ℝ) =
          nonfullSum z a - (nonfullCount z a : ℝ) * a idx := by rw [hsub, hc']; ring
      linarith
    · -- Non-crossing at rank 1: same nonfull set, one element increased by p > 0!
      push Not at hcross
      have hnot_cross : ¬ (a idx < z ∧ z ≤ a idx + p) := fun h => not_lt.mpr h.2 hcross
      have hcnt : nonfullCount z a' = nonfullCount z a := (nonfullCount_update z a idx hp).2 hnot_cross
      have hsum : nonfullSum z a ≤ nonfullSum z a' := by
        unfold nonfullSum
        have hfilt : Finset.univ.filter (fun j : Fin m => a' j < z) =
            Finset.univ.filter (fun j : Fin m => a j < z) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, a']
          by_cases hj : j = idx
          · subst hj; simp [hcross, hidx_lt]
          · simp [hj]
        rw [hfilt]
        refine Finset.sum_le_sum (fun j _ => ?_)
        dsimp only [a']
        by_cases hj : j = idx
        · subst hj; simp [le_of_lt hp]
        · simp [hj]
      unfold nonfullMean
      rw [hcnt]
      exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)

/-! ## Variable-Omitted-Excess Potential `potF` -/

/-- Variable-omitted-excess potential `F_{J/m}` omitting `J` excesses above rank `bm`. -/
def potF {m : ℕ} (bm : ℕ) (z : ℝ) (J : ℕ) (hJ : bm + J ≤ m) (a : Fin m → ℝ) : ℝ :=
  ((∑ j : Fin m, a j) - ∑ i : Fin J, (sortedLoads a ⟨bm + i.1, by omega⟩ - z)) / (m : ℝ)

lemma potF_zero {m : ℕ} (bm : ℕ) (z : ℝ) (h0 : bm + 0 ≤ m) (a : Fin m → ℝ) :
    potF bm z 0 h0 a = (∑ j : Fin m, a j) / (m : ℝ) := by
  simp [potF]

lemma potF_le_avg {m : ℕ} (_hm : 0 < m) (bm : ℕ) (z : ℝ) (J : ℕ) (hJ : bm + J ≤ m)
    (a : Fin m → ℝ) (hfull : ∀ i : Fin J, z ≤ sortedLoads a ⟨bm + i.1, by omega⟩) :
    potF bm z J hJ a ≤ (∑ j : Fin m, a j) / (m : ℝ) := by
  unfold potF
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)
  have hnn : 0 ≤ ∑ i : Fin J, (sortedLoads a ⟨bm + i.1, by omega⟩ - z) :=
    Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (hfull i))
  linarith

lemma potF_alt {m : ℕ} (bm : ℕ) (z : ℝ) (J : ℕ) (hJ : bm + J ≤ m) (a : Fin m → ℝ) :
    potF bm z J hJ a =
      ((∑ i : Fin bm, sortedLoads a ⟨i.1, by omega⟩) +
       (J : ℝ) * z +
       (∑ i : Fin (m - (bm + J)), sortedLoads a ⟨bm + J + i.1, by omega⟩)) / (m : ℝ) := by
  unfold potF
  congr 1
  -- Partition `∑ j, a j = ∑ sortedLoads` into `[0, bm)`, `[bm, bm+J)`, `[bm+J, m)`
  have hsum : ∑ j : Fin m, a j =
      (∑ i : Fin bm, sortedLoads a ⟨i.1, by omega⟩) +
      (∑ i : Fin J, sortedLoads a ⟨bm + i.1, by omega⟩) +
      (∑ i : Fin (m - (bm + J)), sortedLoads a ⟨bm + J + i.1, by omega⟩) := by
    rw [← sortedLoads_sum a]
    have h1 : ∑ i : Fin m, sortedLoads a i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < bm), sortedLoads a i +
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.1 < bm), sortedLoads a i :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.1 < bm), sortedLoads a i =
        ∑ i ∈ (Finset.univ.filter (fun i : Fin m => ¬ i.1 < bm)).filter (fun i : Fin m => i.1 < bm + J),
          sortedLoads a i +
        ∑ i ∈ (Finset.univ.filter (fun i : Fin m => ¬ i.1 < bm)).filter (fun i : Fin m => ¬ i.1 < bm + J),
          sortedLoads a i :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [h1, h2, ← add_assoc]
    congr 1
    · congr 1
      · symm
        refine Finset.sum_nbij (fun i : Fin bm => (⟨i.1, by omega⟩ : Fin m))
          (fun i _ => by simp)
          (fun x _ y _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun k hk => by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
            exact ⟨⟨k.1, hk⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => rfl)
      · symm
        refine Finset.sum_nbij (fun i : Fin J => (⟨bm + i.1, by omega⟩ : Fin m))
          (fun i _ => by simp)
          (fun x _ y _ h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
          (fun k hk => by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
            exact ⟨⟨k.1 - bm, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩)
          (fun _ _ => rfl)
    · symm
      refine Finset.sum_nbij (fun i : Fin (m - (bm + J)) => (⟨bm + J + i.1, by omega⟩ : Fin m))
        (fun i _ => by simp; omega)
        (fun x _ y _ h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
        (fun k hk => by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
          exact ⟨⟨k.1 - (bm + J), by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩)
        (fun _ _ => rfl)
  rw [hsum, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- At fixed `J`, `potF` is nondecreasing under pointwise load increase. -/
lemma potF_mono {m : ℕ} (bm : ℕ) (z : ℝ) (J : ℕ) (hJ : bm + J ≤ m)
    {a b : Fin m → ℝ} (hab : ∀ j, a j ≤ b j) :
    potF bm z J hJ a ≤ potF bm z J hJ b := by
  rw [potF_alt, potF_alt]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)
  have h1 : ∑ i : Fin bm, sortedLoads a ⟨i.1, by omega⟩ ≤
      ∑ i : Fin bm, sortedLoads b ⟨i.1, by omega⟩ :=
    Finset.sum_le_sum (fun i _ => sortedLoads_mono_of_le hab _)
  have h2 : ∑ i : Fin (m - (bm + J)), sortedLoads a ⟨bm + J + i.1, by omega⟩ ≤
      ∑ i : Fin (m - (bm + J)), sortedLoads b ⟨bm + J + i.1, by omega⟩ :=
    Finset.sum_le_sum (fun i _ => sortedLoads_mono_of_le hab _)
  linarith

/-- Fundamental step inequality (`eq:step`): increasing any single coordinate by `p`
and decreasing omitted ranks from `J + 1` to `J` advances `potF` by at least
`(p + a_{bm+1} - z) / m`. -/
theorem potF_step {m : ℕ} (_hm : 0 < m) (bm : ℕ) (z : ℝ) (J : ℕ) (hJ : bm + (J + 1) ≤ m)
    (a : Fin m → ℝ) (idx : Fin m) (p : ℝ) :
    potF bm z (J + 1) hJ a + (p + sortedLoads a ⟨bm, by omega⟩ - z) / (m : ℝ) ≤
      potF bm z J (by omega) (Function.update a idx (a idx + p)) := by
  let a' := Function.update a idx (a idx + p)
  have hsum : ∑ j : Fin m, a' j = (∑ j : Fin m, a j) + p := by
    dsimp only [a']
    rw [Finset.sum_update_of_mem (Finset.mem_univ _), Finset.sdiff_singleton_eq_erase]
    have h1 := Finset.sum_erase_add (Finset.univ : Finset (Fin m)) a (Finset.mem_univ idx)
    linarith
  have hsplit : ∑ i : Fin (J + 1), (sortedLoads a ⟨bm + i.1, by omega⟩ - z) =
      (sortedLoads a ⟨bm, by omega⟩ - z) +
      ∑ i : Fin J, (sortedLoads a ⟨bm + i.1 + 1, by omega⟩ - z) := by
    rw [Fin.sum_univ_succ]; rfl
  have hinter : ∑ i : Fin J, (sortedLoads a' ⟨bm + i.1, by omega⟩ - z) ≤
      ∑ i : Fin J, (sortedLoads a ⟨bm + i.1 + 1, by omega⟩ - z) := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    have := sortedLoads_interlace a idx p (bm + i.1) (by omega)
    linarith
  unfold potF
  rw [← add_div, hsum, hsplit]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)
  linarith

/-- Unconditional lower bound on `potF` when `nonfullCount ≤ bm` and nonfull sum `≥ c * t`. -/
theorem potF_ge_base {m : ℕ} (hm : 0 < m) (bm : ℕ) (z t : ℝ) (J : ℕ) (hJ : bm + J ≤ m)
    (a : Fin m → ℝ) (hle : nonfullCount z a ≤ bm)
    (hmean : (nonfullCount z a : ℝ) * t ≤ nonfullSum z a) :
    z - ((nonfullCount z a : ℝ) / (m : ℝ)) * (z - t) ≤ potF bm z J hJ a := by
  set c := nonfullCount z a
  have hbot : (bm : ℝ) * z - (c : ℝ) * (z - t) ≤
      ∑ i : Fin bm, sortedLoads a ⟨i.1, by omega⟩ := by
    have hsplit : ∑ i : Fin bm, sortedLoads a ⟨i.1, by omega⟩ =
        ∑ i ∈ Finset.univ.filter (fun i : Fin bm => i.1 < c), sortedLoads a ⟨i.1, by omega⟩ +
        ∑ i ∈ Finset.univ.filter (fun i : Fin bm => ¬ i.1 < c), sortedLoads a ⟨i.1, by omega⟩ :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin bm => i.1 < c), sortedLoads a ⟨i.1, by omega⟩ =
        nonfullSum z a := by
      rw [nonfullSum_eq_sorted_sum]
      symm
      refine Finset.sum_nbij (fun i : Fin c => (⟨i.1, lt_of_lt_of_le i.2 hle⟩ : Fin bm))
        (fun i _ => by simp)
        (fun x _ y _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun k hk => by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact ⟨⟨k.1, hk⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    have hcard_ge : (Finset.univ.filter (fun i : Fin bm => ¬ i.1 < c)).card = bm - c := by
      have hdisj := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin bm)))
        (p := fun i : Fin bm => i.1 < c)
      have hlt : (Finset.univ.filter (fun i : Fin bm => i.1 < c)).card = c := by
        have : Finset.univ.filter (fun i : Fin bm => i.1 < c) =
            (Finset.range c).attach.map ⟨fun ⟨n, hn⟩ => ⟨n, lt_of_lt_of_le (Finset.mem_range.mp hn) hle⟩,
              fun ⟨x, _⟩ ⟨y, _⟩ h => by simp at h; exact Subtype.ext h⟩ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          · intro hi; exact ⟨i.1, hi, Fin.ext rfl⟩
          · rintro ⟨n, hn, hEq⟩; rw [← hEq]; exact hn
        rw [this, Finset.card_map, Finset.card_attach, Finset.card_range]
      simp only [Finset.card_univ, Fintype.card_fin] at hdisj
      omega
    have h2 : ((bm - c : ℕ) : ℝ) * z ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin bm => ¬ i.1 < c), sortedLoads a ⟨i.1, by omega⟩ := by
      calc ((bm - c : ℕ) : ℝ) * z
          = ∑ _i ∈ Finset.univ.filter (fun i : Fin bm => ¬ i.1 < c), z := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard_ge]
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin bm => ¬ i.1 < c), sortedLoads a ⟨i.1, by omega⟩ := by
              refine Finset.sum_le_sum (fun i hi => ?_)
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
              exact ge_of_nonfullCount_le z a _ hi
    have hsub_cast : ((bm - c : ℕ) : ℝ) = (bm : ℝ) - (c : ℝ) := Nat.cast_sub hle
    rw [hsub_cast] at h2
    linarith
  have htop : ((m - (bm + J) : ℕ) : ℝ) * z ≤
      ∑ i : Fin (m - (bm + J)), sortedLoads a ⟨bm + J + i.1, by omega⟩ := by
    calc ((m - (bm + J) : ℕ) : ℝ) * z
        = ∑ _i : Fin (m - (bm + J)), z := by simp
      _ ≤ ∑ i : Fin (m - (bm + J)), sortedLoads a ⟨bm + J + i.1, by omega⟩ :=
          Finset.sum_le_sum (fun i _ => ge_of_nonfullCount_le z a _ (by simp; omega))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [potF_alt, le_div_iff₀ hm_pos]
  have hsub_m : ((m - (bm + J) : ℕ) : ℝ) = (m : ℝ) - ((bm : ℝ) + (J : ℝ)) := by
    rw [Nat.cast_sub hJ]; push_cast; ring
  rw [hsub_m] at htop
  have hlhs : (z - (c : ℝ) / (m : ℝ) * (z - t)) * (m : ℝ) = (m : ℝ) * z - (c : ℝ) * (z - t) := by
    field_simp [ne_of_gt hm_pos]
  rw [hlhs]
  linarith

/-- Noncritical lower bound (`eq:noncrit`) on `potF`. -/
theorem potF_noncrit {m : ℕ} (hm : 0 < m) (bm : ℕ) (hbm : 0 < bm) (h2bm : 2 * bm < m)
    {ρ : ℝ} (hρ : 0 < ρ) (z t : ℝ) (J : ℕ) (hJ : bm + J ≤ m)
    (a : Fin m → ℝ) (hle : nonfullCount z a ≤ bm)
    (hmean : (nonfullCount z a : ℝ) * t ≤ nonfullSum z a)
    (hnc : ¬ isCritical bm h2bm ρ a) :
    z - ((nonfullCount z a : ℝ) / (m : ℝ)) * (z - t) +
      min (1 - 2 * ((bm : ℝ) / (m : ℝ))) (1 - ((bm : ℝ) / (m : ℝ)) - ((J : ℝ) / (m : ℝ))) *
        max 0 ((z - ((nonfullCount z a : ℝ) / (m : ℝ)) * (z - t) / ((bm : ℝ) / (m : ℝ))) / ρ - z) ≤
      potF bm z J hJ a := by
  set b : ℝ := (bm : ℝ) / (m : ℝ)
  set r : ℝ := (nonfullCount z a : ℝ) / (m : ℝ)
  set j : ℝ := (J : ℝ) / (m : ℝ)
  set c := nonfullCount z a
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hbm_pos : (0 : ℝ) < bm := Nat.cast_pos.mpr hbm
  -- Bottom sum lower bound (identical to potF_ge_base)
  have hbot : (bm : ℝ) * z - (c : ℝ) * (z - t) ≤
      ∑ i : Fin bm, sortedLoads a ⟨i.1, by omega⟩ := by
    have hsplit : ∑ i : Fin bm, sortedLoads a ⟨i.1, by omega⟩ =
        ∑ i ∈ Finset.univ.filter (fun i : Fin bm => i.1 < c), sortedLoads a ⟨i.1, by omega⟩ +
        ∑ i ∈ Finset.univ.filter (fun i : Fin bm => ¬ i.1 < c), sortedLoads a ⟨i.1, by omega⟩ :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin bm => i.1 < c), sortedLoads a ⟨i.1, by omega⟩ =
        nonfullSum z a := by
      rw [nonfullSum_eq_sorted_sum]
      symm
      refine Finset.sum_nbij (fun i : Fin c => (⟨i.1, lt_of_lt_of_le i.2 hle⟩ : Fin bm))
        (fun i _ => by simp)
        (fun x _ y _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun k hk => by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact ⟨⟨k.1, hk⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    have hcard_ge : (Finset.univ.filter (fun i : Fin bm => ¬ i.1 < c)).card = bm - c := by
      have hdisj := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin bm)))
        (p := fun i : Fin bm => i.1 < c)
      have hlt : (Finset.univ.filter (fun i : Fin bm => i.1 < c)).card = c := by
        have : Finset.univ.filter (fun i : Fin bm => i.1 < c) =
            (Finset.range c).attach.map ⟨fun ⟨n, hn⟩ => ⟨n, lt_of_lt_of_le (Finset.mem_range.mp hn) hle⟩,
              fun ⟨x, _⟩ ⟨y, _⟩ h => by simp at h; exact Subtype.ext h⟩ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          · intro hi; exact ⟨i.1, hi, Fin.ext rfl⟩
          · rintro ⟨n, hn, hEq⟩; rw [← hEq]; exact hn
        rw [this, Finset.card_map, Finset.card_attach, Finset.card_range]
      simp only [Finset.card_univ, Fintype.card_fin] at hdisj
      omega
    have h2 : ((bm - c : ℕ) : ℝ) * z ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin bm => ¬ i.1 < c), sortedLoads a ⟨i.1, by omega⟩ := by
      calc ((bm - c : ℕ) : ℝ) * z
          = ∑ _i ∈ Finset.univ.filter (fun i : Fin bm => ¬ i.1 < c), z := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard_ge]
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin bm => ¬ i.1 < c), sortedLoads a ⟨i.1, by omega⟩ := by
              refine Finset.sum_le_sum (fun i hi => ?_)
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
              exact ge_of_nonfullCount_le z a _ hi
    have hsub_cast : ((bm - c : ℕ) : ℝ) = (bm : ℝ) - (c : ℝ) := Nat.cast_sub hle
    rw [hsub_cast] at h2
    linarith
  -- Noncriticality gives lower bound on `sortedLoads a ⟨2*bm, h2bm⟩`
  have h2bm_ge : (z - r * (z - t) / b) / ρ ≤ sortedLoads a ⟨2 * bm, h2bm⟩ := by
    unfold isCritical at hnc
    push Not at hnc
    rw [div_le_iff₀ hρ, mul_comm (sortedLoads a ⟨2 * bm, h2bm⟩) ρ]
    have hmu : z - r * (z - t) / b ≤ bottomMean bm (by omega) a := by
      unfold bottomMean
      rw [le_div_iff₀ hbm_pos]
      have hrb : r * (z - t) / b * (bm : ℝ) = (c : ℝ) * (z - t) := by
        dsimp only [r, b, c]; field_simp [ne_of_gt hm_pos, ne_of_gt hbm_pos]
      linarith
    exact hmu.trans hnc
  set ex := max 0 ((z - r * (z - t) / b) / ρ - z)
  have hex_nn : 0 ≤ ex := le_max_left _ _
  -- Bound retained top loads: at least `min(m - 2*bm, m - bm - J)` of them have index `≥ 2*bm`
  let topHigh := Finset.univ.filter (fun i : Fin (m - (bm + J)) => 2 * bm ≤ bm + J + i.1)
  have htopHigh_card : topHigh.card = min (m - 2 * bm) (m - (bm + J)) := by
    by_cases hJbm : J ≤ bm
    · have hmin : min (m - 2 * bm) (m - (bm + J)) = m - 2 * bm := Nat.min_eq_left (by omega)
      rw [hmin]
      have hcard_eq : topHigh.card = (Finset.univ : Finset (Fin (m - 2 * bm))).card := by
        symm
        refine Finset.card_bij (fun (n : Fin (m - 2 * bm)) _ => (⟨bm - J + n.1, by omega⟩ : Fin (m - (bm + J))))
          (fun n _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
          (fun x _ y _ h => Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
          (fun i hi => by
            simp only [topHigh, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact ⟨⟨bm + J + i.1 - 2 * bm, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      simpa using hcard_eq
    · have hmin : min (m - 2 * bm) (m - (bm + J)) = m - (bm + J) := Nat.min_eq_right (by omega)
      rw [hmin]
      have hall : topHigh = Finset.univ := Finset.filter_true_of_mem (fun i _ => by omega)
      rw [hall, Finset.card_univ, Fintype.card_fin]
  have htop_ge : ((m - (bm + J) : ℕ) : ℝ) * z + (min (m - 2 * bm) (m - (bm + J)) : ℕ) * ex ≤
      ∑ i : Fin (m - (bm + J)), sortedLoads a ⟨bm + J + i.1, by omega⟩ := by
    have hsplit : ∑ i : Fin (m - (bm + J)), sortedLoads a ⟨bm + J + i.1, by omega⟩ =
        ∑ i ∈ topHigh, sortedLoads a ⟨bm + J + i.1, by omega⟩ +
        ∑ i ∈ Finset.univ.filter (fun i : Fin (m - (bm + J)) => ¬ 2 * bm ≤ bm + J + i.1),
          sortedLoads a ⟨bm + J + i.1, by omega⟩ :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have h1 : (topHigh.card : ℝ) * (z + ex) ≤ ∑ i ∈ topHigh, sortedLoads a ⟨bm + J + i.1, by omega⟩ := by
      calc (topHigh.card : ℝ) * (z + ex)
          = ∑ _i ∈ topHigh, (z + ex) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ topHigh, sortedLoads a ⟨bm + J + i.1, by omega⟩ := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            simp only [topHigh, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            have hge_z : z ≤ sortedLoads a ⟨bm + J + i.1, by omega⟩ :=
              ge_of_nonfullCount_le z a _ (by simp; omega)
            have hge_2bm : sortedLoads a ⟨2 * bm, h2bm⟩ ≤ sortedLoads a ⟨bm + J + i.1, by omega⟩ :=
              sortedLoads_monotone a (show (⟨2 * bm, h2bm⟩ : Fin m) ≤ ⟨bm + J + i.1, by omega⟩ from hi)
            dsimp only [ex]
            rcases max_choice 0 ((z - r * (z - t) / b) / ρ - z) with hmax | hmax
            · rw [hmax]; linarith
            · rw [hmax]; linarith
    have h2 : ((Finset.univ.filter (fun i : Fin (m - (bm + J)) => ¬ 2 * bm ≤ bm + J + i.1)).card : ℝ) * z ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin (m - (bm + J)) => ¬ 2 * bm ≤ bm + J + i.1),
          sortedLoads a ⟨bm + J + i.1, by omega⟩ := by
      calc _ = ∑ _i ∈ Finset.univ.filter (fun i : Fin (m - (bm + J)) => ¬ 2 * bm ≤ bm + J + i.1), z := by
                rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum (fun i _ => ge_of_nonfullCount_le z a _ (by simp; omega))
    have hcard_sum : (topHigh.card : ℝ) +
        ((Finset.univ.filter (fun i : Fin (m - (bm + J)) => ¬ 2 * bm ≤ bm + J + i.1)).card : ℝ) =
        ((m - (bm + J) : ℕ) : ℝ) := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (m - (bm + J)))))
        (p := fun i : Fin (m - (bm + J)) => 2 * bm ≤ bm + J + i.1)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have hz_mul : (topHigh.card : ℝ) * z +
        ((Finset.univ.filter (fun i : Fin (m - (bm + J)) => ¬ 2 * bm ≤ bm + J + i.1)).card : ℝ) * z =
        ((m - (bm + J) : ℕ) : ℝ) * z := by
      rw [← add_mul, hcard_sum]
    rw [hsplit, ← htopHigh_card]
    linarith
  rw [potF_alt, le_div_iff₀ hm_pos]
  have hmin_eq : min (1 - 2 * b) (1 - b - j) * (m : ℝ) = (min (m - 2 * bm) (m - (bm + J)) : ℕ) := by
    have h1 : (1 - 2 * b) * (m : ℝ) = ((m - 2 * bm : ℕ) : ℝ) := by
      dsimp only [b]
      rw [Nat.cast_sub (le_of_lt h2bm)]
      push_cast; field_simp [ne_of_gt hm_pos]
    have h2 : (1 - b - j) * (m : ℝ) = ((m - (bm + J) : ℕ) : ℝ) := by
      dsimp only [b, j]
      rw [Nat.cast_sub hJ]
      push_cast; field_simp [ne_of_gt hm_pos]; ring
    rw [min_mul_of_nonneg _ _ (le_of_lt hm_pos), h1, h2]
    exact (Nat.cast_min _ _).symm
  have hsub_m : ((m - (bm + J) : ℕ) : ℝ) = (m : ℝ) - ((bm : ℝ) + (J : ℝ)) := by
    rw [Nat.cast_sub hJ]; push_cast; ring
  rw [hsub_m] at htop_ge
  have hlhs : (z - r * (z - t) + min (1 - 2 * b) (1 - b - j) * ex) * (m : ℝ) =
      (m : ℝ) * z - (c : ℝ) * (z - t) + (min (m - 2 * bm) (m - (bm + J)) : ℕ) * ex := by
    have hr : r * (z - t) * (m : ℝ) = (c : ℝ) * (z - t) := by
      dsimp only [r, c]; field_simp [ne_of_gt hm_pos]
    calc (z - r * (z - t) + min (1 - 2 * b) (1 - b - j) * ex) * (m : ℝ)
        = (m : ℝ) * z - r * (z - t) * (m : ℝ) + (min (1 - 2 * b) (1 - b - j) * (m : ℝ)) * ex := by ring
      _ = (m : ℝ) * z - (c : ℝ) * (z - t) + (min (m - 2 * bm) (m - (bm + J)) : ℕ) * ex := by
          rw [hr, hmin_eq]
  rw [hlhs]
  linarith

/-- Chebyshev prefix-excess interpolation (`eq:interp`): since omitted excesses
`a_i - z ≥ 0` are nondecreasing, `F_H ≥ F_D + ((D - H) / D) * (v - F_D)` for `H ≤ D`. -/
theorem potF_interp {m : ℕ} (hm : 0 < m) (bm : ℕ) (z : ℝ) (H D : ℕ)
    (hHD : H ≤ D) (hDpos : 0 < D) (hD : bm + D ≤ m) (a : Fin m → ℝ)
    (hfull : z ≤ sortedLoads a ⟨bm, by omega⟩) :
    let v : ℝ := (∑ j : Fin m, a j) / (m : ℝ)
    potF bm z D hD a + (((D : ℝ) - (H : ℝ)) / (D : ℝ)) * (v - potF bm z D hD a) ≤
      potF bm z H (by omega) a := by
  intro v
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hDpos
  let e : ℕ → ℝ := fun i =>
    if hi : bm + i < m then sortedLoads a ⟨bm + i, hi⟩ - z else 0
  have he_mono : ∀ i₁ i₂, i₁ ≤ i₂ → bm + i₂ < m → e i₁ ≤ e i₂ := by
    intro i₁ i₂ h12 h2
    have h1 : bm + i₁ < m := by omega
    simp only [e, h1, h2, ↓reduceDIte]
    have := sortedLoads_monotone a (show (⟨bm + i₁, h1⟩ : Fin m) ≤ ⟨bm + i₂, h2⟩ by change bm + i₁ ≤ bm + i₂; omega)
    linarith
  let SH := ∑ i : Fin H, (sortedLoads a ⟨bm + i.1, by omega⟩ - z)
  let SD := ∑ i : Fin D, (sortedLoads a ⟨bm + i.1, by omega⟩ - z)
  -- Chebyshev: D * SH ≤ H * SD
  have hcheb : (D : ℝ) * SH ≤ (H : ℝ) * SD := by
    have hsplit : SD = SH + ∑ i : Fin (D - H), (sortedLoads a ⟨bm + H + i.1, by omega⟩ - z) := by
      dsimp only [SD, SH]
      have h1 : ∑ i : Fin D, (sortedLoads a ⟨bm + i.1, by omega⟩ - z) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin D => i.1 < H), (sortedLoads a ⟨bm + i.1, by omega⟩ - z) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin D => ¬ i.1 < H), (sortedLoads a ⟨bm + i.1, by omega⟩ - z) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      rw [h1]
      congr 1
      · symm
        refine Finset.sum_nbij (fun i : Fin H => (⟨i.1, lt_of_lt_of_le i.2 hHD⟩ : Fin D))
          (fun i _ => by simp [i.2])
          (fun x _ y _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun k hk => by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
            exact ⟨⟨k.1, hk⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => rfl)
      · symm
        refine Finset.sum_nbij (fun i : Fin (D - H) => (⟨H + i.1, by omega⟩ : Fin D))
          (fun i _ => by simp)
          (fun x _ y _ h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
          (fun k hk => by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
            exact ⟨⟨k.1 - H, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩)
          (fun i _ => by congr 2; ext; simp; omega)
    by_cases hH0 : H = 0
    · subst hH0
      have hSH0 : SH = 0 := by simp [SH]
      rw [hSH0]; simp
    · by_cases hHD_eq : H = D
      · subst hHD_eq; linarith
      · have hH_lt_D : H < D := lt_of_le_of_ne hHD hHD_eq
        let pivot : ℝ := sortedLoads a ⟨bm + H, by omega⟩ - z
        have hSH_le : SH ≤ (H : ℝ) * pivot := by
          calc SH = ∑ i : Fin H, (sortedLoads a ⟨bm + i.1, by omega⟩ - z) := rfl
            _ ≤ ∑ _i : Fin H, pivot := by
                refine Finset.sum_le_sum (fun i _ => ?_)
                have := sortedLoads_monotone a (show (⟨bm + i.1, by omega⟩ : Fin m) ≤ ⟨bm + H, by omega⟩ by
                  change bm + i.1 ≤ bm + H; omega)
                linarith
            _ = (H : ℝ) * pivot := by simp
        have htail_ge : ((D - H : ℕ) : ℝ) * pivot ≤
            ∑ i : Fin (D - H), (sortedLoads a ⟨bm + H + i.1, by omega⟩ - z) := by
          calc ((D - H : ℕ) : ℝ) * pivot
              = ∑ _i : Fin (D - H), pivot := by simp
            _ ≤ ∑ i : Fin (D - H), (sortedLoads a ⟨bm + H + i.1, by omega⟩ - z) := by
                refine Finset.sum_le_sum (fun i _ => ?_)
                have := sortedLoads_monotone a (show (⟨bm + H, by omega⟩ : Fin m) ≤ ⟨bm + H + i.1, by omega⟩ by
                  change bm + H ≤ bm + H + i.1; omega)
                linarith
        have hsub_cast : ((D - H : ℕ) : ℝ) = (D : ℝ) - (H : ℝ) := Nat.cast_sub hHD
        rw [hsub_cast] at htail_ge
        rw [hsplit]
        nlinarith
  have hv_minus_D : v - potF bm z D hD a = SD / (m : ℝ) := by
    dsimp only [v, potF, SD]; ring
  have hv_minus_H : v - potF bm z H (by omega) a = SH / (m : ℝ) := by
    dsimp only [v, potF, SH]; ring
  have h1 : SH / (m : ℝ) ≤ ((H : ℝ) / (D : ℝ)) * (SD / (m : ℝ)) := by
    rw [div_le_iff₀ hm_pos]
    have : ((H : ℝ) / (D : ℝ)) * (SD / (m : ℝ)) * (m : ℝ) = (H : ℝ) * SD / (D : ℝ) := by
      field_simp [ne_of_gt hm_pos, ne_of_gt hD_pos]
    rw [this, le_div_iff₀ hD_pos]
    linarith
  have h2 : potF bm z D hD a + (((D : ℝ) - (H : ℝ)) / (D : ℝ)) * (v - potF bm z D hD a) =
      v - ((H : ℝ) / (D : ℝ)) * (SD / (m : ℝ)) := by
    have hpot : potF bm z D hD a = v - SD / (m : ℝ) := by linarith
    rw [hv_minus_D, hpot]
    field_simp [ne_of_gt hD_pos]
    ring
  rw [h2]
  linarith

/-! ## Generic `(bm, ρ)` Schedule Trace and Lemma 3.1 (`lem_start`) -/

/-- A trace of a `(bm, ρ)` schedule executing job list `τ` with arbitrary caps `caps`. -/
structure SchedTrace {m : ℕ} (bm : ℕ) (h2bm : 2 * bm < m) (ρ : ℝ) (τ : List ℝ) where
  states : ℕ → (Fin m → ℝ)
  caps : ℕ → ℝ
  init : states 0 = fun _ => 0
  step : ∀ k : ℕ, (hk : k < τ.length) →
    let j := schedChoice bm h2bm ρ (states k) (τ.get ⟨k, hk⟩) (caps k)
    states (k + 1) = Function.update (states k) j (states k j + τ.get ⟨k, hk⟩)

lemma trace_mono {m bm : ℕ} {h2bm : 2 * bm < m} {ρ : ℝ} {τ : List ℝ}
    (tr : SchedTrace bm h2bm ρ τ) (hτ : ValidJobs τ) {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (h2 : k₂ ≤ τ.length)
    (j : Fin m) : tr.states k₁ j ≤ tr.states k₂ j := by
  induction k₂ with
  | zero =>
    have h0 : k₁ = 0 := by omega
    subst h0; exact le_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · have hle : k₁ ≤ k := by omega
      have hprev := ih hle (by omega)
      have hstep := tr.step k (by omega)
      have hp : 0 < τ.get ⟨k, by omega⟩ := hτ _ (List.get_mem _ _)
      refine hprev.trans ?_
      rw [hstep]
      by_cases hj : j = schedChoice bm h2bm ρ (tr.states k) (τ.get ⟨k, by omega⟩) (tr.caps k)
      · subst hj; simp only [Function.update_self]; linarith
      · simp only [Function.update_of_ne hj, le_rfl]

lemma trace_nonfull_anti {m bm : ℕ} {h2bm : 2 * bm < m} {ρ : ℝ} {τ : List ℝ}
    (tr : SchedTrace bm h2bm ρ τ) (hτ : ValidJobs τ) (z : ℝ) {k₁ k₂ : ℕ}
    (h12 : k₁ ≤ k₂) (h2 : k₂ ≤ τ.length) :
    nonfullCount z (tr.states k₂) ≤ nonfullCount z (tr.states k₁) :=
  nonfullCount_anti z (trace_mono tr hτ h12 h2)

/-- Crossing predicate at step `k` of a trace. -/
def isCrossingStep {m bm : ℕ} {h2bm : 2 * bm < m} {ρ : ℝ} {τ : List ℝ}
    (tr : SchedTrace bm h2bm ρ τ) (z : ℝ) (k : ℕ) : Prop :=
  nonfullCount z (tr.states (k + 1)) + 1 = nonfullCount z (tr.states k)

lemma trace_nonfull_step_cases {m bm : ℕ} {h2bm : 2 * bm < m} {ρ : ℝ} {τ : List ℝ}
    (tr : SchedTrace bm h2bm ρ τ) (hτ : ValidJobs τ) (z : ℝ) {k : ℕ} (hk : k < τ.length) :
    isCrossingStep tr z k ∨ nonfullCount z (tr.states (k + 1)) = nonfullCount z (tr.states k) := by
  have hp : 0 < τ.get ⟨k, hk⟩ := hτ _ (List.get_mem _ _)
  have hupd := nonfullCount_update z (tr.states k)
    (schedChoice bm h2bm ρ (tr.states k) (τ.get ⟨k, hk⟩) (tr.caps k)) hp
  rw [← tr.step k hk] at hupd
  by_cases hc : tr.states k (schedChoice bm h2bm ρ (tr.states k) (τ.get ⟨k, hk⟩) (tr.caps k)) < z ∧
      z ≤ tr.states k (schedChoice bm h2bm ρ (tr.states k) (τ.get ⟨k, hk⟩) (tr.caps k)) + τ.get ⟨k, hk⟩
  · exact Or.inl (hupd.1 hc)
  · exact Or.inr (hupd.2 hc)

/-- Number of crossing steps in `[t₁, t₂)` equals `nonfullCount(t₁) - nonfullCount(t₂)`. -/
lemma trace_crossings_card {m bm : ℕ} {h2bm : 2 * bm < m} {ρ : ℝ} {τ : List ℝ}
    (tr : SchedTrace bm h2bm ρ τ) (hτ : ValidJobs τ) (z : ℝ) {t₁ t₂ : ℕ}
    (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ τ.length) :
    ((Finset.univ : Finset (Fin τ.length)).filter
      (fun k => t₁ ≤ k.1 ∧ k.1 < t₂ ∧ isCrossingStep tr z k.1)).card =
      nonfullCount z (tr.states t₁) - nonfullCount z (tr.states t₂) := by
  induction t₂ with
  | zero =>
    have h0 : t₁ = 0 := by omega
    subst h0
    simp
  | succ t ih =>
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · simp only [Nat.sub_self, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ h; omega
    · have hle : t₁ ≤ t := by omega
      have hprev := ih hle (by omega)
      have hanti : nonfullCount z (tr.states t) ≤ nonfullCount z (tr.states t₁) :=
        trace_nonfull_anti tr hτ z hle (by omega)
      let kt : Fin τ.length := ⟨t, by omega⟩
      have hcases := trace_nonfull_step_cases tr hτ z (k := t) (by omega)
      rcases hcases with hcr | hncr
      · have heq : (Finset.univ : Finset (Fin τ.length)).filter
            (fun k => t₁ ≤ k.1 ∧ k.1 < t + 1 ∧ isCrossingStep tr z k.1) =
            insert kt ((Finset.univ : Finset (Fin τ.length)).filter
              (fun k => t₁ ≤ k.1 ∧ k.1 < t ∧ isCrossingStep tr z k.1)) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, kt]
          constructor
          · rintro ⟨h1, h2', h3⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp h2' with hlt' | heq'
            · exact Or.inr ⟨h1, hlt', h3⟩
            · exact Or.inl (Fin.ext heq')
          · rintro (rfl | ⟨h1, h2', h3⟩)
            · exact ⟨hle, Nat.lt_succ_self t, hcr⟩
            · exact ⟨h1, Nat.lt_succ_of_lt h2', h3⟩
        have hnot : kt ∉ (Finset.univ : Finset (Fin τ.length)).filter
            (fun k => t₁ ≤ k.1 ∧ k.1 < t ∧ isCrossingStep tr z k.1) := by
          simp [kt]
        rw [heq, Finset.card_insert_of_notMem hnot, hprev]
        unfold isCrossingStep at hcr
        omega
      · have heq : (Finset.univ : Finset (Fin τ.length)).filter
            (fun k => t₁ ≤ k.1 ∧ k.1 < t + 1 ∧ isCrossingStep tr z k.1) =
            (Finset.univ : Finset (Fin τ.length)).filter
              (fun k => t₁ ≤ k.1 ∧ k.1 < t ∧ isCrossingStep tr z k.1) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨h1, h2', h3⟩
            refine ⟨h1, ?_, h3⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp h2' with hlt' | heq'
            · exact hlt'
            · exfalso; rw [heq'] at h3; unfold isCrossingStep at h3; omega
          · rintro ⟨h1, h2', h3⟩; exact ⟨h1, Nat.lt_succ_of_lt h2', h3⟩
        rw [heq, hprev, hncr]

/-- Discrete intermediate value theorem: if `nonfullCount` starts at `m` and ends at `0`,
then for every `c ≤ m` there exists a first time `t ≤ τ.length` where `nonfullCount = c`. -/
lemma trace_exists_first_nonfull {m bm : ℕ} {h2bm : 2 * bm < m} {ρ : ℝ} {τ : List ℝ}
    (tr : SchedTrace bm h2bm ρ τ) (hτ : ValidJobs τ) {z : ℝ} (hz : 0 < z)
    (hend : nonfullCount z (tr.states τ.length) = 0) (c : ℕ) (hc : c ≤ m) :
    ∃ t : ℕ, t ≤ τ.length ∧ nonfullCount z (tr.states t) = c ∧
      ∀ k < t, c < nonfullCount z (tr.states k) := by
  have hex : ∃ t : ℕ, t ≤ τ.length ∧ nonfullCount z (tr.states t) ≤ c :=
    ⟨τ.length, le_rfl, by omega⟩
  set t := Nat.find hex
  have ht_spec : t ≤ τ.length ∧ nonfullCount z (tr.states t) ≤ c := Nat.find_spec hex
  have ht_min : ∀ k < t, ¬ (k ≤ τ.length ∧ nonfullCount z (tr.states k) ≤ c) :=
    fun k hk => Nat.find_min hex hk
  refine ⟨t, ht_spec.1, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos t with ht0 | htpos
    · rw [ht0] at ht_spec ⊢
      have h0 : nonfullCount z (tr.states 0) = m := by rw [tr.init]; exact nonfullCount_zero_vec hz
      omega
    · obtain ⟨t', ht'⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      rw [ht'] at ht_spec ⊢
      have hprev : c < nonfullCount z (tr.states t') := by
        have h := ht_min t' (by omega)
        have hle' : t' ≤ τ.length := by omega
        push Not at h
        exact h hle'
      have hcases := trace_nonfull_step_cases tr hτ z (k := t') (by omega)
      rcases hcases with hcr | hncr
      · unfold isCrossingStep at hcr; omega
      · omega
  · intro k hk
    have h := ht_min k hk
    have hle' : k ≤ τ.length := by omega
    push Not at h
    exact h hle'

/-- Monotonicity of `nonfullMean` across multiple steps once `nonfullCount ≤ bm`. -/
lemma trace_nonfullMean_mono {m bm : ℕ} {h2bm : 2 * bm < m} {ρ : ℝ} {τ : List ℝ}
    (tr : SchedTrace bm h2bm ρ τ) (hτ : ValidJobs τ) (z : ℝ) {k₁ k₂ : ℕ}
    (h12 : k₁ ≤ k₂) (h2 : k₂ ≤ τ.length)
    (hbm_le : nonfullCount z (tr.states k₁) ≤ bm)
    (hpos : 1 ≤ nonfullCount z (tr.states k₂)) :
    nonfullMean z (tr.states k₁) ≤ nonfullMean z (tr.states k₂) := by
  induction k₂ with
  | zero =>
    have h0 : k₁ = 0 := by omega
    subst h0; exact le_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · have hle : k₁ ≤ k := by omega
      have hpos_k : 1 ≤ nonfullCount z (tr.states k) :=
        hpos.trans (trace_nonfull_anti tr hτ z (Nat.le_succ k) h2)
      have hbm_k : nonfullCount z (tr.states k) ≤ bm :=
        (trace_nonfull_anti tr hτ z hle (by omega)).trans hbm_le
      have hstep := nonfullMean_step_mono bm h2bm ρ z (tr.states k)
        (hτ _ (List.get_mem _ _)) (tr.caps k) hbm_k (by rw [← tr.step k (by omega)]; exact hpos)
      rw [← tr.step k (by omega)] at hstep
      exact (ih hle (by omega) hpos_k).trans hstep

/-- On any crossing step, the machine chosen by `schedChoice` increases from load `< z` to `≥ z`. -/
lemma crossing_job_ge_sub_load {m bm : ℕ} {h2bm : 2 * bm < m} {ρ : ℝ} {τ : List ℝ}
    (tr : SchedTrace bm h2bm ρ τ) (hτ : ValidJobs τ) (z : ℝ) {k : ℕ} (hk : k < τ.length)
    (hcr : isCrossingStep tr z k) :
    let idx := schedChoice bm h2bm ρ (tr.states k) (τ.get ⟨k, hk⟩) (tr.caps k)
    tr.states k idx < z ∧ z ≤ tr.states k idx + τ.get ⟨k, hk⟩ := by
  intro idx
  by_contra hnot
  have hp : 0 < τ.get ⟨k, hk⟩ := hτ _ (List.get_mem _ _)
  have h := (nonfullCount_update z (tr.states k) idx hp).2 hnot
  rw [← tr.step k hk] at h
  unfold isCrossingStep at hcr
  omega

/-- On a critical crossing with `nonfullCount ≤ bm`, rank `bm + 1` is already full so the
job MUST have been rejected at rank `bm + 1`, i.e., `a_{bm+1} + p > cap`. -/
lemma critical_crossing_rejected {m bm : ℕ} {h2bm : 2 * bm < m} {ρ : ℝ} {τ : List ℝ}
    (tr : SchedTrace bm h2bm ρ τ) (hτ : ValidJobs τ) (z : ℝ) {k : ℕ} (hk : k < τ.length)
    (hle : nonfullCount z (tr.states k) ≤ bm)
    (hcr : isCrossingStep tr z k)
    (hcrit : isCritical bm h2bm ρ (tr.states k)) :
    tr.caps k < sortedLoads (tr.states k) ⟨bm, by omega⟩ + τ.get ⟨k, hk⟩ := by
  by_contra hle_cap
  push Not at hle_cap
  have hlt := (crossing_job_ge_sub_load tr hτ z hk hcr).1
  have hidx : schedChoice bm h2bm ρ (tr.states k) (τ.get ⟨k, hk⟩) (tr.caps k) =
      Tuple.sort (tr.states k) ⟨bm, by omega⟩ := by
    simp only [schedChoice, hcrit, hle_cap, and_self, ↓reduceIte]
  rw [hidx] at hlt
  have hfull : z ≤ sortedLoads (tr.states k) ⟨bm, by omega⟩ := ge_of_nonfullCount_le z _ _ hle
  change sortedLoads (tr.states k) ⟨bm, by omega⟩ < z at hlt
  linarith

/-- Part (a) of Lemma 3.1: if every critical crossing with `r ≤ b` uses a large job,
and the prefix has `< m` large jobs, then at the last candidate state (`t_b` or before
the last noncritical crossing after `t_b`), the nonfull mean is at least `t = min(ρ z, z - 1/2)`. -/
theorem lem_start_nonfullMean_ge {m bm : ℕ} (hbm : 0 < bm) (h2bm : 2 * bm < m)
    {ρ : ℝ} (hρ : 0 < ρ) {τ : List ℝ} (tr : SchedTrace bm h2bm ρ τ)
    (hτ : ValidJobs τ) (hlarge_lt : largeCount τ < m)
    {z : ℝ} (hz : (1 : ℝ) / 2 < z) (hmin_end : z ≤ vecMinLoad (by omega) (tr.states τ.length))
    (hcrit_large : ∀ k : Fin τ.length,
      nonfullCount z (tr.states k.1) ≤ bm → isCrossingStep tr z k.1 →
      isCritical bm h2bm ρ (tr.states k.1) → (1 : ℝ) / 2 < τ.get k)
    (t_cand : ℕ) (ht_le : t_cand ≤ τ.length)
    (ht_bm : nonfullCount z (tr.states t_cand) ≤ bm)
    (ht_pos : 1 ≤ nonfullCount z (tr.states t_cand))
    (ht_last : ∀ k : Fin τ.length, t_cand ≤ k.1 → isCrossingStep tr z k.1 →
      isCritical bm h2bm ρ (tr.states k.1) ∨ k.1 = t_cand) :
    min (ρ * z) (z - 1 / 2) ≤ nonfullMean z (tr.states t_cand) := by
  set t := min (ρ * z) (z - 1 / 2)
  have ht_le_ρz : t ≤ ρ * z := min_le_left _ _
  have ht_le_z2 : t ≤ z - 1 / 2 := min_le_right _ _
  have hz_pos : 0 < z := by linarith
  have hend : nonfullCount z (tr.states τ.length) = 0 :=
    nonfullCount_eq_zero_of_min_ge (by omega) hmin_end
  by_contra hlt_mean
  push Not at hlt_mean
  -- Find first times t_{2b} and t_b where nonfullCount = 2*bm and bm
  obtain ⟨t2b, ht2b_le, ht2b_eq, ht2b_first⟩ :=
    trace_exists_first_nonfull tr hτ hz_pos hend (2 * bm) (by omega)
  obtain ⟨tb, htb_le, htb_eq, htb_first⟩ :=
    trace_exists_first_nonfull tr hτ hz_pos hend bm (by omega)
  have ht2b_le_tb : t2b ≤ tb := by
    by_contra hgt; push Not at hgt
    have := ht2b_first tb hgt; omega
  have htb_le_tcand : tb ≤ t_cand := by
    by_contra hgt; push Not at hgt
    have := htb_first t_cand hgt; omega
  -- At tb, nonfullMean = bottomMean < t
  have hmean_tb : bottomMean bm (by omega) (tr.states tb) < t := by
    rw [← nonfullMean_eq_bottomMean bm (by omega) z (tr.states tb) htb_eq]
    exact lt_of_le_of_lt (trace_nonfullMean_mono tr hτ z htb_le_tcand ht_le (by omega) ht_pos) hlt_mean
  -- Bottom mean is nondecreasing so bottomMean < t for all k ≤ tb
  have hmu_lt : ∀ k ≤ tb, bottomMean bm (by omega) (tr.states k) < t := by
    intro k hk
    have hle_mu : bottomMean bm (by omega) (tr.states k) ≤ bottomMean bm (by omega) (tr.states tb) := by
      unfold bottomMean
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg bm)
      exact Finset.sum_le_sum (fun i _ => sortedLoads_mono_of_le (trace_mono tr hτ hk htb_le) _)
    exact lt_of_le_of_lt hle_mu hmean_tb
  -- Between t2b and tb, every state is noncritical!
  have hnc_mid : ∀ k, t2b ≤ k → k < tb → ¬ isCritical bm h2bm ρ (tr.states k) := by
    intro k h1 h2
    unfold isCritical
    push Not
    have hnf_le : nonfullCount z (tr.states k) ≤ 2 * bm := by
      have := trace_nonfull_anti tr hτ z h1 (by omega); omega
    have ha2 : z ≤ sortedLoads (tr.states k) ⟨2 * bm, h2bm⟩ := ge_of_nonfullCount_le z _ _ hnf_le
    have hmu := hmu_lt k (le_of_lt h2)
    have hρz : ρ * z ≤ ρ * sortedLoads (tr.states k) ⟨2 * bm, h2bm⟩ :=
      mul_le_mul_of_nonneg_left ha2 (le_of_lt hρ)
    linarith
  -- Prove rank bm+1 at t2b has load < t (otherwise the bm rank-1 crossings in [t2b, tb) clear all < t machines!)
  have hs_bm_lt : sortedLoads (tr.states t2b) ⟨bm, by omega⟩ < t := by
    by_contra hge_t
    push Not at hge_t
    -- Count of machines with load < t at time k
    let lowCnt : ℕ → ℕ := fun k => (Finset.univ.filter (fun j : Fin m => tr.states k j < t)).card
    have hlow_t2b : lowCnt t2b ≤ bm := by
      dsimp only [lowCnt]
      by_contra hgt_bm
      push Not at hgt_bm
      have hcard_le : bm + 1 ≤ (Finset.univ.filter (fun j : Fin m => tr.states t2b j < t)).card := by omega
      have hsub : Finset.univ.filter (fun j : Fin m => tr.states t2b j < t) ⊆
          Finset.univ.filter (fun j : Fin m => tr.states t2b j ≤ t) :=
        fun j hj => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact le_of_lt hj
      -- Even better: nonfullCount t (states t2b) > bm -> sortedLoads ⟨bm⟩ < t!
      have hlt := (sortedLoads_lt_iff_lt_nonfullCount t (tr.states t2b) ⟨bm, by omega⟩).mpr (by unfold nonfullCount; omega)
      linarith
    -- On every step in [t2b, tb), lowCnt decreases by at least 1 on crossings (if > 0) and never increases
    have hlow_drop : ∀ k, t2b ≤ k → k ≤ tb →
        lowCnt k + ((Finset.univ : Finset (Fin τ.length)).filter
          (fun r => t2b ≤ r.1 ∧ r.1 < k ∧ isCrossingStep tr z r.1)).card ≤ bm ∨ lowCnt k = 0 := by
      intro k hk1 hk2
      induction k with
      | zero =>
        have h0 : t2b = 0 := by omega
        subst h0; left; simp [hlow_t2b]
      | succ k ih =>
        rcases eq_or_lt_of_le hk1 with rfl | hlt
        · left
          have hemp : (Finset.univ : Finset (Fin τ.length)).filter
              (fun r => k + 1 ≤ r.1 ∧ r.1 < k + 1 ∧ isCrossingStep tr z r.1) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro r _; omega
          rw [hemp, Finset.card_empty, add_zero]
          exact hlow_t2b
        · have hprev := ih (by omega) (by omega)
          have hlow_anti : lowCnt (k + 1) ≤ lowCnt k :=
            nonfullCount_anti t (trace_mono tr hτ (Nat.le_succ k) (by omega))
          rcases hprev with hsum | hzero
          · by_cases hcr : isCrossingStep tr z k
            · by_cases hl0 : lowCnt k = 0
              · right; omega
              · -- Crossing at noncritical state k -> uses rank 1 (minimum load < t) -> raises to ≥ z > t -> lowCnt drops by 1!
                have hnc := hnc_mid k (by omega) (by omega)
                have hk_lt : k < τ.length := by omega
                have hidx : schedChoice bm h2bm ρ (tr.states k) (τ.get ⟨k, hk_lt⟩) (tr.caps k) =
                    Tuple.sort (tr.states k) ⟨0, by omega⟩ := by
                  have hcond : ¬ (isCritical bm h2bm ρ (tr.states k) ∧
                      sortedLoads (tr.states k) ⟨bm, by omega⟩ + τ.get ⟨k, hk_lt⟩ ≤ tr.caps k) :=
                    fun h => hnc h.1
                  simp only [schedChoice, hcond, ↓reduceIte]
                have hmin_lt_t : tr.states k (Tuple.sort (tr.states k) ⟨0, by omega⟩) < t := by
                  have hpos_low : 0 < nonfullCount t (tr.states k) := by
                    dsimp only [lowCnt] at hl0; unfold nonfullCount; omega
                  exact (sortedLoads_lt_iff_lt_nonfullCount t (tr.states k) ⟨0, by omega⟩).mpr hpos_low
                have hcross_ge := (crossing_job_ge_sub_load tr hτ z hk_lt hcr).2
                rw [hidx] at hcross_ge
                have hnew_ge_t : t ≤ tr.states k (Tuple.sort (tr.states k) ⟨0, by omega⟩) + τ.get ⟨k, hk_lt⟩ := by
                  linarith
                have hupd_t := (nonfullCount_update t (tr.states k) (Tuple.sort (tr.states k) ⟨0, by omega⟩)
                  (hτ _ (List.get_mem _ _))).1 ⟨hmin_lt_t, hnew_ge_t⟩
                have hdrop : lowCnt (k + 1) + 1 = lowCnt k := by
                  dsimp only [lowCnt]
                  have hst := tr.step k hk_lt
                  rw [hidx] at hst
                  rw [hst]; exact hupd_t
                -- The crossing set increases by 1
                have hcard_inc : ((Finset.univ : Finset (Fin τ.length)).filter
                    (fun r => t2b ≤ r.1 ∧ r.1 < k + 1 ∧ isCrossingStep tr z r.1)).card ≤
                    ((Finset.univ : Finset (Fin τ.length)).filter
                      (fun r => t2b ≤ r.1 ∧ r.1 < k ∧ isCrossingStep tr z r.1)).card + 1 := by
                  let rk : Fin τ.length := ⟨k, hk_lt⟩
                  have hsub : (Finset.univ : Finset (Fin τ.length)).filter
                      (fun r => t2b ≤ r.1 ∧ r.1 < k + 1 ∧ isCrossingStep tr z r.1) ⊆
                      insert rk ((Finset.univ : Finset (Fin τ.length)).filter
                        (fun r => t2b ≤ r.1 ∧ r.1 < k ∧ isCrossingStep tr z r.1)) := by
                    intro r hr
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, rk] at hr ⊢
                    rcases Nat.lt_succ_iff_lt_or_eq.mp hr.2.1 with h1 | h2
                    · exact Or.inr ⟨hr.1, h1, hr.2.2⟩
                    · exact Or.inl (Fin.ext h2)
                  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
                left; omega
            · -- Not a crossing: crossing set card unchanged
              have hcard_eq : ((Finset.univ : Finset (Fin τ.length)).filter
                  (fun r => t2b ≤ r.1 ∧ r.1 < k + 1 ∧ isCrossingStep tr z r.1)) =
                  ((Finset.univ : Finset (Fin τ.length)).filter
                    (fun r => t2b ≤ r.1 ∧ r.1 < k ∧ isCrossingStep tr z r.1)) := by
                ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨h1, h2, h3⟩
                  refine ⟨h1, ?_, h3⟩
                  rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with hlt' | heq'
                  · exact hlt'
                  · exfalso; rw [heq'] at h3; exact hcr h3
                · rintro ⟨h1, h2, h3⟩; exact ⟨h1, Nat.lt_succ_of_lt h2, h3⟩
              left; rw [hcard_eq]; omega
          · right; omega
    have hlow_tb : lowCnt tb = 0 := by
      have hcr_card := trace_crossings_card tr hτ z ht2b_le_tb htb_le
      rw [ht2b_eq, htb_eq] at hcr_card
      rcases hlow_drop tb ht2b_le_tb le_rfl with hsum | hzero
      · omega
      · exact hzero
    -- Since lowCnt tb = 0, every machine at tb has load ≥ t, so bottomMean ≥ t, contradicting hmean_tb!
    have hall_ge : ∀ j : Fin m, t ≤ tr.states tb j := by
      intro j
      by_contra hlt
      push Not at hlt
      have hmem : j ∈ Finset.univ.filter (fun j : Fin m => tr.states tb j < t) := by simp [hlt]
      have hpos_card := Finset.card_pos.mpr ⟨j, hmem⟩
      dsimp only [lowCnt] at hlow_tb
      omega
    have hbm_ge : t ≤ bottomMean bm (by omega) (tr.states tb) := by
      unfold bottomMean
      rw [le_div_iff₀ (Nat.cast_pos.mpr hbm)]
      calc t * (bm : ℝ) = ∑ _i : Fin bm, t := by simp [mul_comm]
        _ ≤ ∑ i : Fin bm, sortedLoads (tr.states tb) ⟨i.1, by omega⟩ :=
            Finset.sum_le_sum (fun i _ => hall_ge _)
    linarith
  -- Now EVERY crossing in [0, τ.length) uses a large job (> 1/2)!
  have hall_cross_large : ∀ k : Fin τ.length, isCrossingStep tr z k.1 → (1 : ℝ) / 2 < τ.get k := by
    intro k hcr
    have hload := crossing_job_ge_sub_load tr hτ z k.2 hcr
    change tr.states k.1 (schedChoice bm h2bm ρ (tr.states k.1) (τ.get k) (tr.caps k.1)) < z ∧
      z ≤ tr.states k.1 (schedChoice bm h2bm ρ (tr.states k.1) (τ.get k) (tr.caps k.1)) + τ.get k at hload
    by_cases h1 : k.1 < t2b
    · -- Before t2b: placed on rank 1 or rank bm+1, both ≤ sortedLoads (states t2b) bm < t
      have hidx_le : tr.states k.1 (schedChoice bm h2bm ρ (tr.states k.1) (τ.get k) (tr.caps k.1)) ≤
          sortedLoads (tr.states t2b) ⟨bm, by omega⟩ := by
        have hstep_le : tr.states k.1 (schedChoice bm h2bm ρ (tr.states k.1) (τ.get k) (tr.caps k.1)) ≤
            sortedLoads (tr.states k.1) ⟨bm, by omega⟩ := by
          unfold schedChoice
          split_ifs
          · exact le_rfl
          · exact sortedLoads_monotone (tr.states k.1) (Nat.zero_le _)
        exact hstep_le.trans (sortedLoads_mono_of_le (trace_mono tr hτ (le_of_lt h1) ht2b_le) _)
      linarith
    · push Not at h1
      by_cases h2 : k.1 < tb
      · -- Between t2b and tb: noncritical, so placed on rank 1 ≤ bottomMean < t
        have hnc := hnc_mid k.1 h1 h2
        have hidx : schedChoice bm h2bm ρ (tr.states k.1) (τ.get k) (tr.caps k.1) =
            Tuple.sort (tr.states k.1) ⟨0, by omega⟩ := by
          have hcond : ¬ (isCritical bm h2bm ρ (tr.states k.1) ∧
              sortedLoads (tr.states k.1) ⟨bm, by omega⟩ + τ.get k ≤ tr.caps k.1) :=
            fun h => hnc h.1
          simp only [schedChoice, hcond, ↓reduceIte]
        have hmin_le_mu : sortedLoads (tr.states k.1) ⟨0, by omega⟩ ≤
            bottomMean bm (by omega) (tr.states k.1) := by
          unfold bottomMean
          rw [le_div_iff₀ (Nat.cast_pos.mpr hbm)]
          calc sortedLoads (tr.states k.1) ⟨0, by omega⟩ * (bm : ℝ)
              = ∑ _i : Fin bm, sortedLoads (tr.states k.1) ⟨0, by omega⟩ := by simp [mul_comm]
            _ ≤ ∑ i : Fin bm, sortedLoads (tr.states k.1) ⟨i.1, by omega⟩ :=
                Finset.sum_le_sum (fun i _ => sortedLoads_monotone _ (Nat.zero_le _))
        have hmu := hmu_lt k.1 (le_of_lt h2)
        rw [hidx] at hload
        change sortedLoads (tr.states k.1) ⟨0, by omega⟩ < z ∧
          z ≤ sortedLoads (tr.states k.1) ⟨0, by omega⟩ + τ.get k at hload
        linarith
      · push Not at h2
        have hnf_le : nonfullCount z (tr.states k.1) ≤ bm := by
          have := trace_nonfull_anti tr hτ z h2 (le_of_lt k.2); omega
        by_cases hcrit : isCritical bm h2bm ρ (tr.states k.1)
        · exact hcrit_large k hnf_le hcr hcrit
        · -- Noncritical crossing at k ≥ tb: must have k ≤ t_cand!
          have hk_le_tc : k.1 ≤ t_cand := by
            by_contra hgt; push Not at hgt
            rcases ht_last k (le_of_lt hgt) hcr with hc | heq
            · exact hcrit hc
            · omega
          have hmean_k : nonfullMean z (tr.states k.1) < t := by
            have hpos_k : 1 ≤ nonfullCount z (tr.states k.1) :=
              ht_pos.trans (trace_nonfull_anti tr hτ z hk_le_tc ht_le)
            exact lt_of_le_of_lt (trace_nonfullMean_mono tr hτ z hk_le_tc ht_le hnf_le ht_pos) hlt_mean
          have hidx : schedChoice bm h2bm ρ (tr.states k.1) (τ.get k) (tr.caps k.1) =
              Tuple.sort (tr.states k.1) ⟨0, by omega⟩ := by
            have hcond : ¬ (isCritical bm h2bm ρ (tr.states k.1) ∧
                sortedLoads (tr.states k.1) ⟨bm, by omega⟩ + τ.get k ≤ tr.caps k.1) :=
              fun h => hcrit h.1
            simp only [schedChoice, hcond, ↓reduceIte]
          have hmin_le_nm : sortedLoads (tr.states k.1) ⟨0, by omega⟩ ≤ nonfullMean z (tr.states k.1) := by
            have hpos_k : 1 ≤ nonfullCount z (tr.states k.1) :=
              ht_pos.trans (trace_nonfull_anti tr hτ z hk_le_tc ht_le)
            unfold nonfullMean
            rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega)), nonfullSum_eq_sorted_sum]
            calc sortedLoads (tr.states k.1) ⟨0, by omega⟩ * (nonfullCount z (tr.states k.1) : ℝ)
                = ∑ _i : Fin (nonfullCount z (tr.states k.1)),
                    sortedLoads (tr.states k.1) ⟨0, by omega⟩ := by simp [mul_comm]
              _ ≤ ∑ i : Fin (nonfullCount z (tr.states k.1)),
                    sortedLoads (tr.states k.1) ⟨i.1, lt_of_lt_of_le i.2 (nonfullCount_le z _)⟩ :=
                  Finset.sum_le_sum (fun i _ => sortedLoads_monotone _ (Nat.zero_le _))
          rw [hidx] at hload
          change sortedLoads (tr.states k.1) ⟨0, by omega⟩ < z ∧
            z ≤ sortedLoads (tr.states k.1) ⟨0, by omega⟩ + τ.get k at hload
          linarith
  -- Total crossings = m, all large -> largeCount τ ≥ m, contradiction!
  have hcr_total := trace_crossings_card tr hτ z (Nat.zero_le τ.length) le_rfl
  rw [tr.init, nonfullCount_zero_vec hz_pos, hend, Nat.sub_zero] at hcr_total
  have hsub : (Finset.univ : Finset (Fin τ.length)).filter
      (fun k => 0 ≤ k.1 ∧ k.1 < τ.length ∧ isCrossingStep tr z k.1) ⊆
      Finset.univ.filter (fun k : Fin τ.length => (1 : ℝ) / 2 < τ.get k) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hall_cross_large k hk.2.2
  have hle_large := Finset.card_le_card hsub
  rw [hcr_total] at hle_large
  unfold largeCount at hlarge_lt
  omega

/-- Unified Lemma 3.1 (`lem:start`): constructs the starting state `t_start` with remaining
nonfull count `s_m ≤ ⌊R m⌋` such that all crossings after `t_start` are critical,
`F_s ≥ S`, `F_s ≥ S + g (R - s - 1/m)` for any `0 < g ≤ γ`, and either there is no delay
(`s_m = ⌊R m⌋`) or step `t_start - 1` is a noncritical crossing with `nonfullMean ≥ t`. -/
theorem lem_start_unified {m bm : ℕ} (hbm : 0 < bm) (h2bm : 2 * bm < m)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {τ : List ℝ} (tr : SchedTrace bm h2bm ρ τ)
    (hτ : ValidJobs τ) {z t : ℝ} (hz : 0 < z) (_ht0 : 0 < t) (htz : t < z)
    (hmin_end : z ≤ vecMinLoad (by omega) (tr.states τ.length))
    (h_hyp :
      (largeCount τ < m ∧ (1 : ℝ) / 2 < z ∧ t = min (ρ * z) (z - 1 / 2) ∧
        ∀ k : Fin τ.length, nonfullCount z (tr.states k.1) ≤ bm → isCrossingStep tr z k.1 →
          isCritical bm h2bm ρ (tr.states k.1) → (1 : ℝ) / 2 < τ.get k)
      ∨
      (∀ tb ≤ τ.length, nonfullCount z (tr.states tb) = bm → t ≤ bottomMean bm (by omega) (tr.states tb))) :
    let b : ℝ := (bm : ℝ) / (m : ℝ)
    let R : ℝ := min b (b * (1 - ρ) * z / (z - t))
    let S : ℝ := z - (z - t) * R
    let γ : ℝ := (z - t) * (1 + (1 - 2 * b) / (b * ρ))
    ∃ (t_start : ℕ) (_ht_le : t_start ≤ τ.length)
      (hsm_le : nonfullCount z (tr.states t_start) ≤ Nat.floor (R * (m : ℝ))),
      let s_m := nonfullCount z (tr.states t_start)
      (∀ k : Fin τ.length, t_start ≤ k.1 → isCrossingStep tr z k.1 →
        isCritical bm h2bm ρ (tr.states k.1)) ∧
      S ≤ potF bm z s_m (by
        have hRm : Nat.floor (R * (m : ℝ)) ≤ bm := by
          have hRb : R ≤ b := min_le_left _ _
          have h1 : R * (m : ℝ) ≤ (bm : ℝ) := by
            have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
            have : b * (m : ℝ) = (bm : ℝ) := by dsimp only [b]; field_simp [ne_of_gt hm_pos]
            nlinarith
          exact Nat.floor_le_of_le (by exact_mod_cast h1)
        omega) (tr.states t_start) ∧
      (∀ g : ℝ, 0 < g → g ≤ γ →
        S + g * (R - (s_m : ℝ) / (m : ℝ) - 1 / (m : ℝ)) ≤
          potF bm z s_m (by
            have hRm : Nat.floor (R * (m : ℝ)) ≤ bm := by
              have hRb : R ≤ b := min_le_left _ _
              have h1 : R * (m : ℝ) ≤ (bm : ℝ) := by
                have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
                have : b * (m : ℝ) = (bm : ℝ) := by dsimp only [b]; field_simp [ne_of_gt hm_pos]
                nlinarith
              exact Nat.floor_le_of_le (by exact_mod_cast h1)
            omega) (tr.states t_start)) ∧
      ((s_m = Nat.floor (R * (m : ℝ)) ∧
          ∀ J : ℕ, (hJ : bm + J ≤ m) →
            z - ((s_m : ℝ) / (m : ℝ)) * (z - t) ≤ potF bm z J hJ (tr.states t_start))
       ∨
       (∃ k_last : Fin τ.length, t_start = k_last.1 + 1 ∧
          isCrossingStep tr z k_last.1 ∧
          ¬ isCritical bm h2bm ρ (tr.states k_last.1) ∧
          nonfullCount z (tr.states k_last.1) = s_m + 1 ∧
          nonfullCount z (tr.states k_last.1) ≤ Nat.floor (R * (m : ℝ)) ∧
          (nonfullCount z (tr.states k_last.1) : ℝ) * t ≤ nonfullSum z (tr.states k_last.1))) := by
  intro b R S γ
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hbm_pos : (0 : ℝ) < bm := Nat.cast_pos.mpr hbm
  have hb_pos : 0 < b := div_pos hbm_pos hm_pos
  have hR_nn : 0 ≤ R := by
    dsimp only [R]
    exact le_min (le_of_lt hb_pos) (div_nonneg (mul_nonneg (mul_nonneg (le_of_lt hb_pos) (by linarith)) (le_of_lt hz)) (by linarith))
  have hR_le_b : R ≤ b := min_le_left _ _
  have hR_le_frac : R ≤ b * (1 - ρ) * z / (z - t) := min_le_right _ _
  have hRm_le_bm : Nat.floor (R * (m : ℝ)) ≤ bm := by
    have h1 : R * (m : ℝ) ≤ (bm : ℝ) := by
      have : b * (m : ℝ) = (bm : ℝ) := by dsimp only [b]; field_simp [ne_of_gt hm_pos]
      nlinarith
    exact Nat.floor_le_of_le h1
  have hend : nonfullCount z (tr.states τ.length) = 0 :=
    nonfullCount_eq_zero_of_min_ge (by omega) hmin_end
  obtain ⟨tR, htR_le, htR_eq, _⟩ :=
    trace_exists_first_nonfull tr hτ hz hend (Nat.floor (R * (m : ℝ))) (by omega)
  obtain ⟨tb, htb_le, htb_eq, htb_first⟩ :=
    trace_exists_first_nonfull tr hτ hz hend bm (by omega)
  have htb_le_tR : tb ≤ tR := by
    by_contra hgt; push Not at hgt
    have := htb_first tR hgt; omega
  -- Consider noncritical crossings at or after tR
  let NC := (Finset.univ : Finset (Fin τ.length)).filter
    (fun k => tR ≤ k.1 ∧ isCrossingStep tr z k.1 ∧ ¬ isCritical bm h2bm ρ (tr.states k.1))
  by_cases hNC : NC.Nonempty
  · -- Delayed case: pick the LAST noncritical crossing k_last ∈ NC
    let k_last := NC.max' hNC
    have hk_mem : k_last ∈ NC := Finset.max'_mem NC hNC
    simp only [NC, Finset.mem_filter, Finset.mem_univ, true_and] at hk_mem
    obtain ⟨htR_le_k, hcr_k, hnc_k⟩ := hk_mem
    let t_start := k_last.1 + 1
    have ht_start_le : t_start ≤ τ.length := k_last.2
    have hnf_k_le : nonfullCount z (tr.states k_last.1) ≤ Nat.floor (R * (m : ℝ)) := by
      have := trace_nonfull_anti tr hτ z htR_le_k (le_of_lt k_last.2); omega
    have hnf_k_pos : 1 ≤ nonfullCount z (tr.states k_last.1) := by
      unfold isCrossingStep at hcr_k; omega
    have hnf_s_eq : nonfullCount z (tr.states t_start) + 1 = nonfullCount z (tr.states k_last.1) := hcr_k
    have hnf_s_le : nonfullCount z (tr.states t_start) ≤ Nat.floor (R * (m : ℝ)) := by omega
    have hall_crit : ∀ k : Fin τ.length, t_start ≤ k.1 → isCrossingStep tr z k.1 →
        isCritical bm h2bm ρ (tr.states k.1) := by
      intro k hk hcr
      by_contra hnc
      have hmem : k ∈ NC := by
        simp only [NC, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by omega, hcr, hnc⟩
      have hle_max : k ≤ k_last := Finset.le_max' NC k hmem
      have : k.1 ≤ k_last.1 := hle_max
      omega
    -- Show nonfullMean at k_last is ≥ t
    have hmean_k : t ≤ nonfullMean z (tr.states k_last.1) := by
      rcases h_hyp with ⟨hlarge_lt, hz2, ht_eq, hcrit_large⟩ | h_b
      · rw [ht_eq]
        refine lem_start_nonfullMean_ge hbm h2bm hρ0 tr hτ hlarge_lt hz2 hmin_end hcrit_large
          k_last.1 (le_of_lt k_last.2) (by omega) hnf_k_pos ?_
        intro k hk hcr
        rcases eq_or_lt_of_le hk with heq | hlt
        · exact Or.inr heq.symm
        · exact Or.inl (hall_crit k (by omega) hcr)
      · have htb_mean : t ≤ nonfullMean z (tr.states tb) := by
          rw [nonfullMean_eq_bottomMean bm (by omega) z _ htb_eq]
          exact h_b tb htb_le htb_eq
        exact htb_mean.trans (trace_nonfullMean_mono tr hτ z (by omega) (le_of_lt k_last.2) (by omega) hnf_k_pos)
    have hsum_k : (nonfullCount z (tr.states k_last.1) : ℝ) * t ≤ nonfullSum z (tr.states k_last.1) := by
      unfold nonfullMean at hmean_k
      rwa [le_div_iff₀ (Nat.cast_pos.mpr (by omega)), mul_comm] at hmean_k
    -- Apply potF_noncrit at k_last with J = nonfullCount(k_last) = s_m + 1
    set r'm := nonfullCount z (tr.states k_last.1)
    set sm := nonfullCount z (tr.states t_start)
    have hr'm_eq : r'm = sm + 1 := hnf_s_eq.symm
    have hr'_le_R : (r'm : ℝ) / (m : ℝ) ≤ R := by
      rw [div_le_iff₀ hm_pos]
      exact (Nat.cast_le.mpr hnf_k_le).trans (Nat.floor_le (mul_nonneg hR_nn (le_of_lt hm_pos)))
    have hpot_before := potF_noncrit (by omega) bm hbm h2bm hρ0 z t r'm (by omega)
      (tr.states k_last.1) (by omega) hsum_k hnc_k
    -- Simplify min(1 - 2b, 1 - b - r') = 1 - 2b since r' ≤ R ≤ b
    have hmin_2b : min (1 - 2 * b) (1 - b - (r'm : ℝ) / (m : ℝ)) = 1 - 2 * b := by
      apply min_eq_left
      have : (r'm : ℝ) / (m : ℝ) ≤ b := hr'_le_R.trans hR_le_b
      linarith
    rw [hmin_2b] at hpot_before
    -- Lower bound the max term by `(R - r') * (z - t) / (b * ρ)`
    have h12b_pos : 0 < 1 - 2 * b := by
      dsimp only [b]
      have h2bm_r : (2 * bm : ℝ) < (m : ℝ) := by exact_mod_cast h2bm
      rw [sub_pos, mul_div_assoc', div_lt_iff₀ hm_pos]; linarith
    have hex_ge : (R - (r'm : ℝ) / (m : ℝ)) * (z - t) / (b * ρ) ≤
        max 0 ((z - (r'm : ℝ) / (m : ℝ) * (z - t) / b) / ρ - z) := by
      refine le_trans ?_ (le_max_right _ _)
      have hRb_ineq : R * (z - t) ≤ b * (1 - ρ) * z := (le_div_iff₀ (by linarith)).mp hR_le_frac
      have hbp_pos : 0 < b * ρ := mul_pos hb_pos hρ0
      rw [div_le_iff₀ hbp_pos]
      have hrhs : ((z - (r'm : ℝ) / (m : ℝ) * (z - t) / b) / ρ - z) * (b * ρ) =
          b * (1 - ρ) * z - (r'm : ℝ) / (m : ℝ) * (z - t) := by
        field_simp [ne_of_gt hb_pos, ne_of_gt hρ0]; ring
      rw [hrhs]
      linarith
    have hpot_before_γ : S + γ * (R - (r'm : ℝ) / (m : ℝ)) ≤ potF bm z r'm (by omega) (tr.states k_last.1) := by
      have h1 : S + γ * (R - (r'm : ℝ) / (m : ℝ)) =
          z - (r'm : ℝ) / (m : ℝ) * (z - t) +
          (1 - 2 * b) * ((R - (r'm : ℝ) / (m : ℝ)) * (z - t) / (b * ρ)) := by
        dsimp only [S, γ]; ring
      rw [h1]
      exact (by nlinarith : z - (r'm : ℝ) / (m : ℝ) * (z - t) +
          (1 - 2 * b) * ((R - (r'm : ℝ) / (m : ℝ)) * (z - t) / (b * ρ)) ≤
          z - (r'm : ℝ) / (m : ℝ) * (z - t) +
          (1 - 2 * b) * max 0 ((z - (r'm : ℝ) / (m : ℝ) * (z - t) / b) / ρ - z)).trans hpot_before
    -- Step from k_last to t_start = k_last + 1 via potF_step!
    have hpot_after : potF bm z r'm (by omega) (tr.states k_last.1) ≤
        potF bm z sm (by omega) (tr.states t_start) := by
      have hstep := potF_step (by omega) bm z sm (by omega) (tr.states k_last.1)
        (schedChoice bm h2bm ρ (tr.states k_last.1) (τ.get k_last) (tr.caps k_last.1)) (τ.get k_last)
      rw [← tr.step k_last.1 k_last.2] at hstep
      have hfull_bm : z ≤ sortedLoads (tr.states k_last.1) ⟨bm, by omega⟩ :=
        ge_of_nonfullCount_le z _ _ (by dsimp; omega)
      have hp_pos : 0 < τ.get k_last := hτ _ (List.get_mem _ _)
      have hinc_nn : 0 ≤ (τ.get k_last + sortedLoads (tr.states k_last.1) ⟨bm, by omega⟩ - z) / (m : ℝ) :=
        div_nonneg (by linarith) (le_of_lt hm_pos)
      have hEq : potF bm z r'm (by omega) (tr.states k_last.1) =
          potF bm z (sm + 1) (by omega) (tr.states k_last.1) := by
        congr 1
      rw [hEq]
      linarith
    have hγ_pos : 0 < γ := by
      dsimp only [γ]
      exact mul_pos (by linarith) (by positivity)
    refine ⟨t_start, ht_start_le, hnf_s_le, hall_crit, ?_, ?_, Or.inr ⟨k_last, rfl, hcr_k, hnc_k, hnf_s_eq.symm, hnf_k_le, hsum_k⟩⟩
    · have hnn : 0 ≤ γ * (R - (r'm : ℝ) / (m : ℝ)) := mul_nonneg (le_of_lt hγ_pos) (by linarith)
      linarith
    · intro g hg0 hgγ
      have hr'_eq : (r'm : ℝ) / (m : ℝ) = (sm : ℝ) / (m : ℝ) + 1 / (m : ℝ) := by
        rw [hr'm_eq]; push_cast; ring
      have h1 : g * (R - (sm : ℝ) / (m : ℝ) - 1 / (m : ℝ)) ≤ γ * (R - (r'm : ℝ) / (m : ℝ)) := by
        rw [hr'_eq]
        have hdiff_nn : 0 ≤ R - ((sm : ℝ) / (m : ℝ) + 1 / (m : ℝ)) := by linarith
        nlinarith
      linarith
  · -- No delay case: start at t_start = tR!
    have hNC_empty : NC = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNC
    have hall_crit : ∀ k : Fin τ.length, tR ≤ k.1 → isCrossingStep tr z k.1 →
        isCritical bm h2bm ρ (tr.states k.1) := by
      intro k hk hcr
      by_contra hnc
      have hmem : k ∈ NC := by
        simp only [NC, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hk, hcr, hnc⟩
      rw [hNC_empty] at hmem; exact Finset.notMem_empty k hmem
    -- Show nonfullSum at tR is ≥ (nonfullCount tR) * t
    have hsum_tR : (nonfullCount z (tr.states tR) : ℝ) * t ≤ nonfullSum z (tr.states tR) := by
      by_cases h0 : nonfullCount z (tr.states tR) = 0
      · unfold nonfullSum
        have hemp : Finset.univ.filter (fun j : Fin m => tr.states tR j < z) = ∅ :=
          Finset.card_eq_zero.mp h0
        rw [h0, hemp]; simp
      · have hpos_tR : 1 ≤ nonfullCount z (tr.states tR) := by omega
        have hmean_tR : t ≤ nonfullMean z (tr.states tR) := by
          rcases h_hyp with ⟨hlarge_lt, hz2, ht_eq, hcrit_large⟩ | h_b
          · -- Check if there are any noncritical crossings between tb and tR!
            let NCpre := (Finset.univ : Finset (Fin τ.length)).filter
              (fun k => tb ≤ k.1 ∧ k.1 < tR ∧ isCrossingStep tr z k.1 ∧ ¬ isCritical bm h2bm ρ (tr.states k.1))
            by_cases hpre : NCpre.Nonempty
            · let k_pre := NCpre.max' hpre
              have hkp_mem : k_pre ∈ NCpre := Finset.max'_mem NCpre hpre
              simp only [NCpre, Finset.mem_filter, Finset.mem_univ, true_and] at hkp_mem
              have hkp_pos : 1 ≤ nonfullCount z (tr.states k_pre.1) := by
                unfold isCrossingStep at hkp_mem; omega
              have hmean_kp : t ≤ nonfullMean z (tr.states k_pre.1) := by
                rw [ht_eq]
                refine lem_start_nonfullMean_ge hbm h2bm hρ0 tr hτ hlarge_lt hz2 hmin_end hcrit_large
                  k_pre.1 (le_of_lt k_pre.2) (by
                    have := trace_nonfull_anti tr hτ z hkp_mem.1 (le_of_lt k_pre.2); omega) hkp_pos ?_
                intro k hk hcr
                rcases eq_or_lt_of_le hk with heq | hlt
                · exact Or.inr heq.symm
                · by_cases hlt_tR : k.1 < tR
                  · left; by_contra hnc
                    have hm' : k ∈ NCpre := by
                      simp only [NCpre, Finset.mem_filter, Finset.mem_univ, true_and]
                      exact ⟨by omega, hlt_tR, hcr, hnc⟩
                    have := Finset.le_max' NCpre k hm'
                    have : k.1 ≤ k_pre.1 := this
                    omega
                  · exact Or.inl (hall_crit k (by omega) hcr)
              exact hmean_kp.trans (trace_nonfullMean_mono tr hτ z (le_of_lt hkp_mem.2.1) htR_le
                (by have := trace_nonfull_anti tr hτ z hkp_mem.1 (le_of_lt k_pre.2); omega) hpos_tR)
            · -- No noncritical crossings after tb at all -> apply at tb!
              have hpre_empty : NCpre = ∅ := Finset.not_nonempty_iff_eq_empty.mp hpre
              have hmean_tb : t ≤ nonfullMean z (tr.states tb) := by
                rw [ht_eq]
                refine lem_start_nonfullMean_ge hbm h2bm hρ0 tr hτ hlarge_lt hz2 hmin_end hcrit_large
                  tb htb_le (by omega) (by omega) ?_
                intro k hk hcr
                by_cases hlt_tR : k.1 < tR
                · left; by_contra hnc
                  have hm' : k ∈ NCpre := by
                    simp only [NCpre, Finset.mem_filter, Finset.mem_univ, true_and]
                    exact ⟨hk, hlt_tR, hcr, hnc⟩
                  rw [hpre_empty] at hm'; exact Finset.notMem_empty k hm'
                · exact Or.inl (hall_crit k (by omega) hcr)
              exact hmean_tb.trans (trace_nonfullMean_mono tr hτ z htb_le_tR htR_le (by omega) hpos_tR)
          · have htb_mean : t ≤ nonfullMean z (tr.states tb) := by
              rw [nonfullMean_eq_bottomMean bm (by omega) z _ htb_eq]
              exact h_b tb htb_le htb_eq
            exact htb_mean.trans (trace_nonfullMean_mono tr hτ z htb_le_tR htR_le (by omega) hpos_tR)
        unfold nonfullMean at hmean_tR
        rwa [le_div_iff₀ (Nat.cast_pos.mpr (by omega)), mul_comm] at hmean_tR
    have hsm_le_R : (nonfullCount z (tr.states tR) : ℝ) / (m : ℝ) ≤ R := by
      rw [htR_eq, div_le_iff₀ hm_pos]
      exact Nat.floor_le (mul_nonneg hR_nn (le_of_lt hm_pos))
    have hR_minus_s : R - (nonfullCount z (tr.states tR) : ℝ) / (m : ℝ) < 1 / (m : ℝ) := by
      rw [htR_eq]
      have hlt := Nat.lt_floor_add_one (R * (m : ℝ))
      have h1 : R * (m : ℝ) - (Nat.floor (R * (m : ℝ)) : ℝ) < 1 := by linarith
      have := div_lt_div_of_pos_right h1 hm_pos
      field_simp [ne_of_gt hm_pos] at this ⊢
      linarith
    have hbase := fun J (hJ : bm + J ≤ m) =>
      potF_ge_base (by omega) bm z t J hJ (tr.states tR) (by omega) hsum_tR
    refine ⟨tR, htR_le, le_of_eq htR_eq, hall_crit, ?_, ?_, Or.inl ⟨htR_eq, hbase⟩⟩
    · have hb := hbase (nonfullCount z (tr.states tR)) (by omega)
      dsimp only [S]
      nlinarith
    · intro g hg0 _
      have hb := hbase (nonfullCount z (tr.states tR)) (by omega)
      have hneg : R - (nonfullCount z (tr.states tR) : ℝ) / (m : ℝ) - 1 / (m : ℝ) < 0 := by linarith
      dsimp only [S]
      nlinarith

/-- Convexity elimination lemma (`eq:conv`): rules out `F_s ≤ z/c + (1 - z/c) exp(-c s)`
for every `s ∈ [0, R]` using only the two endpoint tests at `0` and `R_-`. -/
theorem lem_conv_elim {c z z1 Rm S0 g η s Fs : ℝ}
    (hc : 0 < c) (hz1 : z ≤ z1) (hz1_lt_c : z1 < c)
    (hRm_nn : 0 ≤ Rm) (hg : 0 < g) (hη : 0 ≤ η)
    (hs0 : 0 ≤ s)
    (hFs_ge_S : S0 ≤ Fs)
    (hFs_ge_lin : S0 + g * (Rm - s - η) ≤ Fs)
    (hFs_le_U : Fs ≤ z / c + (1 - z / c) * Real.exp (-c * s))
    (hend0 : 1 < S0 + g * (Rm - η))
    (hendR : 1 < z1 / c + (S0 - g * η - z1 / c) * Real.exp (c * Rm)) :
    False := by
  let U : ℝ → ℝ := fun x => z1 / c + (1 - z1 / c) * Real.exp (-c * x)
  have h1_sub_pos : 0 < 1 - z1 / c := by
    have : z1 / c < 1 := (div_lt_one hc).mpr hz1_lt_c
    linarith
  have hU_z : z / c + (1 - z / c) * Real.exp (-c * s) ≤ U s := by
    dsimp only [U]
    have hexp_le : Real.exp (-c * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hdiff : (z1 / c + (1 - z1 / c) * Real.exp (-c * s)) -
        (z / c + (1 - z / c) * Real.exp (-c * s)) =
        ((z1 - z) / c) * (1 - Real.exp (-c * s)) := by ring
    have hnn : 0 ≤ ((z1 - z) / c) * (1 - Real.exp (-c * s)) :=
      mul_nonneg (div_nonneg (by linarith) (le_of_lt hc)) (by linarith)
    linarith
  have hFs_le_U1 : Fs ≤ U s := hFs_le_U.trans hU_z
  have hU_Rm_lt : U Rm < S0 - g * η := by
    dsimp only [U]
    have h1 : 1 - z1 / c < (S0 - g * η - z1 / c) * Real.exp (c * Rm) := by linarith
    have h2 := mul_lt_mul_of_pos_right h1 (Real.exp_pos (-c * Rm))
    rw [mul_assoc, ← Real.exp_add] at h2
    have h0 : c * Rm + -c * Rm = 0 := by ring
    rw [h0, Real.exp_zero, mul_one] at h2
    linarith
  by_cases hs_gt : Rm < s
  · have hU_dec : U s ≤ U Rm := by
      dsimp only [U]
      have : Real.exp (-c * s) ≤ Real.exp (-c * Rm) := Real.exp_le_exp.mpr (by nlinarith)
      nlinarith
    have hgη : 0 ≤ g * η := mul_nonneg (le_of_lt hg) hη
    linarith
  · push Not at hs_gt
    -- s ∈ [0, Rm]: use convexity of exp on [0, Rm]!
    by_cases hRm0 : Rm = 0
    · have hs0' : s = 0 := by linarith
      subst hRm0; subst hs0'
      dsimp only [U] at hFs_le_U1
      simp at hFs_le_U1 hend0
      linarith
    · have hRm_pos : 0 < Rm := lt_of_le_of_ne hRm_nn (Ne.symm hRm0)
      let θ : ℝ := s / Rm
      have hθ0 : 0 ≤ θ := div_nonneg hs0 (le_of_lt hRm_pos)
      have hθ1 : θ ≤ 1 := (div_le_one hRm_pos).mpr hs_gt
      have hcomb : (1 - θ) * (0 : ℝ) + θ * (-c * Rm) = -c * s := by
        dsimp only [θ]; field_simp [ne_of_gt hRm_pos]; ring
      have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-c * Rm))
        (by linarith : 0 ≤ 1 - θ) hθ0 (by ring)
      simp only [smul_eq_mul] at hconv
      rw [hcomb, Real.exp_zero] at hconv
      have hU_conv : U s ≤ (1 - θ) * 1 + θ * U Rm := by
        dsimp only [U]
        have : z1 / c + (1 - z1 / c) * ((1 - θ) * 1 + θ * Real.exp (-c * Rm)) =
            (1 - θ) * 1 + θ * (z1 / c + (1 - z1 / c) * Real.exp (-c * Rm)) := by ring
        nlinarith
      have hL_eq : S0 + g * (Rm - s - η) = (1 - θ) * (S0 + g * (Rm - η)) + θ * (S0 - g * η) := by
        dsimp only [θ]; field_simp [ne_of_gt hRm_pos]; ring
      have hstrict : (1 - θ) * 1 + θ * U Rm < (1 - θ) * (S0 + g * (Rm - η)) + θ * (S0 - g * η) := by
        rcases eq_or_lt_of_le hθ0 with h0 | hpos
        · rw [← h0]; simp; linarith
        · nlinarith
      linarith

end

end RandomizedMakespan1913
