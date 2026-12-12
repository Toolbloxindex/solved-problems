module

public import PFRLogM.Logarithmic

/-!
# The coset intersection exponent

For a fixed subgroup, the penalty of a uniform distribution on that subgroup
depends only on its size and the largest intersection of a coset with the set.
This gives a finite-set formulation of the upper bound. The cyclic interval
used for the penalty lower bound also witnesses the obstruction in this form.
-/

@[expose] public section

namespace PFRLogM
open scoped Pointwise
open Classical

theorem coset_upper {m : ℕ} (hm : 2 ≤ m)
    {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (ht : HasTorsion m G)
    {A : Finset G} (ha : A.Nonempty) {K : ℝ} (hk : 1 ≤ K)
    (hd : ((A+A).card : ℝ) ≤ K * A.card ∨ ((A-A).card : ℝ) ≤ K * A.card) :
    ∃ (H : AddSubgroup G) (t : G), (A.card : ℝ) * Nat.card H ≤
      K ^ (logCoeff m) * ((A.filter fun a => a-t ∈ H).card : ℝ)^2 := by
  obtain ⟨H, hH⟩ := hd.elim
    (tauA_of_validSumBound_add ht (log_upper hm).2 ha hk)
    (tauA_of_validDiagBound_diff ht (log_upper hm).1 ha hk)
  obtain ⟨t, ht⟩ := exists_maxCosetInter A H
  refine ⟨H, t, ?_⟩
  have ha' : (0 : ℝ) < A.card := Nat.cast_pos.mpr ha.card_pos
  have hH' : (0 : ℝ) < (Dist.subgroupFinset H).card :=
    Nat.cast_pos.mpr (Dist.subgroupFinset_nonempty H).card_pos
  have hi : (0 : ℝ) < maxCosetInter A H := Nat.cast_pos.mpr (one_le_maxCosetInter ha H)
  have hk' : 0 < K := by linarith
  rw [tauA_uniformSubgroup] at hH
  have h := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
    (div_pos (mul_pos ha' hH') (sq_pos_of_pos hi)) (Real.rpow_pos_of_pos hk' _)).mp hH
  change _ ≤ _ * (cosetInterCard A H t : ℝ)^2
  rw [ht, Nat.card_eq_fintype_card, ← Dist.subgroupFinset_card]
  exact (div_le_iff₀ (sq_pos_of_pos hi)).mp h

theorem coset_lower {m : ℕ} (hm : 2 ≤ m) {b : ℝ}
    (hb : ∀ A : Finset (ZMod m), A.Nonempty →
      (A+A).card < 2 * A.card → (A-A).card < 2 * A.card →
      ∃ (H : AddSubgroup (ZMod m)) (t : ZMod m), (A.card : ℝ) * Nat.card H ≤
        (2 : ℝ)^b * ((A.filter fun a => a-t ∈ H).card : ℝ)^2) :
    Real.logb 2 (Nat.sqrt m) ≤ b := by
  let : NeZero m := ⟨by omega⟩
  have hs : 1 ≤ Nat.sqrt m := Nat.sqrt_pos.mpr (by omega)
  have hs' := Nat.sqrt_le m
  have hc : (interval m (Nat.sqrt m)).card = Nat.sqrt m :=
    interval_card ((Nat.le_mul_of_pos_right _ hs).trans hs')
  have ha := Finset.card_pos.mp (hc.trans_gt hs)
  obtain ⟨hadd, hsub⟩ := interval_small (m := m) hs
  obtain ⟨H,t,h⟩ := hb _ ha (by rwa [hc]) (by rwa [hc])
  have hi := (Nat.pow_le_pow_left (cosetInterCard_le_max (interval m (Nat.sqrt m)) H t) 2).trans
    (interval_coset hs' H)
  rw [Dist.subgroupFinset_card, ← Nat.card_eq_fintype_card] at hi
  rw [hc] at h
  apply (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (Nat.cast_pos.mpr hs)).mpr
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (Nat.card_pos (α := H)) : (0 : ℝ) < Nat.card H)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  change (cosetInterCard _ H t : ℝ)^2 ≤ _
  exact_mod_cast hi

end PFRLogM
