import SkewMergedLIS

/-!
# Independent Verification Audit Script for `SkewMergedLIS`

Verifies `#print axioms` and exact statement types for every headline theorem and underlying
core module theorem settling Conjecture 3.3 of Bona, Lackner, and Sagan (2017). Every
declaration must depend strictly on the standard Lean 4 kernel axioms
`[propext, Classical.choice, Quot.sound]`.
-/

namespace SkewMergedLIS.Audit

-- ============================================================================
-- 1. Headline Theorems (`SkewMergedLIS.MainTheorem`)
-- ============================================================================

#print axioms SkewMergedLIS.stankova_characterization
#print axioms SkewMergedLIS.schensted_hook_enumeration
#print axioms SkewMergedLIS.theorem_1_1_closed_form_nat
#print axioms SkewMergedLIS.theorem_1_1_closed_form_int
#print axioms SkewMergedLIS.theorem_1_1_recurrence
#print axioms SkewMergedLIS.theorem_1_2_strict_log_concavity
#print axioms SkewMergedLIS.theorem_1_3_real_rootedness_threshold
#print axioms SkewMergedLIS.concrete_small_counts

-- ============================================================================
-- 2. Underlying Core Theorems Across Modules
-- ============================================================================

#print axioms SkewMergedLIS.isSkewMerged_iff_hasMonotonePartition
#print axioms SkewMergedLIS.card_hook_perms
#print axioms SkewMergedLIS.unique_partition_of_sum_eq_n
#print axioms SkewMergedLIS.markedCount_rec
#print axioms SkewMergedLIS.two_coloring_identity
#print axioms SkewMergedLIS.markedPoly_rec
#print axioms SkewMergedLIS.lisPoly_eq_sub
#print axioms SkewMergedLIS.skewMergedLisCount_formula_nat
#print axioms SkewMergedLIS.skewMergedLisCount_formula_int
#print axioms SkewMergedLIS.lisPoly_recurrence
#print axioms SkewMergedLIS.markedCount_eq_zSum
#print axioms SkewMergedLIS.skewMergedLisCount_normalized
#print axioms SkewMergedLIS.correction_bound
#print axioms SkewMergedLIS.deltaCorr_le_five_sixths
#print axioms SkewMergedLIS.strict_of_bounds
#print axioms SkewMergedLIS.strict_log_concave
#print axioms SkewMergedLIS.laguerreExpr_nonneg_of_splits
#print axioms SkewMergedLIS.lisPoly_29_not_splits
#print axioms SkewMergedLIS.lisPoly_real_rooted_le_28
#print axioms SkewMergedLIS.lisPoly_29_root_structure

-- ============================================================================
-- 3. Exact Statement & Non-Vacuity Type Checks
-- ============================================================================

/-- Check Stankova's characterization on literal `Equiv.Perm (Fin n)`. -/
example {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsSkewMerged π ↔ HasMonotonePartition π :=
  stankova_characterization π

/-- Check Theorem 1.1 closed-form double sum in `ℤ`. -/
example (n k : ℕ) (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (skewMergedLisCount n k : ℤ) =
      ((n.choose k : ℤ) ^ 2) - (((n - 1).choose k : ℤ) ^ 2) -
        2 * ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range (n - k),
          (((n - 2 - i - j).choose (k - 1 - i) : ℤ) * (((i + j).choose i : ℤ) ^ 2)) :=
  theorem_1_1_closed_form_int n k hn hk1 hkn

/-- Check Theorem 1.1 one-step generating-polynomial recurrence. -/
example (R : Type*) [CommRing R] (n : ℕ) (hn : 2 ≤ n) :
    lisPoly R n - (1 + Polynomial.X) * lisPoly R (n - 1) =
      hookPoly R n - (2 + Polynomial.X) * hookPoly R (n - 1) +
        (1 - Polynomial.X) * hookPoly R (n - 2) :=
  theorem_1_1_recurrence R n hn

/-- Check Theorem 1.2 (Conjecture 3.3 of Bona-Lackner-Sagan 2017, strict form). -/
example (n k : ℕ) (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n) :
    skewMergedLisCount n (k - 1) * skewMergedLisCount n (k + 1) <
      skewMergedLisCount n k ^ 2 :=
  theorem_1_2_strict_log_concavity n k hk2 hkn

/-- Check Theorem 1.3 (real-rooted & squarefree for `1 ≤ n ≤ 28`, failure + exact roots at `n = 29`). -/
example :
    (∀ n : ℕ, 1 ≤ n → n ≤ 28 →
      (lisPoly ℝ n).Splits ∧
      Squarefree (lisPoly ℝ n) ∧
      (lisPoly ℝ n).roots.Nodup ∧
      (lisPoly ℝ n).roots.toFinset.card = n) ∧
    (¬ (lisPoly ℝ 29).Splits ∧
      Squarefree (lisPoly ℝ 29) ∧
      (lisPoly ℝ 29).roots.Nodup ∧
      (lisPoly ℝ 29).roots.card = 27 ∧
      (lisPoly ℝ 29).roots.toFinset.card = 27 ∧
      ∃ z : ℂ, Polynomial.aeval z (lisPoly ℝ 29) = 0 ∧ z.im ≠ 0 ∧
        ((lisPoly ℝ 29).map (algebraMap ℝ ℂ)).roots.filter (fun w : ℂ => w.im ≠ 0) =
          z ::ₘ {starRingEnd ℂ z}) :=
  theorem_1_3_real_rootedness_threshold

/-- Check concrete non-vacuity evaluations of literal `skewMergedLisCount`. -/
example :
    skewMergedLisCount 1 1 = 1 ∧
    skewMergedLisCount 2 1 = 1 ∧
    skewMergedLisCount 2 2 = 1 ∧
    skewMergedLisCount 3 2 = 4 ∧
    skewMergedLisCount 4 2 = 11 ∧
    skewMergedLisCount 4 3 = 9 ∧
    skewMergedLisCount 5 3 = 44 ∧
    skewMergedLisCount 29 15 = 2999622072926144 :=
  concrete_small_counts

end SkewMergedLIS.Audit
