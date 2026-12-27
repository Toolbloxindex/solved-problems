module

public import SkewMergedLIS

/-!
# Strict Log-Concavity of the LIS Distribution of Skew-Merged Permutations

Complete proofs of the five exported results associated with Zenodo DOI 10.5281/zenodo.25018800,
delegating to the `SkewMergedLIS` library.
-/

@[expose] public section

open SkewMergedLIS

/-- Stankova's characterization (1994): a permutation avoids `2143` and `3412` if and only if
its domain partitions into one increasing subsequence and one decreasing subsequence. -/
theorem skew_merged_stankova_characterization {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsSkewMerged π ↔ HasMonotonePartition π :=
  stankova_characterization π

/-- Theorem 1.1 (closed-form double sum): for every `n ≥ 1` and `1 ≤ k ≤ n`,
`s_{n,k} + C(n - 1, k)^2 + 2 ∑_{i=0}^{k-1} ∑_{j=0}^{n-k-1} C(n - 2 - i - j, k - 1 - i) C(i + j, i)^2 = C(n, k)^2`. -/
theorem skew_merged_theorem_1_1_closed_form (n k : ℕ) (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    skewMergedLisCount n k + ((n - 1).choose k) ^ 2 +
      2 * ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range (n - k),
        ((n - 2 - i - j).choose (k - 1 - i)) * ((i + j).choose i) ^ 2 =
      (n.choose k) ^ 2 :=
  theorem_1_1_closed_form_nat n k hn hk1 hkn

/-- Theorem 1.1 (generating-polynomial recurrence): for every `n ≥ 2` over any commutative ring `R`,
`L_n(x) - (1 + x) L_{n - 1}(x) = H_n(x) - (2 + x) H_{n - 1}(x) + (1 - x) H_{n - 2}(x)`. -/
theorem skew_merged_theorem_1_1_recurrence (R : Type*) [CommRing R] (n : ℕ) (hn : 2 ≤ n) :
    lisPoly R n - (1 + Polynomial.X) * lisPoly R (n - 1) =
      hookPoly R n - (2 + Polynomial.X) * hookPoly R (n - 1) +
        (1 - Polynomial.X) * hookPoly R (n - 2) :=
  theorem_1_1_recurrence R n hn

/-- Theorem 1.2 (Conjecture 3.3 of Bona, Lackner, and Sagan 2017, strict form):
for every integer `n ≥ 1` and every interior index `2 ≤ k ≤ n - 1`,
`skewMergedLisCount n (k - 1) * skewMergedLisCount n (k + 1) < skewMergedLisCount n k ^ 2`. -/
theorem skew_merged_theorem_1_2_strict_log_concavity (n k : ℕ) (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n) :
    skewMergedLisCount n (k - 1) * skewMergedLisCount n (k + 1) <
      skewMergedLisCount n k ^ 2 :=
  theorem_1_2_strict_log_concavity n k hk2 hkn

/-- Theorem 1.3 (exact real-rootedness threshold at `n = 29`):
for every `1 ≤ n ≤ 28`, `lisPoly ℝ n` splits completely over `ℝ`, is squarefree, and has exact
`n` distinct real roots; at `n = 29`, `lisPoly ℝ 29` does not split over `ℝ`, is squarefree,
has exact `27` distinct real roots, and has exact one non-real complex-conjugate root pair. -/
theorem skew_merged_theorem_1_3_real_rootedness_threshold :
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

#print axioms skew_merged_stankova_characterization
#print axioms skew_merged_theorem_1_1_closed_form
#print axioms skew_merged_theorem_1_1_recurrence
#print axioms skew_merged_theorem_1_2_strict_log_concavity
#print axioms skew_merged_theorem_1_3_real_rootedness_threshold
