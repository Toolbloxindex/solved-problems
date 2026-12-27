module

public import SkewMergedLIS.RealRootedness

/-!
# Main Theorems: Longest Increasing Subsequences in Skew-Merged Permutations

Unified public exports of the complete, end-to-end formalization settling Conjecture 3.3 of
Miklos Bona, Marie-Louise Lackner, and Bruce E. Sagan (*Ann. Comb.* **21**(4), 2017):

1. **Stankova's Characterization** (`stankova_characterization`):
   A permutation `π : Equiv.Perm (Fin n)` avoids `2143` and `3412` (`IsSkewMerged π`) if and only
   if `Fin n` partitions into one increasing and one decreasing subsequence
   (`HasMonotonePartition π`).
2. **Schensted's Hook Enumeration** (`schensted_hook_enumeration`):
   For all `m, j : ℕ`, the number of hook permutations of `Fin (m + 1)` with `lis π = j + 1` and
   `lds π = m + 1 - j` is `C(m, j)^2`.
3. **Theorem 1.1** (`theorem_1_1_closed_form_nat`, `theorem_1_1_closed_form_int`,
   `theorem_1_1_recurrence`):
   Exact closed-form double sum and exact one-step generating-polynomial recurrence for
   `skewMergedLisCount n k` and `lisPoly R n` for all `n ≥ 1` and `1 ≤ k ≤ n`.
4. **Theorem 1.2** (`theorem_1_2_strict_log_concavity`, Conjecture 3.3 of Bona-Lackner-Sagan 2017
   in strict form):
   For every `n ≥ 1` and every `2 ≤ k ≤ n - 1`,
   `skewMergedLisCount n (k - 1) * skewMergedLisCount n (k + 1) < skewMergedLisCount n k ^ 2`.
5. **Theorem 1.3** (`theorem_1_3_real_rootedness_threshold`):
   For every `1 ≤ n ≤ 28`, `lisPoly ℝ n` splits completely over `ℝ`, is squarefree, and has exact
   `n` distinct real roots; at `n = 29`, `lisPoly ℝ 29` does NOT split over `ℝ`, is squarefree,
   has exact `27` distinct real roots, and has exact `1` non-real complex-conjugate root pair.
6. **Concrete non-vacuity checks** (`concrete_small_counts`):
   Exact literal count identities for small `n` and `n = 29`.
-/

@[expose] public section

namespace SkewMergedLIS

/-- **Stankova's Characterization (1994):**
A permutation avoids `2143` and `3412` if and only if its domain partitions into one increasing
subsequence and one decreasing subsequence. -/
theorem stankova_characterization {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsSkewMerged π ↔ HasMonotonePartition π :=
  isSkewMerged_iff_hasMonotonePartition π

/-- **Schensted's Hook Enumeration:**
The number of permutations of `Fin (m + 1)` satisfying `lis π + lds π = m + 2` and
`lis π = j + 1` is `C(m, j)^2`. -/
theorem schensted_hook_enumeration (m j : ℕ) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
      lis π + lds π = m + 2 ∧ lis π = j + 1).card = (m.choose j) ^ 2 :=
  card_hook_perms m j

/-- **Theorem 1.1 (Part A, closed-form double sum in `ℕ`):**
For every `n ≥ 1` and `1 ≤ k ≤ n`,
`s_{n,k} + C(n - 1, k)^2 + 2 ∑_{i=0}^{k-1} ∑_{j=0}^{n-k-1} C(n - 2 - i - j, k - 1 - i) C(i + j, i)^2 = C(n, k)^2`. -/
theorem theorem_1_1_closed_form_nat (n k : ℕ) (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    skewMergedLisCount n k + ((n - 1).choose k) ^ 2 +
      2 * ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range (n - k),
        ((n - 2 - i - j).choose (k - 1 - i)) * ((i + j).choose i) ^ 2 =
      (n.choose k) ^ 2 :=
  skewMergedLisCount_formula_nat n k hn hk1 hkn

/-- **Theorem 1.1 (Part A, closed-form double sum in `ℤ`):**
For every `n ≥ 1` and `1 ≤ k ≤ n`,
`s_{n,k} = C(n, k)^2 - C(n - 1, k)^2 - 2 ∑_{i=0}^{k-1} ∑_{j=0}^{n-k-1} C(n - 2 - i - j, k - 1 - i) C(i + j, i)^2`. -/
theorem theorem_1_1_closed_form_int (n k : ℕ) (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (skewMergedLisCount n k : ℤ) =
      ((n.choose k : ℤ) ^ 2) - (((n - 1).choose k : ℤ) ^ 2) -
        2 * ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range (n - k),
          (((n - 2 - i - j).choose (k - 1 - i) : ℤ) * (((i + j).choose i : ℤ) ^ 2)) :=
  skewMergedLisCount_formula_int n k hn hk1 hkn

/-- **Theorem 1.1 (Part B, exact one-step generating-polynomial recurrence):**
For every `n ≥ 2` over any commutative ring `R`,
`L_n(x) - (1 + x) L_{n - 1}(x) = H_n(x) - (2 + x) H_{n - 1}(x) + (1 - x) H_{n - 2}(x)`. -/
theorem theorem_1_1_recurrence (R : Type*) [CommRing R] (n : ℕ) (hn : 2 ≤ n) :
    lisPoly R n - (1 + Polynomial.X) * lisPoly R (n - 1) =
      hookPoly R n - (2 + Polynomial.X) * hookPoly R (n - 1) +
        (1 - Polynomial.X) * hookPoly R (n - 2) :=
  lisPoly_recurrence R n hn

/-- **Theorem 1.2 (Conjecture 3.3 of Bona, Lackner, and Sagan 2017, strict form):**
For every integer `n ≥ 1` and every interior index `2 ≤ k ≤ n - 1`,
`skewMergedLisCount n (k - 1) * skewMergedLisCount n (k + 1) < skewMergedLisCount n k ^ 2`. -/
theorem theorem_1_2_strict_log_concavity (n k : ℕ) (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n) :
    skewMergedLisCount n (k - 1) * skewMergedLisCount n (k + 1) <
      skewMergedLisCount n k ^ 2 :=
  strict_log_concave n k hk2 hkn

/-- **Theorem 1.3 (Exact real-rootedness threshold at `n = 29`):**
For every `1 ≤ n ≤ 28`, the LIS polynomial `L_n(x) = lisPoly ℝ n` splits completely over `ℝ`,
is squarefree, and has exact `n` distinct real roots; at `n = 29`, `L_29(x)` fails to split over
`ℝ`, is squarefree, has exact `27` distinct real roots, and has exact one non-real complex-conjugate
root pair `{z, conj z}`. -/
theorem theorem_1_3_real_rootedness_threshold :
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
  ⟨lisPoly_real_rooted_le_28, lisPoly_29_root_structure⟩

/-- Concrete non-vacuity checks linking literal `skewMergedLisCount` counts to exact integers. -/
theorem concrete_small_counts :
    skewMergedLisCount 1 1 = 1 ∧
    skewMergedLisCount 2 1 = 1 ∧
    skewMergedLisCount 2 2 = 1 ∧
    skewMergedLisCount 3 2 = 4 ∧
    skewMergedLisCount 4 2 = 11 ∧
    skewMergedLisCount 4 3 = 9 ∧
    skewMergedLisCount 5 3 = 44 ∧
    skewMergedLisCount 29 15 = 2999622072926144 := by
  have h : ∀ n k v : ℕ, 1 ≤ n → n ≤ 29 → 1 ≤ k →
      (lisRowTable n).getD (k - 1) 0 = (v : ℤ) → skewMergedLisCount n k = v := by
    intro n k v hn1 hn29 hk1 hval
    have h0 := lisRowTable_getD n hn1 hn29 (k - 1)
    rw [show k - 1 + 1 = k by omega, hval] at h0
    exact Int.ofNat.inj h0.symm
  exact ⟨h 1 1 1 (by omega) (by omega) (by omega) (by decide),
    h 2 1 1 (by omega) (by omega) (by omega) (by decide),
    h 2 2 1 (by omega) (by omega) (by omega) (by decide),
    h 3 2 4 (by omega) (by omega) (by omega) (by decide),
    h 4 2 11 (by omega) (by omega) (by omega) (by decide),
    h 4 3 9 (by omega) (by omega) (by omega) (by decide),
    h 5 3 44 (by omega) (by omega) (by omega) (by decide),
    h 29 15 2999622072926144 (by omega) (by omega) (by omega) (by decide)⟩

end SkewMergedLIS
