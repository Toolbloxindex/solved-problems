# Statement Fidelity Check: Bona-Lackner-Sagan Conjecture 3.3 (Skew-Merged LIS)

## 1. Original Conjecture
Miklos Bona, Marie-Louise Lackner, and Bruce E. Sagan, *Longest increasing subsequences and log concavity*, Ann. Comb. **21** (2017), no. 4, 535-549 (`arXiv:1511.08653v1`), **Conjecture 3.3**.
A permutation of `{1, ..., n}` is skew-merged if it avoids the patterns `2143` and `3412` (equivalently, partitions into one increasing and one decreasing subsequence). Letting `s_{n,k}` count skew-merged permutations of length `n` with longest increasing subsequence length `k`, Conjecture 3.3 states that `s_{n,1}, ..., s_{n,n}` is log-concave; we prove strict log-concavity `s_{n,k}^2 > s_{n,k-1} s_{n,k+1}` for all `2 <= k <= n - 1` and pinpoint that real-rootedness of `L_n(x) = sum_{k=1}^n s_{n,k} x^k` holds for `1 <= n <= 28` and fails at `n = 29`.

## 2. Formal Lean 4 Statement
Key definitions (`SkewMergedLIS/Defs.lean` L40-L41, L80-L81, L104-L109) and headline theorems (`SkewMergedLIS/MainTheorem.lean` L81-L83, L91-L104):

```lean
-- SkewMergedLIS/Defs.lean:L40-L41, L80-L81, L104-L109 (Stankova equivalence proved separately)
def IsSkewMerged {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  Avoids2143 π ∧ Avoids3412 π

def lis {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (IsIncSubseq π)).sup Finset.card

def skewMergedLisCount (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun π : Equiv.Perm (Fin n) => IsSkewMerged π ∧ lis π = k).card

noncomputable def lisPoly (R : Type*) [Semiring R] (n : ℕ) : Polynomial R :=
  ∑ k ∈ Finset.Icc 1 n, Polynomial.C (skewMergedLisCount n k : R) * Polynomial.X ^ k

-- SkewMergedLIS/MainTheorem.lean:L81-L83 (Theorem 1.2: strict log-concavity)
theorem theorem_1_2_strict_log_concavity (n k : ℕ) (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n) :
    skewMergedLisCount n (k - 1) * skewMergedLisCount n (k + 1) <
      skewMergedLisCount n k ^ 2

-- SkewMergedLIS/MainTheorem.lean:L91-L104 (Theorem 1.3: exact real-rootedness threshold at n = 29)
theorem theorem_1_3_real_rootedness_threshold :
    (∀ n : ℕ, 1 ≤ n → n ≤ 28 →
      (lisPoly ℝ n).Splits ∧ Squarefree (lisPoly ℝ n) ∧
      (lisPoly ℝ n).roots.Nodup ∧ (lisPoly ℝ n).roots.toFinset.card = n) ∧
    (¬ (lisPoly ℝ 29).Splits ∧ Squarefree (lisPoly ℝ 29) ∧
      (lisPoly ℝ 29).roots.Nodup ∧ (lisPoly ℝ 29).roots.card = 27 ∧
      (lisPoly ℝ 29).roots.toFinset.card = 27 ∧
      ∃ z : ℂ, Polynomial.aeval z (lisPoly ℝ 29) = 0 ∧ z.im ≠ 0 ∧
        ((lisPoly ℝ 29).map (algebraMap ℝ ℂ)).roots.filter (fun w : ℂ => w.im ≠ 0) =
          z ::ₘ {starRingEnd ℂ z})
```

## 3. Kernel Audit Summary
- **Lean toolchain:** `leanprover/lean4:v4.33.1` (Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`), `-DwarningAsError=true`.
- **Size & hygiene:** `6,919` library LOC (`+ 111` audit LOC = `7,030` total), `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`.
- **`#print axioms`:** All `28/28` audited declarations (including `stankova_characterization` and `theorem_1_1_closed_form_nat`) depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Reproduce:** `lake build SkewMergedLIS && lake env lean -DwarningAsError=true scripts/Audit.lean`

## 4. 3-Minute Review Question
Do `IsSkewMerged`, `lis`, `skewMergedLisCount`, and `theorem_1_2_strict_log_concavity` faithfully match the permutation avoidance, LIS length, and log-concavity conventions of Bona-Lackner-Sagan (2017) Conjecture 3.3 without any indexing or boundary omission?

- **Zenodo Preprint (v2.0):** https://doi.org/10.5281/zenodo.25023240
- **Full Verification Report:** https://github.com/Toolbloxindex/solved-problems/blob/main/research/bona-lackner-sagan-skew-merged-lis/VERIFICATION.md
