# Lean 4 Verification Report: Longest Increasing Subsequences in Skew-Merged Permutations

## 1. Executive Summary

This Lean 4 formalization gives a complete, end-to-end, machine-checked proof of all headline theorems settling **Conjecture 3.3** of Miklos Bona, Marie-Louise Lackner, and Bruce E. Sagan (*Ann. Comb.* **21**(4), 2017) on the longest increasing subsequence (LIS) distribution of skew-merged permutations $\operatorname{Av}(2143, 3412)$:

1. **Stankova's Characterization (1994):** Direct equivalence between literal pattern avoidance of `2143` and `3412` on `Equiv.Perm (Fin n)` and partitioning `Fin n` into one increasing and one decreasing subsequence (proved via a self-contained proof of the Foldes-Hammer split-graph theorem).
2. **Schensted's Hook Enumeration:** Exact count `C(m, j)^2` for hook permutations of `Fin (m + 1)` with `lis π = j + 1` and `lds π = m + 1 - j` (proved via a self-contained row-1/column-1 hook-RSK bijection).
3. **Theorem 1.1 (Exact Closed-Form Double Sum & One-Step Recurrence):** Exact formula for `skewMergedLisCount n k` in both `ℕ` and `ℤ` and exact one-step generating-polynomial recurrence for `lisPoly R n` over any commutative ring `R` for all `n ≥ 1` and `1 ≤ k ≤ n`.
4. **Theorem 1.2 (Bona-Lackner-Sagan Conjecture 3.3, Strict Form):** For every `n ≥ 1` and every interior index `2 ≤ k ≤ n - 1`,
   `skewMergedLisCount n (k - 1) * skewMergedLisCount n (k + 1) < skewMergedLisCount n k ^ 2`.
5. **Theorem 1.3 (Exact Real-Rootedness Threshold at `n = 29`):** For every `1 ≤ n ≤ 28`, `lisPoly ℝ n` splits completely over `ℝ`, is squarefree, and has exact `n` distinct real roots (`0` and `n - 1` strictly negative); at `n = 29`, `lisPoly ℝ 29` does NOT split over `ℝ` (certified via Laguerre's inequality at `x = -1 / 43`), is squarefree, has exact `27` distinct real roots, and has exact one non-real complex-conjugate root pair `{z, conj z}`.

Reference manuscript: Zenodo DOI `10.5281/zenodo.25018800`.

| Verification Criterion | Result |
|---|---|
| Lean 4 Toolchain | `leanprover/lean4:v4.33.1` |
| Mathlib4 Revision | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Compiler Strictness | `-DwarningAsError=true` across library and `scripts/Audit.lean` |
| Total Library LOC (7 `.lean` files) | `6,919` LOC (`7,030` LOC including `scripts/Audit.lean`) |
| Clean Rebuild Time (`rm -rf .lake/build`, 2 threads) | `70.06s` (`3,414` Lake jobs, exit code `0`, `0` warnings) |
| Audit Script Time (`scripts/Audit.lean`) | `4.09s` (exit code `0`, `0` warnings) |
| Total Clean Verification Time | `74.15s` |
| Kernel Axioms (`#print axioms`, 28 declarations) | Strictly `[propext, Classical.choice, Quot.sound]` |
| Forbidden Token Scan (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, `set_option`) | `0` hits |

Every theorem is proved from literal `Equiv.Perm (Fin n)` pattern-avoidance and subsequence-cardinality definitions, with zero axiomatized external theorems (including Stankova's theorem, Foldes-Hammer's split-graph theorem, Schensted's hook bijection, Laguerre's inequality, and all polynomial root counts).

---

## 2. Reproducing the Verification

From the project root directory (with `lake-manifest.json` pinned to Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` and Lean `v4.33.1`):

```bash
rm -rf .lake/build
LEAN_NUM_THREADS=2 lake build SkewMergedLIS --offline
LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true scripts/Audit.lean
```

Note: `lakefile.toml` sets `moreLeanArgs = ["-DwarningAsError=true"]` on the `SkewMergedLIS` library target. If reproducing against a freshly fetched Mathlib cache instead of a local mirror, remove the `packagesDir` override in `lakefile.toml` and drop `--offline`.

---

## 3. Module Inventory & LOC

| File | LOC | Mathematical Role |
|---|---:|---|
| `SkewMergedLIS/Defs.lean` | 789 | Literal `Equiv.Perm (Fin n)` definitions (`Avoids2143`, `Avoids3412`, `IsSkewMerged`, `IsIncSubseq`, `IsDecSubseq`, `HasMonotonePartition`, `lis`, `lds`, `IsLIS`, `IsLDS`, `skewMergedLisCount`, `lisPoly`, `hookPoly`), inversion-graph construction (`invGraph`), self-contained proof of the Foldes-Hammer split-graph theorem, and **Stankova's Theorem** (`isSkewMerged_iff_hasMonotonePartition`). |
| `SkewMergedLIS/HookRSK.lean` | 1,904 | Self-contained row-1/column-1 hook-RSK insertion/extraction bijection (`HookState`, `hookStep`, `hookUnstep`, `hookRun`, `hookUnrun`), exact patience-sorting and hook-column invariants (`HookInv`), and **Schensted's Hook Enumeration Theorem** (`card_hook_perms`). |
| `SkewMergedLIS/Enumeration.lean` | 2,258 | Crossing-block structure (Lemmas 2.1 and 2.2: `skewMerged_sum_eq_n_or_succ`, `unique_partition_of_sum_eq_n`, `crossing_unique_pair`, `hook_unique_lis_or_lds`, `crossing_interval_of_unique_lis`, `nonleftmost_crossing_pred`), orientation-sensitive contraction-expansion bijection (`expandInc`, `expandDec`, `contractAt`, `contractDec`), marked recurrence (Proposition 2.4: `markedCount_rec`, `markedPoly_rec`, `markedCount_double_sum`), exact two-coloring subtraction (Proposition 2.5: `two_coloring_identity`, `lisPoly_eq_sub`), and **Theorem 1.1** (`skewMergedLisCount_formula_nat`, `skewMergedLisCount_formula_int`, `lisPoly_recurrence`). |
| `SkewMergedLIS/LogConcavity.lean` | 821 | Elementary Vandermonde-factorial proof of `markedCount_eq_zSum`, hypergeometric normalization (Proposition 3.1: `skewMergedLisCount_normalized`), correction bounds (Lemma 3.2: `correction_bound`, `deltaCorr_nonneg`, `deltaCorr_le_one`, `deltaCorr_le_five_sixths`), two-regime gap certificates (`small_gap`, `large_gap`, `strict_of_bounds`), and **Theorem 1.2** (`strict_log_concave`). |
| `SkewMergedLIS/RealRootedness.lean` | 1,009 | Kernel-verified coefficient tables (`pascalRowTable`, `lisRowTable`) linked to `skewMergedLisCount` via `lisPoly_recurrence`, **Laguerre's inequality** (`laguerreExpr_nonneg_of_splits`) proved via `Submonoid.closure_induction`, tail-recursive homogeneous integer Horner evaluation (`evalHom`), exact failure certificate at `n = 29, x = -1 / 43` (`lisPoly_29_not_splits`), IVT sign-alternation root-counting framework (`checkPts`, `exists_distinct_real_roots_of_checkPts`), complex-conjugate root-structure analysis (`degree_sub_two_real_roots_structure`), and **Theorem 1.3** (`lisPoly_real_rooted_le_28`, `lisPoly_29_root_structure`). |
| `SkewMergedLIS/MainTheorem.lean` | 132 | Unified public exports of Stankova's characterization, Schensted's hook enumeration, Theorems 1.1, 1.2, and 1.3, plus concrete non-vacuity checks (`concrete_small_counts`). |
| `SkewMergedLIS.lean` | 6 | Root library aggregator importing all 6 modules. |
| `scripts/Audit.lean` | 111 | Independent `#print axioms` audit on 28 declarations plus 6 exact statement/non-vacuity `example` checks. |
| **Total** | **7,030** | (`6,919` library LOC + `111` audit script LOC) |

---

## 4. Literal Combinatorial Definitions (`SkewMergedLIS/Defs.lean`)

All counts and generating polynomials are defined directly on `Equiv.Perm (Fin n)`:

```lean
def Avoids2143 {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (π j < π i ∧ π i < π l ∧ π l < π k)

def Avoids3412 {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (π k < π l ∧ π l < π i ∧ π i < π j)

def IsSkewMerged {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  Avoids2143 π ∧ Avoids3412 π

def IsIncSubseq {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i < j → π i < π j

def IsDecSubseq {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i < j → π j < π i

def HasMonotonePartition {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ A : Finset (Fin n), IsIncSubseq π A ∧ IsDecSubseq π Aᶜ

def lis {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (IsIncSubseq π)).sup Finset.card

def lds {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (IsDecSubseq π)).sup Finset.card

def skewMergedLisCount (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun π : Equiv.Perm (Fin n) => IsSkewMerged π ∧ lis π = k).card

noncomputable def lisPoly (R : Type*) [Semiring R] (n : ℕ) : Polynomial R :=
  ∑ k ∈ Finset.Icc 1 n, Polynomial.C (skewMergedLisCount n k : R) * Polynomial.X ^ k

noncomputable def hookPoly (R : Type*) [Semiring R] (m : ℕ) : Polynomial R :=
  ∑ j ∈ Finset.range (m + 1), Polynomial.C (((m.choose j) ^ 2 : ℕ) : R) * Polynomial.X ^ j
```

---

## 5. Exact Headline Theorem Signatures (`SkewMergedLIS/MainTheorem.lean`)

### Stankova's Characterization & Schensted's Hook Enumeration

```lean
theorem stankova_characterization {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsSkewMerged π ↔ HasMonotonePartition π

theorem schensted_hook_enumeration (m j : ℕ) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) =>
      lis π + lds π = m + 2 ∧ lis π = j + 1).card = (m.choose j) ^ 2
```

### Theorem 1.1 (Exact Closed-Form Double Sum & One-Step Recurrence)

```lean
theorem theorem_1_1_closed_form_nat (n k : ℕ) (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    skewMergedLisCount n k + ((n - 1).choose k) ^ 2 +
      2 * ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range (n - k),
        ((n - 2 - i - j).choose (k - 1 - i)) * ((i + j).choose i) ^ 2 =
      (n.choose k) ^ 2

theorem theorem_1_1_closed_form_int (n k : ℕ) (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (skewMergedLisCount n k : ℤ) =
      ((n.choose k : ℤ) ^ 2) - (((n - 1).choose k : ℤ) ^ 2) -
        2 * ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range (n - k),
          (((n - 2 - i - j).choose (k - 1 - i) : ℤ) * (((i + j).choose i : ℤ) ^ 2))

theorem theorem_1_1_recurrence (R : Type*) [CommRing R] (n : ℕ) (hn : 2 ≤ n) :
    lisPoly R n - (1 + Polynomial.X) * lisPoly R (n - 1) =
      hookPoly R n - (2 + Polynomial.X) * hookPoly R (n - 1) +
        (1 - Polynomial.X) * hookPoly R (n - 2)
```

### Theorem 1.2 (Conjecture 3.3 of Bona-Lackner-Sagan 2017, Strict Form)

```lean
theorem theorem_1_2_strict_log_concavity (n k : ℕ) (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n) :
    skewMergedLisCount n (k - 1) * skewMergedLisCount n (k + 1) <
      skewMergedLisCount n k ^ 2
```

### Theorem 1.3 (Exact Real-Rootedness Threshold at `n = 29`)

```lean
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
          z ::ₘ {starRingEnd ℂ z})
```

### Concrete Non-Vacuity Evaluations

```lean
theorem concrete_small_counts :
    skewMergedLisCount 1 1 = 1 ∧
    skewMergedLisCount 2 1 = 1 ∧
    skewMergedLisCount 2 2 = 1 ∧
    skewMergedLisCount 3 2 = 4 ∧
    skewMergedLisCount 4 2 = 11 ∧
    skewMergedLisCount 4 3 = 9 ∧
    skewMergedLisCount 5 3 = 44 ∧
    skewMergedLisCount 29 15 = 2999622072926144
```

---

## 6. Independent Axiom & Hygiene Audit

Running `LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true scripts/Audit.lean` exited with status `0` in `4.09s` with zero warnings and reported strictly `[propext, Classical.choice, Quot.sound]` for all 28 audited declarations:

- `SkewMergedLIS.stankova_characterization`
- `SkewMergedLIS.schensted_hook_enumeration`
- `SkewMergedLIS.theorem_1_1_closed_form_nat`
- `SkewMergedLIS.theorem_1_1_closed_form_int`
- `SkewMergedLIS.theorem_1_1_recurrence`
- `SkewMergedLIS.theorem_1_2_strict_log_concavity`
- `SkewMergedLIS.theorem_1_3_real_rootedness_threshold`
- `SkewMergedLIS.concrete_small_counts`
- `SkewMergedLIS.isSkewMerged_iff_hasMonotonePartition`
- `SkewMergedLIS.card_hook_perms`
- `SkewMergedLIS.unique_partition_of_sum_eq_n`
- `SkewMergedLIS.markedCount_rec`
- `SkewMergedLIS.two_coloring_identity`
- `SkewMergedLIS.markedPoly_rec`
- `SkewMergedLIS.lisPoly_eq_sub`
- `SkewMergedLIS.skewMergedLisCount_formula_nat`
- `SkewMergedLIS.skewMergedLisCount_formula_int`
- `SkewMergedLIS.lisPoly_recurrence`
- `SkewMergedLIS.markedCount_eq_zSum`
- `SkewMergedLIS.skewMergedLisCount_normalized`
- `SkewMergedLIS.correction_bound`
- `SkewMergedLIS.deltaCorr_le_five_sixths`
- `SkewMergedLIS.strict_of_bounds`
- `SkewMergedLIS.strict_log_concave`
- `SkewMergedLIS.laguerreExpr_nonneg_of_splits`
- `SkewMergedLIS.lisPoly_29_not_splits`
- `SkewMergedLIS.lisPoly_real_rooted_le_28`
- `SkewMergedLIS.lisPoly_29_root_structure`

Static scans across all 8 `.lean` files (`7,030` LOC) confirmed `0` occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, or `set_option` (including inside comments).
