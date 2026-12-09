# Lean 4 Verification Report: Recognizing `k`-Switch Matrices and `k`-Crossing Elections for Every Fixed `k >= 4`

## 1. Executive Summary

This Lean 4 formalization gives a complete, machine-checked proof of the mathematical reductions settling **Conjectures 5 and 9** of Andrei Constantinescu and Roger Wattenhofer, *Single-Crossing Preferences on a Circle* (IJCAI 2022, `arXiv:2205.00474v2`), together with the Wang-Lau circular one-run reduction corresponding to **Conjecture 12**:

- **Conjecture 9 (`k`-switch binary matrix recognition):** For every fixed integer `k >= 4`, linear `r`-one-run binary matrix recognition with `r = k / 2 >= 2` (NP-complete by Goldberg, Golumbic, Kaplan, and Shamir 1995, Section 5, Theorem 5.2 and Lemma 5.1) reduces in linear-plus-constant size to `k`-switch binary matrix recognition.
- **Conjecture 5 (`k`-crossing strict election recognition):** For every fixed integer `k >= 4`, the same source problem reduces via the paired-candidate construction of Constantinescu and Wattenhofer (Lemma 10) to `k`-crossing strict preference profile recognition.
- **Odd-threshold Endpoint-Guard Lemma (Lemma 4):** For every `r >= 1`, two distinct marked rows `s, t` and a disjoint `(2*r + 3)`-row test pool `Q` with the `2 * Nat.choose (2*r + 3) r` guard columns supported on `{a} ∪ S` (`a ∈ {s, t}`, `S ⊆ Q`, `|S| = r`) satisfy the switch bound `2*r + 1` under a row permutation `π` if and only if `π` places `{s, t}` at the two endpoints `{0, N - 1}`.

Reference manuscript: Zenodo DOI `10.5281/zenodo.25018894`.

| Verification Criterion | Result |
|---|---|
| Lean 4 Toolchain | `leanprover/lean4:v4.33.1` |
| Mathlib4 Revision | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Compiler Strictness | `-DwarningAsError=true` across library and `scripts/Audit.lean` |
| Total Library LOC (5 `.lean` files) | `2,538` LOC (`2,662` LOC including `scripts/Audit.lean`) |
| Clean Rebuild Time (`rm -rf .lake/build`, 2 threads) | `12.95s` (`785` Lake jobs, exit code `0`, `0` warnings) |
| Audit Script Time (`scripts/Audit.lean`) | `1.93s` (exit code `0`, `0` warnings) |
| Total Clean Verification Time | `14.88s` |
| Kernel Axioms (`#print axioms`, 24 declarations) | Strictly a subset of `[propext, Classical.choice, Quot.sound]` |
| Forbidden Token Scan on Library (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, `set_option`) | `0` hits (even under raw substring match) |
| Em-Dash Scan (`U+2014`) Across Project | `0` hits |

Note on scope: The Lean 4 kernel verifies all combinatorial identities, the Endpoint-Guard Lemma, the even and odd many-one reductions with explicit row/column/candidate size bounds, the bidirectional matrix-election equivalence (Lemmas 10 and Theorem 11), and concrete certified YES/NO separator witnesses (`M_{5,10}` and `M_{4,6}`). NP-hardness of the fixed-`r` linear `r`-one-run source problem for `r >= 2` is imported as a published theorem of Goldberg, Golumbic, Kaplan, and Shamir (1995), and polynomial-time verification of a permutation certificate is immediate from the explicit definitions of `linearSwitches` and `Election.pairReversals`.

---

## 2. Reproducing the Verification

From the project root directory (with `lake-manifest.json` pinned to Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` and Lean `v4.33.1`):

```bash
rm -rf .lake/build
LEAN_NUM_THREADS=2 lake build KCrossing --offline
LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true scripts/Audit.lean
```

Note: `lakefile.toml` specifies `moreLeanArgs = ["-DwarningAsError=true"]` on the `KCrossing` library target. If reproducing against a freshly fetched Mathlib cache instead of a local mirror, remove the `packagesDir` override in `lakefile.toml` and drop `--offline`.

---

## 3. Module Inventory and LOC

| File | LOC | Mathematical Role |
|---|---:|---|
| `KCrossing/Switches.lean` | 1,009 | Exact definitions of `BinaryMatrix`, `linearSwitches`, `circularSwitches`, `linearOneRuns`, `circularOneRuns`, and recognition predicates (`HasLinearOneRunOrder`, `HasCircularOneRunOrder`, `HasLinearSwitchOrder`); discrete telescoping identity `linearSwitches w + boolNat (w 0) + boolNat (w (n - 1)) = 2 * linearOneRuns w`; circular parity identity `circularSwitches w = 2 * circularOneRuns w` for every word with at least one `false` (hence every nonconstant word); Constantinescu-Wattenhofer Lemma 13 (`hasLinearSwitchOrder_two_mul_iff_hasCircularOneRunOrder`); rotation invariance; Wang-Lau zero-row reduction Lemma 2 (`appendZeroRow`, `hasLinearOneRunOrder_iff_hasCircularOneRunOrder_appendZeroRow`); combined even-bound reduction (`even_switch_reduction`); subword deletion monotonicity and framed zero-padding invariance for `linearOneRuns`. |
| `KCrossing/OddGuard.lean` | 779 | Abstract Endpoint-Guard Lemma 4 (`guardColumn`, `placesAtEndpoints`, `endpoint_guard_sufficiency`, constructive exact `2*r + 2` violation witness `exists_violating_guard_of_interior`, `endpoint_guard_necessity`, and full equivalence `endpoint_guard_iff`); augmented matrix construction `oddGuardMatrix r M` of exact dimensions `(max n (2*r + 3) + 2) × (m + 2 * Nat.choose (2*r + 3) r)` with exact cardinality proof `card_guardColIndex`; and the Odd-Switch Reduction Theorem (`odd_switch_reduction`). |
| `KCrossing/Election.lean` | 369 | Strict preference profiles `Election n c` (with irreflexivity, transitivity, asymmetry, and trichotomy of `Election.prefers`), `Election.pairReversals` with explicit adjacent-reversal characterization (`pairReversals_eq_card_adjacent_reversals`), `IsKCrossing` (and unordered-pair equivalence `isKCrossing_iff_lt`), explicit paired-candidate construction `matrixToElection M` (`2 * m` candidates via involutive per-voter ranking `voterRank`), Constantinescu-Wattenhofer Lemma 10 (`matrixToElection_order_iff`, `hasLinearSwitchOrder_iff_isKCrossing_matrixToElection`), and reverse Theorem 11 comparison-matrix reduction (`electionToMatrix`, `isKCrossing_iff_hasLinearSwitchOrder_electionToMatrix`). |
| `KCrossing/MainTheorem.lean` | 377 | Unified even/odd reduction (`unifiedSwitchMatrix`, `unifiedCrossingElection`), headline theorem `main_theorem_constantinescu_wattenhofer_conjectures_5_and_9` covering every fixed `k >= 4` for both Conjecture 9 and Conjecture 5 with explicit size bounds, separate even/odd exports (`theorem_even_bounds`, `theorem_odd_bounds`), exact small guard counts (`guard_column_counts_small`), and complete certified optima and YES/NO reduction witnesses for `M_{5,10}` (`separator_M5_10`) and `M_{4,6}` (`separator_M4_6`). |
| `KCrossing.lean` | 4 | Root library aggregator importing all four modules. |
| `scripts/Audit.lean` | 124 | Independent `#print axioms` audit on 24 declarations plus 8 explicit theorem-type and concrete separator verification checks. |
| **Total** | **2,662** | (`2,538` library LOC + `124` audit script LOC) |

---

## 4. Formalized Headline Theorem Statements

### 4.1 Unified Main Theorem (`KCrossing/MainTheorem.lean`)

```lean
theorem main_theorem_constantinescu_wattenhofer_conjectures_5_and_9
    (k : ℕ) (hk : 4 ≤ k) :
    2 ≤ k / 2 ∧
    (∀ {n m : ℕ} (M : BinaryMatrix n m),
      (HasLinearOneRunOrder M (k / 2) ↔ HasLinearSwitchOrder (unifiedSwitchMatrix k M) k) ∧
      (HasLinearOneRunOrder M (k / 2) ↔ IsKCrossing (unifiedCrossingElection k M) k) ∧
      unifiedRows k n ≤ n + 2 * (k / 2) + 5 ∧
      unifiedCols k m ≤ m + 2 * Nat.choose (2 * (k / 2) + 3) (k / 2))
```

### 4.2 Even and Odd Branch Exports (`KCrossing/MainTheorem.lean`)

```lean
theorem theorem_even_bounds (r : ℕ) (hr : 2 ≤ r) {n m : ℕ} (M : BinaryMatrix n m) :
    (HasLinearOneRunOrder M r ↔ HasCircularOneRunOrder (appendZeroRow M) r) ∧
    (HasLinearOneRunOrder M r ↔ HasLinearSwitchOrder (appendZeroRow M) (2 * r)) ∧
    (HasLinearOneRunOrder M r ↔ IsKCrossing (matrixToElection (appendZeroRow M)) (2 * r))

theorem theorem_odd_bounds (r : ℕ) (_hr : 2 ≤ r) {n m : ℕ} (M : BinaryMatrix n m) :
    (HasLinearOneRunOrder M r ↔ HasLinearSwitchOrder (oddGuardMatrix r M) (2 * r + 1)) ∧
    (HasLinearOneRunOrder M r ↔ IsKCrossing (matrixToElection (oddGuardMatrix r M)) (2 * r + 1)) ∧
    oddGuardRows r n = max n (2 * r + 3) + 2 ∧
    oddGuardCols r m = m + 2 * Nat.choose (2 * r + 3) r
```

### 4.3 Core Structural Lemmas (`Switches.lean`, `OddGuard.lean`, `Election.lean`)

```lean
theorem linearSwitches_add_endpoints {n : ℕ} (hn : 0 < n) (w : Fin n → Bool) :
    linearSwitches w + boolNat (w ⟨0, hn⟩) + boolNat (w ⟨n - 1, by omega⟩) =
      2 * linearOneRuns w

theorem circularSwitches_eq_two_mul_circularOneRuns_of_nonconst {n : ℕ} (w : Fin n → Bool)
    (hnc : ∃ i j : Fin n, w i ≠ w j) :
    circularSwitches w = 2 * circularOneRuns w

theorem hasLinearSwitchOrder_two_mul_iff_hasCircularOneRunOrder {n m r : ℕ} (hr : 1 ≤ r)
    (M : BinaryMatrix n m) :
    HasLinearSwitchOrder M (2 * r) ↔ HasCircularOneRunOrder M r

theorem hasLinearOneRunOrder_iff_hasCircularOneRunOrder_appendZeroRow {n m : ℕ}
    (M : BinaryMatrix n m) (r : ℕ) :
    HasLinearOneRunOrder M r ↔ HasCircularOneRunOrder (appendZeroRow M) r

theorem endpoint_guard_iff {r N : ℕ} (hN : 0 < N)
    {s t : Fin N} (hst : s ≠ t) {Q : Finset (Fin N)}
    (hsQ : s ∉ Q) (htQ : t ∉ Q) (hQ : Q.card = 2 * r + 3)
    (π : Equiv.Perm (Fin N)) :
    (∀ a ∈ ({s, t} : Finset (Fin N)), ∀ S ⊆ Q, S.card = r →
      linearSwitches (fun i => guardColumn a S (π i)) ≤ 2 * r + 1) ↔
    placesAtEndpoints hN s t π

theorem hasLinearSwitchOrder_iff_isKCrossing_matrixToElection {n m : ℕ}
    (M : BinaryMatrix n m) (k : ℕ) :
    HasLinearSwitchOrder M k ↔ IsKCrossing (matrixToElection M) k
```

---

## 5. Certified Separator Instances and Non-Vacuity Witnesses

The formalization proves exact optima for the two separator matrices from the manuscript and instantiates the unified reduction on both at `k = 4` and `k = 5`:

- **`M_{5,10}` (`separator_M5_10`):** All 10 weight-3 binary columns on 5 rows.
  - Linear one-run optimum: `3` (`HasLinearOneRunOrder mat5_10 3` and `¬ HasLinearOneRunOrder mat5_10 2`).
  - Circular one-run optimum: `2` (`HasCircularOneRunOrder mat5_10 2` and `¬ HasCircularOneRunOrder mat5_10 1`).
  - Linear switch optimum: `4` (`HasLinearSwitchOrder mat5_10 4` and `¬ HasLinearSwitchOrder mat5_10 3`).
  - Padded circular one-run optimum (`appendZeroRow mat5_10`): `3`.
  - Election crossing optimum (`matrixToElection mat5_10`): `4`.
  - Certified NO-instance for `unifiedSwitchMatrix` and `unifiedCrossingElection` at both `k = 4` and `k = 5`.
- **`M_{4,6}` (`separator_M4_6`):** All 6 weight-2 binary columns on 4 rows.
  - Linear one-run optimum: `2` (`HasLinearOneRunOrder mat4_6 2` and `¬ HasLinearOneRunOrder mat4_6 1`).
  - Circular one-run optimum: `2`.
  - Linear switch optimum: `3` (`HasLinearSwitchOrder mat4_6 3` and `¬ HasLinearSwitchOrder mat4_6 2`).
  - Padded circular one-run optimum (`appendZeroRow mat4_6`): `2`.
  - Election crossing optimum (`matrixToElection mat4_6`): `3`.
  - Certified YES-instance for `unifiedSwitchMatrix` and `unifiedCrossingElection` at both `k = 4` and `k = 5`.
- **Guard column counts (`guard_column_counts_small`):** Kernel-checked with zero axioms: `oddGuardColCount 1 = 10`, `oddGuardColCount 2 = 42`, `oddGuardColCount 3 = 168`.

---

## 6. Verbatim `#print axioms` Output and Clean Rebuild Log

After `rm -rf .lake/build`, running `LEAN_NUM_THREADS=2 lake build KCrossing --offline` (`12.95s`, `785` jobs) followed by `LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true scripts/Audit.lean` (`1.93s`) exited with code `0`, `0` errors, and `0` warnings:

```text
Build completed successfully (785 jobs).
'KCrossing.main_theorem_constantinescu_wattenhofer_conjectures_5_and_9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KCrossing.unified_k_switch_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'KCrossing.unified_k_crossing_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'KCrossing.theorem_even_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'KCrossing.theorem_odd_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'KCrossing.guard_column_counts_small' does not depend on any axioms
'KCrossing.separator_M5_10' depends on axioms: [propext, Classical.choice, Quot.sound]
'KCrossing.separator_M4_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'KCrossing.linearSwitches_add_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound]
'KCrossing.circularSwitches_eq_two_mul_circularOneRuns_of_nonconst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KCrossing.linearSwitches_le_two_mul_iff_circularOneRuns_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'KCrossing.hasLinearSwitchOrder_two_mul_iff_hasCircularOneRunOrder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KCrossing.hasLinearOneRunOrder_iff_hasCircularOneRunOrder_appendZeroRow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KCrossing.even_switch_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'KCrossing.endpoint_guard_sufficiency' depends on axioms: [propext, Classical.choice, Quot.sound]
'KCrossing.exists_violating_guard_of_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
'KCrossing.endpoint_guard_necessity' depends on axioms: [propext, Classical.choice, Quot.sound]
'KCrossing.endpoint_guard_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'KCrossing.card_guardColIndex' depends on axioms: [propext, Classical.choice, Quot.sound]
'KCrossing.odd_switch_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'KCrossing.Election.pairReversals_eq_card_adjacent_reversals' depends on axioms: [propext, Classical.choice, Quot.sound]
'KCrossing.matrixToElection_order_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'KCrossing.hasLinearSwitchOrder_iff_isKCrossing_matrixToElection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KCrossing.isKCrossing_iff_hasLinearSwitchOrder_electionToMatrix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
