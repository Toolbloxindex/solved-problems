# Statement Check: `constantinescu-wattenhofer-k-crossing-recognition`

## 1. Original Conjecture Reference
- Source: Andrei Constantinescu and Roger Wattenhofer, *Single-Crossing Preferences on a Circle* (IJCAI 2022, `arXiv:2205.00474v2`), settling **Conjecture 5** (`k`-crossing strict election recognition) and **Conjecture 9** (`k`-switch binary matrix recognition) for every fixed integer `k >= 4`, together with the Wang-Lau circular one-run reduction corresponding to **Conjecture 12**.
- Companion manuscript: Zenodo DOI `10.5281/zenodo.25018894`.

## 2. Headline Formalized Statements (`KCrossing/MainTheorem.lean`)
```lean
theorem main_theorem_constantinescu_wattenhofer_conjectures_5_and_9
    (k : ℕ) (hk : 4 ≤ k) :
    2 ≤ k / 2 ∧
    (∀ {n m : ℕ} (M : BinaryMatrix n m),
      (HasLinearOneRunOrder M (k / 2) ↔ HasLinearSwitchOrder (unifiedSwitchMatrix k M) k) ∧
      (HasLinearOneRunOrder M (k / 2) ↔ IsKCrossing (unifiedCrossingElection k M) k) ∧
      unifiedRows k n ≤ n + 2 * (k / 2) + 5 ∧
      unifiedCols k m ≤ m + 2 * Nat.choose (2 * (k / 2) + 3) (k / 2))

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
Core supporting theorems across the library (`KCrossing.lean` imports all four modules):
- Switch identities (`KCrossing/Switches.lean`): `KCrossing.linearSwitches_add_endpoints`, `KCrossing.circularSwitches_eq_two_mul_circularOneRuns_of_nonconst`, `KCrossing.hasLinearSwitchOrder_two_mul_iff_hasCircularOneRunOrder`, `KCrossing.hasLinearOneRunOrder_iff_hasCircularOneRunOrder_appendZeroRow`, and `KCrossing.even_switch_reduction`.
- Endpoint-Guard Lemma (`KCrossing/OddGuard.lean`): `KCrossing.endpoint_guard_iff` proves that for `Q.card = 2 * r + 3` disjoint from `{s, t}`, all `guardColumn a S` (`a ∈ {s, t}`, `S ⊆ Q`, `S.card = r`) satisfy `linearSwitches ≤ 2 * r + 1` under `π` iff `placesAtEndpoints hN s t π`, powering `KCrossing.odd_switch_reduction` (with `KCrossing.exists_violating_guard_of_interior` and `KCrossing.card_guardColIndex`).
- Matrix-election equivalence (`KCrossing/Election.lean`): `KCrossing.hasLinearSwitchOrder_iff_isKCrossing_matrixToElection` (`2 * m` candidates via `matrixToElection`), reverse `KCrossing.isKCrossing_iff_hasLinearSwitchOrder_electionToMatrix`, and `KCrossing.Election.pairReversals_eq_card_adjacent_reversals`.

## 3. Formalization Scope and Hypotheses
- Verified in Lean: all combinatorial equivalences, explicit size bounds, strict preference axioms (`Election.prefers`, `Election.pairReversals`), and guard cardinalities for every fixed `k >= 4` and arbitrary `M : BinaryMatrix n m`.
- External complexity bridge: NP-hardness of fixed-`r` linear `r`-one-run binary matrix recognition for `r >= 2` is cited from Goldberg, Golumbic, Kaplan, and Shamir (1995, Section 5, Theorem 5.2 and Lemma 5.1); NP membership is immediate from checking a permutation via `linearSwitches` and `Election.pairReversals`.
- Reduction size: for fixed `k`, `unifiedRows k n` and `unifiedCols k m` grow linearly in `n` and `m` plus a `k`-dependent constant.

## 4. Axioms and Kernel Hygiene
- Toolchain: `leanprover/lean4:v4.33.1`, Mathlib4 `0df444a360eaa60ab8c11dca51a86af692955474`, built with `-DwarningAsError=true`.
- Audit (`scripts/Audit.lean`): `#print axioms` on 24 declarations uses strictly a subset of `[propext, Classical.choice, Quot.sound]`.
- Forbidden tokens: 0 hits for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, or `set_option` in the 5 library files (`2,538` LOC).

## 5. Non-Vacuity Check
- NO-witness (`KCrossing.separator_M5_10`): certifies `HasLinearOneRunOrder mat5_10 3 ∧ ¬ HasLinearOneRunOrder mat5_10 2`, separates linear vs. circular one-runs (`HasCircularOneRunOrder mat5_10 2`, `HasLinearSwitchOrder mat5_10 4`), and proves `unifiedSwitchMatrix k mat5_10` and `unifiedCrossingElection k mat5_10` are NO-instances at `k = 4, 5`.
- YES-witness (`KCrossing.separator_M4_6`): certifies `HasLinearOneRunOrder mat4_6 2 ∧ ¬ HasLinearOneRunOrder mat4_6 1`, `HasLinearSwitchOrder mat4_6 3 ∧ ¬ HasLinearSwitchOrder mat4_6 2`, and confirms YES-witnesses for the `k = 4, 5` unified reductions (alongside `KCrossing.guard_column_counts_small`).

## 6. One-Command Local Verification
```bash
lake build KCrossing && lake env lean -DwarningAsError=true scripts/Audit.lean
```
- Add `--offline` to `lake build KCrossing` when using a local Mathlib mirror; clean rebuild plus audit finishes in ~15s with 0 warnings.
