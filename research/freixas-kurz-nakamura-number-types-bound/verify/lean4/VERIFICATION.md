# Lean 4 Verification Report: Complete Resolution and Exponential Disproof of Freixas-Kurz Conjecture 1

## 1. Executive Summary

This standalone Lean 4 formalization provides a complete, machine-checked, zero-`sorry` proof resolving **Conjecture 1** of **Josep Freixas** and **Sascha Kurz**, *Social Choice and Welfare* **52(4)** (2019), 607-634 (`arXiv:1711.06611v3`), across weighted voting games (`T`), complete simple games (`C`), and arbitrary simple games (`S`).

From first principles over finite coalition families (`Finset (Fin n)`), the formalization proves:

1. **Exact Definitions & Bin-Packing / Complement Reductions (`FreixasKurzNakamura/Basic.lean`, `FreixasKurzNakamura/BinPacking.lean`):** Formalizes `SimpleGame n`, omissible coalitions `O`, `IsVetoerFree`, `IsNullFree`, desirability preorder `Desirable`, equivalence `DesirEquiv`, `numTypes`, `IsComplete`, real-valued `IsWeighted` (`q : ℝ`, `w : Fin n → ℝ`, `0 < q`, `0 ≤ w i`), `nakamuraNum`, `nakThreshold`, and Dedekind numbers `dedekindNum`. Proves **Lemma 2.1** (`lemma2_1_omissible_partition` and `lemma2_1_bin_packing`: `ν(N, W) = BP(w; Δ)`), **Lemma 2.2** (`lemma2_2_desirable_iff_omissible`, `lemma2_2_isNullFree_iff_omissible`), and **Lemma 2.3** (`lemma2_3_r_le_one`, `lemma2_3_n_eq_three`: exact `r ≤ 1` and `n = 3` boundaries).
2. **Exponential Disproof of Conjecture 1 & Explicit Binary-Weight Family (`FreixasKurzNakamura/BinaryWeightFamily.lean`):** Constructs the explicit integer weighted voting game `W(n, t)` (`binaryWeightGame`) for every `t ≥ 5` and `n ≥ t` with slack `Δ = 3 * 2^r` (`r = nakThreshold t = min {r : 2^r + r ≥ t}`). Proves **Theorem 1.1(b)** (`theorem1_1b_binary_weight_family`: `W(n, t)` is weighted, vetoer-free, null-player-free, has `numTypes = t`, and achieves `ν = n - r(t)`) and **Exponential Disproof of Conjecture 1** (`disproof_conjecture1`: `((n - t + 2 : ℕ) : ℕ∞) < G.nakamuraNum` for all `t ≥ 5, n ≥ t`).
3. **Sharp Universal Upper Bound for Complete Simple Games (`FreixasKurzNakamura/CompleteUpperBound.lean`):** Proves **Lemmas 4.1-4.2** and **Theorem 1.1(a)** (`theorem1_1a_complete_upper_bound`: every vetoer-free complete simple game on `n ≥ 2` players with `ν = n - r` satisfies `t ≤ 2^r + r`), **Proposition 4.3** (`prop4_3_no_small_complete`: nonexistence of vetoer-free complete simple games with `1 ≤ t ≤ 4` and `n ≤ t`), and **Theorem 1.1(c)** (`theorem1_1c_exact_weighted_and_complete`: exact coincidence `NakT(n, t) = NakC(n, t) = n - min {r : 2^r + r ≥ t}` for all `t ≥ 5, n ≥ t`).
4. **General Simple Games, Hall/Tutte-Berge at `ν = n - 2`, First Separation at `t = 7`, and Dedekind Law (`FreixasKurzNakamura/GeneralSimpleGames.lean`):** Kernel-verifies `dedekindNum 2 = 6` and `dedekindNum 3 = 20` without `native_decide`; proves **Theorem 1.3(a)** (`theorem1_3a_dedekind_upper_bound`: `t ≤ D(2r) - 1 + 2r`), **Theorem 1.3(b)** (`theorem1_3b_dedekind_family`: explicit non-complete Dedekind family `G_S(n, t, r)`), **Theorem 1.2(a)** (`theorem1_2a_nu_n_minus_2_bound`: `ν = n - 2 → t ≤ 7` via `Mathlib.Combinatorics.Hall.Finite` and `SimpleGraph.tutte`), **Theorem 1.2(b)-(d)** (exact `NakS(n, t) = n - 2` for `t ∈ {5, 6}`, first strict separation `NakT(n, 7) = NakC(n, 7) = n - 3 < n - 2 = NakS(n, 7)` at `t = 7`, and exact `NakS(n, t) = n - 3` for `8 ≤ t ≤ 22`), and **Theorem 1.3(c)** (`theorem1_3c_double_log_bounds`: explicit double-logarithmic bounds `(1/2) log₂ log₂ t - 1/2 < n - NakS(n, t) ≤ ⌈log₂ log₂ t + log₂ log₂ log₂ t⌉ + 2` for all `t ≥ 16`).
5. **Concrete Non-Vacuity Controls (`FreixasKurzNakamura/NonVacuity.lean`):** Instantiates all Proposition 6 controls (`t = 1..4`), exact weights and quotas for `W(5,5) = [21; 1, 2, 11, 10, 9]`, `W(6,6) = [33; 1, 2, 11, 10, 12, 9]`, and `W(7,7) = [65; 1, 2, 4, 23, 22, 20, 17]`, the first strict separation witness `G_S(7,7,2)` (`¬ IsComplete`, `ν = 5 > 4`), and the non-complete `P_4` boundary witness on `Fin 4` proving sharpness of `IsComplete` in Proposition 4.3.

| Verification Criterion | Result |
|---|---|
| Lean 4 Toolchain | `leanprover/lean4:v4.33.1` |
| Mathlib4 Revision | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Compiler Strictness | `-DwarningAsError=true` across library and `scripts/audit_axioms.lean` |
| Total Library LOC (7 `.lean` files) | `6,402` LOC (`6,638` LOC including `scripts/audit_axioms.lean`) |
| Clean Rebuild Time (`rm -rf .lake/build`, 2 threads) | `48.65s` (`2,271` Lake jobs, exit code `0`, `0` warnings) |
| Audit Script Time (`scripts/audit_axioms.lean`) | `2.62s` (exit code `0`, `0` warnings) |
| Total Clean Verification Time | `51.28s` |
| Kernel Axioms (`#print axioms`, 40 declarations) | Strictly `[propext, Classical.choice, Quot.sound]` |
| Forbidden Token Scan (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, `set_option`) | `0` hits across all 7 library files (`0` non-comment/non-`#print axioms` hits in audit script) |
| Em-Dash (`U+2014`) & Internal-Path Scan | `0` hits across all `.lean` and `.md` files |

---

## 2. Reproducing the Verification

From the project root directory (with `lake-manifest.json` pinned to Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` and Lean `v4.33.1`):

```bash
rm -rf .lake/build
LEAN_NUM_THREADS=2 lake build FreixasKurzNakamura --offline
LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true scripts/audit_axioms.lean
```

Note: `lakefile.toml` sets `moreLeanArgs = ["-DwarningAsError=true"]` on the `FreixasKurzNakamura` library target. If reproducing against a freshly fetched Mathlib cache instead of a local package directory, remove the `packagesDir` line in `lakefile.toml` and drop `--offline`.

---

## 3. Module Inventory & LOC

| File | LOC | Mathematical Role |
|---|---:|---|
| `FreixasKurzNakamura/Basic.lean` | 762 | Literal definitions (`SimpleGame`, `omissible`, `ofOmissible`, `IsVetoerFree`, `IsNullFree`, `Desirable`, `DesirEquiv`, `numTypes`, `IsComplete`, `IsWeighted`, `nakamuraNum`, `relabel`, `weightedGameNat`, `nakThreshold`, `dedekindNum`, `IsLowerSet`, `lowerSetsFinset`) and invariance/counting lemmas. |
| `FreixasKurzNakamura/BinPacking.lean` | 808 | `binPackingNum`, Lemma 2.1 (`lemma2_1_omissible_partition`, `lemma2_1_bin_packing`), Lemma 2.2 (`lemma2_2_desirable_iff_omissible`, `lemma2_2_isNullFree_iff_omissible`, weighted criteria), and Lemma 2.3 (`lemma2_3_r_le_one`, `lemma2_3_n_eq_three`). |
| `FreixasKurzNakamura/BinaryWeightFamily.lean` | 724 | Binary subset-sum identities, explicit `binaryWeights` and `binaryWeightGame` (`W(n, t)`), Theorem 1.1(b) (`theorem1_1b_binary_weight_family`), and exponential disproof (`disproof_conjecture1`). |
| `FreixasKurzNakamura/CompleteUpperBound.lean` | 913 | `exists_sorted_relabel`, Lemmas 4.1-4.2, Theorem 1.1(a) (`theorem1_1a_complete_upper_bound`: `t ≤ 2^r + r`), Proposition 4.3 (`prop4_3_no_small_complete`), and unified Theorem 1.1(c) (`theorem1_1c_exact_weighted_and_complete`). |
| `FreixasKurzNakamura/GeneralSimpleGames.lean` | 2,388 | Kernel-verified `dedekindNum_two = 6` and `dedekindNum_three = 20`, Theorem 1.3(a) (`theorem1_3a_dedekind_upper_bound`), Theorem 1.3(b) (`dedekindGame`, `theorem1_3b_dedekind_family`), Theorem 1.2(a) (`theorem1_2a_nu_n_minus_2_bound` via Hall + `SimpleGraph.tutte`), Theorem 1.2(b)-(d) (`theorem1_2b_exact_NakS_5_6`, `theorem1_2c_first_separation_t7`, `theorem1_2d_exact_NakS_8_to_22`), and Theorem 1.3(c) (`theorem1_3c_double_log_bounds`). |
| `FreixasKurzNakamura/NonVacuity.lean` | 801 | Proposition 6 controls (`control_prop6_t1..t4_n5`), explicit `W(5,5), W(6,6), W(7,7)` witnesses (`control_conjecture1_disproof_witnesses`), first strict separation witness `G_S(7,7,2)` (`control_first_separation_t7`), non-complete `P_4` witness (`control_noncomplete_n4_t4`), and `control_nonvacuity_suite`. |
| `FreixasKurzNakamura.lean` | 6 | Root library aggregator importing all 6 submodules. |
| `scripts/audit_axioms.lean` | 236 | Independent `#print axioms` audit on all 40 exported declarations plus verbatim headline signature and non-vacuity control `example` checks. |
| **Total** | **6,638** | (`6,402` library LOC + `236` audit script LOC) |

---

## 4. Exact Kernel Axiom Audit (`scripts/audit_axioms.lean`)

Running `LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true scripts/audit_axioms.lean` exited with code `0`, `0` warnings, in `2.62s`, printing:

```text
'FreixasKurzNakamura.disproof_conjecture1' depends on axioms: [propext, Classical.choice, Quot.sound]
'FreixasKurzNakamura.theorem1_1a_complete_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FreixasKurzNakamura.theorem1_1b_binary_weight_family' depends on axioms: [propext, Classical.choice, Quot.sound]
'FreixasKurzNakamura.theorem1_1c_exact_weighted_and_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'FreixasKurzNakamura.prop4_3_no_small_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'FreixasKurzNakamura.theorem1_2a_nu_n_minus_2_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FreixasKurzNakamura.theorem1_2b_exact_NakS_5_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'FreixasKurzNakamura.theorem1_2c_first_separation_t7' depends on axioms: [propext, Classical.choice, Quot.sound]
'FreixasKurzNakamura.theorem1_2d_exact_NakS_8_to_22' depends on axioms: [propext, Classical.choice, Quot.sound]
'FreixasKurzNakamura.theorem1_3a_dedekind_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FreixasKurzNakamura.theorem1_3b_dedekind_family' depends on axioms: [propext, Classical.choice, Quot.sound]
'FreixasKurzNakamura.theorem1_3c_double_log_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'FreixasKurzNakamura.control_prop6_t1' depends on axioms: [propext, Classical.choice, Quot.sound]
'FreixasKurzNakamura.control_prop6_t2' depends on axioms: [propext, Classical.choice, Quot.sound]
'FreixasKurzNakamura.control_prop6_t3' depends on axioms: [propext, Classical.choice, Quot.sound]
'FreixasKurzNakamura.control_prop6_t4_n5' depends on axioms: [propext, Classical.choice, Quot.sound]
'FreixasKurzNakamura.control_conjecture1_disproof_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound]
'FreixasKurzNakamura.control_first_separation_t7' depends on axioms: [propext, Classical.choice, Quot.sound]
'FreixasKurzNakamura.control_noncomplete_n4_t4' depends on axioms: [propext, Classical.choice, Quot.sound]
'FreixasKurzNakamura.control_nonvacuity_suite' depends on axioms: [propext, Classical.choice, Quot.sound]
'FreixasKurzNakamura.SimpleGame.IsWeighted.isComplete' depends on axioms: [propext, Classical.choice, Quot.sound]
'FreixasKurzNakamura.SimpleGame.nakamuraNum_eq_top_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'FreixasKurzNakamura.SimpleGame.relabel_numTypes' depends on axioms: [propext, Classical.choice, Quot.sound]
'FreixasKurzNakamura.SimpleGame.relabel_nakamuraNum' depends on axioms: [propext, Classical.choice, Quot.sound]
'FreixasKurzNakamura.weightedGameNat_isWeighted' depends on axioms: [propext, Classical.choice, Quot.sound]
'FreixasKurzNakamura.lemma2_1_omissible_partition' depends on axioms: [propext, Classical.choice, Quot.sound]
'FreixasKurzNakamura.lemma2_1_bin_packing' depends on axioms: [propext, Classical.choice, Quot.sound]
'FreixasKurzNakamura.lemma2_2_desirable_iff_omissible' depends on axioms: [propext, Classical.choice, Quot.sound]
'FreixasKurzNakamura.lemma2_2_isNullFree_iff_omissible' depends on axioms: [propext, Classical.choice, Quot.sound]
'FreixasKurzNakamura.lemma2_3_r_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'FreixasKurzNakamura.lemma2_3_n_eq_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'FreixasKurzNakamura.binaryWeightGame_weighted_vf_nf' depends on axioms: [propext, Classical.choice, Quot.sound]
'FreixasKurzNakamura.binaryWeightGame_numTypes' depends on axioms: [propext, Classical.choice, Quot.sound]
'FreixasKurzNakamura.binaryWeightGame_nakamuraNum' depends on axioms: [propext, Classical.choice, Quot.sound]
'FreixasKurzNakamura.exists_sorted_relabel' depends on axioms: [propext, Classical.choice, Quot.sound]
'FreixasKurzNakamura.dedekindNum_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'FreixasKurzNakamura.dedekindNum_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'FreixasKurzNakamura.dedekindGame_properties' depends on axioms: [propext, Classical.choice, Quot.sound]
'FreixasKurzNakamura.two_pow_choose_le_dedekindNum' depends on axioms: [propext, Classical.choice, Quot.sound]
'FreixasKurzNakamura.two_pow_le_succ_mul_choose_middle' depends on axioms: [propext, Classical.choice, Quot.sound]
```
