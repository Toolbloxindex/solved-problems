# Lean 4 Verification Report: Unconditional LDU Decomposition of the Five-Parameter ASEP Bimoment Matrix (Brak-Moore Conjecture 1)

## 1. Executive Summary

This standalone Lean 4 formalization provides a complete, machine-checked, zero-`sorry` proof resolving **Conjecture 1** of **R. Brak and W. Moore**, *"Bi-orthogonal polynomials and the five parameter asymmetric simple exclusion process"*, preprint (February 2019), 20 pp., `arXiv:1902.06373v1`, over an arbitrary field `K` satisfying the standing non-degeneracy hypothesis `q ≠ 0` and `1 - a*b*c*d*q^m ≠ 0` (`m ≥ -2`).

From first principles over Mathlib4, the formalization establishes every core definition, scalar rational identity, tridiagonal operator identity, division-free uniqueness argument, headline theorem, printed-typo diagnostic, and non-vacuity control:

1. **Core Definitions (`BrakMooreASEP/Defs.lean`):** Defines `NonDeg`, `P`, verbatim rational sequences `d'`, `e'`, `gInt`, `g`, infinite triangular factors `LMat`, `UMat`, explicit inverses `LInv`, `UInv`, diagonal sequence `DSeq`, `q`-Pochhammer symbol `qpoch`, free associative algebra `Alg K = FreeAlgebra K Gen`, and the five-parameter ASEP linear functional predicate `IsASEPFunctional`. Proves parameter-swap symmetries, automatic boundary vanishing `gInt (-1) = 0`, and unit triangularity of `LMat`, `UMat`, `LInv`, `UInv`.
2. **Rational Identities (`BrakMooreASEP/RationalIdentities.lean`):** Establishes the `(S1, S2, p1, p2)` quadratic splitting via 3-variable polynomials `alpha` and `beta`, closed-form `n = 0` values (`d'_zero`, `e'_zero`), boundary scalar identities (`right_bdry_k0`, `left_bdry_k0`), linear-combination factorizations (`e'_add_ac_X_d'`, `q_e'_add_ac_X_d'`), superdiagonal and subdiagonal identities (`diag_plus_one_id`, `diag_minus_one_id`), pole-free `k = 0`/`k ≥ 1` unification (`cancel_gCurr`, `cancel_gPrev` without invoking `1 - P q^(-3)`), and the main-diagonal identity (`diag_zero_id`, `diag_zero_k0`, `diag_zero_succ`).
3. **Tridiagonal Operators & LDU Pairing (`BrakMooreASEP/Operators.lean`):** Constructs the square-root-free tridiagonal operators `sd`, `se` on `ℕ →₀ K` and algebra homomorphism `evalOp : Alg K →ₐ[K] Module.End K (ℕ →₀ K)`. Proves the five-diagonal bulk `q`-commutation relation (`sd_se_comm`), right and left boundary vector equations (`right_bdry_op`, `left_bdry_op`), row/column actions (`sd_pow_eval_zero`, `se_pow_single_zero`), and the finite-sum bilinear LDU pairing (`ldu_bilinear_pairing`).
4. **Functional Realization & Division-Free Uniqueness (`BrakMooreASEP/Functional.lean`):** Constructs `L_tilde w = (evalOp w e_0) 0`, proves `isASEPFunctional_L_tilde`, derives the division-free bimoment recurrences (`IsHomASEP.bimoment_rec_left`, `IsHomASEP.bimoment_rec_right`, `bdry_col0_one`, `bdry_col0_succ`, `bdry_row0_one`, `bdry_row0_succ`) without dividing by `ac` or `bd`, and proves uniqueness on all of `Alg K` via `(e, d)` word inversions (`isASEPFunctional_unique`, `existsUnique_isASEPFunctional`).
5. **Main Theorem, Explicit Inverses & Eq. (3.26) Check (`BrakMooreASEP/MainTheorem.lean`):** Proves Theorem 1 parts (i), (ii), and (iii) (`brak_moore_conjecture_one`), uniqueness of unit-triangular LDU factorization when `∀ k, g k ≠ 0` (`ldu_unique`), explicit two-sided matrix inverses `LSub * LInvSub = 1`, `LInvSub * LSub = 1`, `USub * UInvSub = 1`, `UInvSub * USub = 1` and Corollary 1(a) (`unlocked_cor1_a`), the exact corrected `(L⁻¹ B)_{n,m}` recursion (`eq326_corrected_recursion`), and the exact Remark 4.2 discrepancy `-b*d*q^m*(1 - g_m)*D_{m+1}` of printed Eq. (3.26) (`eq326_printed_discrepancy`).
6. **Non-Vacuity Controls (`BrakMooreASEP/NonVacuity.lean`):** Instantiates the formalization over the generic five-parameter rational function field `ℚ(q, a, b, c, d)` (`generic_nonDeg`, `generic_g_ne_zero`, `generic_brak_moore_unconditional`, `generic_eq326_printed_ne_zero`), concrete `ℚ` witnesses (`rat_witness_nonDeg`, `rat_witness_nontrivial_det`, and the physical five-parameter ASEP benchmark `phys_witness_benchmark` certifying `d'_0 = 2/3`, `e'_0 = 5/9`, `g_0 = 1190/3753`, `det B^{(1)} = 1190/3753`, and printed Eq. (3.26) discrepancy `217855 / 9390006 ≠ 0`), and the three-parameter ASEP limit `c = d = 0` over any field (`three_param_nonDeg`, `d'_three_param`, `e'_three_param`, `g_three_param`, `three_param_det_collapse`).

| Verification Criterion | Result |
|---|---|
| Lean 4 Toolchain | `leanprover/lean4:v4.33.1` |
| Mathlib4 Revision | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Compiler Strictness | `-DwarningAsError=true` across library and `scripts/audit_axioms.lean` |
| Total Library LOC (7 `.lean` files) | `2,878` LOC (`2,944` LOC including `scripts/audit_axioms.lean`) |
| Clean Rebuild Time (`rm -rf .lake/build`, 2 threads) | `41.107s` (`1,733` Lake jobs, exit code `0`, `0` warnings) |
| Audit Script Time (`scripts/audit_axioms.lean`) | `2.104s` (exit code `0`, `0` warnings) |
| Total Clean Verification Time | `43.211s` |
| Kernel Axioms (`#print axioms`, 53 declarations) | Strictly `[propext, Classical.choice, Quot.sound]` |
| Forbidden Token Scan (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `@[extern`, `partial def`, `set_option`) | `0` hits across all library files |
| Em-Dash Scan (`U+2014`) & Local-Path Scan | `0` hits across all `.lean` and `.md` files |

---

## 2. Reproducing the Verification

From the project root directory (with `lean-toolchain` pinned to `leanprover/lean4:v4.33.1` and `lake-manifest.json` pinned to Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`):

```bash
rm -rf .lake/build
LEAN_NUM_THREADS=2 nice -n 10 lake build BrakMooreASEP --offline
LEAN_NUM_THREADS=2 nice -n 10 lake env lean -DwarningAsError=true scripts/audit_axioms.lean
```

Note: `lakefile.toml` enforces `moreLeanArgs = ["-DwarningAsError=true"]` on `BrakMooreASEP`. If reproducing against a freshly downloaded Mathlib cache instead of a pre-populated local package cache, remove the `packagesDir` line in `lakefile.toml` and drop `--offline`.

---

## 3. Module Inventory & LOC

| File | LOC | Clean Build Time | Mathematical Role |
|---|---:|---:|---|
| `BrakMooreASEP/Defs.lean` | 298 | 2.7s | `NonDeg`, `P`, `d'`, `e'`, `gInt`, `g`, `LMat`, `UMat`, `LInv`, `UInv`, `DSeq`, `qpoch`, `Gen`, `Alg`, `IsASEPFunctional`, symmetries and unit triangularity. |
| `BrakMooreASEP/RationalIdentities.lean` | 511 | 18.0s | `(S1, S2, p1, p2)` quadratic splitting (`alpha`, `beta`), `d'_0`/`e'_0`, linear-combination factorizations, 5-diagonal commutator and boundary scalar identities. |
| `BrakMooreASEP/Operators.lean` | 379 | 3.0s | Square-root-free tridiagonal `sd`, `se` on `ℕ →₀ K`, `evalOp`, bulk commutator (`sd_se_comm`), right/left boundaries, row/column actions, LDU pairing. |
| `BrakMooreASEP/Functional.lean` | 543 | 4.6s | `FreeAlgebra` realization `L_tilde`, division-free bimoment recurrences (Prop. 4.1(a)), and inversion-based uniqueness on `Alg K` (Prop. 4.1(b)). |
| `BrakMooreASEP/MainTheorem.lean` | 668 | 3.8s | Theorem 1 (`brak_moore_conjecture_one`), `ldu_unique`, explicit inverses & Corollary 1(a) (`unlocked_cor1_a`), Remark 4.2 corrected Eq. (3.26) & discrepancy. |
| `BrakMooreASEP/NonVacuity.lean` | 473 | 5.3s | Generic `ℚ(q, a, b, c, d)` controls, concrete `ℚ` and physical ASEP benchmarks, and 3-parameter (`c = d = 0`) collapse to Brak-Moore (2015). |
| `BrakMooreASEP.lean` | 6 | 1.3s | Root library aggregator importing all 6 submodules. |
| `scripts/audit_axioms.lean` | 66 | 2.1s | Standalone `#print axioms` audit covering all 53 exported declarations. |
| **Total** | **2,944** | **43.211s** | (`2,878` library LOC + `66` audit script LOC; `41.107s` clean build + `2.104s` audit) |

---

## 4. Exact Kernel Axiom Audit (`scripts/audit_axioms.lean`)

Running `LEAN_NUM_THREADS=2 nice -n 10 lake env lean -DwarningAsError=true scripts/audit_axioms.lean` exited with code `0`, `0` warnings, in `2.104s`, printing:

```text
'BrakMooreASEP.d'_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.e'_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.right_bdry_k0' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.left_bdry_k0' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.e'_add_ac_X_d'' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.q_e'_add_ac_X_d'' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.diag_plus_one_id' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.diag_minus_one_id' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.cancel_gCurr' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.cancel_gPrev' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.diag_zero_id' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.diag_zero_k0' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.diag_zero_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.sd_se_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.right_bdry_op' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.left_bdry_op' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.sd_pow_eval_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.se_pow_single_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.ldu_bilinear_pairing' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.isASEPFunctional_L_tilde' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.IsHomASEP.bimoment_rec_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.IsHomASEP.bimoment_rec_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.isASEPFunctional_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.existsUnique_isASEPFunctional' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.LMat_mul_LInv' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.LSub_mul_LInvSub' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.LInvSub_mul_LSub' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.LInv_mul_LMat' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.USub_mul_UInvSub' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.UInvSub_mul_USub' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.bimoment_ldu_entrywise' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.bimoment_ldu_submatrix' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.DSeq_eq_qpoch' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.bimoment_det_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.brak_moore_conjecture_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.ldu_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.unlocked_cor1_a' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.LBEntry_eq_D_mul_U' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.eq326_corrected_recursion' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.eq326_printed_discrepancy' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.generic_nonDeg' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.generic_g_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.generic_brak_moore_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.generic_eq326_printed_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.rat_witness_nonDeg' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.rat_witness_nontrivial_det' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.phys_witness_nonDeg' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.phys_witness_benchmark' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.three_param_nonDeg' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.d'_three_param' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.e'_three_param' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.g_three_param' depends on axioms: [propext, Classical.choice, Quot.sound]
'BrakMooreASEP.three_param_det_collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 5. Hygiene Scans

All hygiene checks returned zero matches across the formalization and documentation:

```bash
grep -rn $'\xe2\x80\x94' BrakMooreASEP BrakMooreASEP.lean scripts STATEMENT_CHECK.md VERIFICATION.md
grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|set_option)\b|@\[extern|partial def' BrakMooreASEP BrakMooreASEP.lean
wc -l STATEMENT_CHECK.md   # 58 lines (< 60)
```
