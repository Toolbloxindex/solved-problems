# Lean 4 Verification Report: Resolution of Zhang-Tepedelenlioglu Conjecture 1 and Unconditional Peeling Rescue

## 1. Executive Summary

This standalone Lean 4 formalization provides a complete, machine-checked, zero-`sorry` proof of **Theorem 1** (the sharp dimensional resolution of Conjecture 1 of Yuan Zhang and Cihan Tepedelenlioglu, *IEEE Trans. Inf. Theory* 60(1), 72-83, 2014; `arXiv:1302.1484v1`, Sec. V, p. 16), **Lemma 2**, **Theorem 3** & **Corollary 4** (`n <= 3` sharpness and binary DMC dictionaries), **Theorem 5** (all 7 minimal `n = 4` Table 1 witnesses), **Theorems 6, 7, 8 & Corollary 9** (explicit infinite counterexample families for every `n >= 4` across unimodular `{0,1}`, doubly stochastic circulant, strictly positive, and `n^2 x n` Shannon channel-inclusion dictionaries), **Proposition 10**, **Theorem 11** (unconditional minimum-residual peeling rescue of Appendix H Lemmas 2-3 and ZT14 Theorem 7 without Conjecture 1 and without nonnegativity), and **Remark 3** (the Algorithm 2 depth-`s` boundary bug witness and one-line repair).

From first principles over finite-dimensional real Euclidean spaces, the formalization proves:

1. **Schur-Complement Characterization & Structural Invariances (`NonnegProj/SchurProjection.lean`):** For any full-column-rank matrix `G` with `P = (G^T G)^{-1}`, `lemma2_schur_projection` establishes that the unique unconstrained least-squares minimizer of `||g_k - G_{-k} x||_2^2` is `xhat_j = -P_{jk} / P_{kk}` with squared residual `1 / P_{kk}`. Consequently (`lemma2_conj1_iff_invGram`), `SatisfiesConj1 G <-> exists k, forall j != k, P_{jk} <= 0`, equivalently the dual-cone criterion (`lemma2_dual_cone`), invariant under positive column scaling (`lemma2_col_scaling_invariance`) and Gram scaling (`gram_smul_invariance`), with openness of failure under small perturbations (`lemma2_openness_of_failure`, `lemma2_strictly_positive_perturbation`, `lemma2_pos_doubly_stochastic_circulant_perturbation`).
2. **Sharp Affirmative Regime for `n <= 3` (`NonnegProj/SmallDimension.lean`):** `theorem3_sharp_le_three` proves Conjecture 1 unconditionally for every entrywise nonnegative full-column-rank matrix `G` with `1 <= n <= 3` columns (via the exact `3 x 3` cofactor formula `P_{ij} = (a_{ik} a_{jk} - a_{kk} a_{ij}) / det A` and maximal-product selection in `theorem3_n3_constructive`). `G3Uniq_properties` certifies uniqueness of the valid column for `G3Uniq`; `cor4_two_by_two_dmc_dict`, `cor4_bsc`, and `cor4_bec_transpose` recover all `2 x 2` DMC dictionaries including `BSC(p)` and `BEC(eps)^T`.
3. **Complete Disproof for Every `n >= 4` (`NonnegProj/MinimalFour.lean`, `NonnegProj/InfiniteFamilies.lean`, `NonnegProj/Disproof.lean`):**
   - **Minimal `n = 4` witnesses (`theorem5_minimal_four`):** Exact certification of all 7 Table 1 witnesses (`G4`, `G4Pos`, `W4ColStoch`, `W4PosColStoch`, `W4Circ`, `W4CircPos`, and `dictMat W4Circ`).
   - **Infinite families for all `n >= 4` (`theorem1b_complete_disproof`):** `{0,1}` unimodular (`det = 1`) upper-bidiagonal matrices for all `n >= 4` (`unimodular_bidiag_disproof`); odd doubly stochastic circulants `W_n = (I_n + C_n)/2` with exact rational projection entries `(-1)^{d+1}(n - 2d)/n` and `2 floor((n-1)/4)` negative entries per column (`theorem6_odd_circulant`); even unimodular `G_n = I_n + C_n + E_{n-1,n-1}` with exact Gram inverse, `n/2 - 1` negative entries per column, and exact extrema `-(2n-5)/(2n-3)` and `-(2n-2)/n` (`theorem7_even_unimodular`); unified doubly stochastic circulant `W_n^{(alpha)} = (1 - alpha) I_n + alpha C_n` for all `n >= 4` and `alpha in (0, 1) \ {1/2}` plus strictly positive circulant perturbations (`theorem8_unified_circulant`); strictly positive integer and column-stochastic matrices for all `n >= 4` (`strictly_positive_integer_and_colStoch_all_ge_four`); and genuine `n^2 x n` Shannon channel-inclusion dictionaries `dictMat K` with `gram (dictMat K) = n • gram K` (`cor9_dict_gram`, `cor9_dict_disproof`).
4. **Unconditional Peeling Rescue & Algorithm 2 Repair (`NonnegProj/PeelingRescue.lean`, `NonnegProj/NonVacuity.lean`):** `prop10_universal_peeling_iff` proves Conjecture 1 is logically equivalent to universal (signal-independent) peeling and `prop10_failure_G4_W5` exhibits explicit failures on `G4` and `W_5`. `theorem11a_min_residual_peeling_rule`, `theorem11a_peeling_step`, `theorem11b_peeling_chain`, and `theorem7_zt14_unconditional_rescue` rescue Appendix H Lemmas 2-3 and ZT14 Theorem 7 for EVERY full-column-rank real matrix without Conjecture 1 and without nonnegativity via minimum-residual peeling `k* in argmin y_k^2 / P_{kk}` and strict Cauchy-Schwarz on `P > 0`. `alg2_bug_algebra` and `alg2_bug_and_one_line_repair` certify the depth-`s` termination bug witness `(A_bug, h_bug, s = 2)` and its one-line repair `if t < s or ||r_t||_inf < eps then t := t + 1`.

| Verification Criterion | Result |
|---|---|
| Lean 4 Toolchain | `leanprover/lean4:v4.33.1` |
| Mathlib4 Revision | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Compiler Strictness | `-DwarningAsError=true` across library and `scripts/audit_axioms.lean` |
| Total Library LOC (9 `.lean` files) | `5,435` LOC (`5,722` LOC including `scripts/audit_axioms.lean`) |
| Clean Rebuild Time (`rm -rf .lake/build`, 2 threads) | `60.79s` (`3,205` Lake jobs, exit code `0`, `0` warnings) |
| Audit Script Time (`scripts/audit_axioms.lean`) | `3.43s` (exit code `0`, `0` warnings) |
| Total Clean Verification Time | `64.22s` |
| Kernel Axioms (`#print axioms`, 57 declarations) | Strictly `[propext, Classical.choice, Quot.sound]` |
| Forbidden Token Scan (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, `set_option`) | `0` hits across all 9 library files (`0` non-comment/non-`#print axioms` hits in audit script) |
| Em-Dash Scan (`U+2014`) | `0` hits across all `.lean` and `.md` files |

---

## 2. Reproducing the Verification

From the project root directory (with `lake-manifest.json` pinned to Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` and Lean `v4.33.1`):

```bash
rm -rf .lake/build
LEAN_NUM_THREADS=2 lake build NonnegProj --offline
LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true scripts/audit_axioms.lean
```

Note: `lakefile.toml` sets `moreLeanArgs = ["-DwarningAsError=true"]` on the `NonnegProj` library target. If reproducing against a freshly fetched Mathlib cache instead of a local package directory, remove the `packagesDir` line in `lakefile.toml` and drop `--offline`.

---

## 3. Module Inventory & LOC

| File | LOC | Mathematical Role |
|---|---:|---|
| `NonnegProj/Basic.lean` | 307 | Literal definitions (`NonnegMatrix`, `PosMatrix`, `HasIndepCols`, `sqNorm`, `colSubmatrix`, `submatrixCols`, `IsLSMinimizer`, `SatisfiesConj1`, `gram`, `orthProj`, `RowStochastic`, `ColStochastic`, `DoublyStochastic`, `shiftMat`, `circulantMat`, `IsCirculant`, `IsUnimodularInt`, `dictMat`) and unconstrained LS normal equations, Pythagoras, and uniqueness. |
| `NonnegProj/SchurProjection.lean` | 617 | `gram_posDef`, strict Cauchy-Schwarz `posDef_cauchy_schwarz_strict`, `orthProj_mulVec_ls`, Lemma 2 (`lemma2_schur_projection`, `lemma2_conj1_iff_invGram`, `lemma2_not_conj1_iff_invGram`, `lemma2_dual_cone`, `lemma2_col_scaling_invariance`, `gram_smul_invariance`), and openness/perturbation theorems (`lemma2_openness_of_failure`, `lemma2_strictly_positive_perturbation`, `lemma2_pos_doubly_stochastic_circulant_perturbation`). |
| `NonnegProj/SmallDimension.lean` | 561 | Theorem 3 (`theorem3_n1`, `theorem3_n2`, `theorem3_n3_constructive`, `theorem3_n3`, `theorem3_sharp_le_three`), `G3Uniq_properties`, and Corollary 4 (`cor4_two_by_two_dmc_dict`, `cor4_bsc`, `cor4_bec_transpose`). |
| `NonnegProj/MinimalFour.lean` | 423 | Exact algebraic certifications of the 6 square `n = 4` Table 1 witnesses (`theorem5a_G4`, `theorem5b_G4Pos`, `theorem5b_W4ColStoch`, `theorem5b_W4PosColStoch`, `theorem5c_W4Circ`, `theorem5c_W4CircPos`). |
| `NonnegProj/InfiniteFamilies.lean` | 2,074 | Infinite counterexample families for all `n >= 4`: `{0,1}` unimodular (`unimodular_bidiag_disproof`), Theorem 6 odd circulant (`theorem6_odd_circulant`), Theorem 7 even unimodular (`theorem7_even_unimodular`), Theorem 8 unified doubly stochastic circulant (`theorem8_unified_circulant`), and Corollary 9 `n^2 x n` Shannon channel-inclusion dictionary (`cor9_dict_gram`, `cor9_dict_disproof`). |
| `NonnegProj/Disproof.lean` | 196 | `theorem5c_dictW4Circ`, unified `theorem5_minimal_four` (all 7 Table 1 witnesses), `strictly_positive_integer_and_colStoch_all_ge_four`, and unified `theorem1b_complete_disproof`. |
| `NonnegProj/PeelingRescue.lean` | 996 | `peelCoord`, `peelCoord_lsMinimizer_and_residual`, Proposition 10 (`prop10_universal_peeling_iff`, `prop10_failure_G4_W5`), Theorem 11(a)/(b) (`theorem11a_min_residual_peeling_rule`, `theorem11a_peeling_step`, `lsMinimizer_tower`, `peeling_step_pos_inner_product`, `theorem11b_peeling_chain`), unconditional ZT14 Theorem 7 rescue (`theorem7_zt14_unconditional_rescue`), and Remark 3 Algorithm 2 bug witness & one-line repair (`alg2_bug_algebra`, `alg2_bug_and_one_line_repair`). |
| `NonnegProj/NonVacuity.lean` | 253 | Top-level `main_conj1_threshold`, `theorem1_complete_resolution`, and concrete non-vacuity controls (`control_affirmative_small_dims`, `control_counterexamples_concrete`, `control_peeling_rescue_and_alg2`). |
| `NonnegProj.lean` | 8 | Root library aggregator importing all 8 modules. |
| `scripts/audit_axioms.lean` | 287 | Independent `#print axioms` audit on all 57 exported theorems plus verbatim headline signature and non-vacuity control `example` checks. |
| **Total** | **5,722** | (`5,435` library LOC + `287` audit script LOC) |

---

## 4. Exact Kernel Axiom Audit (`scripts/audit_axioms.lean`)

Running `LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true scripts/audit_axioms.lean` exited with code `0`, `0` warnings, in `3.43s`, printing:

```text
'NonnegProj.main_conj1_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.theorem1_complete_resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.theorem1b_complete_disproof' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.theorem3_sharp_le_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.theorem5_minimal_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.theorem6_odd_circulant' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.theorem7_even_unimodular' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.theorem8_unified_circulant' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.cor9_dict_disproof' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.prop10_universal_peeling_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.prop10_failure_G4_W5' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.theorem11a_min_residual_peeling_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.theorem11a_peeling_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.theorem11b_peeling_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.theorem7_zt14_unconditional_rescue' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.alg2_bug_algebra' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.alg2_bug_and_one_line_repair' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.control_affirmative_small_dims' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.control_counterexamples_concrete' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.control_peeling_rescue_and_alg2' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.lsMinimizer_iff_normalEq' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.lsMinimizer_pythagoras' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.lsMinimizer_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.gram_posDef' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.hasIndepCols_iff_det_gram_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.posDef_cauchy_schwarz_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.orthProj_mulVec_ls' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.lemma2_schur_projection' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.lemma2_conj1_iff_invGram' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.lemma2_not_conj1_iff_invGram' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.lemma2_dual_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.lemma2_col_scaling_invariance' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.gram_smul_invariance' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.lemma2_openness_of_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.lemma2_strictly_positive_perturbation' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.lemma2_pos_doubly_stochastic_circulant_perturbation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NonnegProj.theorem3_n1' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.theorem3_n2' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.theorem3_n3_constructive' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.theorem3_n3' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.G3Uniq_properties' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.cor4_two_by_two_dmc_dict' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.cor4_bsc' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.cor4_bec_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.theorem5a_G4' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.theorem5b_G4Pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.theorem5b_W4ColStoch' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.theorem5b_W4PosColStoch' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.theorem5c_W4Circ' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.theorem5c_W4CircPos' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.theorem5c_dictW4Circ' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.unimodular_bidiag_disproof' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.cor9_dict_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.strictly_positive_integer_and_colStoch_all_ge_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NonnegProj.peelCoord_lsMinimizer_and_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.lsMinimizer_tower' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonnegProj.peeling_step_pos_inner_product' depends on axioms: [propext, Classical.choice, Quot.sound]
```
