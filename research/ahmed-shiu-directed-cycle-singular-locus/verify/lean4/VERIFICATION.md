# Lean 4 Verification Report: Disproof and Complete Dichotomy for Ahmed et al. Conjecture 4.6

## 1. Executive Summary

This standalone Lean 4 formalization provides a complete, machine-checked, zero-`sorry` proof resolving **Conjecture 4.6** of **Saber Ahmed, Natasha Crepeau, Paul R. Dessauer Jr., Alexis Edozie, Odalys Garcia-Lopez, Tanisha Grimsley, Jordy Lopez Garcia, Viridiana Neri, and Anne Shiu**, *"Identifiability of directed-cycle and catenary linear compartmental models"*, *SIAM J. Appl. Dyn. Syst.* **25** (2026), no. 1, 304-350 (`doi:10.1137/25M1728636`, `arXiv:2412.05283v3`, Section 4.1, Conjecture 4.6, p. 24), together with the exact signed Vandermonde-Lagrange global minor factorization and irreducibility of the nonlinear singular-locus hypersurface `P_m` over `ℂ`.

From first principles over multivariate polynomials `ℤ[θ]` and real parameter space `ℝ^{n + |Leak|}`, the formalization proves:

1. **Symmetric Polynomials & Vandermonde-Derivative Identities (`AhmedShiuCycle/SymmetricPoly.lean`):** Defines `esymmOf` over arbitrary `Finset`s, proves Pascal/insertion/erasure laws, the universal erase-power identity `esymmOf_erase_eq_sum`, generating-polynomial identities, disjoint-union convolution `esymmOf_union_disjoint`, Leibniz rules `pderiv_prod` and `pderiv_esymmOf`, and the exact Vandermonde-esymm determinant `det_esymmOf_erase_matrix`.
2. **Compartmental Model, Coefficient Map & Anti-Loophole Bridges (`AhmedShiuCycle/Model.lean`):** Formalizes `ParamIdx`, `Param`, `CoeffIdx`, `exitRatePoly`, `kappaPoly`, `coeffPoly`, `coeffMap`, `jacobianPoly`, `jacobian`, `SingularLocus`, `GenericallyLocallyIdentifiable`, `IsLeakInterlacing`, `Hyperplane`, and the explicit `n × n` cyclic compartmental matrix `compartmentalMatrix`. Proves Anti-Loophole Bridges 1-3: `charpoly_compartmentalMatrix_eq` (exact characteristic polynomial `det(s I - A)`), `jacobian_eq_partial_deriv` (symbolic `pderiv` equals real analytic `deriv`), and `mem_singularLocus_iff_exists_nullvec` (`rank < card cols ↔ ∃ v ≠ 0, J(θ) v = 0`).
3. **Jacobian Nullvectors, `GLI → IsLeakInterlacing` & Theorem 1.1(b) (`AhmedShiuCycle/Nullvectors.lean`):** Proves Anti-Loophole Bridge 4 (`genericallyLocallyIdentifiable_imp_isLeakInterlacing`), the unified directional-derivative cancellation lemma `mulVec_eq_zero_of_exitRate_cancel`, the 2-column constant boundary nullvector at `k_{a+1,a} = 0` (`boundary_nullvector_at_zero`), the 3-column polynomial nullvector for `l < p` (`three_column_nullvector`), the 4-column polynomial nullvector for `l = p` (`four_column_nullvector`), and **Theorem 1.1(b)** (`theorem_1_1_b`: `H_{a,l} ⊆ S_M` whenever `Leak ∩ [p - 1] ≠ ∅`).
4. **Division-Free Global Minor Factorization & Irreducibility of `P_m` (`AhmedShiuCycle/MinorFactorization.lean`):** Defines `minorPolyP`, `MinorIdx`, `minorRowMap`, `minorColEquiv`, `minorSubmatrixPoly`, and proves **Theorem 1.2(a)** (`theorem_1_2_a`: exact signed `(n + 1) × (n + 1)` determinant in `ℤ[θ]` via four unimodular block-triangular reductions), **Theorem 1.2(b)** (`theorem_1_2_b`: specialization on `H_{a,p}`), **Theorem 1.2(c) Part 1** (`theorem_1_2_c_irreducible`: elementary irreducibility of `P_m` in `ℂ[x_1,...,x_m, y]` for all `m ≥ 2`), and **Theorem 1.2(c) Part 2** (`theorem_1_2_c_singularLocus_p_eq_n`: exact defining equation of `SingularLocus n n {n}`).
5. **Positive Witness, Zariski-Openness & Complete Dichotomy (`AhmedShiuCycle/Dichotomy.lean`):** Constructs the explicit strictly positive integer witness `posWitnessZ`, proves **Theorem 1.1(a)** (`theorem_1_1_a`: complete disproof for `Leak = {p}`, `2 ≤ p ≤ n`, with strictly positive integer point and nonempty principal Zariski-open subset of `H_{a,p}` disjoint from `S_M`), and proves **Theorem 1.1(c)** (`theorem_1_1_c_of_leakInterlacing`, `theorem_1_1_c`: Conjecture 4.6 holds iff `Leak ∩ [p - 1] ≠ ∅`).
6. **Concrete Non-Vacuity Controls & Combined Headline Theorem (`AhmedShiuCycle/NonVacuity.lean`):** Verifies explicit `P_1, P_2, P_3` expansions (`control1_minorPolyP_small`), concrete disproofs for `(3, 2, {2})` (`θ = (2, 1, 1, 1)`, `det M = -4 ≠ 0`) and `(4, 3, {3})` (`control2_disproof_n3_p2_and_n4_p3`), irreducibility of `P_3` plus positive distinct point `(1, 2, 6, 1, 3)` on `P_3 = 0` at `(4, 4, {4})` (`control3_irreducible_and_nonlinear_p_eq_n_n4`), Ahmed et al. Example 4.4 `(4, 3, {1, 3})` GLI + 3-col/4-col/boundary checks (`control4_affirmative_n4_p3_both_subcases_and_boundary`), joint satisfiability of `theorem_1_1_c` in both truth values (`control5_dichotomy_both_truth_values`), and the combined theorem `ahmed_shiu_conjecture_4_6_dichotomy`.

| Verification Criterion | Result |
|---|---|
| Lean 4 Toolchain | `leanprover/lean4:v4.33.1` |
| Mathlib4 Revision | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Compiler Strictness | `-DwarningAsError=true` across library and `scripts/audit_axioms.lean` |
| Total Library LOC (7 `.lean` files) | `3,714` LOC (`3,910` LOC including `scripts/audit_axioms.lean`) |
| Clean Rebuild Time (`rm -rf .lake/build`, 2 threads) | `45.96s` (`2,318` Lake jobs, exit code `0`, `0` warnings) |
| Audit Script Time (`scripts/audit_axioms.lean`) | `2.95s` (exit code `0`, `0` warnings) |
| Total Clean Verification Time | `48.90s` |
| Kernel Axioms (`#print axioms`, 36 declarations) | Strictly `[propext, Classical.choice, Quot.sound]` |
| Forbidden Token Scan (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `@[extern`, `partial def`, `set_option`) | `0` hits across all library and audit `.lean` files |
| Em-Dash (`U+2014`) & Internal-Path Scan | `0` hits across all `.lean` and `.md` files |

---

## 2. Reproducing the Verification

From the project root directory (with `lake-manifest.json` pinned to Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` and Lean `v4.33.1`):

```bash
rm -rf .lake/build
LEAN_NUM_THREADS=2 nice -n 10 lake build AhmedShiuCycle --offline
LEAN_NUM_THREADS=2 nice -n 10 lake env lean -DwarningAsError=true scripts/audit_axioms.lean
```

Note: `lakefile.toml` sets `moreLeanArgs = ["-DwarningAsError=true"]` on the `AhmedShiuCycle` library target. If reproducing against a freshly fetched Mathlib cache instead of a local package directory, remove the `packagesDir` line in `lakefile.toml` and drop `--offline`.

---

## 3. Module Inventory & LOC

| File | LOC | Standalone Check | Mathematical Role |
|---|---:|---:|---|
| `AhmedShiuCycle/SymmetricPoly.lean` | 375 | 5.08s | `esymmOf`, Pascal/convolution/erase-power laws (`esymmOf_insert`, `esymmOf_erase_eq_sum`, `esymmOf_union_disjoint`), `pderiv_prod`, `pderiv_esymmOf`, and Vandermonde-esymm determinant `det_esymmOf_erase_matrix`. |
| `AhmedShiuCycle/Model.lean` | 563 | 5.37s | `ParamIdx`, `Param`, `CoeffIdx`, `exitRatePoly`, `kappaPoly`, `coeffPoly`, `coeffMap`, `jacobianPoly`, `jacobian`, `SingularLocus`, `GenericallyLocallyIdentifiable`, `IsLeakInterlacing`, `Hyperplane`, `compartmentalMatrix`, and Anti-Loophole Bridges 1-3. |
| `AhmedShiuCycle/Nullvectors.lean` | 635 | 4.20s | `dirDeriv`, `mulVec_eq_zero_of_exitRate_cancel`, Anti-Loophole Bridge 4 (`GLI → IsLeakInterlacing`), 2-column boundary, 3-column (`l < p`), and 4-column (`l = p`) nullvectors, and Theorem 1.1(b). |
| `AhmedShiuCycle/MinorFactorization.lean` | 1,377 | 20.10s | `minorPolyP`, `MinorIdx`, `minorSubmatrixPoly`, `coreEsymmMatrix`, division-free 4-step exact signed `det M` (Theorem 1.2(a)), `H_{a,p}` specialization (Theorem 1.2(b)), irreducibility of `P_m` over `ℂ`, and full singular locus at `p = n` (Theorem 1.2(c)). |
| `AhmedShiuCycle/Dichotomy.lean` | 216 | 3.55s | Explicit strictly positive integer witness `posWitnessZ`, Zariski-openness, Theorem 1.1(a), and complete `Leak ∩ [p - 1] ≠ ∅` dichotomy (Theorem 1.1(c)). |
| `AhmedShiuCycle/NonVacuity.lean` | 542 | 12.12s | Concrete `n = 3, 4` controls across both branches (`control1` through `control5`), boundary checks, and combined theorem `ahmed_shiu_conjecture_4_6_dichotomy`. |
| `AhmedShiuCycle.lean` | 6 | 2.84s | Root library aggregator importing all 6 submodules. |
| `scripts/audit_axioms.lean` | 196 | 2.95s | Standalone `#print axioms` audit on 36 exported declarations plus 11 verbatim headline signature checks. |
| **Total** | **3,910** | **48.90s** | (`3,714` library LOC + `196` audit script LOC; `45.96s` clean `lake build` + `2.95s` audit) |

---

## 4. Exact Kernel Axiom Audit (`scripts/audit_axioms.lean`)

Running `LEAN_NUM_THREADS=2 nice -n 10 lake env lean -DwarningAsError=true scripts/audit_axioms.lean` exited with code `0`, `0` warnings, in `2.95s`, printing:

```text
'AhmedShiuCycle.ahmed_shiu_conjecture_4_6_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'AhmedShiuCycle.theorem_1_1_a' depends on axioms: [propext, Classical.choice, Quot.sound]
'AhmedShiuCycle.theorem_1_1_b' depends on axioms: [propext, Classical.choice, Quot.sound]
'AhmedShiuCycle.theorem_1_1_c' depends on axioms: [propext, Classical.choice, Quot.sound]
'AhmedShiuCycle.theorem_1_1_c_of_leakInterlacing' depends on axioms: [propext, Classical.choice, Quot.sound]
'AhmedShiuCycle.theorem_1_2_a' depends on axioms: [propext, Classical.choice, Quot.sound]
'AhmedShiuCycle.theorem_1_2_b' depends on axioms: [propext, Classical.choice, Quot.sound]
'AhmedShiuCycle.theorem_1_2_c_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound]
'AhmedShiuCycle.theorem_1_2_c_singularLocus_p_eq_n' depends on axioms: [propext, Classical.choice, Quot.sound]
'AhmedShiuCycle.control1_minorPolyP_small' depends on axioms: [propext, Classical.choice, Quot.sound]
'AhmedShiuCycle.control2_disproof_n3_p2_and_n4_p3' depends on axioms: [propext, Classical.choice, Quot.sound]
'AhmedShiuCycle.control3_irreducible_and_nonlinear_p_eq_n_n4' depends on axioms: [propext, Classical.choice, Quot.sound]
'AhmedShiuCycle.control4_affirmative_n4_p3_both_subcases_and_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'AhmedShiuCycle.control5_dichotomy_both_truth_values' depends on axioms: [propext, Classical.choice, Quot.sound]
'AhmedShiuCycle.esymmOf_insert' depends on axioms: [propext, Classical.choice, Quot.sound]
'AhmedShiuCycle.esymmOf_erase_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'AhmedShiuCycle.esymmOf_erase_sub_erase' depends on axioms: [propext, Classical.choice, Quot.sound]
'AhmedShiuCycle.esymmOf_union_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'AhmedShiuCycle.prod_X_add_C_eq_sum_esymmOf' depends on axioms: [propext, Classical.choice, Quot.sound]
'AhmedShiuCycle.pderiv_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
'AhmedShiuCycle.pderiv_esymmOf' depends on axioms: [propext, Classical.choice, Quot.sound]
'AhmedShiuCycle.det_esymmOf_erase_matrix' depends on axioms: [propext, Classical.choice, Quot.sound]
'AhmedShiuCycle.charpoly_compartmentalMatrix_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'AhmedShiuCycle.jacobian_eq_partial_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
'AhmedShiuCycle.mem_singularLocus_iff_exists_nullvec' depends on axioms: [propext, Classical.choice, Quot.sound]
'AhmedShiuCycle.rank_eq_card_of_submatrix_det_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'AhmedShiuCycle.genericallyLocallyIdentifiable_imp_isLeakInterlacing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'AhmedShiuCycle.mulVec_eq_zero_of_exitRate_cancel' depends on axioms: [propext, Classical.choice, Quot.sound]
'AhmedShiuCycle.boundary_nullvector_at_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'AhmedShiuCycle.three_column_nullvector' depends on axioms: [propext, Classical.choice, Quot.sound]
'AhmedShiuCycle.four_column_nullvector' depends on axioms: [propext, Classical.choice, Quot.sound]
'AhmedShiuCycle.minorPolyP_eval_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'AhmedShiuCycle.minorPolyP_succ_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
'AhmedShiuCycle.posWitnessZ_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'AhmedShiuCycle.posWitnessZ_mem_hyperplane' depends on axioms: [propext, Classical.choice, Quot.sound]
'AhmedShiuCycle.posWitnessZ_minor_det_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 5. Hygiene Verification

All static hygiene checks passed with zero violations:

```bash
# Forbidden code tokens across all 7 library .lean files and audit script (0 hits)
grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|partial[[:space:]]+def|set_option)\b|@\[extern' \
  AhmedShiuCycle.lean AhmedShiuCycle/ scripts/audit_axioms.lean

# Em-dash (U+2014) check across all .lean and .md files (0 hits)
python3 -c 'import pathlib; hits=[f for f in list(pathlib.Path(".").rglob("*.lean"))+list(pathlib.Path(".").rglob("*.md")) if ".lake" not in f.parts and "\u2014" in f.read_text()]; print("em_dash_hits:", len(hits))'

# Line count gate on STATEMENT_CHECK.md (< 60 lines)
wc -l STATEMENT_CHECK.md
```
