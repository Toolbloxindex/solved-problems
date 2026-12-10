# Lean 4 Verification Report: Resolution of Matsui Conjectures 1 and 2 (Multi-State ASEP)

## 1. Executive Summary

This standalone Lean 4 formalization provides a complete, machine-checked, zero-`sorry` proof resolving **Conjectures 1 and 2** of **Chihiro Matsui**, *"Multi-state asymmetric simple exclusion processes"*, *J. Stat. Phys.* 158(1) (2015), 158-191 (`doi:10.1007/s10955-014-1121-9`, `arXiv:1311.7473v3`).

From first principles over Mathlib4, the formalization establishes every theorem, lemma, proposition, corollary, and concrete non-vacuity control of the paper:

1. **Singularity-Free `q`-Binomial Calculus & Triangular Inversion (`MatsuiMultistateASEP/QBinom.lean`):** Defines `qIntNat`, `qInt`, `qFact`, `qBinom`, `qBinomInt`, boundary functionals `L_si` and `L_top`, and extreme-ray weights `extremeRay`, proving Lemma 2.1 (`lemma2_1_cauchy_qbinom`, `lemma2_1_subset_qbinom`, `lemma2_1_alt_qbinom_zero`) and Lemma 5.1 (`lemma5_1_triangular_inversion`, `lemma5_1_top_duality`, `conical_expansion_of_L_top`) uniformly for all `q > 0`, including `q = 1`.
2. **Fused Spin-`l/2` Temperley-Lieb Generators (`MatsuiMultistateASEP/FusedTL.lean`):** Constructs the `q`-symmetrizer `Y_sym`, the `r^2`-generator diamond word `diamondOp`, the nested-arch operator `nestedArchOp`, the fused generator `fusedE`, similarity-conjugated generator `fusedM`, Matsui's `l`-parameter family `combM`, and faithful Markov generator predicates `IsMarkovGen` and `IsStrictlyPosGen`. Proves Proposition 2.2 (`prop2_2_diamond_nested`), Proposition 2.3 (`prop2_3_closed_form`, `prop2_3_zero_col_sum`), and Corollary 2.4 (`cor2_4_q_inv_swap`).
3. **Exact Boundary Transition Rates & Disproof of Conjecture 1 (`MatsuiMultistateASEP/Conj1Disproof.lean`):** Formalizes Matsui's Conjecture 1 inequalities verbatim (`matsuiConj1Ineqs`), proves Theorem 1(a) (`theorem1a_exact_boundary`, `exact_top_row_boundary`), evaluates Matsui's Eq. (35) on the geometric family (`matsui_eq35_geom_eval`), and proves Theorem 1(b) (`theorem1b_disproof_conj1`): for every `l >= 2`, `0 < q < 1`, and `gamma in (q^l, 1)`, `c_r = gamma^(r-1)` strictly satisfies all Conjecture 1 inequalities while producing a strictly negative off-diagonal transition rate `<0, 2 | M | 1, 1> < 0`, violating `IsMarkovGen`.
4. **Quantum-Group Centralizer & Exact Braid-Fusion Identity (`MatsuiMultistateASEP/BraidFusion.lean`):** Defines the `U_q(sl_2)` generators (`E`, `F`, `K`, `K⁻¹`) and centralizer `EndUq` on `Sym_q^l ⊗ Sym_q^l`, the Hecke generator `heckeT`, and the `m^2`-crossing rectangular braid `rectBraid` / `fusedBraid`. Gives a uniform all-`q > 0` (including `q = 1`) proof of Lemma 4.1 (`lemma4_1_end_uq_finrank`), Lemma 4.2 (`lemma4_2_fusedE_column_0l`, `endUq_eq_span_fusedE`), Lemma 4.3 (`lemma4_3_single_path_braid`), Theorem 2 (`theorem2_braid_fusion_identity`), and elementwise nonnegativity for `0 < q <= 1` (`heckeT_nonneg`, `rectBraid_nonneg`).
5. **Exact Simplicial Positivity Cone & Isotropic Limit (`MatsuiMultistateASEP/PositivityCone.lean`):** Proves the exact extreme-ray braid identity (`theorem3c_extreme_ray_braid`), Theorem 3 (`theorem3_simplicial_positivity_cone`) uniformly for all `l >= 1` and `q > 0` via `qt = min q q⁻¹`, irredundancy of every top-row facet (`theorem3_irredundancy`), redundancy of all lower boundary facets (`theorem3_lower_facets_redundant`), and Corollary 5.2 (`cor5_2_q1_hypergeom_kernel`) for the isotropic `q = 1` hypergeometric kernel.
6. **Exact `q -> 0+` TASEP Limit, Resolution of Conjecture 2 & Mirror Limit (`MatsuiMultistateASEP/TASEPLimit.lean`):** Proves Lemma 6.1 (`lemma6_1_valuation`), Theorem 4(a) (`theorem4a_tasep_convergence`: exact `O(q^2)` convergence to `tasepLimitM`), Theorem 4(b) (`theorem4b_tasep_monotone_simplex`: sharp monotone simplex `a_1 > ... > a_l > 0`; `theorem4b_disproof_conj2_controllability` for normalized `l >= 3`; `theorem4b_disproof_conj2_unnormalized` for `l >= 2`), Theorem 4(c) (`theorem4c_facet_convergence`, `theorem4c_batch_rays_and_decomp`), and Corollary 6.2 (`cor6_2_mirror_tasep`: mirror `q -> +infty` rightward-hopping TASEP).
7. **Non-Vacuity Controls & Headline Resolution (`MatsuiMultistateASEP/NonVacuity.lean`):** Verifies Matsui Proposition 2 at `l = 2` (`control_l2_matsui_prop2`), exact `q = 1/2` rational counterexamples for `l = 2, 3` (`control_ce_l2_half`, `control_ce_l3_half`), explicit `l = 3` simplicial cone rays and lower-facet redundancy (`control_l3_simplicial_cone`), `l = 2, 3` TASEP witnesses (`control_tasep_witnesses`), and the combined headline theorem `matsui_conjectures_1_and_2_resolution`.

| Verification Criterion | Result |
|---|---|
| Lean 4 Toolchain | `leanprover/lean4:v4.33.1` |
| Mathlib4 Revision | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Compiler Strictness | `-DwarningAsError=true` across library and `scripts/audit_axioms.lean` |
| Total Library LOC (8 `.lean` files) | `11,243` LOC (`11,300` LOC including `scripts/audit_axioms.lean`) |
| Clean Rebuild Time (`rm -rf .lake/build`, 2 threads) | `59.676s` (`3,015` Lake jobs, exit code `0`, `0` warnings) |
| Audit Script Time (`scripts/audit_axioms.lean`) | `2.603s` (exit code `0`, `0` warnings) |
| Total Clean Verification Time | `62.279s` |
| Kernel Axioms (`#print axioms`, 40 declarations) | Strictly `[propext, Classical.choice, Quot.sound]` |
| Forbidden Token Scan (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `@[extern`, `partial def`, `set_option`) | `0` hits across all library files |
| Em-Dash Scan (`U+2014`) & Local-Path Scan | `0` hits across all `.lean` and `.md` files |

---

## 2. Reproducing the Verification

From the project root directory (with `lean-toolchain` pinned to `leanprover/lean4:v4.33.1` and `lake-manifest.json` pinned to Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`):

```bash
rm -rf .lake/build
LEAN_NUM_THREADS=2 nice -n 10 lake build MatsuiMultistateASEP --offline
LEAN_NUM_THREADS=2 nice -n 10 lake env lean -DwarningAsError=true scripts/audit_axioms.lean
```

Note: `lakefile.toml` enforces `moreLeanArgs = ["-DwarningAsError=true"]` on `MatsuiMultistateASEP`. If reproducing against a freshly downloaded Mathlib cache instead of a pre-populated local package cache, remove the `packagesDir` line in `lakefile.toml` and drop `--offline`.

---

## 3. Module Inventory & LOC

| File | LOC | Mathematical Role |
|---|---:|---|
| `MatsuiMultistateASEP/QBinom.lean` | 1,226 | Singularity-free `qIntNat`, `qInt`, `qFact`, `qBinom`, `qBinomInt`, `L_si`, `L_top`, `extremeRay`, Lemma 2.1, Lemma 5.1, and `conical_expansion_of_L_top`. |
| `MatsuiMultistateASEP/FusedTL.lean` | 2,858 | Spin-`l/2` fused Temperley-Lieb generators `fusedE`, `fusedM`, `combM`, `IsMarkovGen`, `IsStrictlyPosGen`, Propositions 2.2-2.3, and Corollary 2.4. |
| `MatsuiMultistateASEP/Conj1Disproof.lean` | 304 | Verbatim `matsuiConj1Ineqs`, Theorem 1(a) (`theorem1a_exact_boundary`), geometric evaluation (`matsui_eq35_geom_eval`), and Theorem 1(b) (`theorem1b_disproof_conj1`). |
| `MatsuiMultistateASEP/BraidFusion.lean` | 3,619 | `U_q(sl_2)` centralizer `EndUq`, uniform all-`q > 0` Lemma 4.1, Lemma 4.2, Lemma 4.3, Theorem 2 (`theorem2_braid_fusion_identity`), and `heckeT_nonneg` / `rectBraid_nonneg`. |
| `MatsuiMultistateASEP/PositivityCone.lean` | 1,332 | Theorem 3 (`theorem3c_extreme_ray_braid`, `theorem3_simplicial_positivity_cone`, `theorem3_irredundancy`, `theorem3_lower_facets_redundant`) and Corollary 5.2 (`cor5_2_q1_hypergeom_kernel`). |
| `MatsuiMultistateASEP/TASEPLimit.lean` | 1,519 | Lemma 6.1 (`lemma6_1_valuation`), Theorem 4(a)-(c) (`theorem4a_tasep_convergence`, `theorem4b_tasep_monotone_simplex`, `theorem4b_disproof_conj2_controllability`, `theorem4b_disproof_conj2_unnormalized`, `theorem4c_facet_convergence`, `theorem4c_batch_rays_and_decomp`), and Corollary 6.2 (`cor6_2_mirror_tasep`). |
| `MatsuiMultistateASEP/NonVacuity.lean` | 378 | Concrete controls (`control_l2_matsui_prop2`, `control_ce_l2_half`, `control_ce_l3_half`, `control_l3_simplicial_cone`, `control_tasep_witnesses`) and combined headline theorem `matsui_conjectures_1_and_2_resolution`. |
| `MatsuiMultistateASEP.lean` | 7 | Root library aggregator importing all 7 submodules. |
| `scripts/audit_axioms.lean` | 57 | Standalone `#print axioms` audit covering all 40 exported main theorems, lemmas, corollaries, and controls. |
| **Total** | **11,300** | (`11,243` library LOC + `57` audit script LOC) |

---

## 4. Exact Kernel Axiom Audit (`scripts/audit_axioms.lean`)

Running `LEAN_NUM_THREADS=2 nice -n 10 lake env lean -DwarningAsError=true scripts/audit_axioms.lean` exited with code `0`, `0` warnings, in `2.603s`, printing:

```text
'MatsuiMultistateASEP.lemma2_1_cauchy_qbinom' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatsuiMultistateASEP.lemma2_1_subset_qbinom' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatsuiMultistateASEP.lemma2_1_alt_qbinom_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatsuiMultistateASEP.lemma5_1_triangular_inversion' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatsuiMultistateASEP.lemma5_1_top_duality' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatsuiMultistateASEP.conical_expansion_of_L_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatsuiMultistateASEP.prop2_2_diamond_nested' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatsuiMultistateASEP.prop2_3_closed_form' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatsuiMultistateASEP.prop2_3_zero_col_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatsuiMultistateASEP.cor2_4_q_inv_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatsuiMultistateASEP.theorem1a_exact_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatsuiMultistateASEP.exact_top_row_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatsuiMultistateASEP.matsui_eq35_geom_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatsuiMultistateASEP.theorem1b_disproof_conj1' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatsuiMultistateASEP.lemma4_1_end_uq_finrank' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatsuiMultistateASEP.lemma4_2_fusedE_column_0l' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatsuiMultistateASEP.endUq_eq_span_fusedE' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatsuiMultistateASEP.lemma4_3_single_path_braid' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatsuiMultistateASEP.theorem2_braid_fusion_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatsuiMultistateASEP.heckeT_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatsuiMultistateASEP.rectBraid_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatsuiMultistateASEP.theorem3c_extreme_ray_braid' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatsuiMultistateASEP.theorem3_simplicial_positivity_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatsuiMultistateASEP.theorem3_irredundancy' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatsuiMultistateASEP.theorem3_lower_facets_redundant' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatsuiMultistateASEP.cor5_2_q1_hypergeom_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatsuiMultistateASEP.lemma6_1_valuation' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatsuiMultistateASEP.theorem4a_tasep_convergence' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatsuiMultistateASEP.theorem4b_tasep_monotone_simplex' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatsuiMultistateASEP.theorem4b_disproof_conj2_controllability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MatsuiMultistateASEP.theorem4b_disproof_conj2_unnormalized' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatsuiMultistateASEP.theorem4c_facet_convergence' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatsuiMultistateASEP.theorem4c_batch_rays_and_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatsuiMultistateASEP.cor6_2_mirror_tasep' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatsuiMultistateASEP.control_l2_matsui_prop2' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatsuiMultistateASEP.control_ce_l2_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatsuiMultistateASEP.control_ce_l3_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatsuiMultistateASEP.control_l3_simplicial_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatsuiMultistateASEP.control_tasep_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatsuiMultistateASEP.matsui_conjectures_1_and_2_resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 5. Hygiene Scans

All hygiene checks returned zero matches across the entire formalization and documentation:

```bash
grep -rn $'\xe2\x80\x94' MatsuiMultistateASEP MatsuiMultistateASEP.lean scripts STATEMENT_CHECK.md VERIFICATION.md
grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|set_option)\b|@\[extern|partial def' MatsuiMultistateASEP MatsuiMultistateASEP.lean
wc -l STATEMENT_CHECK.md   # 54 lines (< 60)
```
