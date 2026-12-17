# Lean 4 Verification Report: Refined BMV Lower Bound (IQOQI Problem #40)

This directory contains a complete, zero-sorry, zero-warning, standard-axioms-only Lean 4 formalization of:

> *"The Refined Bessis-Moussa-Villani Lower Bound for All Three-Letter Bidegrees and Bidegree (4,4) in Every Dimension"* (`../../paper.tex`, Zenodo 25361586 (v2.0; Concept DOI 10.5281/zenodo.25344300))

## 1. Toolchain and Compiler Configuration

- **Lean toolchain** (`lean-toolchain`): `leanprover/lean4:v4.37.0-rc1`
- **Mathlib dependency**: Mathlib4 (`https://github.com/leanprover-community/mathlib4`, rev `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`)
- **Strict build flags** (`lakefile.toml`):
  - `moreLeanArgs = ["-DwarningAsError=true"]`
  - `autoImplicit = false`
  - `relaxedAutoImplicit = false`
- **Build command**: `lake build`
- **Build result**: `Build completed successfully (6459 jobs).` (exit code `0`, `0` errors, `0` warnings)

## 2. Module Inventory and Line Counts

| Module | Lines | Scope Formalized |
| -- | -- | -- |
| `RefinedBMV/Basic.lean` | 2404 | `wordProd`, `wordSum`, `wordAvg`, `matRpow`, `altTrace`, unitary invariance, swap symmetry, commuting case, continuity in `A + eps I`, `compCount`, `compositions`, `homSym`, `defectD`, Eq. (2.1) `spectral_expansion`, cases `m = 1` and `m = 2` (with equality iff `A B = B A`), `IsPSDKernel` closure properties (including Cauchy kernel `1/(x+y)`), Schur product positivity, and Lemma 2.1 (`three_letter_anchor_kernel_criterion`) |
| `RefinedBMV/Case33.lean` | 343 | Proposition 3.1: three-line Cauchy kernel `K33`, polynomial identity `K33_cyclic_split`, PSDness `K33_isPSDKernel`, trace inequality `bmv_33`, and Lemma 9.1 for `n = 3` (`exp_decay_linear_independent`, `K33_lower_posDef`) |
| `RefinedBMV/Case44.lean` | 837 | Proposition 3.2 and Corollary 1.1: explicit 5x5 integer Gram matrix `M44`, exact rational LDL^T factorization with pivots `[6, 23/6, 204/23, 91/51, 66/91]` (leading principal minors `[6, 23, 204, 364, 264]`), `M44_posDef`, 84-monomial quartic splitting `eq_44_split`, opposite-vertex PSD kernel, `bmv_44_hermitian` (arbitrary Hermitian `B`), block decomposition `bmv_block_split`, and `bmv_44_hermitian_eq_iff` |
| `RefinedBMV/KernelRule.lean` | 1244 | Lemma 4.1: Riemann-sum 2D integral PSD preservation, `intervalIntegral_finset_sum`, monotone `min`/`max` kernels, Lemma 4.1(i) `isPSDKernel_of_left_int_rule`, Lemma 4.1(ii) `isPSDKernel_of_right_int_rule`, and truncated positive-part Gram identity `trunc_posPart_gram_eq_double_integral` |
| `RefinedBMV/SplitM3.lean` | 825 | Section 5: parameters `pVal`, `NVal`, `deltaVal`, `cVal`, auxiliary functions `F_m3`, `g_m3`, `h_m3`, symmetric kernels `Z_ker` and `X_ker`, Proposition 5.1 (`ordered_three_letter_splitting`), and Remark 5.2 (`K_m3`, `K_m3_isPSDKernel`, `K_m3_cyclic_split`) |
| `RefinedBMV/UpperAnchorZ.lean` | 2045 | Proposition 6.1: exact degree-12 Taylor polynomial `A12` with all three shift-chart nonnegativity certificates (`A12_nonneg`, `varphi_nonneg`), alternating-sign derivatives of `H, L, P`, strict positivity `jM_pos_on_Ioo`, three applications of Lemma 4.1(ii) yielding `Z_ker_isPSDKernel`, continuous extension `Z_ext`, `tendsto_Z_ker_to_Z_ext`, and truncated Gram lower bound `Z_ext_sub_trunc_gram_isPSDKernel` |
| `RefinedBMV/LowerAnchorX.lean` | 1098 | Proposition 7.1: formal `ratSW` symbolic differentiation engine, Case 1 (`4 <= n <= 12`, `c = 0`), Case 2 (`n >= 13`, `c = 19/(200 p)`), exact Table 2 expansions `U0_eq_table2` and `U1_eq_table2`, square completion `Dstar_pos`, factorization `U2_eq_factor`, three applications of Lemma 4.1(i) yielding `X_ker_isPSDKernel`, and full `m = 3, n >= 4` trace inequality `bmv_n3` |
| `RefinedBMV/ALT.lean` | 1798 | Section 8: exterior/compound matrices `compound` with Cauchy-Binet multiplicativity, operator monotonicity of `X^theta` via `CFC.rpow_le_rpow`, Weyl weak log-majorization, Lemma 8.1 (`alt_trace_mono`), letter reversal `altTrace_le_swap`, Theorem 1(i) inequality `bmv_E_main`, matrix exponential `matExp` with `matExp_eq_normedSpace_exp`, Lie-Trotter trace limit `tendsto_lie_trotter_trace`, and Theorem 1(ii) inequality `bmv_L_main` |
| `RefinedBMV/Equality.lean` | 1371 | Section 9: left-to-right peeling `posPart_linear_independent`, Lemma 9.1 for `n >= 4` (`Z_ext_posDef`, `K_m3_lower_posDef`), Schur-product positive-definite vector annihilation `posDef_schur_vector_zero`, top-eigenspace reduction and dimension induction `bmv_m3_eq_iff`, complete equality characterization for `(E)` (`bmv_E_eq_iff`) and `(L)` (`bmv_L_eq_iff`) |
| `RefinedBMV/Main.lean` | 150 | Publication-ready wrappers for `Matrix (Fin d) (Fin d) C`: `refined_bmv_theorem1_part1`, `refined_bmv_theorem1_part2`, `refined_bmv_theorem1_part2_normedSpace_exp`, `refined_bmv_total_degree_le_eight`, `refined_bmv_44_hermitian`, `refined_bmv_33` |
| `RefinedBMV.lean` | 12 | Umbrella library root importing all 10 modules |
| `RefinedBMV/AxiomsCheck.lean` | 31 | Standalone `#print axioms` audit across all 26 top-level theorems and numbered results |
| **Total** | **12158** | Complete end-to-end formalization |

## 3. Axiom Audit (`#print axioms`)

Command executed:

```bash
lake env lean RefinedBMV/AxiomsCheck.lean
```

Exact output (exit code `0`):

```text
'RefinedBMV.refined_bmv_theorem1_part1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RefinedBMV.refined_bmv_theorem1_part2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RefinedBMV.refined_bmv_theorem1_part2_normedSpace_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RefinedBMV.refined_bmv_total_degree_le_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
'RefinedBMV.refined_bmv_44_hermitian' depends on axioms: [propext, Classical.choice, Quot.sound]
'RefinedBMV.refined_bmv_33' depends on axioms: [propext, Classical.choice, Quot.sound]
'RefinedBMV.spectral_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
'RefinedBMV.three_letter_anchor_kernel_criterion' depends on axioms: [propext, Classical.choice, Quot.sound]
'RefinedBMV.bmv_33' depends on axioms: [propext, Classical.choice, Quot.sound]
'RefinedBMV.bmv_44_hermitian' depends on axioms: [propext, Classical.choice, Quot.sound]
'RefinedBMV.bmv_44_hermitian_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RefinedBMV.isPSDKernel_of_left_int_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
'RefinedBMV.isPSDKernel_of_right_int_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
'RefinedBMV.ordered_three_letter_splitting' depends on axioms: [propext, Classical.choice, Quot.sound]
'RefinedBMV.Z_ker_isPSDKernel' depends on axioms: [propext, Classical.choice, Quot.sound]
'RefinedBMV.X_ker_isPSDKernel' depends on axioms: [propext, Classical.choice, Quot.sound]
'RefinedBMV.bmv_n3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RefinedBMV.alt_trace_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'RefinedBMV.tendsto_lie_trotter_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
'RefinedBMV.bmv_E_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'RefinedBMV.bmv_L_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'RefinedBMV.K33_lower_posDef' depends on axioms: [propext, Classical.choice, Quot.sound]
'RefinedBMV.K_m3_lower_posDef' depends on axioms: [propext, Classical.choice, Quot.sound]
'RefinedBMV.bmv_m3_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RefinedBMV.bmv_E_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RefinedBMV.bmv_L_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Every single checked theorem depends strictly on Lean's three standard logical axioms `{propext, Classical.choice, Quot.sound}`:
- Zero `sorryAx`
- Zero `Lean.ofReduceBool` / `Lean.trustCompiler` (no `native_decide`)
- Zero custom `axiom` declarations

## 4. Source Hygiene Audit

Automated grep audit across all `.lean` files and `lakefile.toml`:
- `\bsorry\b | \baxiom\b | \bnative_decide\b | \badmit\b`: **0 matches**
- Em dashes (U+2014): **0 matches**
- Triple hyphens: **0 matches**
