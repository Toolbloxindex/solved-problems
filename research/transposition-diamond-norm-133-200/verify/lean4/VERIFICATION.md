# Verification Report: Lean 4 Formalization of Transposition 0.6578 (IQOQI Open Quantum Problem #37)

## Summary

This repository contains a complete, end-to-end, machine-checked Lean 4 formalization of:

> *"A Uniform 0.6578 Transposition Bound for Trace-Annihilating Quantum Perturbations and Unitary Maximizer Classification (Version 2.0)"*
> (`paper.tex`, Zenodo 25344657, Concept DOI 25294621)

Verification status:
- **Lean toolchain**: `leanprover/lean4:v4.37.0-rc1`
- **Mathlib4**: `leanprover-community/mathlib4` pinned at commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`
- **Strict compiler flags**: `moreLeanArgs = ["-DwarningAsError=true"]`, `autoImplicit = false`, `relaxedAutoImplicit = false`
- **Full library build**: `lake build` succeeds with exit code `0`, `0` errors, and `0` warnings (`6469 jobs`)
- **Axiom check build**: `lake build TranspositionAlpha.AxiomsCheck` succeeds with exit code `0`, `0` errors, and `0` warnings (`6470 jobs`)
- **Soundness**: `0` occurrences of `sorry`, `admit`, custom `axiom`, or `native_decide` across all 18,779 lines of Lean 4 code
- **Axioms used**: every single one of the 74 audited theorems depends exclusively on the three standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`)
- **Typography check**: `0` Unicode em dashes (`U+2014`) and `0` triple hyphens across all `.lean`, `.toml`, and `.md` files

## Module Architecture and Line Counts

| Module | Lines | Mathematical Content |
| -- | -- | -- |
| `TranspositionAlpha.lean` | 14 | Root library entry point publicly importing all 12 library modules |
| `TranspositionAlpha/MatrixAnalysis.lean` | 1,977 | Schatten 1, 2, and infinity norms, spectral functional calculus (`sqrtMat`, `absMat`, `posPartMat`, `negPartMat`, `signMat`, `suppProj`, `pinv`, `pinvSqrt`, `pinvFourth`), Löwner order and operator monotonicity `sqrtMat_mono`, SVD, polar decomposition, unitary equivalence from Gram equality |
| `TranspositionAlpha/Bipartite.lean` | 1,267 | Bipartite operations (`partialTranspose`, `partialTrace₁`, `partialTrace₂`, `swapFactors`, `ampliate`, `transposeMap`, `swapMat`, `maxEntangled`), single-pure-state partial transpose identity Eq. (3.2), map classes (`IsHermiticityPreserving`, `IsTraceAnnihilating`, `IsHPTA`, `IsCPTP`, `adUnitary`), diamond norm, and all problem constants (`tVal`, `kVal`, `alphaUnitary`, `alphaCPTP`, `alphaHPTA`, `alphaCPTPStar`, `alphaHPTAStar`, `beta`, `betaOne`, `betaRankTwo`) |
| `TranspositionAlpha/Reduction.lean` | 1,892 | Section 2 (`prop:reduction`): pure-state and ancilla-dimension diamond-norm reduction, CPTP realization via Kraus operators including singular marginals `R`, `alphaCPTP d = betaOne d`, `alphaHPTA d = beta d`, and exact qubit identities (`d = 2`, all constants equal `1/2`, attained by every non-identity qubit unitary) |
| `TranspositionAlpha/Unitary.lean` | 2,460 | Section 3 (`prop:two-pure`) and Remark 4.2 (`rem:fourier-dual`): skew-Toeplitz discrete sign matrix spectrum `t_d = cot(pi/(2d))`, strict monotonicity and limit `k_d -> 2/pi`, sharp two-purification inequality `2 t_d ‖a‖^2`, `alphaUnitary d = kVal d`, `betaRankTwo d = kVal d`, and fixed-witness Fourier dual certificate |
| `TranspositionAlpha/UnitaryClass.lean` | 1,982 | Section 3 (`prop:unitary-class`): exact individual unitary diamond norms `2 lambda_max(Sigma_sin)` and `2 sqrt(1 - nu^2)`, rank-two extremizer classification for `d >= 3`, and rotated regular `d`-gon unitary maximizer classification for `d >= 3` |
| `TranspositionAlpha/Optimality.lean` | 895 | Section 4 (`prop:hb`): existence of a normalized optimizer `X = P - Q`, finite-dimensional Hahn-Banach separation `H = K + I ⊗ Lambda`, minimax identity `beta_minimax_identity`, and marginal identity plus Cauchy-Schwarz inequality |
| `TranspositionAlpha/Quadratic.lean` | 1,388 | Section 5 (`lem:discrepancy`, `prop:quad`): leading-vector extraction (`LeadingData`), Hilbert-Schmidt purity bounds, operator bound and `h` upper bound, discrepancy estimates, raw and strengthened quadratic leading-vector discrepancy inequalities |
| `TranspositionAlpha/ScalarBounds.lean` | 1,377 | Section 6 (`prop:scalar-cert`, `prop:finite-d`, Tables 2 and 3): elementary scalar quadratic certificates (`d = 3, 4, 5, 6` and uniform `0.66196`), fractional-part lower bound on `ell`, zeta-strengthened bounds, and pure-kernel `decide` verification of all 188 dyadic interval certificates proving `beta 3 < 0.63275 < 2/pi`, `beta 4 < 0.64568`, `beta 5 < 0.65122`, and `beta 6 < 0.65402` |
| `TranspositionAlpha/SecondMoment.lean` | 3,758 | Sections 7.1 and 7.2 (`lem:weighted-res`, `lem:lower-T`, `lem:upper-T`, Eqs. 7.4, 7.6, 7.7): normalized trace and left unitary conjugation, weighted residual bound (Lemma 7.1), lower bound on `tau(Y^2 T)` (Lemma 7.2), exact sum expansion Eq. (7.4), all five group upper bounds for both `N_1` and `N_2` (Lemma 7.3), coupled `(s, ell, h)` inequality Eq. (7.7), and monotone slope reduction to `(s, h_*(s), l(h_*(s)))` |
| `TranspositionAlpha/Bernstein.lean` | 320 | Section 7.3 (`subsec:bernstein`, Table 4): denominator-cleared degree-8 polynomials `PN1` and `PN2`, exact rational power-basis and degree-8 Bernstein-basis identities on `[0, 213/2000]` and `[213/2000, 1/5]`, certification of all 18 Table 4 `floor(10^6 c_j)` values, and the universal strict bound `beta d < 3289/5000 = 0.6578` for all `d >= 2` |
| `TranspositionAlpha/Consequences.lean` | 1,138 | Section 8 (`cor:converse`, `rem:hw`, `cor:neg`, `rem:nomarginal`): channel tensor products and tensor powers, CPTP preservation of `Theta ∘ D ∘ Theta`, diamond-norm submultiplicativity, triangle-inequality Holevo-Werner converse and `[2500/3289, pi/4]` threshold bracket, direct `eps < 1` swap-test converse, shared-marginal negativity and logarithmic negativity continuity (either subsystem), and saturation `d / sqrt 2` without a shared marginal in every even dimension `d = 2m` |
| `TranspositionAlpha/Main.lean` | 206 | Master Theorem 1 (`thm:main`): Eq. (1.1), Parts (i), (ii), (iii), combined `theorem_1`, and Abstract gap closure (`> 69.95%`) |
| `TranspositionAlpha/AxiomsCheck.lean` | 105 | Complete `#print axioms` audit across all 74 top-level theorems |
| **Total** | **18,779** | **Complete paper formalization** |

## Exact Build Commands and Results

### 1. Full Library Build

```bash
lake build
```

Output:
```text
Build completed successfully (6469 jobs).
```

### 2. Complete Axiom Audit

```bash
lake env lean -DwarningAsError=true TranspositionAlpha/AxiomsCheck.lean
```

Exit code: `0`. Full output (all 74 declarations):

```text
'TranspositionAlpha.theorem_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.main_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.main_part_i' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.main_part_ii' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.main_part_iii' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.gap_closed_gt_6995_percent' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.alphaHPTA_eq_beta' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.alphaCPTP_eq_betaOne' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.diamondNorm_eq_one_of_isCPTP' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.diamondNorm_transposeMap' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.qubit_traceNorm_partialTranspose_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.qubit_transpositionRatio_eq_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.qubit_unitary_transpositionRatio_eq_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.qubit_constants_eq_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.traceNorm_partialTranspose_pureState' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.opNorm_hermSignMat' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.traceNorm_partialTranspose_pureState_sub_unitary' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.transpositionRatio_unitary_le_kVal' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.fourierUnitary_attains_kVal' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.alphaUnitary_eq_kVal' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.betaRankTwo_eq_kVal' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.kVal_lt_two_div_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.kVal_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.tendsto_kVal' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.diamondNorm_transpose_id_sub_adUnitary' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.diamondNorm_id_sub_adUnitary' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.two_pure_equality_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.rankTwo_extremizer_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.unitary_maximizer_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.fourier_fixed_witness_dual_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.exists_beta_optimizer' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.exists_hahn_banach_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.hahn_banach_optimality' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.beta_minimax_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.marginal_identity_and_cauchy_schwarz' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.LeadingData.hs_purity_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.LeadingData.op_bound_and_h_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.LeadingData.discrepancy_estimates' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.LeadingData.quadratic_discrepancy_raw' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.LeadingData.quadratic_discrepancy_inequality' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.exists_leadingData' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.beta_lt_of_scalar_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.scalar_cert_d3' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.scalar_cert_d4' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.scalar_cert_d5' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.scalar_cert_d6' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.scalar_cert_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.frac_ell_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.zeta_strengthened_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.beta_lt_of_cert_list' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.finite_bound_d3' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.finite_bound_d4' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.finite_bound_d5' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.finite_bound_d6' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.SMData.weighted_res_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.SMData.lower_T_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.SMData.Y2T_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.SMData.upper_T_GN_le_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.SMData.coupled_s_ell_h_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.SMData.GN_at_hstar_le_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.exists_s_GN_at_hstar_le_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.PN2_pos_on_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.PN1_pos_on_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.table4_bernstein_floors' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.beta_lt_3289_div_5000' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.transpose_conj_isCPTP' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.diamondNorm_comp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.diamondNorm_tensorProd_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.diamondNorm_tensorPow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.holevo_werner_triangle_converse' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.holevo_werner_threshold_bracket' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.holevo_werner_direct_swap_converse' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.shared_marginal_negativity_continuity' depends on axioms: [propext, Classical.choice, Quot.sound]
'TranspositionAlpha.necessity_of_shared_marginal' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Proof Engineering Note Caught During Formalization

In Section 7.2 (`lem:upper-T`, Group 1, `paper.tex` line 608), the prose writes that orthogonality `tau(A_+^* A_-) = 0` yields `tau(B U A) = 0`, and rewrites `F_{--} = tau(U B^2) = tau(B U (B - A))`. Since `A_+ = A` and `A_- = U B`, orthogonality actually gives `tau(A U B) = tau(U B A) = 0`, so `F_{--} = tau(U B^2) = tau(U B (B - A))`. Because `‖U B‖_infty = ‖B‖_infty <= sqrt(M)`, the bound `|F_{--}| <= sqrt(M) |A - B|_1` and all downstream inequalities hold verbatim, and the corrected identity is proved in `TranspositionAlpha/SecondMoment.lean` (`SMData.group1_bound`).
