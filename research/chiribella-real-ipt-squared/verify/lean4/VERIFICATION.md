# Verification Report: `RealIPT2` (Lean 4.33.1)

## Summary

- **Target:** Conjecture 9.7 (Section 9.1) of Giulio Chiribella, Kenneth R. Davidson, Vern I. Paulsen, and Mizanur Rahaman, *"Positive maps and entanglement in real Hilbert spaces"*, *Ann. Henri Poincare* **24** (2023), `arXiv:2207.02510v2`, together with Christandl's `PPT^2` Conjecture (2012).
- **Outcome:** Disproved unconditionally in local dimension `n = 14`, and hence in every dimension `n ≥ 14`, over both `ℝ` and `ℂ`, via explicit real IPT maps `Φ_ε : M_14(ℝ) → M_14(ℝ)` and explicit trace-preserving real IPT (hence complex PPT) quantum channels `Θ_ε : M_14(ℝ) → M_14(ℝ)` (and block-pinched direct-sum extensions `Θ^{(n)}` for every `n ≥ 14`) whose squares are neither `ℂ`-entanglement breaking nor `ℝ`-entanglement breaking, lowering the single-channel record from `15` to `14`.
- **Toolchain:** `leanprover/lean4:v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
- **Compiler Flags:** `-DwarningAsError=true`, `autoImplicit = false`, `relaxedAutoImplicit = false`.
- **Clean Rebuild Timing:** `real 125.38s` (`user 386.07s`, `sys 14.82s`), `Build completed successfully (3316 jobs)`, `0` warnings, `0` errors.
- **Total Lean 4 LOC:** `9,259` lines (`9,125` library lines across `RealIPT2.lean` + 11 submodules, plus `134` lines in `scripts/audit_axioms.lean`).

## File Inventory

| File | LOC | Contents |
|---|---|---|
| `RealIPT2.lean` | 11 | Library root importing all 11 submodules |
| `RealIPT2/Defs.lean` | 900 | Real CP maps (`RealCPMap`), input-first Choi matrix `choi`/`choiC`, `IsRealIPT`, `IsComplexPPT`, `IsTracePreserving`, `IsComplexSeparable`/`IsRealSeparable`, `IsComplexEB`/`IsRealEB`, Gram IPT criterion, CDPR Prop. 9.2 (`CSEP ∩ IPT = RSEP`), local compression preserves separability |
| `RealIPT2/CertData.lean` | 243 | Exact integer certificate tables: `M_0, ..., M_3`, multiplication matrices `N_1, N_2, N_3` (cleared denominator `D_N`), characteristic polynomial `f`, and rational quotient reduction matrices |
| `RealIPT2/RabinCertData.lean` | 327 | Exact Rabin irreducibility and Bezout coprimality certificates for primes `p = 97`, `19`, and `43` |
| `RealIPT2/QuotientCertData.lean` | 46 | Exact integer Bezout witness proving disjointness of the 16 residual points from the singular line `ℓ` |
| `RealIPT2/LDLTCertData.lean` | 30 | Exact integer `LDL^T` factorization certificate for `F^*(I_6) ≻ 0` |
| `RealIPT2/BaseMap.lean` | 840 | `sym_gram_exact` (`M_iᵀ M_j = M_jᵀ M_i`), integer lifts `Utilde_int`/`Vtilde_int`, Hodge involution `K_hodge_int`, 15 Kraus operators `K_F`/`K_G`, `F_map_isRealIPT`, `G_map_isRealIPT`, `GF_map_isRealIPT`, `zero_overlap_block`, `kerZ_contains_Cin_tensor`, `kerZ_contains_singular` |
| `RealIPT2/CompactSep.lean` | 409 | Compactness of trace-1 complex separable states via Caratheodory's theorem on `S^{n-1} × S^{m-1}` (`isCompact_traceOneComplexSep`), threshold perturbation lemma (`exists_threshold_not_complexSeparable`) |
| `RealIPT2/DedekindGalois.lean` | 1,419 | Pure-kernel `ZMod p` polynomial arithmetic, Rabin irreducibility theorem (`irreducible_of_rabin`), Dedekind Frobenius cycle-type theorem (`exists_gal_frob_of_mod_p`), transitive `S_16` generation from `[16]`, `[1, 15]`, `[1, 2, 13]` (`perm_fin16_eq_top_of_16_15_13`) |
| `RealIPT2/RabinCerts.lean` | 708 | Pure-kernel verification of modular factorizations at `p = 97 ([16])`, `19 ([1, 15])`, `43 ([1, 2, 13])`, irreducibility of `f_rat`, and `gal_f_surjective_S16` (`Gal(f/ℚ) = S_16`) |
| `RealIPT2/QuotientGalois.lean` | 2,149 | Exact `5 × 3` matrix `Mtilde`, 10 maximal `3 × 3` minors, rank-15 leading degree-4 matrix `H` (no roots at infinity), `basisMk_span` and `finrank_A_quot = 16`, `f_rat_aeval_N1_zero`, `x_pt_disjoint_line`, `x_pt_singular`, `x_pt_in_kerZ`, `simultaneous_general_position_10`, `simultaneous_general_position_7` |
| `RealIPT2/GluingAndMain.lean` | 2,043 | Exact `LDL^T` proof of `Fstar_I6_posDef`, spectral inverse square root `T_TP`, witnesses `cert_witness_nonTP = 45` and `cert_witness_TP = 374`, 2D zero-overlap gluing (`10 + 6 - 2 = 14`), range-kernel obstruction (`9 + 6 = 15 < 16`) proving `MT_not_complex_separable`, trace-preserving absorbing-sink channel `Theta_TP`, exact compressed square identity `Theta_TP_sq_compress_choiC`, thresholds `exists_threshold_nonTP`/`exists_threshold_TP`, direct-sum extension `Theta_ext_counterexample` for every `n ≥ 14`, and Theorem 1.1 (`main_dim14_ipt2_counterexample`) |
| `scripts/audit_axioms.lean` | 134 | Standalone axiom and verbatim signature audit (52 `#print axioms` checks + 6 verbatim `example` signature checks) |

## Reproducible Verification Commands

```bash
rm -rf .lake/build
LEAN_NUM_THREADS=2 nice -n 10 lake build RealIPT2 --offline
LEAN_NUM_THREADS=2 nice -n 10 lake env lean -DwarningAsError=true scripts/audit_axioms.lean
```

## Hygiene Audit

- `sorry`: `0` occurrences
- `admit`: `0` occurrences
- Custom `axiom`: `0` occurrences
- `native_decide`: `0` occurrences
- `unsafe`: `0` occurrences
- `implemented_by`: `0` occurrences
- `@[extern`: `0` occurrences
- `partial def`: `0` occurrences
- `set_option`: `0` occurrences
- Unicode em dash (`U+2014`): `0` occurrences

## Axiom Audit Output (`scripts/audit_axioms.lean`, exit 0, 0 warnings)

All 52 audited declarations depend strictly on standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]` (with `cert_witness_nonTP` and `cert_witness_TP` depending only on `[propext, Quot.sound]`), with zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, and zero `sorryAx`:

```text
'RealIPT2.main_dim14_ipt2_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.Theta_ext_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.exists_threshold_TP' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.exists_threshold_nonTP' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.Theta_TP_isRealIPT' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.Theta_TP_isTracePreserving' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.Theta_TP_sq_compress_choiC' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.Phi_nonTP_isRealIPT' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.MT_not_complex_separable' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.zero_overlap_cancellation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.zero_overlap_kraus_cancel' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.Fstar_I6_posDef' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.Fstar_I6_eq_ldlt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.cert_witness_nonTP' depends on axioms: [propext, Quot.sound]
'RealIPT2.cert_witness_TP' depends on axioms: [propext, Quot.sound]
'RealIPT2.cert_u3_TP_orth' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.exists_threshold_not_complexSeparable' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.isCompact_traceOneComplexSep' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.traceOneComplexSep_eq_convexHull' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.simultaneous_general_position_10' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.simultaneous_general_position_7' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.x_pt_in_kerZ' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.x_pt_singular' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.x_pt_disjoint_line' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.f_rat_aeval_N1_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.finrank_A_quot' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.basisMk_span' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.p_minor_eq_P_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.Galois.gal_f_surjective_S16' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.Galois.f_rat_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.Galois.g_rat_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.Galois.f_mod_97_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.Galois.h19_15_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.Galois.h43_2_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.Galois.h43_13_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.Galois.exists_gal_frob_of_mod_p' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.Galois.perm_fin16_eq_top_of_16_15_13' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.Galois.irreducible_of_rabin' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.sym_gram_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.L_map_isRealIPT' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.F_map_isRealIPT' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.R_map_isRealIPT' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.G_map_isRealIPT' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.GF_map_isRealIPT' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.zero_overlap_block' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.kerZ_contains_Cin_tensor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.kerZ_contains_singular' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.isRealSeparable_iff_isComplexSeparable_of_ipt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.RealCPMap.isRealEB_iff_isComplexEB_of_ipt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.RealCPMap.IsComplexEB.compress' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.RealCPMap.IsRealIPT.comp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RealIPT2.RealCPMap.IsRealIPT.compress' depends on axioms: [propext, Classical.choice, Quot.sound]
```
