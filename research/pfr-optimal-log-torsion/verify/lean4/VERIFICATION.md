# Verification

**LEAN4_FULL_FORMALIZATION_COMPLETE**

Lean checks the logarithmic upper and lower bounds, the two-input distance inequality, the six-variable ternary bound and both covering conclusions. It also checks the manuscript’s third theorem on quadratic correlation and its two explicit corollaries. The general Fourier theorem accepts a valid covering exponent, and the two corollaries supply one by the proved PFR theorems.

## Verification summary

The default target was rebuilt from local Lean sources with the configured Mathlib store. The build finished with zero errors and zero warnings. There are 51 Lean source files, including the root and the signature inventory. The audit contains 105 checked declarations. 104 use the three standard axioms and 1 uses only `propext`. Each declaration also has a separately checked signature in [STATEMENT_CHECK.md](STATEMENT_CHECK.md).

* Toolchain `leanprover/lean4:v4.33.1`
* Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`
* Default build `LEAN_NUM_THREADS=2 nice -n 10 lake build`
* Type inventory `LEAN_NUM_THREADS=2 nice -n 10 lake build PFRLogM.Signatures`
* The original warnings-as-errors configuration remains enabled.
* The signature build also finished without warnings or errors. Its last line was `Build completed successfully (3415 jobs).`.
* The SHA-256 digest of the complete default build log is `dc983ff38c63dec4d4ae6cba4d4b5d8cdf904a3a05f04c4fa655a400cbfec576`.
* The source scan found no proof placeholders, additional axioms, native decision procedures, unchecked implementations, or local weakening of the warning setting.

The following build summary omits only the audit messages reproduced separately below.

```text
✔ [2236/2263] Built PFRLogM.Inverse.Quant (4.3s)
✔ [3367/3417] Built PFRLogM.Entropy (10s)
✔ [3369/3417] Built PFRLogM.Inverse.Fourier (5.6s)
✔ [3370/3417] Built PFRLogM.Inverse.Spectrum (5.0s)
✔ [3371/3417] Built PFRLogM.Inverse.Dual (3.7s)
✔ [3372/3417] Built PFRLogM.Inverse.Twist (3.8s)
✔ [3373/3417] Built PFRLogM.Inverse.Graph (3.5s)
✔ [3374/3417] Built PFRLogM.Inverse.Energy (3.9s)
✔ [3375/3417] Built PFRLogM.Ruzsa (23s)
✔ [3376/3417] Built PFRLogM.Inverse.Lift (3.7s)
✔ [3377/3417] Built PFRLogM.Inverse.Popular (4.1s)
✔ [3378/3417] Built PFRLogM.Inverse.Moment (4.1s)
✔ [3379/3417] Built PFRLogM.Inverse.Skew (7.1s)
✔ [3380/3417] Built PFRLogM.Inverse.Trim (6.0s)
✔ [3381/3417] Built PFRLogM.Inverse.Paths (3.4s)
✔ [3382/3417] Built PFRLogM.Inverse.BSG (4.6s)
✔ [3383/3417] Built PFRLogM.Penalties (24s)
✔ [3384/3417] Built PFRLogM.Inverse.LinearBias (5.1s)
✔ [3385/3417] Built PFRLogM.Lower (4.1s)
✔ [3386/3417] Built PFRLogM.Observations (6.4s)
✔ [3387/3417] Built PFRLogM.Inverse.Symmetry (5.1s)
✔ [3388/3417] Built PFRLogM.Extremum (4.9s)
✔ [3389/3417] Built PFRLogM.Obstruction (6.0s)
✔ [3390/3417] Built PFRLogM.Conclusions (3.8s)
✔ [3391/3417] Built PFRLogM.Inverse.Phase (5.2s)
✔ [3392/3417] Built PFRLogM.Independent (4.5s)
✔ [3393/3417] Built PFRLogM.Composition (8.3s)
✔ [3394/3417] Built PFRLogM.Projection (5.1s)
✔ [3395/3417] Built PFRLogM.Powers (4.1s)
✔ [3396/3417] Built PFRLogM.Mask (4.6s)
✔ [3397/3417] Built PFRLogM.Shear (6.4s)
✔ [3398/3417] Built PFRLogM.ShearBounds (5.2s)
✔ [3399/3417] Built PFRLogM.Triples (4.7s)
✔ [3400/3417] Built PFRLogM.Logarithmic (5.3s)
✔ [3401/3417] Built PFRLogM.Six (4.4s)
✔ [3402/3417] Built PFRLogM.Rotation (3.4s)
✔ [3403/3417] Built PFRLogM.Transitions (3.5s)
✔ [3404/3417] Built PFRLogM.Four (3.9s)
✔ [3405/3417] Built PFRLogM.Mixed (3.6s)
✔ [3406/3417] Built PFRLogM.Ternary (5.0s)
✔ [3407/3417] Built PFRLogM.KL (3.0s)
✔ [3408/3417] Built PFRLogM.Constants (3.1s)
✔ [3409/3417] Built PFRLogM.Order (3.5s)
✔ [3410/3417] Built PFRLogM.Ambient (4.3s)
✔ [3411/3417] Built PFRLogM.Inverse.Cover (4.9s)
✔ [3412/3417] Built PFRLogM.Inverse.Explicit (6.5s)
✔ [3413/3417] Built PFRLogM.Inverse.Polynomial (8.8s)
✔ [3414/3417] Built PFRLogM.Manuscript (4.2s)
ℹ [3415/3417] Built PFRLogM.AxiomsCheck (3.6s)
✔ [3416/3417] Built PFRLogM (4.6s)
Build completed successfully (3417 jobs).
```

## Kernel dependency output

The rows below reproduce the messages from `PFRLogM/AxiomsCheck.lean` without the source position prefixes.

```text
'PFRLogM.H_submodularity' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.I_mut_data_processing' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.I_cmut_data_processing' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.ruzsaDist_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.kvm_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.ruzsa_submodularity' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.penalty_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.exists_extremal' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.zero_ruzsaDist_eq_uniform_coset' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Comparison.conditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.score_push' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.score_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Step.compose' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Step.once' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Step.twice' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Step.thrice' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.shear_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.long_noise' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.binary_masks' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.digit_masking' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.shear_symmetry' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.grid_projections' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.grid_mask' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.first_shear' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.second_shear' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.log_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.log_extremal_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.log_binary' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.log_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.log_distance' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.interval_coset' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.universal_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.optimal_logarithmic' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.least_B' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.least_Bplus' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.least_cKL' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.log_constants' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.logarithmic_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.log_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.log_cover_ambient' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Ternary.rotation' depends on axioms: [propext]
'PFRLogM.Ternary.P_middle' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Ternary.P_last' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Ternary.sum_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Ternary.coords' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Ternary.three_tests' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Ternary.rotation_invariance' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Ternary.ternary_transitions' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Ternary.Kp_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Ternary.Km_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Ternary.Mp_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Ternary.Mm_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Ternary.K_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Ternary.mixed_plus' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Ternary.mixed_minus' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Ternary.certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Ternary.extremal_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.ternary_binary' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.ternary_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.klPenalty_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.klPenalty_twoSidedAdmissible' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.klPenalty_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.ternary_KL' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.ternary_constants' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.cover_both' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.finite_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.ternary_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.ternary_cover_ambient' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.f3_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.weighted_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Step.thrice_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.cover_at_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Comparison.split' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Ternary.mixed_C' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.grid_information' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.D_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.P_refine' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.P_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.reference_twoSidedAdmissible' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.binary_of_extremal' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.maxPrimeFactor_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Inverse.cube_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Inverse.parseval' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Inverse.fourth' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Inverse.selfdual' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Inverse.graph_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Inverse.bsg' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Inverse.lift_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Inverse.covered_graph' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Inverse.pair_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Inverse.large_linearMean' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Inverse.symmetry' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Inverse.phase_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Inverse.inverse_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Inverse.phase_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Inverse.phase_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Inverse.inverse_u3' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Inverse.cover_log' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Inverse.inverse_log' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Inverse.cover_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Inverse.inverse_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.paper_logm' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.paper_ternary' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Inverse.cube_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'PFRLogM.Inverse.expc_int' depends on axioms: [propext, Classical.choice, Quot.sound]
```
