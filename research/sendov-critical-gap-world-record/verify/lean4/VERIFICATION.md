# Verification Report: `SendovGap` (Lean 4.33.1)

## Summary

- **Target:** Theorem 1 (Parts 1 to 4), eq. (1.8), and all 10 manuscript lemmas (Lemmas 2.1 to 2.7, 3.1, 4.1, 4.2) of *"Quantitative Sendov Critical-Gap Bounds: Exact Rouche-Balayage Asymptotics, Certified Finite-Degree Witnesses, and a Matching Dual Barrier"* (Tomás Correia, 2026), together with the unconditional refutation of Miller's Conjecture 13 (`c = 0.233`).
- **Outcome:** Formalized end-to-end from literal complex polynomials (`ℂ[X]`, `Polynomial.derivative`, `‖·‖`) and Borel measures (`MeasureTheory.Measure ℝ`) via 100% pure-kernel reduction:
  1. **Part (1):** Explicit 5-factor Rouche-balayage family proving `c_n <= 29545 / (127912 * (1 - 255824 / (10000 * n))) < 231/1000` for every `n >= 495926561231892393`, `inf_{n >= 2} c_n <= limsup c_n <= 29545/127912 < 231/1000 < 233/1000 < 7600/26477`, and unconditionally refuting Miller's Conjecture 13 (`c = 233/1000`) and every `c > 29545/127912`.
  2. **Part (2):** Bareiss-divided integer Schur-Cohn certificates proving `c_30 <= 235458217/835523196 < 141/500 < 7600/26477` and `c_9 <= 739995707/2224539591 < 1/3` with strict unit-disk root confinement and exact squared critical distances.
  3. **Part (3):** Explicit 3-critical-point witness family proving `c_n^(3-crit) <= 31971 / (119878 * (1 - 119878 / (100000 * n))) < 2667/10000` for every `n >= 2397560` and `limsup c_n^(3-crit) <= 31971/119878` (within `3 * 10^{-5}` of `4/15`).
  4. **Part (4):** Exact 18-atom / 118-interval logarithmic-potential dual lower barrier proving `c(μ) >= 5977559/25977559 > 23/100` for every finite nonnegative Borel measure `μ` on `(0, 1/2]`, paired with the matching 5-atom boundary upper bound `c_bal <= 29545/127912` (primal-dual width `< 0.000875`), plus the full 14-term strict rational chain (eq. (1.8)).
- **Toolchain:** `leanprover/lean4:v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
- **Compiler Flags:** `-DwarningAsError=true`, `autoImplicit = false`, `relaxedAutoImplicit = false`.
- **Clean Rebuild Timing:** `real 220.40s` (`user 612.72s`, `sys 13.90s`), `Build completed successfully (2939 jobs)`, `0` warnings, `0` errors.
- **Total Lean 4 LOC:** `8,244` lines (`8,076` library lines across `SendovGap.lean` + 7 submodules, plus `168` lines in `scripts/audit_axioms.lean`).

## File Inventory

| File | LOC | Contents |
|---|---|---|
| `SendovGap.lean` | 7 | Library root importing all 7 submodules |
| `SendovGap/Defs.lean` | 1,148 | Literal definitions (`IsSendovPoly`, `IsStrictSendovPoly`, `HasAtMostThreeCritPts`, `critDist`, `sendovRadius`, `sendovRadius3Crit`, `sendovGapConst`, `sendovGapConst3Crit`), `isSendovPoly_iff_prod`, `sendov_quotient_lower_bound`, `sendovGapConst_eq_sSup_valid`, boundary bounds at `a = 0, 1`, and Master Polynomial Rouche Theorem `rouche_unitDisc_of_degree_le` via Maximum Modulus Principle on reciprocal polynomials |
| `SendovGap/PosDyadic.lean` | 734 | Zero-GCD outward-rounded positive dyadic arithmetic (`PosDyadic`, `bitLog`, strict tail-recursive `powLo`/`powHi`, `divNatLo`/`divNatHi`) and Lemma 2.7 (`lemma_2_7_exp_bounds`, `expRatLo_le`, `le_expNatHi`) |
| `SendovGap/SchurCohn.lean` | 1,058 | Lemma 3.1 (`lemma_3_1_schur_cohn_step`), Bareiss-divided integer Schur-Cohn root-confinement engine (`all_roots_in_unitDisc_of_schurCohn`), exact pure-kernel tables for `p_30` and `p_9`, `p30_strictSendov`, `p30_critDist_sq`, `p9_strictSendov`, `p9_critDist_sq`, `theorem_1_part2a_c30`, `theorem_1_part2b_c9`, `theorem_1_part2_finite_records` |
| `SendovGap/RoucheCore.lean` | 1,830 | Analytic Rouche-balayage framework: Lemmas 2.1 to 2.6 (`lemma_2_1_Q_geom`, `lemma_2_2_ibp`, `lemma_2_3_exp_factor`, `lemma_2_4_nearest_crit`, `lemma_2_5_master_rouche`, `lemma_2_5_master_rouche_3crit`, `lemma_2_6_primal_interval`), `quadMinPrimal_le`, and `limsup_ereal_le_of_eventually_div_bound` |
| `SendovGap/RoucheBalayage.lean` | 1,543 | Pure-kernel interval and polynomial L1 verifiers (`primalCheckInterval`, `listDerivL1`, binary polynomial power `buildQInt`), all 87 dyadic intervals and exact `N_3`/`N_4` checks for Part (1) (`part1_intervals_ok`, `part1_N3_ok`, `part1_N4_ok`), all 26 dyadic intervals for Part (3) (`part3_intervals_ok`), `theorem_1_part1_asymptotic_bound`, `refute_miller_conjecture_13`, and `theorem_1_part3_three_critical_points` |
| `SendovGap/DualBarrier.lean` | 1,659 | Boundary-arc kernel `gDual`, potential functional `Phi_mu`/`t_mu`/`c_mu`/`c_bal`, Bochner bridge `Phi_mu_eq_bochner_of_cos_lt_half`, boundary blowup `Phi_mu_pi_div_three_eq_top_of_mass_half`, Lemmas 4.1 and 4.2 (`lemma_4_1_weak_duality`, `lemma_4_2_two_region_dual`), 18-atom / 118-interval pure-kernel dual certificate (`dual_intervals_ok`, `dual_potential_le_zero`), 5-atom boundary upper bracket (`part1_bdy_intervals_ok`, `c_bal_le_part1_limit`), and `theorem_1_part4_dual_barrier` |
| `SendovGap/Main.lean` | 97 | Unified assembly of all 4 parts of Theorem 1 (`theorem_1_sendov_critical_gap`) and the 14-term strict rational chain eq. (1.8) (`master_rational_chain`) |
| `scripts/audit_axioms.lean` | 168 | Standalone axiom and verbatim signature audit (45 `#print axioms` checks + 7 verbatim `example` signature checks) |

## Reproducible Verification Commands

```bash
rm -rf .lake/build
LEAN_NUM_THREADS=2 nice -n 10 lake build SendovGap --offline
LEAN_NUM_THREADS=2 nice -n 10 lake env lean -DwarningAsError=true scripts/audit_axioms.lean
```

## Hygiene Audit

Scanned across all `.lean` files (`SendovGap.lean`, `SendovGap/*.lean`, `scripts/audit_axioms.lean`), `STATEMENT_CHECK.md`, and `VERIFICATION.md`:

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
- Internal path strings: `0` occurrences

## Axiom Audit Output (`scripts/audit_axioms.lean`, exit 0, 0 warnings)

All 45 audited declarations depend strictly on standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]` (with the 6 pure-kernel `decide` certificate theorems depending solely on `[propext]`), with zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, and zero `sorryAx`:

```text
'SendovGap.theorem_1_sendov_critical_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'SendovGap.master_rational_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
'SendovGap.theorem_1_part1_asymptotic_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'SendovGap.refute_miller_conjecture_13' depends on axioms: [propext, Classical.choice, Quot.sound]
'SendovGap.theorem_1_part2_finite_records' depends on axioms: [propext, Classical.choice, Quot.sound]
'SendovGap.theorem_1_part2a_c30' depends on axioms: [propext, Classical.choice, Quot.sound]
'SendovGap.theorem_1_part2b_c9' depends on axioms: [propext, Classical.choice, Quot.sound]
'SendovGap.theorem_1_part3_three_critical_points' depends on axioms: [propext, Classical.choice, Quot.sound]
'SendovGap.theorem_1_part4_dual_barrier' depends on axioms: [propext, Classical.choice, Quot.sound]
'SendovGap.c_bal_le_part1_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'SendovGap.RoucheFamily.lemma_2_1_Q_geom' depends on axioms: [propext, Classical.choice, Quot.sound]
'SendovGap.RoucheFamily.lemma_2_2_ibp' depends on axioms: [propext, Classical.choice, Quot.sound]
'SendovGap.RoucheFamily.lemma_2_3_exp_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
'SendovGap.RoucheFamily.lemma_2_4_nearest_crit' depends on axioms: [propext, Classical.choice, Quot.sound]
'SendovGap.RoucheFamily.lemma_2_5_master_rouche' depends on axioms: [propext, Classical.choice, Quot.sound]
'SendovGap.RoucheFamily.lemma_2_5_master_rouche_3crit' depends on axioms: [propext, Classical.choice, Quot.sound]
'SendovGap.RoucheFamily.lemma_2_6_primal_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'SendovGap.lemma_2_7_exp_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'SendovGap.lemma_3_1_schur_cohn_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'SendovGap.lemma_4_1_weak_duality' depends on axioms: [propext, Classical.choice, Quot.sound]
'SendovGap.lemma_4_2_two_region_dual' depends on axioms: [propext, Classical.choice, Quot.sound]
'SendovGap.part1_intervals_ok' depends on axioms: [propext]
'SendovGap.part1_N3_ok' depends on axioms: [propext]
'SendovGap.part1_N4_ok' depends on axioms: [propext]
'SendovGap.part3_intervals_ok' depends on axioms: [propext]
'SendovGap.dual_intervals_ok' depends on axioms: [propext]
'SendovGap.part1_bdy_intervals_ok' depends on axioms: [propext]
'SendovGap.p30_strictSendov' depends on axioms: [propext, Classical.choice, Quot.sound]
'SendovGap.p30_critDist_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'SendovGap.p9_strictSendov' depends on axioms: [propext, Classical.choice, Quot.sound]
'SendovGap.p9_critDist_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'SendovGap.all_roots_in_unitDisc_of_schurCohn' depends on axioms: [propext, Classical.choice, Quot.sound]
'SendovGap.dual_potential_le_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'SendovGap.expRatLo_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'SendovGap.le_expNatHi' depends on axioms: [propext, Classical.choice, Quot.sound]
'SendovGap.rouche_unitDisc_of_degree_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'SendovGap.isSendovPoly_iff_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
'SendovGap.sendovGapConst_eq_sSup_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'SendovGap.sendovGapConst_bddBelow' depends on axioms: [propext, Classical.choice, Quot.sound]
'SendovGap.sendovGapConst3Crit_bddBelow' depends on axioms: [propext, Classical.choice, Quot.sound]
'SendovGap.sendov_quotient_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'SendovGap.critDist_le_one_at_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'SendovGap.critDist_le_one_at_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'SendovGap.Phi_mu_eq_bochner_of_cos_lt_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'SendovGap.Phi_mu_pi_div_three_eq_top_of_mass_half' depends on axioms: [propext, Classical.choice, Quot.sound]
```
