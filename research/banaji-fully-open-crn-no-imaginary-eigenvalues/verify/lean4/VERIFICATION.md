# Lean 4 Verification Report: Disproof of Murad Banaji (2018) Conjecture 5.2 for All `n ≥ 4`

## 1. Executive Summary

This standalone Lean 4 formalization provides a complete, machine-checked, zero-`sorry` proof of **Theorem 1** (`thm:path`) of **Tomás Correia** (2026), *"Positive hyperbolic periodic orbits in fully open reaction paths with everywhere Hurwitz Jacobians"*, disproving **Conjecture 5.2** of **Murad Banaji**, *"Inheritance of oscillation in chemical reaction networks"*, *Appl. Math. Comput.* **325** (2018), 191-209 (`doi:10.1016/j.amc.2017.12.012`, `arXiv:1706.00684v2`), for every species count `n ≥ 4` under both complete positive general kinetics (Banaji Definition 3.4) and complete smooth general kinetics (Banaji Definition 3.5).

From first principles over real calculus, Banach-space implicit function theorems, and complex spectral theory in Mathlib4, the formalization proves:

1. **Core CRN Definitions (`BanajiCRN/Basic.lean`):** Defines `Vec n`, `Mat n`, `PosOrthant n`, `NonnegOrthant n`, `ReactionNetwork n`, `PathRxn n`, `pathNetwork n` (`2n + 2(n - 1)` reactions), `IsPositiveGeneralRate`, `IsSmoothGeneralRate`, `IsPositiveGeneralKinetics`, `IsSmoothGeneralKinetics`, `networkODE`, exact Fréchet `jacobian`, `IsHurwitz`, and coordinate-free `IsPositiveHyperbolicPeriodicOrbit`.
2. **Tridiagonal Diagonal Similarity & Theorem 1(a) (`BanajiCRN/TridiagHurwitz.lean`):** Proves Lemma 1 (`tridiag_isHurwitz`: diagonal similarity `P⁻¹ J P = diag(J) + K` yields `μ.re < 0`) and **Theorem 1(a)** (`pathNetwork_jacobian_isHurwitz`: every Jacobian of `pathNetwork n` is Hurwitz throughout `PosOrthant n` for every `n` and every positive general rate vector).
3. **Smooth Boundary-Compatible Rate Builders (`BanajiCRN/SmoothCutoff.lean`):** Constructs `C^∞` transition `theta0`, compact bump `boxBump`, localized cubic bump `cubicBump` with global derivative bound, and verifies `IsSmoothGeneralRate` for constant inflows, linear catalytic/outflow rates, binary mass-action sinks, saturating outflows, and modulated mixed sinks.
4. **Spectral & Hyperbolicity Matrix Infrastructure (`BanajiCRN/HyperbolicMatrix.lean`):** Proves `isHurwitz_iff_charpoly_roots`, similarity invariance `charpoly_similar_eq`, block characteristic polynomial factorizations `charpoly_fromBlocks_one_zero` and `charpoly_fromBlocks_upper_one`, openness of `NoUnitCircleEigenvalue` via compactness of `S¹` (`noUnitCircleEigenvalue_eventually`), and Gershgorin disk hyperbolicity (`gershgorin_disk`, `gershgorin_noUnitCircle_of_diag_perturb`).
5. **Banach-Space Volterra IFT (`BanajiCRN/VolterraIFT.lean`):** Proves `volterra_linear_unique` via exponential weighting on `PathSpace T n`, `hasStrictFDerivAt_volterraOp`, continuity of CLE inversion `continuous_cle_symm`, and the reusable `volterra_implicit_flow` theorem yielding both the local `C¹` solution flow `U` and its exact linearized Volterra derivative `L`.
6. **Global Periodic & Monodromy Extension (`BanajiCRN/PeriodicMonodromy.lean`):** Proves global `T`-periodic extension `periodicExtend_hasDerivAt`, linear ODE and fundamental matrix uniqueness on `[0, T]`, Floquet tangent eigenvector `monodromy_mulVec_tangent`, monodromy invertibility `exists_inv_monodromy`, global extension `fundamental_extend`, rank-1 coordinate-section basis factorization `charpoly_monodromy_eq`, and continuation invertibility `sectionPeriodDerivCLE`.
7. **Exact 4D Resonant Averaging (`BanajiCRN/ResonantAveraging.lean`):** Constructs the 4D skew-tridiagonal matrix `Kmat` (`b₁ = b₃ = √3`, `b₂ = 2`), orthonormal eigenbasis `Umat`, rotation flow `rotMat`, exact Fourier integrals on `[0, 2π]`, averaged vector field `Favg`, fixed point `uStar = (0, 2, 0, 2/√3)`, invertible section Jacobian `FavgSectionDerivCLE`, rational diagonalization of `B0Mat` with eigenvalues `2π(3/16, -3/16, -3/8)`, and strict box/oscillation bounds on `zStar`.
8. **Base Case `n = 4` of Theorem 1(b) (`BanajiCRN/FourSpeciesOrbit.lean`):** Combines `volterra_implicit_flow`, finite-dimensional section IFT, Gershgorin hyperbolicity on `1 + ε B(ε)`, and 14-reaction smooth general realization inside `(2, 10)^4` to prove `four_species_hyperbolic_orbit`.
9. **Inductive Hyperbolic Continuation `n → n + 1` (`BanajiCRN/HyperbolicContinuation.lean`):** Shifts any positive hyperbolic orbit to nonzero initial velocity (`orbit_shift_nonzero_velocity`), appends species `Xₙ` with inflow `1`, outflow `xₙ`, catalytic production `η xₙ`, and mixed sink `η xₙ₋₁ xₙ`, establishes block-diagonal hyperbolicity at `η = 0`, continues via Volterra + section IFT and openness of `NoUnitCircleEigenvalue`, and proves `hyperbolic_continuation_step` including nonconstancy of all `n + 1` species.
10. **Main Theorem Assembly (`BanajiCRN/MainTheorem.lean`):** Proves `exists_path_hyperbolic_orbit`, `path_network_disproves_banaji_conjecture` (Theorem 1(a) and 1(b) for every `n ≥ 4`), and `path_network_smooth_orbit_everywhere_hurwitz`.
11. **Concrete Non-Vacuity Controls (`BanajiCRN/NonVacuity.lean`):** Verifies unit-rate mass-action kinetics on `pathNetwork 4` with exact off-diagonal Jacobian entries `1` and `-1`, non-Hurwitz matrix witnesses, non-hyperbolicity of the positive shifted 2D harmonic center, sharp `n = 1` impossibility, and strict boundary vanishing of smooth general rates.

| Verification Criterion | Result |
|---|---|
| Lean 4 Toolchain | `leanprover/lean4:v4.33.1` |
| Mathlib4 Revision | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Compiler Strictness | `-DwarningAsError=true` across library and `scripts/audit_axioms.lean` |
| Total Library LOC (12 `.lean` files) | `8,216` LOC (`8,386` LOC including `scripts/audit_axioms.lean`) |
| Clean Rebuild Time (`rm -rf .lake/build`, 2 threads) | `74.98s` (`2,745` Lake jobs, exit code `0`, `0` warnings) |
| Audit Script Time (`scripts/audit_axioms.lean`) | `2.88s` (exit code `0`, `0` warnings) |
| Total Clean Verification Time | `77.87s` |
| Kernel Axioms (`#print axioms`, 67 declarations) | Strictly `[propext, Classical.choice, Quot.sound]` |
| Forbidden Token Scan (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `@[extern`, `partial def`, `set_option`) | `0` hits across all library and audit `.lean` files |
| Em-Dash (`U+2014`) & Internal-Path Scan | `0` hits across all `.lean` and `.md` files |

---

## 2. Reproducing the Verification

From the project root directory (with `lake-manifest.json` pinned to Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` and Lean `v4.33.1`):

```bash
rm -rf .lake/build
LEAN_NUM_THREADS=2 nice -n 10 lake build BanajiCRN --offline
LEAN_NUM_THREADS=2 nice -n 10 lake env lean -DwarningAsError=true scripts/audit_axioms.lean
```

Note: `lakefile.toml` enforces `moreLeanArgs = ["-DwarningAsError=true"]` on the `BanajiCRN` library target. If reproducing against a freshly fetched Mathlib cache instead of a local package directory, remove the `packagesDir` line in `lakefile.toml` and drop `--offline`.

---

## 3. Module Inventory, LOC & Clean Build Timings

| File | LOC | Clean Build Time | Mathematical Role |
|---|---:|---:|---|
| `BanajiCRN/Basic.lean` | 213 | 2.7s | Orthants, `ReactionNetwork`, `PathRxn`, `pathNetwork`, positive/smooth general kinetics, `networkODE`, `jacobian`, `IsHurwitz`, `IsPositiveHyperbolicPeriodicOrbit`. |
| `BanajiCRN/TridiagHurwitz.lean` | 467 | 5.1s | Lemma 1 (`tridiag_isHurwitz`) diagonal similarity and Theorem 1(a) (`pathNetwork_jacobian_isHurwitz`) for all `n`. |
| `BanajiCRN/SmoothCutoff.lean` | 326 | 3.7s | Smooth boundary-compatible cutoff `theta0`, `boxBump`, `cubicBump`, and `IsSmoothGeneralRate` constructors. |
| `BanajiCRN/HyperbolicMatrix.lean` | 274 | 3.8s | `isHurwitz_iff_charpoly_roots`, similarity and block `charpoly` identities, openness of `NoUnitCircleEigenvalue`, Gershgorin disk hyperbolicity. |
| `BanajiCRN/VolterraIFT.lean` | 1,112 | 27s | Exponentially weighted linear Volterra invertibility, `C¹` nonlinear Volterra operator, and reusable `volterra_implicit_flow`. |
| `BanajiCRN/PeriodicMonodromy.lean` | 1,039 | 6.3s | Global periodic extension, fundamental matrix extension, tangent Floquet eigenvector, rank-1 coordinate-section `charpoly` factorization, `sectionPeriodDerivCLE`. |
| `BanajiCRN/ResonantAveraging.lean` | 1,210 | 26s | 4D skew-tridiagonal `Kmat`, eigenbasis `Umat`, exact Fourier integrals on `[0, 2π]`, averaged field `Favg`, fixed point `uStar`, rational diagonalization of `B0Mat`. |
| `BanajiCRN/FourSpeciesOrbit.lean` | 1,399 | 16s | Volterra + section IFT, Gershgorin hyperbolicity on `1 + ε B(ε)`, 14-reaction smooth general realization on `(2, 10)^4`, base case `four_species_hyperbolic_orbit`. |
| `BanajiCRN/HyperbolicContinuation.lean` | 1,676 | 29s | Orbit time-shift, mass-action coupling `extendRates`, block fundamental matrix at `η = 0`, Volterra + section IFT continuation, `hyperbolic_continuation_step`. |
| `BanajiCRN/MainTheorem.lean` | 72 | 2.2s | Induction `n ≥ 4` assembling `exists_path_hyperbolic_orbit`, `path_network_disproves_banaji_conjecture`, and `path_network_smooth_orbit_everywhere_hurwitz`. |
| `BanajiCRN/NonVacuity.lean` | 417 | 5.3s | Five concrete non-vacuity controls (`control1` through `control5`), including mass-action Jacobian entries, 2D harmonic center non-hyperbolicity, and sharp `n = 1` impossibility. |
| `BanajiCRN.lean` | 11 | 1.7s | Root library aggregator importing all 11 submodules. |
| `scripts/audit_axioms.lean` | 170 | 2.88s | Standalone `#print axioms` audit on 67 exported declarations plus 7 verbatim headline signature checks. |
| **Total** | **8,386** | **77.87s** | (`8,216` library LOC + `170` audit script LOC; `74.98s` clean parallel `lake build` + `2.88s` audit) |

---

## 4. Exact Kernel Axiom Audit (`scripts/audit_axioms.lean`)

Running `LEAN_NUM_THREADS=2 nice -n 10 lake env lean -DwarningAsError=true scripts/audit_axioms.lean` exited with code `0`, `0` warnings, in `2.88s`, printing:

```text
'BanajiCRN.path_network_disproves_banaji_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.path_network_smooth_orbit_everywhere_hurwitz' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.exists_path_hyperbolic_orbit' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.pathNetwork_jacobian_isHurwitz' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.tridiag_isHurwitz' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.four_species_hyperbolic_orbit' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.hyperbolic_continuation_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.control1_massAction_pathNetwork4' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.control2_nonHurwitz_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.control3_nonHyperbolic_controls' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.control4_oneSpecies_path_impossible' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.control5_boundary_vanishing_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.isOpen_posOrthant' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.IsSmoothGeneralKinetics.toPositive' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.jacobian_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.jacobian_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.networkODE_pathNetwork_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.tridiagScale_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.tridiagScale_skew' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.jacobian_pathNetwork_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.exists_deriv_cubicBump_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.isSmoothGeneralRate_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.isSmoothGeneralRate_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.isSmoothGeneralRate_massAction_binary' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.isSmoothGeneralRate_outflow' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.isSmoothGeneralRate_mixedSink' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.eval_charpoly_eq_zero_iff_exists_eigenvector' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.isHurwitz_iff_charpoly_roots' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.noUnitCircleEigenvalue_iff_no_eigenvector' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.charpoly_similar_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.charpoly_fromBlocks_one_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.charpoly_fromBlocks_upper_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.noUnitCircleEigenvalue_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.gershgorin_disk' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.gershgorin_noUnitCircle_of_diag_perturb' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.volterra_linear_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.hasStrictFDerivAt_volterraOp' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.continuous_cle_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.volterra_implicit_flow' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.periodicExtend_periodic' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.periodicExtend_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.linear_ode_unique_on_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.fundamental_unique_on_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.monodromy_mulVec_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.exists_inv_monodromy' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.fundamental_extend' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.charpoly_monodromy_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.sectionPeriodDerivCLE_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.Umat_conj_Kmat' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.uField_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.integral_avg_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.Favg_uStar' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.hasStrictFDerivAt_Favg_section' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.QmatInv_mul_B0Mat_mul_Qmat' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.B0Mat_eq_reduced_FavgDeriv' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.zStar_abs_lt_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.zStar_nonconst_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.pathRates4_isSmoothGeneral' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.networkODE_pathRates4_eq_oscField' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.jacobian_pathRates4_eq_oscField' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.jacobian_oscField_eq_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.orbit_shift_nonzero_velocity' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.isSmoothGeneralRate_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.extendRates_isSmoothGeneral' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.extendODE_castSucc' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.extendODE_last' depends on axioms: [propext, Classical.choice, Quot.sound]
'BanajiCRN.jacobian_extendODE_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 5. Hygiene Verification

All static hygiene checks passed with zero violations:

```bash
# Forbidden code tokens across all 12 library .lean files and audit script (0 hits)
grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|partial[[:space:]]+def|set_option)\b|@\[extern' \
  BanajiCRN.lean BanajiCRN/ scripts/audit_axioms.lean

# Em-dash (U+2014) check across all .lean and .md files (0 hits)
python3 -c 'import pathlib; hits=[f for f in list(pathlib.Path(".").rglob("*.lean"))+list(pathlib.Path(".").rglob("*.md")) if ".lake" not in f.parts and "\u2014" in f.read_text()]; print("em_dash_hits:", len(hits))'

# Line count gate on STATEMENT_CHECK.md (< 60 lines: 56 lines)
wc -l STATEMENT_CHECK.md
```
