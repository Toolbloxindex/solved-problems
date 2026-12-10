# Lean 4 Verification Report: Positive Replacement Theorem and Complete Disproof of Readdy (2011) Conjecture 4.1

## 1. Executive Summary

This standalone Lean 4 formalization provides a complete, machine-checked, zero-`sorry` proof of the **Positive Replacement Theorem** (exact bivariate polynomiality of degree `3k` for all `k >= 0`) and complete disproof for all `k >= 2` of **Conjecture 4.1** of **M. A. Readdy**, *"Enumerative and asymptotic analysis of a moduli space"*, *Adv. in Appl. Math.* **47** (2011), no. 3, 575-588 (`doi:10.1016/j.aam.2010.12.001`; `arXiv:1009.4938v2`).

Working purely algebraically over `ℚ`, `PowerSeries`, `LaurentSeries`, `Polynomial`, and `MvPolynomial` (with zero real/complex analysis imports), the formalization proves every stage from first principles over Mathlib4:

1. **Keel Recursion (`ReaddyModuli/KeelRecursion.lean`):** Defines the symmetrized Keel recursion `alpha`, diagonal exponential generating functions `fSeries`, formal integration `psInt`, and iterated integrals `gSeries`, proving Readdy Lemma 2.3 (`readdy_lemma23`).
2. **Exponential Polynomial Ring (`ReaddyModuli/ExpPoly.lean`):** Defines `ExpPoly := Polynomial (Polynomial ℚ)`, formal exponentials `expScaled`, the canonical ring homomorphism `expPolyToPS : ExpPoly →+* PowerSeries ℚ`, and `HasExpPolyCoeff`, proving algebraic linear independence (`expPolyToPS_injective`) and unambiguous coefficient extraction (`HasExpPolyCoeff.unique`).
3. **Formal Lagrange-Burmann Inversion (`ReaddyModuli/FormalLagrange.lean`):** Proves residue vanishing of derivatives in `LaurentSeries` and formal Lagrange-Burmann inversion (`formal_lagrange_inversion`) in `PowerSeries`.
4. **Quasilinear PDE (`ReaddyModuli/QuasilinearPDE.lean`):** Packages `gSeries` into the bivariate generating function `GSeries` / `GSeriesU`, deriving the quasilinear PDE `(1 - u G) G_x = x + (1 + u) G` (`quasilinear_pde`) and formal-series uniqueness (`quasilinear_pde_unique`).
5. **Implicit Curve & Exact `[e^{tx}]` Extraction (`ReaddyModuli/ImplicitCurve.lean`):** Sets `W = 1 + x + G`, proves the formal implicit curve `W^u - u^2 W = A(x, u)` (`implicit_curve`), applies formal Lagrange inversion to prove `fSeries_isExpPoly` (existence and uniqueness of exponential-polynomial representation for every `j`), and extracts `[e^{tx}] g_{s+t-1}` explicitly.
6. **Defect Grading & Master Finite Sum (`ReaddyModuli/DefectGrading.lean`):** Establishes the defect grading `def(x^a u^b) = 2b - a` (`coeff_Ft_polyU_eq_cHat`), defines `Lambda`, `readdyScale`, `unshiftedScale`, verbatim `ReaddyConjectureAt` and unbounded-degree `ReaddyConjectureAnyDeg`, constructs the master finite sum `R_poly k ∈ ℚ[s, t]`, and proves `R_poly_hasExpPolyCoeff`.
7. **Positive Replacement Theorem (`ReaddyModuli/PositiveReplacement.lean`):** Proves the bivariate grid-vanishing lemma (`mvPoly_eq_zero_of_vanish_grid`), Theorem 1 existence and uniqueness (`positive_replacement_exists_unique`), exact total degree `3k` (`R_poly_totalDegree`), exact top homogeneous component (`R_poly_topHom`), divisibility by `s^{\underline{⌈k/2⌉}}` and `t^k` (`R_poly_dvd`), and exact `[s^{2k}]` / positive `[t^{2k}]` leading coefficients (`R_poly_coeffS_2k`, `R_poly_coeffT_2k_pos`).
8. **Explicit `k = 0, 1, 2` Forms & Prime Poles (`ReaddyModuli/ExplicitK2.lean`):** Computes exact closed forms `R_poly_zero_closed`, `R_poly_one_closed`, and `R_poly_two_closed`, proves the exact partial-fraction identity `Q2_line_t2` along `t = 2`, and proves the infinite prime-pole family `Q2_prime_pole_witness` (`p ∣ Q_2(p + 1, 2).den` for every prime `p ∉ {2, 3, 11}`).
9. **Complete Disproof & Non-Vacuity Controls (`ReaddyModuli/MainDisproof.lean`):** Proves non-divisibility on all `⌊3k/2⌋ - 1` pole lines (`R_poly_not_dvd_pole_lines`), complete disproof for all `k >= 2` (`disproof_readdy_conjecture`), Readdy's positive cases `k = 0, 1` (`readdy_conjecture_at_zero`, `readdy_conjecture_at_one`), the exact dichotomies (`readdy_conjecture_dichotomy`, `readdy_conjecture_iff`), Poincare symmetry (`alpha_symm`), Table 1 total cohomology dimensions `σ_0 = 1` through `σ_6 = 14747` (`sigma_0`..`sigma_6`), concrete Table 2 prime-pole witnesses at `(6, 2), (8, 2), (14, 2), (18, 2), (20, 2)` (`Q2_witness_6_2`..`Q2_witness_20_2`), and domain/coefficient non-vacuity (`Lambda_nonempty`, `HasExpPolyCoeff_unique`).

| Verification Criterion | Result |
|---|---|
| Lean 4 Toolchain | `leanprover/lean4:v4.33.1` |
| Mathlib4 Revision | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Compiler Strictness | `-DwarningAsError=true` across library and `scripts/audit_axioms.lean` |
| Total Library LOC (10 `.lean` files) | `8,228` LOC (`8,293` LOC including `scripts/audit_axioms.lean`) |
| Clean Rebuild Time (`rm -rf .lake/build`, 2 threads) | `72.54s` (`3,080` Lake jobs, exit code `0`, `0` warnings) |
| Audit Script Time (`scripts/audit_axioms.lean`) | `2.75s` (exit code `0`, `0` warnings) |
| Total Clean Verification Time | `75.29s` |
| Kernel Axioms (`#print axioms`, 46 declarations) | Strictly subset of `[propext, Classical.choice, Quot.sound]` |
| Forbidden Token Scan (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `@[extern`, `partial def`, `set_option`) | `0` hits across all library files |
| Em-Dash Scan (`U+2014`) & Local-Path Scan | `0` hits across all `.lean` and `.md` files |

---

## 2. Reproducing the Verification

From the project root directory (with `lean-toolchain` pinned to `leanprover/lean4:v4.33.1` and `lake-manifest.json` pinned to Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`):

```bash
rm -rf .lake/build
LEAN_NUM_THREADS=2 nice -n 10 lake build ReaddyModuli --offline
LEAN_NUM_THREADS=2 nice -n 10 lake env lean -DwarningAsError=true scripts/audit_axioms.lean
```

Note: `lakefile.toml` enforces `moreLeanArgs = ["-DwarningAsError=true"]` on `ReaddyModuli`. If reproducing against a freshly downloaded Mathlib cache instead of a pre-populated local package cache, remove the `packagesDir` line in `lakefile.toml` and drop `--offline`.

---

## 3. Module Inventory & LOC

| File | LOC | Mathematical Role |
|---|---:|---|
| `ReaddyModuli/KeelRecursion.lean` | 301 | Symmetrized Keel recursion `alpha`, diagonal EGFs `fSeries`, formal `psInt`, `gSeries`, Readdy Lemma 2.3 (`readdy_lemma23`). |
| `ReaddyModuli/ExpPoly.lean` | 420 | Ring `ExpPoly`, `expScaled`, `expPolyToPS`, `HasExpPolyCoeff`, algebraic injectivity (`expPolyToPS_injective`). |
| `ReaddyModuli/FormalLagrange.lean` | 525 | Residue vanishing in `LaurentSeries` and formal Lagrange-Burmann inversion (`formal_lagrange_inversion`). |
| `ReaddyModuli/QuasilinearPDE.lean` | 401 | Bivariate series `GSeries` / `GSeriesU`, PDE `(1 - u G) G_x = x + (1 + u) G`, formal uniqueness. |
| `ReaddyModuli/ImplicitCurve.lean` | 1,751 | Formal `W^u - u^2 W = A(x, u)` (`implicit_curve`), Lagrange extraction, exponential polynomiality (`fSeries_isExpPoly`). |
| `ReaddyModuli/DefectGrading.lean` | 1,540 | Defect grading `def(x^a u^b) = 2b - a`, conjecture predicates, master finite sum `R_poly k`, `R_poly_hasExpPolyCoeff`. |
| `ReaddyModuli/PositiveReplacement.lean` | 2,234 | Grid-vanishing lemma, Theorem 1 uniqueness, exact degree `3k`, `top_{3k}`, divisibility, `[s^{2k}]` and `[t^{2k}]` bounds. |
| `ReaddyModuli/ExplicitK2.lean` | 614 | Closed forms `R_poly 0`, `R_poly 1`, `R_poly 2`, exact partial fraction `Q2_line_t2`, prime poles `Q2_prime_pole_witness`. |
| `ReaddyModuli/MainDisproof.lean` | 433 | Pole-line non-divisibility, complete disproof for `k >= 2`, dichotomy, Readdy `k = 0, 1` controls, Table 1 & 2 witnesses. |
| `ReaddyModuli.lean` | 9 | Root library aggregator importing all 9 submodules. |
| `scripts/audit_axioms.lean` | 65 | Standalone `#print axioms` audit covering all 46 exported declarations. |
| **Total** | **8,293** | (`8,228` library LOC + `65` audit script LOC; `72.54s` clean build + `2.75s` audit = `75.29s`) |

---

## 4. Exact Kernel Axiom Audit (`scripts/audit_axioms.lean`)

Running `LEAN_NUM_THREADS=2 nice -n 10 lake env lean -DwarningAsError=true scripts/audit_axioms.lean` exited with code `0`, `0` warnings, in `2.75s`, printing:

```text
'ReaddyModuli.alpha_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.alpha_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.alpha_succ_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.readdy_lemma23' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.expPolyToPS_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.HasExpPolyCoeff.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.formal_lagrange_inversion' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.quasilinear_pde' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.quasilinear_pde_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.implicit_curve' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.fSeries_isExpPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.coeff_Ft_polyU_eq_cHat' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.R_poly_hasExpPolyCoeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.mvPoly_eq_zero_of_vanish_grid' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.positive_replacement_exists_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.R_poly_totalDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.R_poly_topHom' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.R_poly_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.R_poly_coeffS_2k' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.R_poly_coeffT_2k_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.R_poly_zero_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.R_poly_one_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.R_poly_two_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.Q2_line_t2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.Q2_prime_pole_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.R_poly_not_dvd_pole_lines' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.disproof_readdy_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.readdy_conjecture_at_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.readdy_conjecture_at_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.readdy_conjecture_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.readdy_conjecture_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.alpha_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.sigma_0' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.sigma_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.sigma_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.sigma_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.sigma_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.sigma_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.sigma_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.Q2_witness_6_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.Q2_witness_8_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.Q2_witness_14_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.Q2_witness_18_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.Q2_witness_20_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReaddyModuli.Lambda_nonempty' does not depend on any axioms
'ReaddyModuli.HasExpPolyCoeff_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 5. Hygiene Scans

All hygiene checks returned zero matches across the formalization and documentation:

```bash
grep -rn $'\xe2\x80\x94' ReaddyModuli ReaddyModuli.lean scripts STATEMENT_CHECK.md VERIFICATION.md
grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|set_option)\b|@\[extern|partial def' ReaddyModuli ReaddyModuli.lean
wc -l STATEMENT_CHECK.md   # 50 lines (< 60)
```
