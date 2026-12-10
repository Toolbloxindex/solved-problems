# Verification Report: `SCG` (Constantinescu-Elkind Single-Crossing Grid Laminar Tilings)

- **Target Result:** Resolution of Conjecture 1 of Andrei Constantinescu and Edith Elkind (*Proportional Representation under Single-Crossing Preferences Revisited*, `arXiv:2010.08637v1`, Sec. 5; AAAI 2021, 5286-5293; Conjecture 22 in *Review of Economic Design* 30, 787-813, 2026).
- **Zenodo Lineage:** Version 2.0 revising Version 1.0 (`10.5281/zenodo.25025676`; concept DOI `10.5281/zenodo.25025675`).
- **Date:** 2026-12-10
- **Status:** **PASS** (pure `Init`, zero Mathlib, 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `unsafe`, 0 `partial`, 0 warnings under `-DwarningAsError=true`, **0 axioms total**, not even `propext`, `Classical.choice`, or `Quot.sound`).

## 1. Build Environment and Exact Reproducibility Commands

- **Lean Toolchain (`lean-toolchain`):** `leanprover/lean4:v4.33.1` (`commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Release)
- **Dependencies:** Pure `Init` only (zero external packages, zero network access).

### Exact Commands

1. **Type-check `SCG.lean` and compile `SCG.olean` (strict warnings):**
   ```sh
   lean -DwarningAsError=true -o SCG.olean SCG.lean
   ```
   - **Result:** Exit code `0`, 0 errors, 0 warnings, `0.97s` real (`1.45s` user, `0.26s` sys). All 9 internal `#print axioms` checks report zero axioms.

2. **Run `scripts/audit_axioms.lean` (exported signature checks, concrete non-vacuity checks, and `#print axioms`):**
   ```sh
   LEAN_PATH=. lean -DwarningAsError=true scripts/audit_axioms.lean
   ```
   - **Result:** Exit code `0`, 0 errors, 0 warnings, `0.39s` real (`0.56s` user, `0.16s` sys). All 4 audited theorems report zero axioms.

3. **Zero-Cheat Grep Check:**
   ```sh
   grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b' \
     SCG.lean scripts/audit_axioms.lean
   ```
   - **Result:** `0` matches.

## 2. File-by-File Summary

| File | LOC | Role |
|---|---:|---|
| `SCG.lean` | 753 | Complete pure-`Init` constructive proof of `SCG.canonical_laminar` (Theorem 1) and `SCG.laminar_optimum` (optimality transfer for Corollary 2), plus internal `#print axioms` checks |
| `scripts/audit_axioms.lean` | 272 | Exported type checks (`#check`), concrete 2x2 non-vacuity witnesses (`nonvacuity_canonical_laminar`, `nonvacuity_laminar_optimum`), and `#print axioms` audit |
| **Total** | **1,025** | **753 LOC core proof + 272 LOC audit script; 0 `sorry`, 0 warnings, 0 axioms** |

- **SHA-256 of `SCG.lean`:** `cf53457daed3f7fce2c4a53b89c27d6e74674e7bcf289490855bf41b0307f36f`

## 3. Verbatim `#print axioms` Output

### From `SCG.lean`
```text
'SCG.canonical_laminar' does not depend on any axioms
'_private.SCG.0.SCG.horizontal_cut' does not depend on any axioms
'_private.SCG.0.SCG.first_cut_or_leaf' does not depend on any axioms
'_private.SCG.0.SCG.choose_bottom' does not depend on any axioms
'_private.SCG.0.SCG.lower_from_witness' does not depend on any axioms
'_private.SCG.0.SCG.classify' does not depend on any axioms
'_private.SCG.0.SCG.pair_strip' does not depend on any axioms
'_private.SCG.0.SCG.fiber_interval' does not depend on any axioms
'SCG.laminar_optimum' does not depend on any axioms
```

### From `scripts/audit_axioms.lean`
```text
'SCG.canonical_laminar' does not depend on any axioms
'SCG.laminar_optimum' does not depend on any axioms
'SCGAudit.nonvacuity_canonical_laminar' does not depend on any axioms
'SCGAudit.nonvacuity_laminar_optimum' does not depend on any axioms
```

## 4. Scope Boundary

`SCG.lean` formally verifies the complete structural laminarity theorem (`SCG.canonical_laminar`) and the optimality transfer from any feasible optimum to a feasible laminar optimum (`SCG.laminar_optimum`) under any transitive objective monotone under pointwise rank improvement. Finite existence of an initial optimum, equivalence between shortest-path single-crossing on rectangular grid graphs and coordinate-box closure (`SCG.SingleCrossing`), and the polynomial runtime and bit-length analysis of the Constantinescu-Elkind dynamic program are proved directly in the companion manuscript.
