# Reproduction Receipt: `santa-claus-clp-gap-13-4` (v2.0, Lean 4 Machine-Checked)

## 1. End-to-End Lean 4 Formalization (`verify/lean4/`)

- **Toolchain:** `leanprover/lean4:v4.37.0-rc1`
- **Mathlib Pin:** `leanprover-community/mathlib4` commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`
- **Compiler Flags:** `-DwarningAsError=true`, `autoImplicit = false`, `relaxedAutoImplicit = false`
- **Codebase Size:** `8,191` lines across `9` Lean source files (`0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` custom axioms, `0` `native_decide`, `0` `unsafe`)
- **Master Bundle:** `SantaClaus134.santa_claus_13_4_master` (bundling Theorem 1 `santa_claus_clp_gap_13_4`, Proposition 7.1 `six_row_lp_optimal`, and the 4-player gap-2 witness)
- **Preprint PDF SHA-256 (v2.0):** `45551ea55bbf36a5c85671646ee8d3cbe9a00144b66e1af1b088faf7403883b6`

### Lean 4 Reproduction Commands

```bash
cd verify/lean4
lake build
lake env lean SantaClaus134/Audit.lean
```

### Recorded Lean 4 Verification Results

- Clean build from scratch: `Build completed successfully (6637 jobs).` (`0` errors, `0` warnings).
- Axiom audit (`SantaClaus134/Audit.lean`): All `23/23` audited declarations (`santa_claus_13_4_master`, `santa_claus_clp_gap_13_4`, `hasIntegralAllocation_normalized`, `eta_ge_card_normalized`, `topological_transversal`, `meshulam_edge_ineq`, `weighted_incidence_bound`, `fat_clique_reduction`, `run_phase`, `first_stopping_lemma`, `second_stopping_lemma`, `phaseC_P1_adj`, `phaseC_P1_same_player`, `phaseC_P2`, `phaseC_P3`, `product_lemma`, `residual_value_bound`, `six_row_lp_lower_bound`, `six_row_lp_tight_attainment`, `six_row_lp_optimal`, `gap2_clp_feasible`, `gap2_integral_le_one`, `gap2_integral_one`) depend exclusively on `[propext, Classical.choice, Quot.sound]`.

## 2. Standalone Exact Rational Python Verifier (`verify_santa_claus_gap.py`)

- **Script:** `verify_santa_claus_gap.py` (401 lines, Python standard library `fractions`, `itertools`, and `functools` only; 0 floats, 0 true-divisions, 0 `assert` statements)
- **Script SHA-256:** `f52a2b2672af2277086ec90d10bc6fabc9e557f4a81c5c9d9bbe05bfec21bcc5`
- **Stdout SHA-256:** `dc83f4bd2fa1c97811925257fab92b80f10e01f4c7590a80e3fe6dcfeeaafeeb`

### Python Reproduction Commands

```bash
prlimit --as=235000000:235000000 python3 verify_santa_claus_gap.py
prlimit --as=235000000:235000000 python3 -O verify_santa_claus_gap.py
```

### Recorded Python Results (Python 3.14.4)

- Normal mode: exit code `0`, wall time `0.19s`, peak RSS `13,440 KiB`.
- Optimized `-O` mode: exit code `0`, wall time `0.15s`, peak RSS `13,468 KiB`.
- Byte-identical stdout across both runs (`cmp` exit code `0`).
