# Lean 4 and Zero-Float Verification Replay (`woodall-strict-quarter-bound` v2.0)

- **Zenodo Record:** `10.5281/zenodo.25404975` (Concept `10.5281/zenodo.25402609`, superseding v1.0 `10.5281/zenodo.25402610`)
- **PDF SHA-256:** `e9da747549a90661c57ed0a1f0024f25ab7f3ce1fabbe851aaa10ff3f5f2e9d4`

## 1. Complete End-to-End Lean 4 Formal Verification (`verify/lean4/`)

- **Toolchain:** `leanprover/lean4:v4.37.0-rc1`
- **Mathlib Revision:** `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`
- **Build & Axiom Audit:**
  ```bash
  cd verify/lean4
  lake build
  lake env lean WoodallStrictQuarter/Audit.lean
  ```
- **Verified Receipts:** `18,488` lines across `13` Lean 4 files, `6,673` Lake jobs (`-DwarningAsError=true`, `autoImplicit = false`), `0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` custom axioms, `0` `native_decide`, and `62/62` audited theorems/corollaries/lemmas (`thm_strict_quarter`, `cor_tau8_nu3`, `cor_tau12_nu4`, `cor_tau16_nu5`, `thm_tree_peeling`, `thm_local_w2`, `thm_mixed_is_w2plus`, `thm_Ds_family`, `thm_strength_bound`, `thm_d_edge_connected_bound`, `thm_vertex_parity_realization`, `thm_circular_flow_barrier`, `thm_tau7_barrier_D234`, and all supporting lemmas) depending exclusively on `[propext, Classical.choice, Quot.sound]`.

## 2. Standalone Zero-Float Python Replay

- **Replay Command:** `bash verify/replay.sh` (requires POSIX `sh` and Python 3.10+; executed with `python3 -B -S` site packages disabled and `PYTHONHASHSEED=0`; zero external packages, zero SAT/LP solvers, zero floating-point literals, zero `/` true-division operators across all `12` Python modules)

## Verified Three-Stage Replay (Exit Code `0`, `22.36s` wall clock, `18.5 MiB` peak RSS)

1. **Stage 1 (Core Exact Audit, `verify/core/audit.py`):** Verifies all `82,944` root-set supermodularity comparisons, `4,845` scalar truncation cases, `5,135` interface patterns, `38,788` multi-root-set forests, `89,460` local coverage requirements, `24,656` tight-set forest extensions, `7,272` uncrossings (`96` full unions), `1,820` complete lifts, `2,846` positive-cost laminar charging systems across `49,985` Kruskal levels (`165` global Section 5.3 systems, `4,364` three-vertex checks across five terminal coincidence patterns), `160` archived exact rational LP certificates + `36` adversarial benchmark LP gaps (`20` revised positive, `16` old zero), `240` unimodular box enumerations, `210` Theorem 2(a) peels, `96` local two-tree pairs, `4,168` Theorem 3 level inequalities, `72` Theorem 4(a) parity realizations, and all `234` roots of the `tau = 7` barrier (`282/144 = 47/24 < 2`).
2. **Stage 2 (Independent Zero-Shared-Code Clean-Room Stress Audit, `verify/stress_audit.py`):** Independently re-verifies Table (3.2) for `k = 3..6`, asymmetric lifting across all `25` coincidence modes of `(h, x, y) x (b, u, v)` (`52` concrete graphs), `152` local mixed-2-cut contraction lifts (including `f`-disappearance and `1`-vertex quotients), `40` multi-root-set branching runs, `1,270` positive-cost laminar charging systems across `16` adversarial local graphs (`16` full-set unions), `379` Local W2 checks, `200` global Section 5.3 tests with cubic root `o`, and builds `D_234` from scratch to certify `7` disjoint dijoins, exact Gomory-Hu tree proof that all `3`-edge cuts are trivial singletons (`1` 4-edge-connected component of size `162` + `72` singletons), and exact `B/L_0 = 47/24` across all `234` roots.
3. **Stage 3 (Theorem 2(c) `D_s` Density Family Audit, `verify/verify_ds_family.py`):** Explicitly constructs `D_s` for `s = 2..10` (`n = 7..31`, `m = 11..51 = (5/3)(n - 1) + 1 < 2n - 2`), verifies `T_1` spanning tree covering the independent mixed set `I`, `S` connected on `V \ I`, exact Dinic max-flow `lambda(G) = tau(D_s) = 3`, and verifies three explicit pairwise arc-disjoint dijoins (`nu(D_s) = 3`).
