# Verification Guide: Al Fran, Simpson & Tuffley (2019), Conjecture 8.1

This document gives complete, reproducible instructions for verifying the Lean 4 formalization of Al Fran, Simpson & Tuffley (*Australas. J. Combin.* 75(3), 2019, Conjecture 8.1) in this project.

## 1. Environment & Toolchain

- Lean toolchain: `leanprover/lean4:v4.33.1` (pinned in `lean-toolchain`)
- Mathlib4 revision: `0df444a360eaa60ab8c11dca51a86af692955474` (pinned in `lakefile.toml` and `lake-manifest.json`)
- Strict warning mode: `moreLeanArgs = ["-DwarningAsError=true"]` in `lakefile.toml`

## 2. Clean Build Reproduction

Run a full clean build from scratch (fetching prebuilt Mathlib oleans first on a fresh clone):

```bash
lake exe cache get
rm -rf .lake/build
LEAN_NUM_THREADS=2 nice -n 10 lake build AlFranSimpsonTuffley
```

Observed clean build result:
- Exit code: `0` (3058 Lake jobs, 0 errors, 0 warnings under `-DwarningAsError=true`)
- Clean build wall time: `152.19s` (`< 180s`)

## 3. Axiom Audit Reproduction

Run the standalone axiom audit script checking `#print axioms` on all 40 major exported theorems and non-vacuity examples:

```bash
LEAN_NUM_THREADS=2 nice -n 10 lake env lean -DwarningAsError=true scripts/audit_axioms.lean
```

Observed audit result:
- Exit code: `0` (wall time `3.30s`)
- Every checked theorem depends solely on Lean's three standard axioms: `[propext, Classical.choice, Quot.sound]`.
- Zero occurrences of `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or custom axioms.

## 4. Module Architecture & Line Counts

| File | LOC | Role |
| --- | ---: | --- |
| `AlFranSimpsonTuffley.lean` | 20 | Root import module |
| `AlFranSimpsonTuffley/Basic.lean` | 826 | Hypercube `Q_n`, spanning trees, signatures, edge slides, (quasi-)irreducibility |
| `AlFranSimpsonTuffley/Water.lean` | 574 | Leftmost water-filling algorithm, basin property, Hall matching & gap >= 3 |
| `AlFranSimpsonTuffley/Structure.lean` | 2101 | Upright trees, Tuffley (2012) inequalities & Cor. 15, reducible chains & fibers |
| `AlFranSimpsonTuffley/Reduction.lean` | 2422 | AST19 Thm. 8.3 (saturated reduction) and Thm. 7.1 (necessity / disconnectedness) |
| `AlFranSimpsonTuffley/Moves.lean` | 2253 | Quotient slides, lower-face tree replacement, `combineUpright` decomposition |
| `AlFranSimpsonTuffley/ForestMoves.lean` | 1728 | Prescribing lower edges, walking vertical edges, `forest_slide_upper` |
| `AlFranSimpsonTuffley/Exchanges.lean` | 1835 | 4-slide `tile_slide_lift`, `exchange_of_cut_and_split`, telescoping exchanges |
| `AlFranSimpsonTuffley/Tiles.lean` | 2821 | Uniform sliding-tile theorem (gap >= 3), `Q_3` cases, water splitting & basin classes |
| `AlFranSimpsonTuffley/ReachSplit.lean` | 2356 | Half 2 (`reach_water_split_of_irreducible`), 4-slide vacancy descent, subcube lift, automatic cut |
| `AlFranSimpsonTuffley/HalfOne.lean` | 2557 | Half 1 (`reach_irreducible_lower_face`), `minRedCard` induction, AST19 Theorem 8.2 |
| `AlFranSimpsonTuffley/SmallCases.lean` | 487 | Constructive base cases `n = 1, 2, 3, 4` (`connected_dim_1..4`, `no_irreducible_dim_2`) |
| `AlFranSimpsonTuffley/MainTheorem.lean` | 253 | `conjecture_8_1` (both directions, all `n >= 1`) and 7 verified examples (`n = 2..5`) |
| **Library Subtotal** | **20233** | 13 Lean files |
| `scripts/audit_axioms.lean` | 61 | `#print axioms` verification for all 40 major theorems and examples |

## 5. Hygiene Audit

Check that no escape hatches, unfinished proofs, or prohibited tokens appear in the Lean sources:

```bash
grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe|set_option)\b|implemented_by|@\[extern|\bpartial\s+def\b' \
  AlFranSimpsonTuffley.lean AlFranSimpsonTuffley/
```

Expected result: zero matches (exit code `1` from `grep`).
