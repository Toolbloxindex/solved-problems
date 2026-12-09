# Lean 4 Verification Report: Constrained Shuffle of Finite-Star Languages

This directory contains a self-contained Lean 4 (`v4.33.1`) formalization verifying the polynomial-time many-one reduction from `UNARY-3-PARTITION` to the fixed-language constrained shuffle problem `CSh[F*]` resolving Conjecture 3.10 of Amarilli and Paperman (*ICALP 2018*, p. 115:6).

## Toolchain and Environment

- **Lean toolchain:** `leanprover/lean4:v4.33.1`
- **Mathlib commit:** `0df444a360eaa60ab8c11dca51a86af692955474`
- **Build flags:** `-DwarningAsError=true`
- **Clean build timing:** `19.33s` (`lake build FiniteStarShuffle`, `3,008` Lake jobs, `0` warnings, `0` errors)
- **Audit timing:** `3.09s` (`lake env lean -DwarningAsError=true scripts/Audit.lean`)
- **Axioms:** strictly `[propext, Classical.choice, Quot.sound]`
- **Static hygiene scan:** `0` occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, or `set_option`.

## File Inventory

| File | LOC | Role |
|---|---:|---|
| `FiniteStarShuffle.lean` | 1 | Root module export |
| `FiniteStarShuffle/Reduction.lean` | 886 | Maximal-ratio potential, prefix bound, scaled `UNARY-3-PARTITION` gadget, soundness, completeness, and emitted size bound |
| `scripts/Audit.lean` | 6 | Independent type and `#print axioms` check |

## Audited Main Theorems

1. `FiniteStarShuffle.finite_star_three_partition`: For every finite language `F` over an alphabet with decidable equality and every letter `a` satisfying `FiniteStarShuffle.Admissible F a` (`a` occurs in some word of `F` and `F` contains no nonempty pure-`a` word), there exists a maximal-ratio generator `u in F` such that for every valid `UNARY-3-PARTITION` instance `(n, m, T, x)` with `n = 3*m`, `T/4 < x_j < T/2`, and `sum_j x_j = m*T`, `ThreePartition x m T <-> CSh F (instanceWords a u S m T x)`.
2. `FiniteStarShuffle.emitted_size`: The total emitted word length equals `2 * (|aPart a u| + |other a u|) * S * m * T`, certifying polynomial (unary) size of the reduction.

## Reproducing Locally

```bash
lake exe cache get
lake build FiniteStarShuffle
lake env lean -DwarningAsError=true scripts/Audit.lean
```
