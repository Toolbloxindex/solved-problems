# Statement Check: `amarilli-paperman-constrained-shuffle-finite-star`

## 1. Original Conjecture Reference
- **Source:** Conjecture 3.10 of Amarilli and Paperman (*ICALP 2018*, p. 115:6), concerning NP-hardness of the fixed-language constrained shuffle problem `CSh[F*]` for finite-star languages `F*`.
- **Reduction Formalized:** A polynomial-time (unary-size) many-one reduction from `UNARY-3-PARTITION` to `CSh[F*]` via a maximal-ratio generator in `F`.

## 2. Audited Lean Statements
The root module `FiniteStarShuffle` (`FiniteStarShuffle.lean`, 1 LOC) exports `FiniteStarShuffle/Reduction.lean` (886 LOC). Two main theorems are audited by `scripts/Audit.lean` (6 LOC):

1. `FiniteStarShuffle.finite_star_three_partition`
   - **Hypotheses:** A finite language `F` over an alphabet with decidable equality and a letter `a` satisfying `FiniteStarShuffle.Admissible F a` (`a` occurs in some word of `F`, and `F` contains no nonempty pure-`a` word).
   - **Conclusion:** There exists a maximal-ratio generator `u` in `F` such that for every valid `UNARY-3-PARTITION` instance `(n, m, T, x)` with `n = 3*m`, `T/4 < x_j < T/2`, and `sum_j x_j = m*T`:
     `ThreePartition x m T <-> CSh F (instanceWords a u S m T x)`.
2. `FiniteStarShuffle.emitted_size`
   - **Conclusion:** The total emitted word length equals `2 * (|aPart a u| + |other a u|) * S * m * T`, certifying unary (polynomial) size of the reduction output.

## 3. Exact Scope, Hypotheses, and Boundaries
- **Proven in Lean:** Maximal-ratio potential, prefix bound, scaled `UNARY-3-PARTITION` gadget (`instanceWords`), soundness and completeness (`ThreePartition x m T <-> CSh F (instanceWords a u S m T x)`), and the emitted-size identity (`FiniteStarShuffle.emitted_size`).
- **Standard background outside Lean:** Strong NP-hardness of `UNARY-3-PARTITION` and routine polynomial-time constructibility of the explicitly length-bounded word list `instanceWords a u S m T x`.
- **Exact signature check:** `scripts/Audit.lean` runs `#check @FiniteStarShuffle.finite_star_three_partition` and `#check @FiniteStarShuffle.emitted_size`, exposing all binders, typeclass arguments, and quantification of `S`.

## 4. Trust Base and Static Hygiene
- **Toolchain:** `leanprover/lean4:v4.33.1`, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, build flag `-DwarningAsError=true`.
- **Axioms (`#print axioms`):** Strictly `[propext, Classical.choice, Quot.sound]` for both `FiniteStarShuffle.finite_star_three_partition` and `FiniteStarShuffle.emitted_size`.
- **Hygiene scan:** `0` occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, or `set_option`.
- **Measured timings:** Clean build `19.33s` (`3,008` Lake jobs, `0` warnings, `0` errors); audit script `3.09s`.

## 5. Non-Vacuity and Fidelity Check (< 5 Minutes)
- **Admissibility is non-vacuous:** `FiniteStarShuffle.Admissible F a` holds for any finite language `F` containing `a` in some word and containing no nonempty pure-`a` word (for example, `F = {ab}` over `{a, b}` with letter `a`), matching the nontrivial finite-star case of Conjecture 3.10.
- **Input domain is non-vacuous:** Valid `UNARY-3-PARTITION` instances `(n, m, T, x)` with `n = 3*m`, `T/4 < x_j < T/2`, and `sum_j x_j = m*T` exist for every `m >= 1` (e.g., `T = 12` and `x_j = 4`, where `3 < 4 < 6`), and the equivalence covers both YES and NO instances.
- **Manual definition audit:** In `FiniteStarShuffle/Reduction.lean`, verify the definitions of:
  - `FiniteStarShuffle.Admissible` (language admissibility condition on `F` and `a`),
  - `ThreePartition` (exact 3-element partition into `m` triples summing to `T`),
  - `CSh` (constrained shuffle membership in `F*` for a list of input words),
  - `instanceWords`, `aPart`, and `other` (gadget encoding and witness word decomposition),
  - independence of the scaling parameter `S` from the input instance `(m, T, x)` in `#check` output.

## 6. One-Command Local Verification
Run from the repository root (if Mathlib oleans are not cached, run `lake exe cache get` first):

```bash
lake build FiniteStarShuffle && lake env lean -DwarningAsError=true scripts/Audit.lean
```

**Verification criteria:**
- Exit code `0` with `0` warnings and `0` errors under `-DwarningAsError=true`.
- `#check` output displays the full unabstracted types of `FiniteStarShuffle.finite_star_three_partition` and `FiniteStarShuffle.emitted_size`.
- `#print axioms` output lists only `propext`, `Classical.choice`, and `Quot.sound` for both theorems.
