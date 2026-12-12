# Breaking the Two-Fifths Barrier for Frankl's Union-Closed Sets Conjecture via Resampled Labelled Unions and Four-Indicator Divergence Certificates

**Author:** Tomás Correia (Independent researcher, Delft, The Netherlands; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); email: thomas.correia.dc@gmail.com)
**Edition:** Version 1.0 (12 December 2026; DOI [10.5281/zenodo.25113498](https://doi.org/10.5281/zenodo.25113498); concept DOI [10.5281/zenodo.25113497](https://doi.org/10.5281/zenodo.25113497))

## Contents

- `paper.tex` / `paper.pdf`: Complete self-contained LaTeX manuscript (100% pure ASCII TeX) and compiled 21-page PDF proving:
  1. **Theorem 1 (Breaking the 2/5 Barrier for Union-Closed Families):** Every finite union-closed family of distinct finite sets with nonempty union contains an element belonging to strictly more than `40111/100000 = 0.40111` of its members, providing the first rigorous universal lower bound exceeding `2/5 = 0.40` for Frankl's 1979 union-closed sets conjecture (improving prior bounds `781/2000 = 0.3905`, `0.3888`, `0.3850905`, `0.38288525`, `0.38271`, `0.38234`, and `(3 - sqrt(5))/2 ~ 0.38197`).
  2. **Theorem 2 (Resampled Labelled-Union Entropy Inequality):** For any random binary word `X` on finitely many coordinates with independent copy `Y`, coordinatewise union `Z = X u Y`, shared auxiliary coordinate labels `L = (L_1, ..., L_n)` obeying a one-copy independence rule, two conditionally independent ordered decompositions `P^1, P^2` given the entire shared pair `C = (Z, L)`, and all four arm-choice unions `U_{jk} = P^{1,j} u P^{2,k}` with mean entropy `bar{H}(U) = (1/4) sum_{j,k} H(U_{jk})`, if `Pr(X_i = 0) >= 59889/100000` for every coordinate `i`, then `(3/7) H(Z) + (4/7) bar{H}(U) >= (1 + 10^{-7}) H(X)` (in natural logarithms).
  3. **Corollary 2.1 (Divergence Form):** Under the same omission hypothesis on any law supported on a union-closed family `F` of size `N`, `(3/7) D(L(Z) || Unif(F)) + (4/7) * (1/4) sum_{j,k} D(L(U_{jk}) || Unif(F)) <= ln N - (1 + 10^{-7}) H(X)`, yielding Theorem 1 directly.
  4. **Four-Indicator Divergence Theorem, Global Test Ceilings, and Exact Local Obstruction:** Proves a posterior-free four-indicator Shearer divergence theorem at `gamma = 3/4` certifying the full continuum of joint posteriors without any posterior mesh; proves sharpness of the `(k - 1)` history-cost factor for `k` returns; certifies global test ceilings for `19` resampling schemes across `2,658` outward-rounded intervals; bounds the binary-label pure-product ceiling to `(0.40287573, 0.40287574)`; and proves an exact obstruction (Theorem 9.2) showing that this local square-decoupled certificate framework cannot reach `0.401112`, within two millionths of the proved bound.
- `verify/lean4/`: Complete end-to-end pure-kernel Lean 4.33.1 / Mathlib formalization (`UnionClosed040111`, `12,277` library LOC across `86` Lean files, zero `sorry`, zero `native_decide`, `-DwarningAsError=true`, `autoImplicit = false`, `134/134` audited declarations strictly standard axioms: 108 on `[propext, Classical.choice, Quot.sound]`, 25 on `[propext, Quot.sound]`, 1 on `[propext]`). See [verify/lean4](https://github.com/Toolbloxindex/solved-problems/tree/main/research/union-closed-labelled-040111/verify/lean4), [STATEMENT_CHECK.md](https://github.com/Toolbloxindex/solved-problems/blob/main/research/union-closed-labelled-040111/verify/lean4/STATEMENT_CHECK.md), and [VERIFICATION.md](https://github.com/Toolbloxindex/solved-problems/blob/main/research/union-closed-labelled-040111/verify/lean4/VERIFICATION.md).
- `verify/verify_union_closed_040.py` (SHA-256 `14f097a8850ce7d9e5bd684ea6c66dace640f1c5d34f89466bec8e394cfeb82d`): Standalone zero-float Python 3.10+ verification script (standard library only, exact integer and `fractions.Fraction` arithmetic, zero floating-point operations, zero external packages, zero `assert` statements so `-O` disables no check) certifying:
  - all `23` entropy bands from `0.7 > ln 2` down to `e_* = 3/10000` (`2,065` total nodes, `114,448` unordered grid rows, minimum certified surplus `388,231 x 10^{-12}` beyond the required `1 + 10^{-7}` gain);
  - all `96,596` within-band reference-pair requirements (`85,155` distinct pairs, at most `17` witness steps) via exact denominator-cleared integer inequalities;
  - all analytic low-entropy inequalities for `e <= 3/10000` (`180` subintervals on `[1/10, 1]` plus size-bias and subinterval bounds);
  - all `19` scheme ceilings across `2,658` outward-rounded intervals, endpoint demo intervals, sharp history-cost checks (`k = 2, 3, 4`), binary-label ceiling, old-posterior counterexample, and `0.401112` local-certificate obstruction;
  - independent finite-law audits covering all `5,092` nontrivial labeled union-closed families through ground size `4` (`2, 12, 120, 4,958`; `2,686` labelled coordinates), `8` pure product audits, and `60` exact all-ones mixture audits at omission `59889/100000`.

## Reproducing Verification and PDF Build

### 0. Re-verify the Lean 4.33.1 formalization

From inside `verify/lean4/` (with Lean 4.33.1 / elan installed):

```bash
lake exe cache get && lake build
```

### 1. Verify file integrity and run the zero-float exact verifier

Requires Python 3.10+ (standard library only; runs identically with or without `-O`, completing in roughly 2 minutes on a single CPU core):

```bash
sha256sum verify/verify_union_closed_040.py
python3 -I -B -O verify/verify_union_closed_040.py
```

Expected SHA-256:

```text
14f097a8850ce7d9e5bd684ea6c66dace640f1c5d34f89466bec8e394cfeb82d  verify/verify_union_closed_040.py
```

Expected output:

```text
Threshold 40111/100000 omission 59889/100000 gain 1/10000000
Grid OK 23 bands, 114448 rows, minimum surplus in trillionths 388231
Pair bounds OK 96596 requirements, 85155 distinct pairs, 17 maximum witness steps
Low entropy inequalities OK
Obstruction tests OK 19 schemes, 2658 intervals
Endpoint rate intervals OK, plain below 1 and labelled above 1
Sharp history cost tests OK for k = 2, 3, 4
Binary label, local method and old posterior limits OK
Families n = 1 OK 2 full union 2 half 1 labelled coordinates 0
Families n = 2 OK 12 full union 8 half 4 labelled coordinates 2
Families n = 3 OK 120 full union 90 half 14 labelled coordinates 54
Families n = 4 OK 4958 full union 4542 half 51 labelled coordinates 2630
All 5092 family audits OK
Product audits OK 8 labelled and plain, 60 all-ones mixtures OK
PASS: strict frequency above 40111/100000
```

### 2. Compile the manuscript from source

Requires a standard TeX Live distribution (`pdflatex`, `amsart`, `tikz`, `pgfplots`, `booktabs`, `hyperref`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Transparency Note

AI mathematical reasoning tools assisted with proof development, independent cross-family adversarial auditing, exposition, Lean 4 formalization, and verification scripting. Theorems 1 and 2 (`union_closed_frequency` and `labelled_inequality`, including all 23 entropy bands, 114,448 unordered grid rows, 96,596 dual pair checks, and 180 analytic low-entropy subintervals) are formally verified end-to-end in pure-kernel Lean 4.33.1 against Mathlib (`0df444a360eaa60ab8c11dca51a86af692955474`), with zero `sorry`, zero `native_decide`, zero warnings, and `134/134` audited declarations depending strictly on standard axioms (108 on `[propext, Classical.choice, Quot.sound]`, 25 on `[propext, Quot.sound]`, 1 on `[propext]`), alongside the independent zero-float verifier `verify/verify_union_closed_040.py`. Independent human specialist peer review remains pending, and the author takes full responsibility for the mathematical content.
