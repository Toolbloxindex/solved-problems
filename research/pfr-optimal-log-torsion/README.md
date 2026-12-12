# Optimal Logarithmic Exponents for Bounded-Torsion PFR, the U^3(F_p^n) Inverse Theorem, and a Six-Variable Ternary Bound

**Author:** Tomás Correia (Independent researcher, Delft, The Netherlands; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
**Edition:** Version 1.0 (12 December 2026; DOI [10.5281/zenodo.25110264](https://doi.org/10.5281/zenodo.25110264); concept DOI [10.5281/zenodo.25110263](https://doi.org/10.5281/zenodo.25110263))

## Contents

- `paper.tex` / `paper.pdf`: Complete self-contained LaTeX manuscript (100% pure ASCII TeX) and compiled 19-page PDF proving:
  1. **Theorem 1 (Optimal `Theta(log m)` Bounded-Torsion PFR for All Integer Moduli `m >= 2`):** With `L = ceil(log_2 m)`, `log_2 floor(sqrt(m)) <= B(m), B_+(m) <= 188 L - 73` for all two-sided-admissible penalties across every abelian group of torsion `m >= 2` (even or odd, prime or composite), settling the optimal asymptotic exponent order as `Theta(log m)` and giving subgroup covering bounds `p_max(m) K^{188 L - 72} <= m K^{188 L - 72}` for both `|A + A| <= K|A|` and `|A - A| <= K|A|`.
  2. **Theorem 2 (Six-Variable Ternary World Record over `F_3^n`):** `B(3), B_+(3), c_KL(3) <= 747/50 = 14.94`, yielding the covering bound `3 K^{797/50} = 3 K^{15.94}` over `F_3^n` for both sum and difference doubling (improving Gowers-Green-Manners-Tao `> 1,900`, Shmalo `34.570`, and Correia Dec 11 `32.875` / Lean-verified `33`).
  3. **Theorem 3 (Direct `U^3(F_p^n)` Inverse Theorem with `eta^{O(log p)}` Correlation):** For every odd prime `p >= 3`, `||f||_{U^3} >= eta` (`0 < eta <= 1/2`) implies `max_{deg q <= 2} |E_x f(x) e_p(-q(x))| >= eta^{147 + 5L + 1920 C}` with `C = 188 L - 72` (and `C = 797/50` at `p = 3`), collapsing the correlation exponent from `O(p^3)` and `O(p^2)` to `O(log p)` via a direct, self-contained proof.
- `verify/lean4/`: Complete end-to-end pure-kernel Lean 4.33.1 / Mathlib formalization (`PFRLogM`, `9,484` library LOC across `51` Lean files, zero `sorry`, zero `native_decide`, `-DwarningAsError=true`, `autoImplicit = false`, `105/105` audited declarations strictly standard axioms: 104 on `[propext, Classical.choice, Quot.sound]`, 1 on `[propext]`). See [verify/lean4](https://github.com/Toolbloxindex/solved-problems/tree/main/research/pfr-optimal-log-torsion/verify/lean4), [STATEMENT_CHECK.md](https://github.com/Toolbloxindex/solved-problems/blob/main/research/pfr-optimal-log-torsion/verify/lean4/STATEMENT_CHECK.md), and [VERIFICATION.md](https://github.com/Toolbloxindex/solved-problems/blob/main/research/pfr-optimal-log-torsion/verify/lean4/VERIFICATION.md).
- `verify/verify_pfr_optimal.py`: Standalone zero-float Python verification script (pure integer and `fractions.Fraction` arithmetic, zero external libraries, zero tolerances, zero `assert` statements suppressed by `-O`) certifying all Shannon maps, universal polynomial positivity in `Q[L - 1]`, the exact six-variable ternary dual (`-198297434521/15498951079050 < 0`), KL/covering and `U^3` algebra, all `6,132` subset/subgroup/sign cases in `F_3^2`, the cyclic lower bound through `m <= 512`, and `1,019` exact-entropy comparisons, `242` exact equalities, and `59` conditional compositions across adversarial finite laws.

## Reproducing Verification and PDF Build

### 0. Re-verify the Lean 4.33.1 formalization

From inside `verify/lean4/` (with Lean 4.33.1 / elan installed):

```bash
lake exe cache get && lake build
```

### 1. Run the zero-float exact verifier

Requires only Python 3 (standard library only):

```bash
python3 -B verify/verify_pfr_optimal.py
python3 -I -B -O verify/verify_pfr_optimal.py
```

### 2. Compile the manuscript from source

Requires a standard TeX Live distribution (`pdflatex`, `amsart`, `tikz`, `pgfplots`, `booktabs`, `hyperref`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Transparency Note

AI mathematical reasoning tools assisted with proof development, independent cross-family adversarial auditing, exposition, Lean 4 formalization, and verification scripting. Theorems 1, 2, and 3 (`paper_logm`, `paper_ternary`, `inverse_u3`, `inverse_log`, `inverse_three`) are formally verified end-to-end in pure-kernel Lean 4.33.1 against Mathlib (`0df444a360eaa60ab8c11dca51a86af692955474`), with zero `sorry`, zero `native_decide`, zero warnings, and `105/105` audited declarations depending strictly on standard axioms (104 on `[propext, Classical.choice, Quot.sound]`, 1 on `[propext]`), alongside the independent zero-float verifier `verify/verify_pfr_optimal.py`. Independent human specialist peer review remains pending, and the author takes full responsibility for the mathematical content.
