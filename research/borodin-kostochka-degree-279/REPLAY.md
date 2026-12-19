# Reproducible Verification Guide (`borodin-kostochka-degree-279`)

All numerical inequalities required for the base case $D = 279$ (and the lower boundary check for $9 \le D \le 278$ plus the independent Appendix comparison) are verified using exact integer and `fractions.Fraction` arithmetic only, with zero floating-point literals, zero external solvers, zero precomputed tables, and zero network access.

## Command

```bash
bash verify/replay.sh
```

The replay script enforces `ulimit -v 1600000` (1.6 GB virtual memory cap) and runs four stages sequentially:

1. **Static Zero-Float & Hygiene AST Gate:** Parses all 7 Python modules (`verify/certificate/*.py` and `verify/verify_bk279_blind.py`) and asserts zero `float` literals, zero `float` references, zero em dashes, zero triple hyphens, and zero scratch paths.
2. **Lower Boundary Check (`certificate/check.py boundary`):** Confirms that with the fixed scalar parameters of Sections 6 and 7, sparse leftover rates exceed $\lambda = 1.48$ for all $9 \le D \le 277$ (minimum floor $1{,}545{,}067 \times 10^{-6}$ at $D = 277$) and the deficit-2 private-center bound at $D = 278$ gives ceiling $576{,}272 \times 10^{-6}$ whose rate exceeds $\lambda$.
3. **Primary Exact Rational Certificate (`certificate/check.py`):** Verifies every LLL activity inequality at $D = 279$ across sparse/cut leftovers (max rate $1{,}313{,}526 \times 10^{-6} < 1{,}480{,}000 \times 10^{-6}$), small deficits $p = 1, \dots, 6$ (tightest at $p = 2$: family $4{,}033{,}747 \times 10^{-6} < 4{,}350{,}000 \times 10^{-6}$, fixed center $1{,}435{,}350 \times 10^{-6} < 1{,}480{,}000 \times 10^{-6}$), and all seven large-deficit bands covering $7 \le p \le 132$ (max rate $363{,}170 \times 10^{-6} < 1{,}480{,}000 \times 10^{-6}$), plus the independent Appendix uncapped insertion comparison (`445906`).
4. **Independent Zero-Shared-Code Clean-Room Verifier (`verify_bk279_blind.py`):** Reimplements every structural inequality, leftover DP/Fourier bound, small-deficit potential-count/mixture bound, and large-deficit band bound directly from the manuscript equations without importing any module from `verify/certificate/`, matching every bound digit-for-digit (tightening $p = 2$ family rate by $3$ millionths to $4{,}033{,}744 \times 10^{-6}$).

## File Inventory

- `paper.tex` / `paper.pdf`: 18-page standalone `amsart` manuscript (`belousov_lint.py` 0 errors / 0 warnings, zero `pdflatex` warnings).
- `verify/replay.sh`: Single-command replay entry point.
- `verify/certificate/{check,common,lll,leftovers,local,large}.py`: Primary exact-arithmetic certificate modules.
- `verify/verify_bk279_blind.py`: Independent zero-shared-code clean-room verifier.
