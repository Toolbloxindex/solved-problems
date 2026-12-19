# Reproducible Verification Guide (`dp-borodin-kostochka-degree-473`)

All finite numerical inequalities required for the uniform all-degree correspondence-coloring theorem ($\Delta \ge 473$, $q = \Delta - 1 \ge 472$) are verified using exact integer and `fractions.Fraction` arithmetic only, with zero floating-point literals, zero `float` references, zero external solvers, zero precomputed tables, and zero network access.

## Command

```bash
bash verify/replay.sh
```

The replay script enforces `ulimit -v 1600000` (1.6 GB virtual memory cap) and executes three isolated stages in Python 3.10+:

1. **Static Zero-Float & Hygiene AST Gate:** Parses all 5 Python modules (`verify/certificate/*.py` and `verify/verify_dp_bk473_blind.py`) and asserts zero `float` literals, zero `float` references, zero em dashes, zero triple hyphens, and zero scratch paths.
2. **Primary Exact Rational Certificate (`verify/certificate/{bounds,setup_checks,dense,sparse}.py`):** Verifies all structural checks, vertex/clique/part/comparison selection LLL inequalities (`Vertex margin 1171`, `Load margin 87`), all 19 small-deficit selection & color tests (`k = 6, 11, 14, 17, 20, 11, 13, 9, 10, 9, 9, 8, 9, 8, 8, 8, 8, 8, 8`; min margins `26` and `24` at scale $10^3$), all 273 dense ratio bands (`p >= 20`; min margins `5931` and `2098630` at scale $10^6$), and the complete sparse grid across $500 \le i \le 737$ (`Sparse margin x10^8 = 2650` at `(500, 324, 178, 324)`).
3. **Independent Zero-Shared-Code Clean-Room Verifier (`verify/verify_dp_bk473_blind.py`):** Reimplements every directed logarithm, structural check, 500 random twisted $W_4$ covers, 500 two-root density tests, all 19 small deficits, all 273 dense bands (plus direct $q$-scaling checks at $q \in \{472, 473, 1000, 10^5\}$), and the full sparse grid directly from the manuscript equations without importing any module from `verify/certificate/`, reproducing every bound digit-for-digit.

## File Inventory

- `paper.tex` / `paper.pdf`: Standalone `amsart` manuscript (`belousov_lint.py` 0 errors / 0 warnings, zero `pdflatex` warnings).
- `verify/replay.sh`: Single-command replay entry point.
- `verify/certificate/{bounds,setup_checks,dense,sparse}.py`: Primary exact-arithmetic certificate modules.
- `verify/verify_dp_bk473_blind.py`: Independent zero-shared-code clean-room verifier.
