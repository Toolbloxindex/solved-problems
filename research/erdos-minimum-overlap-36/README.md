# Two Strict Improvements for Erdős's Minimum Overlap Constant

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-4142](https://orcid.org/0009-0002-4052-4142); `research@tomdco.com`)  
**Domain:** Additive Combinatorics / Fourier Analysis  
**Edition:** Version 1.0 (19 December 2026; DOI `10.5281/zenodo.25424685`; Concept DOI: `10.5281/zenodo.25424684`)  
**Paper:** [paper.pdf](paper.pdf) (4 pages, `amsart`) and [paper.tex](paper.tex)  
**Canonical research page:** [www.tomdco.com/research/erdos-minimum-overlap-36](https://www.tomdco.com/research/erdos-minimum-overlap-36)

## Summary

Establishes simultaneous strict improvements on both sides of Erdős's 1955 minimum overlap constant (`Problem 36`, `C_{1b}`):

$$\frac{1522739567}{4000000000} = 0.38068489175 < c \le \frac{6770999828756422981116783067178460171}{17778424443623249800088419431249608704} < 0.380854886788634381.$$

- **Lower bound (also valid for every finite `M(n)/n`):** Improves PR 1244 (`0.38068352`) by `5487/4000000000 = 1.37175e-6` (`~0.8%` of the open gap) using a two-shift cubic-Bernstein subadditivity correction (`4,948` pair cuts across `112` guards) paired with weighted Fourier inequalities across `1,383` leaves.
- **Upper bound:** Improves PR 1281 by `524351382016672836739 / 8889212221811624900044209715624804352` (`~5.89874e-17`) via an explicit rational step function on `N = 3,506,176` cells (`Q = 2^53`), with all `7,012,351` overlap knots verified exactly by integer convolution (unique max `K_{-1286862} = 54167998630051383848934264537427681368`).

## Verification and Audit Patch Disclosure

```bash
ulimit -v 1600000
bash verify/replay.sh
```

- **Audit patch disclosure:** During hostile auditing, Striker R3 caught a missing scale factor `BASE = 2^80` at line 143 of the submitted primary lower-bound verifier (`ceil(18*error)` corrected to `ceil(18*BASE*error)`). The bundled `verify/certificate/verify.py` carries this one-token fix; the certificate passes intact with minimum margin `10,558,217e-18 > 0` (down `17e-18` from `10,558,234e-18`).
- **Patched primary exact verifier (`verify/certificate/replay.sh`):** Exited `0` in `43.14 s` (`656,240 KiB` peak RSS); `18/18` negative controls rejected.
- **Standalone upper-bound cross-check:** Independent 5-prime 151-bit CRT C NTT checker (zero GMP, zero Python) verified all `7,012,351` overlap knots.
- **Independent clean-room blind referee (`verify/verify_overlap_blind.py`):** Zero shared code; replayed all guards, `1,383` leaves (confirming minimum margin `10,558,217.11e-18`), and all `7,012,351` overlap knots in `107.95 s` (`707,440 KiB` peak RSS); `10/10` negative controls rejected.

## Disclosure

AI mathematical reasoning tools assisted with dual optimization, cubic pair-cut subadditivity construction, step-function optimization, proof drafting, independent cross-family adversarial auditing, and exact verification scripting. No computer-assisted bound from external preprints is assumed as an input. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the mathematical content.
