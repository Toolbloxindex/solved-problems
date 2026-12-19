# Chromatic and Antiferromagnetic Potts Zeros Below $3.67(\Delta - 1)$ and Below $5.94$ for Subcubic Graphs

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 2.0 (19 December 2026; DOI [10.5281/zenodo.25403100](https://doi.org/10.5281/zenodo.25403100); supersedes v1.0 [10.5281/zenodo.25264265](https://doi.org/10.5281/zenodo.25264265); concept DOI [10.5281/zenodo.25264264](https://doi.org/10.5281/zenodo.25264264))
**Canonical research page:** [www.tomdco.com/research/chromatic-zeros-below-367-cubic-594](https://www.tomdco.com/research/chromatic-zeros-below-367-cubic-594)
**Verification Tier:** Machine-Checked Lean 4 (zero `sorry`, zero custom axioms, zero `native_decide`, pure kernel `decide +kernel` certification of all `216` phase bins, standard axioms `propext`, `Classical.choice`, `Quot.sound` only)

## Summary

Proves new complex zero-free regions for the chromatic polynomial and the multivariate real antiferromagnetic Potts partition function $Z_G(q, \mathbf{w})$ ($w_e \in [-1, 0]$) on finite simple graphs of maximum degree $\Delta$:

- General graphs ($\Delta \ge 3$): $|q| < 3.67(\Delta - 1)$ (weighted: $|q| \ge 3.67\,D$ is zero-free)
- Triangle-free graphs ($\Delta \ge 3$): $|q| < 3.65(\Delta - 1)$ (weighted: $|q| \ge 3.65\max(D, 6p_*)$ is zero-free)
- Subcubic graphs ($\Delta \le 3$): $|q| < 5.94$ (clearing the $|q| = 6$ threshold for all subcubic graphs)
- Small degrees: $|q| < 9.63$ ($\Delta \le 4$), $|q| < 13.32$ ($\Delta \le 5$), $|q| < 16.99$ ($\Delta \le 6$)

Introduces a single distinguished-color external field with an exact second-order multiaffine recursion retaining pairwise neighborhood interaction factors $\beta_{ij} = 1 + w_{ij}$, paired with phase-dependent $32$- to $64$-direction support-function polygons and an overlap-saving large-field extension.

## Files

- `paper.pdf`: Compiled 8-page AMS journal (`amsart`) v2.0 preprint PDF (SHA-256 `fb04cdc0e69ce67c1d982e8b9bacb495ffc18ab6dcc25d83e51694db5a9d6f32`).
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard.
- `verify/lean4/`: Complete portable Lean 4 formalization (`37` Lean files, `29,329` lines, `leanprover/lean4:v4.37.0-rc1` + Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, `-DwarningAsError=true`, `5,961` Lake build jobs, `0` errors / `0` warnings, `23/23` audited declarations depending solely on `[propext, Classical.choice, Quot.sound]`).
- `verify_chromatic_zeros_new.py`: Standalone zero-float exact Python 3 verifier (349 lines, standard library only; SHA-256 `e46476cb97a0f3680181ba22169cbe3c814284cd9e252ad339031da240356f83`; `8,138` exact checks across `216` contiguous phase intervals, `0` failures, `16.33s`, peak RSS `14,624 KiB`, enforcing `RLIMIT_AS = 235,000,000` bytes).
- `REPLAY.md`: Reproducibility commands for Lean 4 verification, exact Python verification, and PDF compilation.

## Verification

```bash
# Lean 4 machine-checked verification
cd verify/lean4 && lake build && lake env lean ChromaticZeros/Audit.lean

# Standalone zero-float Python verification
python3 -I -B verify_chromatic_zeros_new.py
python3 -I -B -O verify_chromatic_zeros_new.py
```

## Disclosure

AI mathematical reasoning tools assisted with proof discovery, independent adversarial auditing, exposition, exact verification scripting, and complete Lean 4 formalization. No prior bound, graph enumeration, or numerical root estimate is assumed. Independent human specialist peer review remains pending, and the author takes full responsibility for the content as published.
