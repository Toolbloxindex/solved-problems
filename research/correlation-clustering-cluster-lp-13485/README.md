# A 1.3485 Cluster LP Rounding and Approximation Algorithm for Correlation Clustering

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 1.0 (16 December 2026; DOI [10.5281/zenodo.25275015](https://doi.org/10.5281/zenodo.25275015); concept DOI [10.5281/zenodo.25275014](https://doi.org/10.5281/zenodo.25275014))
**Canonical research page:** [www.tomdco.com/research/correlation-clustering-cluster-lp-13485](https://www.tomdco.com/research/correlation-clustering-cluster-lp-13485)

## Summary

Proves a deterministic `2697/2000 = 1.3485` Cluster LP rounding guarantee and deterministic polynomial-time `(1.3485 + epsilon)`-approximation algorithm for complete unweighted minimum-disagreement correlation clustering:

- **Deterministic `1.3485` Cluster LP rounding & `(1.3485 + epsilon)`-approximation:** Takes the cheaper of deterministic first-hit cluster sampling and a new shared-threshold pivot procedure (applying one shared uniform threshold $U \in [0, 1)$ across all positive spokes of a pivot and drawing conditionally independent coins on negative spokes, aggregated via a 3D variance potential), improving the previous strongest record (`2773/2000 = 1.3865`, García-Soriano and Schohn, `arXiv:2607.27829v3`, 3 November 2026) by `19/500 = 0.038`.
- **Narrowed Cluster LP integrality gap:** Establishes `4/3 <= sup OPT(G)/CL(G) <= 2697/2000 = 1.3485`, closing over `71%` of the remaining gap to `4/3` (leaving width `91/6000 approx 0.01517`), together with exact finite optima `OPT(L(K_n)) = 2 C(n, 3) - 5` and `CL(L(K_n)) = (3/2) C(n, 3)` (`n >= 5`) and a self-contained deterministic polynomial-size auxiliary LP solver.
- **Exact degree-eight polynomial certificate:** Across all 8 triangle sign strings, exact polytope hyperplane splitting, triangulation, and adaptive bisection certify `14,636` accepted leaves (depth `<= 6`) with `2,414,940` nonnegative terminal degree-eight homogeneous integer coefficients.

## Files

- `paper.pdf`: Compiled 8-page AMS journal (`amsart`) preprint PDF.
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard.
- `verify_correlation_clustering.py`: Standalone zero-float exact Python 3 verifier (standard library only; SHA-256 `e41a88df586e73ee76dcc175f97c71adc205f8b2b4af194e2af1f700a7e0dfac`; `7,267` initial tetrahedra, `14,636` accepted leaves, `2,414,940` nonnegative terminal coefficients, `111,298` grouped checks, `0` failures, `17.0s`, peak RSS `18.0 MiB`, enforcing `RLIMIT_AS = 235,000,000` bytes).
- `REPLAY.md`: Reproducibility commands for exact verification and PDF compilation.

## Verification

```bash
python3 -I -B verify_correlation_clustering.py
python3 -I -B -O verify_correlation_clustering.py
```

## Disclosure

AI mathematical reasoning tools assisted with proof development, independent adversarial auditing, exposition, and exact verification scripting. Independent human specialist peer review remains pending, and the author takes full responsibility for the content as published.
