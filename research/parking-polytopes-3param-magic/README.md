# Signed Pseudoforest Generating Functions and Unshifted Magic Positivity for Three-Parameter Parking-Function Polytopes

- **Zenodo v1.0:** [10.5281/zenodo.25293504](https://doi.org/10.5281/zenodo.25293504) (Concept DOI: [10.5281/zenodo.25293503](https://doi.org/10.5281/zenodo.25293503))
- **Research Page:** [tomdco.com/research/parking-polytopes-3param-magic](https://www.tomdco.com/research/parking-polytopes-3param-magic)
- **Classification:** Flagship (math.CO, v1.0)
- **Preprint PDF SHA-256:** `204e7fdb094a9fe61140a6b2302fe36ae89037ebd9d71e038b6d56c8cb610a65` (11 pages)
- **Standalone Verifier:** [`verify_parking3.py`](verify_parking3.py) (Python 3 stdlib only, SHA-256 `d3156ef8ceb6dea524b3514bbca9fe0b97037372b8c7462a54c6c19f5fcdb7e2`)

## Summary

Studies the Ehrhart theory and magic positivity of the three-parameter generalized parking-function polytope `X_n(a, b, ..., b, c)` (`n >= 3`, `a, b >= 1`, `c >= 0`), where the full-support weight `w_n = c - b` in the coordinate-simplex Minkowski decomposition may be negative (placing the regime `0 <= c < b` outside all nonnegative-weight frameworks and extending Hill-Luo-Trinh-Vindas-Melendez `arXiv:2607.15503` for `c = b` and Schubr Zenodo `25136128` for `c >= b`).

Retaining the tree-component count `m` in the labelled pseudoforest expansion yields an exact closed-form generating function for `M_n(y; a, b, c) = (1 - y)^n E_n(y/(1 - y))`. Combining reverse Lagrange extraction, a ten-step rational forest-ratio bootstrap ladder, exact `D = 3` Laurent certificates (`19` residual pairs, `10` Abel-summation convex blocks, `2` boundary series), and two Vandermonde factorizations at `r = 0`, we prove unshifted full-support strict magic positivity for all `n >= 4`: every monomial `x^j z^k c^p` with `j + k + p <= i` appears in `[y^i] M_n(y; 1 + x, 1 + z, c)` with strictly positive coefficient, hence strict magic positivity across all real `a, b >= 1, c >= 0`. We also prove the exact `n = 3` classification (at `c = 0`, magic positivity holds iff `18(a - 1) + 16(b - 1) >= 2`, with `6 M_3(y; 1, 1, 0) = 6 - 2y + y^2`), deduce strict ordinary Ehrhart positivity, strictly negative real-rootedness, ultra-log-concavity, and unimodality of `h*(z)` via self-contained arguments, and independently reproduce Edwin Chan's two dimension-14 counterexamples (`aiXiv:2611.03093`) outside the family.

## Files

- `paper.pdf`: 11-page standalone preprint (`amsart`)
- `paper.tex`: Complete LaTeX source
- `verify_parking3.py`: Standalone pure-integer/rational verifier (zero floats, zero true-divisions, zero `assert` statements)
- `REPLAY.md`: Deterministic verification commands, digests, timings, and memory bounds
