# Binary counterexamples to the Merino–Welsh inequalities and sharp growth of the Tutte quotient

**Author:** Tomás Correia (Delft University of Technology, Delft, The Netherlands; [https://www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
**Edition:** Version 1.0 (15 December 2026; DOI [10.5281/zenodo.25241205](https://doi.org/10.5281/zenodo.25241205); concept DOI [10.5281/zenodo.25241204](https://doi.org/10.5281/zenodo.25241204))
**Canonical Page:** [https://www.tomdco.com/research/matroid-merino-welsh-counterexample](https://www.tomdco.com/research/matroid-merino-welsh-counterexample)

## Abstract

An explicit connected binary matroid of rank 80 on 160 elements has T(1,1) strictly larger than both T(2,0) and T(0,2). All three Merino-Welsh inequalities fail. This witness is neither self-dual nor 3-connected. A separate probabilistic proof gives self-dual binary counterexamples of arbitrarily high Tutte connectivity, with complementary bases and girth and cogirth equal to the connectivity parameter. The 124-element and 3,072-element bounds are existence certificates only. The maximum squared basis count divided by the product of the axial evaluations has order Theta((9/8)^(N/2)/N) at size N and Theta((2/(sqrt(8)-1))^(2H)/H) for cyclic-flat chains with at most H members, both over all loopless coloopless matroids and over binary ones.

This preprint separates the explicit band matrix from the random symmetric form construction. The latter combines binary representability, self-duality and arbitrarily high Tutte connectivity on the same matroid. The standalone verifier computes the three Tutte evaluations, checks connectivity, complementary bases and a Fano minor, and verifies the finite counting bounds. The matching asymptotic estimates are proved in the manuscript. The deposit includes the PDF, LaTeX source and verify_matroid_ehrhart.py. Run python3 -I -B verify_matroid_ehrhart.py on Linux with the Python standard library.

## Contents

- `paper.tex` / `paper.pdf` (archived on Zenodo as `matroid-merino-welsh-counterexample.pdf`): Complete self-contained LaTeX manuscript and compiled PDF.
- `verify_matroid_ehrhart.py`: Standalone Python verification script accompanying this release.
- `REPLAY.md`: Standalone verification and LaTeX build instructions.

## Reproducing Verification and PDF Build

### 1. Run the standalone Python verifier(s)

Requires Python 3.10 or later (standard library only):

```bash
python3 -I -B verify_matroid_ehrhart.py
```

### 2. Compile the manuscript from source

Requires a standard TeX Live distribution (`pdflatex`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Verification and Disclosure

AI-assisted mathematical reasoning with independent cross-model audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
