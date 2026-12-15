# Minimal Weakly Reversible Bimolecular Hopf Oscillators

**Author:** Tomás Correia (Delft University of Technology, Delft, The Netherlands; [https://www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
**Edition:** Version 1.0 (15 December 2026; DOI [10.5281/zenodo.25239063](https://doi.org/10.5281/zenodo.25239063); concept DOI [10.5281/zenodo.25239062](https://doi.org/10.5281/zenodo.25239062))
**Canonical Page:** [https://www.tomdco.com/research/crnt-minimal-weakly-reversible-hopf](https://www.tomdco.com/research/crnt-minimal-weakly-reversible-hopf)

## Abstract

We determine the componentwise minimal size (3 species, 5 complexes, 5 reactions) of an open weakly reversible bimolecular mass-action chemical reaction network admitting a positive Andronov-Hopf bifurcation, and we completely classify all networks attaining this bound. First, we give a self-contained proof that every weakly reversible bimolecular network with stoichiometric rank at most two has strictly negative trace at every positive equilibrium and strictly negative weighted planar divergence, ruling out both Hopf bifurcations and periodic orbits for arbitrary reaction counts. Second, we exhaustively classify all 912 isomorphism classes of open rank-three (3, 5, 5) weakly reversible bimolecular networks with zero undecided cases: exactly 901 are unconditionally Hurwitz-stable at every positive equilibrium and exactly 11 admit Hopf bifurcations. All 11 Hopf classes admit supercritical Hopf bifurcations with explicit exact rational witnesses, and exactly 2 admit nondegenerate Bautin (generalized Hopf) bifurcations with certified second Lyapunov coefficients. Finally, we exhibit an exact integer mass-conserving closed (4, 5, 5) weakly reversible bimolecular Hopf oscillator witness with explicit negative first Lyapunov coefficient. Accompanied by a zero-float verification script.

## Contents

- `paper.tex` / `paper.pdf` (archived on Zenodo as `crnt-minimal-weakly-reversible-hopf.pdf`): Complete self-contained LaTeX manuscript and compiled PDF.
- `verify_crnt_355_455.py`: Standalone Python verification script accompanying this release.
- `REPLAY.md`: Standalone verification and LaTeX build instructions.

## Reproducing Verification and PDF Build

### 1. Run the standalone Python verifier(s)

Requires Python 3.10 or later (standard library only):

```bash
python3 -I -B verify_crnt_355_455.py
```

### 2. Compile the manuscript from source

Requires a standard TeX Live distribution (`pdflatex`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Verification and Disclosure

AI-assisted mathematical reasoning with independent cross-model audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
