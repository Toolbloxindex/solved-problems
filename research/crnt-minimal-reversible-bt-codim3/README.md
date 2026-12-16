# Minimal reversible oscillators and higher bifurcations in bimolecular mass-action networks

**Author:** Tomás Correia (Delft University of Technology, Delft, The Netherlands; [https://www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
**Edition:** Version 2.0 (16 December 2026; DOI [10.5281/zenodo.25261342](https://doi.org/10.5281/zenodo.25261342); concept DOI [10.5281/zenodo.25239816](https://doi.org/10.5281/zenodo.25239816))
**Canonical Page:** [https://www.tomdco.com/research/crnt-minimal-reversible-bt-codim3](https://www.tomdco.com/research/crnt-minimal-reversible-bt-codim3)

## Abstract

We determine componentwise minima for local bifurcations at positive equilibria within weakly and fully reversible bimolecular mass-action networks. Of 294 conservative rank-three directed five-cycles on four species, nine admit Hopf and seven admit Bautin bifurcations. An order-three weak focus yields three nearby limit cycles at fixed mass. Among minimal reversible trees, 148 open and 95 closed classes admit Hopf bifurcations, with 147 and 94 admitting Bautin points. Nondegenerate Bogdanov-Takens points under weak reversibility require six complexes and six directed reactions, attained with three open or four closed species.

This deposit contains a preprint, LaTeX source and two standalone Python verifiers. It classifies conservative rank-three five-cycles and minimal fully reversible trees, and supplies examples and lower bounds for higher local bifurcations. Directed reactions and reversible pairs are counted separately. The certificates use integer and rational arithmetic, polynomial coefficient tests and outward interval bounds.

## Contents

- `paper.tex` / `paper.pdf` (archived on Zenodo as `crnt-minimal-reversible-bt-codim3.pdf`): Complete self-contained LaTeX manuscript and compiled PDF.
- `verify_crnt_455.py`: Standalone Python verification script accompanying this release.
- `verify_crnt_rev_bt.py`: Standalone Python verification script accompanying this release.
- `REPLAY.md`: Standalone verification and LaTeX build instructions.

## Reproducing Verification and PDF Build

### 1. Run the standalone Python verifier(s)

Requires Python 3.10 or later (standard library only):

```bash
python3 -I -B verify_crnt_455.py
python3 -I -B verify_crnt_rev_bt.py
```

### 2. Compile the manuscript from source

Requires a standard TeX Live distribution (`pdflatex`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Verification and Disclosure

AI-assisted mathematical reasoning with independent cross-model audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
