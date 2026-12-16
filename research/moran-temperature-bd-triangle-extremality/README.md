# Temperature-initialized Birth-death fixation on unweighted graphs: a universal gap to weighted graphs and an extremal triangle

**Author:** Tomás Correia (Delft University of Technology, Delft, The Netherlands; [https://www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
**Edition:** Version 2.0 (16 December 2026; DOI [10.5281/zenodo.25261381](https://doi.org/10.5281/zenodo.25261381); concept DOI [10.5281/zenodo.25238990](https://doi.org/10.5281/zenodo.25238990))
**Canonical Page:** [https://www.tomdco.com/research/moran-temperature-bd-triangle-extremality](https://www.tomdco.com/research/moran-temperature-bd-triangle-extremality)

## Abstract

We study the Moran Birth-death (Bd) evolutionary process on a finite connected graph when a single mutant of relative fitness r > 0 arises under temperature initialization (chosen with probability proportional to vertex temperature). For graphs without self-loops, a known bound states that the fixation probability is at most r/(r + 1). We prove three unconditional theorems for simple unweighted connected graphs G on n >= 3 vertices. First, we establish a universal strict separation between weighted and unweighted graphs: rho_T(G, r) < r/(r + 1) - r^2 / ((r + 1)^3 (r + 4)) for every unweighted connected G and all r > 0. Second, we derive the exact high-fitness expansion rho_T(G, r) = 1 - a_1(G)/r + O(r^{-2}) with a_1(G) = 1 + <(t - 1)^2> and sharp universal constant c* = 1. Third, we prove unconditional triangle extremality across all r > 0 and all n >= 3: rho_T(G, r) < r^2 / (r^2 + r + 1) = rho_T(K_3, r) for every connected simple unweighted graph G != K_3 and every r > 0. Accompanied by standalone exact-arithmetic verification scripts.

## Contents

- `paper.tex` / `paper.pdf` (archived on Zenodo as `moran-temperature-bd-triangle-extremality.pdf`): Complete self-contained LaTeX manuscript and compiled PDF.
- `verify_moran_all_r.py`: Standalone Python verification script accompanying this release.
- `verify_moran_paper.py`: Standalone Python verification script accompanying this release.
- `REPLAY.md`: Standalone verification and LaTeX build instructions.

## Reproducing Verification and PDF Build

### 1. Run the standalone Python verifier(s)

Requires Python 3.10 or later (standard library only):

```bash
python3 -I -B verify_moran_paper.py
python3 -I -B verify_moran_all_r.py
```

### 2. Compile the manuscript from source

Requires a standard TeX Live distribution (`pdflatex`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Verification and Disclosure

AI-assisted mathematical reasoning with independent cross-model audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
