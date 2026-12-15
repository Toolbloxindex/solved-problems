# Short directed cycles from expansion inside out-balls

**Author:** Tomás Correia (Delft University of Technology, Delft, The Netherlands; [https://www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
**Edition:** Version 1.0 (15 December 2026; DOI [10.5281/zenodo.25246854](https://doi.org/10.5281/zenodo.25246854); concept DOI [10.5281/zenodo.25246853](https://doi.org/10.5281/zenodo.25246853))
**Canonical Page:** [https://www.tomdco.com/research/caccetta-haggkvist-4-5-cycles](https://www.tomdco.com/research/caccetta-haggkvist-4-5-cycles)

## Abstract

A finite loopless digraph on n vertices without parallel arcs has a directed cycle of length at most four if its minimum outdegree r is at least 0.28282386330880 n, and of length at most five if r is at least 0.23053863573987 n. Counting reachable pairs inside induced out-balls gives slightly stronger algebraic thresholds. For x = n/r and r > 0, the directed girth is at most min{ceil(1.1582 x), max{40, ceil(1.136 x)}}. This combined bound strictly improves on floor(x) + 73 throughout n/r < 461. The first ceiling alone is strictly below x + 73 exactly when 1.1582 x <= ceil(x) + 72.

The paper proves the four- and five-cycle thresholds by counting and polynomial arithmetic. An exact finite calculation and a graph power construction extend the girth estimates to all cutoffs. The standard-library verifier checks both root isolations, 3,843 quadratics and the transfer constant. Run python3 -I -B verify_extcomb.py on Linux with Python 3.9 or later. Add --replay to reconstruct every quadratic by direct iteration.

## Contents

- `paper.tex` / `paper.pdf` (archived on Zenodo as `caccetta-haggkvist-4-5-cycles.pdf`): Complete self-contained LaTeX manuscript and compiled PDF.
- `verify_extcomb.py`: Standalone Python verification script accompanying this release.
- `REPLAY.md`: Standalone verification and LaTeX build instructions.

## Reproducing Verification and PDF Build

### 1. Run the standalone Python verifier(s)

Requires Python 3.10 or later (standard library only):

```bash
python3 -I -B verify_extcomb.py
python3 -I -B verify_extcomb.py --replay
```

### 2. Compile the manuscript from source

Requires a standard TeX Live distribution (`pdflatex`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Verification and Disclosure

AI-assisted mathematical reasoning with independent cross-model audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
