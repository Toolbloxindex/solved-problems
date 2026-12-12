# An Upper Bound of 284 for Cap Sets in F_3^7 via Global Minimum-Direction Pencils and Exact Integer Certificates

**Author:** Tomás Correia (Independent researcher, Delft, The Netherlands; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
**Edition:** Version 1.0 (12 December 2026; DOI [10.5281/zenodo.25110330](https://doi.org/10.5281/zenodo.25110330); concept DOI [10.5281/zenodo.25110329](https://doi.org/10.5281/zenodo.25110329))

## Contents

- `paper.tex` / `paper.pdf`: Complete self-contained LaTeX manuscript and compiled PDF (100% pure ASCII TeX) proving `a(7) <= 284` from first principles (simultaneously reproving `a(2) <= 4`, `a(3) <= 9`, `a(4) <= 20`, affine uniqueness of 19- and 20-caps in `F_3^4`, minimum section 8 for 44-caps in `F_3^5`, `a(5) <= 45` with unique 45-cap spectrum `{(18,18,9), (15,15,15)}`, forced `(45,45,21)` direction for every 111-cap in `F_3^6`, and `a(6) <= 112` with unique 112-cap spectrum `{(45,45,22), (40,36,36)}`).
- `verify/verify_upper_bound.py`: Standalone zero-float Python 3.10+ certificate verifier (467 lines, importing only `fractions.Fraction`, refusing `-O`) executing every finite search, symmetry check, and exact integer dual certificate from dimension 1 to `a(7) <= 284`.
- `verify/check_glue.cpp`: Independent C++17 re-verification of all six dimension-5 gluing exclusions (`c <= 7` in a 44-cap) using 128-bit bitmasks with only `0 in C`, without difference-orbit reduction or central-symmetry pruning on `B`.
- `verify/audit.cpp` and `audit.py`: Independent C++17 unnormalized ordered-grid cross-checker recovering `T` via `18 T = sum U(Y_j) - 3(U(A) + U(B) + U(C))` and evaluating all 24 integer certificates in signed 128-bit integer arithmetic (`__int128`) across 1,455,232 ordered dimension-6 grids and 333,753,209 ordered dimension-7 grids.

## Reproducing Verification and PDF Build

### 1. Run the standalone exact-integer Python verifier

Requires Python 3.10 or later (no external packages):

```bash
python3 -I -S -B verify/verify_upper_bound.py | tee upper.log
```

Expected output (in ~44 s): `PASS. No 285-cap in dimension 7. Hence a(7) <= 284.` (exit code 0).

### 2. Run the independent C++17 cross-checkers

Requires `g++` supporting C++17 and `__int128`:

```bash
g++ -std=c++17 -O3 -march=native verify/check_glue.cpp -o check_glue && ./check_glue
g++ -std=c++17 -O3 -march=native verify/audit.cpp -o audit && python3 -B verify/audit.py
```

Expected output: all six dimension-5 profiles excluded by `check_glue` (~5 s), and exact bit-for-bit agreement of all 24 margins (`All margins agree`, ~9 s) from `audit.py`.

### 3. Compile the manuscript from source

Requires a standard TeX Live distribution (`pdflatex`, `amsart`, `tikz`, `booktabs`, `hyperref`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Expected result: clean `paper.pdf` with zero errors, zero LaTeX warnings, and zero Overfull/Underfull `\hbox` or `\vbox` diagnostics.

## Transparency Note

AI mathematical reasoning tools (GPT-6.3 Astra, together with independent cross-family adversarial verification) assisted with proof development, LP certificate discovery, code auditing, and exposition. Every finite search and exact integer dual certificate is verified with zero floating-point operations in Python (`verify_upper_bound.py`) and independently cross-checked in signed 128-bit C++ (`audit.cpp`, `check_glue.cpp`). Independent human specialist peer review and Lean 4 formalization remain pending, and the author takes full responsibility for the mathematical content.
