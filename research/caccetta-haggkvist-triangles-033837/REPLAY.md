# Replay and Verification Instructions

**Paper:** Directed Triangles Below 0.33837, Short Directed Cycles, and Minimum-Outdegree Second Neighborhoods
**Zenodo DOI:** [10.5281/zenodo.25261975](https://doi.org/10.5281/zenodo.25261975) (Concept DOI [10.5281/zenodo.25261974](https://doi.org/10.5281/zenodo.25261974))

## 1. Exact Computational Verification

Requires Python 3.10 or later on Linux (standard library only; run without `-O`):

```bash
python3 -I -B verify_caccetta_triangle_seymour.py
```

Exits with status 0 after 181,529 exact integer and rational checks (0 failures, peak RSS ~70.9 MiB under 235 MB RLIMIT_AS), verifying all 43 Bareiss-checked Gram matrices, all 242 quadratic cones, all 6,583 six-vertex triangle-free oriented graph classes (4,168,935 labeled graphs, sorted endpoint digest `4edebd5b222ef54ce813ce410db00646ee77edaf7dea1e7a4c615530d6a769f8`), and all 3,842 short-cycle ball steps.

## 2. Recompile PDF from Source

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
