# The Planar Bunkbed Problem: Unconditional Proof for W_4-Minor-Free Multigraphs and 25-Vertex Planar Counterexamples

**Author:** Tomas Correia (Independent researcher, Delft, The Netherlands; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
**Date:** 11 December 2026

## Contents

- `paper.tex` / `paper.pdf`: Complete self-contained pure-ASCII LaTeX manuscript and compiled 15-page PDF establishing two flagship results on the Planar Bunkbed Problem using exact, zero-floating-point integer and rational certificates:
  1. **Theorem 1 (Unconditional Proof for All `W_4`-Minor-Free Multigraphs):** Proves generalized `C_2`-bunkbed percolation, unconditionally implying the Strong (Inhomogeneous, Conditioned-`T`), Complete (Unconditioned), and Alternate Bunkbed Conjectures, for every finite `W_4`-minor-free multigraph (a minor-closed planar family of treewidth at most 3). This unconditionally resolves all outerplanar graphs (unsettled since Linusson's 2019 retraction of his 2011 proof), all series-parallel / `K_4`-minor-free / partial 2-tree graphs (`tw <= 2`, certified by an exact 12-facet, 14-extreme-ray pointed cone `K_{K_4}`), and all 2-sums of `K_4`'s, cycles, and edges (certified by an exact zero-leak 16-dimensional orthogonal channel reduction `B_16` of the 52-state 2-cut partition space and a strictly extreme 51-ray integer cone `K_{W_4}` with zero redundant rays). In particular, every minimal forbidden minor in Denart's finite obstruction set `H` contains `W_4` as a minor, sharpening the previous necessary condition from a subdivided diamond `D` to `W_4`.
  2. **Theorem 2 (Exact Treewidth-4 Bound, Exact Alternate-Model Identity, and 25-Vertex Planar Counterexample Records):** Proves that all pure-fan substitutions `G(n_0, ..., n_5)` into Hollom's 10-vertex, 6-hyperedge 3-uniform hypergraph are simple, connected, and planar with exact treewidth 4 and an octahedron `K_{2,2,2}` minor; derives the exact 52-term multilinear `p -> 0` asymptotic `Delta_lim(R_0, ..., R_5)` (`min_{|V| <= 24} Delta_lim = +58`, uniquely at `(2,6,5,3,5,5)`; unique `|V| = 25` minimizer `-226` at `(3,6,5,3,5,5)` among 79 negative tuples); proves the exact non-asymptotic Alternate Bunkbed identity `Delta_alt(G(n_0, ..., n_5)) = Delta_lim(n_0 - 1, ..., n_5 - 1) / 2^{|E|}`; and certifies the unified 25-vertex, 48-edge planar counterexample `G(3,6,5,3,5,5)` setting new size records for both weighted bond percolation (`Delta ~= -6.684623e-95 < 0` at `p_path = 1/100, p_spoke = 99/100`, improving the published 28-vertex, 54-edge record of Gladkov, Pak, and Zimin) and the Alternate Bunkbed Model (exact rational gap `-113 / 2^47 ~= -8.029133e-13`, alongside secondary 25-vertex witnesses `-137 / 2^48` and `-7 / 2^44`). Independently confirms Maciej Nowicki's (Ioxelyn, `doi:10.5281/zenodo.24485429`) 73-vertex, 144-edge uniform `p = 1/2` fair-bond witness `G(6,16,16,6,16,15)` bit-for-bit.
- `verify_bunkbed_w4.py`: Standalone isolated Python 3 verification suite using the Python standard library only (`collections`, `fractions`, `functools`, `itertools`, `math`, `random`, `time`), executing `5,848,475` zero-float exact integer and `Fraction` assertions with zero failures across five suites covering Lemmas 1 through 5b and Theorem 2.

## Reproducing Verification and PDF Build

### 1. Run the standalone verification suite

Requires Python 3 (standard library only; no external packages):

```bash
python3 -I verify_bunkbed_w4.py
```

Expected output (in approximately 27 seconds on a single CPU core, peak RSS ~45 MiB):

```text
ALL 5,848,475 ZERO-FLOAT EXACT VERIFICATION ASSERTIONS PASSED IN ~27s.
```

### 2. Compile the manuscript from source

Requires a standard TeX Live installation (`pdflatex`, `amsart`, `tikz`, `booktabs`, `hyperref`):

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Expected output: 15-page `paper.pdf` with zero errors, zero warnings, and zero Overfull or Underfull `\hbox` diagnostics.

## Transparency Note

AI mathematical reasoning tools assisted with proof development, literature verification, exposition, and verification scripting. Formal verification in Lean 4 has not yet been carried out and is planned as separate follow-up work. Independent human specialist peer review remains pending, and the author takes full responsibility for the mathematical content.
