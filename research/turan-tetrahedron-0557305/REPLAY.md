# Replay and Verification Instructions

**Paper:** An Exact Seven-Vertex Upper Bound Below 0.557305 for Turán's Tetrahedron Problem
**Zenodo DOI:** [10.5281/zenodo.25262954](https://doi.org/10.5281/zenodo.25262954) (Concept DOI [10.5281/zenodo.25262953](https://doi.org/10.5281/zenodo.25262953))

## 1. Exact Computational Verification

Requires Python 3.10 or later on Linux (standard library only; run without `-O`):

```bash
python3 -I -B verify_turan_3graph.py
```

Exits with status 0 in ~109 seconds (`PASS, zero failures`, peak RSS `147,660 KiB` under `235,000,000`-byte `RLIMIT_AS`; SHA-256 `c4e2dc052ed164534e452db3b2f7a31483b38b657ed83ee34eed92f75f51dec1`), independently verifying the `5/9` and `2/7` lower constructions, all 26 integer Gram factor blocks (`1,491,675` entries), `S_5`-invariance of `w(J, r)`, all `964` six-vertex and `1,295,600` seven-vertex `K_4^(3)`-free classes (`6,328,684,392` labelled graphs), the exact global maximum `35109959657848966980 / 63000000000000000000` (mask `8588886016`), full-stream SHA-256 digest `27c18f23cba4b10f409f60cff0a7265079cf5e1de21c4720153f677dfe0da817`, all 88 independent `S_7`-averaging cross-checks, and the final rational bound `13712639322115603/24605275456776000 < 0.557305`.

## 2. Recompile PDF from Source

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
