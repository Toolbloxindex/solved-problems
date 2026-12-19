# Two Irregular Pentagon Tests and a 0.8382 Lower Bound for Lebesgue's Universal Covering Problem

**Author:** Tomás Correia (`research@tomdco.com`, ORCID: `0009-0002-4052-4142`)  
**Date:** 19 December 2026  
**Domain:** Discrete & Convex Geometry  
**Zenodo DOI (v1.0):** `10.5281/zenodo.25420203` (Concept DOI: `10.5281/zenodo.25420202`)  
**Paper:** [paper.pdf](paper.pdf) (7 pages, `amsart`) and [paper.tex](paper.tex)  
**Verification:** Standalone zero-float Python 3.10+ suite (`bash verify/replay.sh`, see [REPLAY.md](REPLAY.md))

## Main Results

- **Theorem 1 (`0.8382 < a_E <= a_S`):** Under full Euclidean isometries `E(2)` (translations, rotations, and reflections), the minimum area of a compact convex planar universal cover for sets of diameter at most `1` strictly exceeds **`4191/5000 = 0.8382`** (with a uniform positive excess across all placements). This beats Blanco Gómez (11 December 2026: `0.8372`) by `+0.0010`, Tomar (November 2026: `0.8366`) by `+0.0016`, and Brass and Sharifi (2005: `0.832`) by `+0.0062`, removing more than `14.5%` of the gap `[0.8372, 0.844081119339]`. The same lower bound holds when the two mirror-symmetric irregular pentagon tests `P_770, P_850` are replaced by completely asymmetric (trivial symmetry group) diameter-`1` convex polygons.
- **Proposition 1.1 (Explicit placements & necessity of irregular tests):** Certifies that all nine regular bodies `D, R_3, R_5, R_7, R_9, R_11, R_13, R_15, R_17` fit simultaneously in area `< 0.8380850747 < 0.838086`, and that adding either `P_770` or `P_850` alone to `{D, R_3..R_11}` stays strictly below `0.8380`.

## Verification

Run the complete self-contained, pure-integer verification suite (`~18.7 MB`, standard-library Python 3.10+ only, `ulimit -v 1600000`):

```bash
bash verify/replay.sh
```
