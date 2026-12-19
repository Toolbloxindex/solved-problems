# Spherical Profiles for Grothendieck Constants of Orders Three and Four and a Cubic Local Model for Two-Qubit Werner States

**Author:** Tomás Correia (`research@tomdco.com`, ORCID: `0009-0002-4052-4142`)  
**Date:** 19 December 2026  
**Domain:** Quantum Information Theory / Functional Analysis / Bell Nonlocality  
**Zenodo DOI (v1.0):** `10.5281/zenodo.25418786` (Concept DOI: `10.5281/zenodo.25418785`)  
**Paper:** [paper.pdf](paper.pdf) (15 pages, `amsart`) and [paper.tex](paper.tex)  
**Verification:** Standalone zero-float Python 3.10+ suite (`bash verify/replay.sh`, see [REPLAY.md](REPLAY.md))

## Main Theorems

All terminating decimals denote exact rational numbers.

1. **Theorem 1 (Real Grothendieck constants of orders 3 and 4 and projective Werner locality):**
   - `K_G(3) < 1.44514021` (equivalently `v_proj > 0.69197438` for projective measurements on the two-qubit Werner state), improving Pokutta's December 2026 benchmark (`< 1.445215237167`).
   - `K_G(4) < 1.5188984`, improving Team Marseille's December 2026 benchmark (`<= 1.5189856861370`).
   - Certified via freshly generated spherical harmonic profile mixtures (`law3.txt`, `profiles.txt`, degree `851` on `S^2`; `law4.txt`, `hopf.txt`, degree `381` on `S^3`) and a self-contained second-variation comparison.

2. **Theorem 2 (Arbitrary countably additive POVMs vs. projective measurements):**
   - Simultaneous local hidden-variable model for the two-qubit Werner state up to visibility `v = 0.6393` (`+0.0350` above Goel's December 2026 benchmark `23247/38470 = 0.604289`).
   - Driven by an odd cubic projective response `g(t) = 3t/(2s) - t^3/(2s^3)` (`s = sqrt(3/5)`) paired with four explicit degree-three-orthogonal partition families (pair, split pair, trine, regular tetrahedron) certified across a `935`-box nearest-face subdivision (`faces.txt`).

3. **Theorem 3 (Arbitrary countably additive POVMs on both parties):**
   - Simultaneous local hidden-variable model for the two-qubit Werner state up to visibility `v_POVM = 588039/1000000 = 0.588039` (`+0.027084` above Goel's December 2026 general-POVM benchmark `627669/1118930 = 0.560955`, and exceeding Goel's coplanar benchmark `0.57519236`).
   - Achieved by feeding Theorem 2 into a two-sided extension with a south cap and `32` adjustable angular transfer sectors certified across `216` height intervals (`caps.txt`), plus an explicit measure-theoretic extension to arbitrary measurable outcome spaces.

## Verification

Run the complete self-contained, zero-float verification suite (standard-library Python 3.10+ only, `ulimit -v 1600000`):

```bash
bash verify/replay.sh
```
