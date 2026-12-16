# An Edge-Integral Upper Bound of 499999/500000 for Congruent Packings of Regular Tetrahedra

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 1.0 (16 December 2026; DOI [10.5281/zenodo.25282260](https://doi.org/10.5281/zenodo.25282260); concept DOI [10.5281/zenodo.25282259](https://doi.org/10.5281/zenodo.25282259))
**Canonical research page:** [www.tomdco.com/research/tetrahedron-packing-499999-500000](https://www.tomdco.com/research/tetrahedron-packing-499999-500000)

## Summary

Proves that every congruent packing of regular tetrahedra in three-dimensional Euclidean space, periodic or nonperiodic, satisfies the certified upper packing density bound **`phi_cong(T) <= 499999/500000 = 1 - 2 x 10^{-6}`**, paired with a first-principles exact integer verification of the Chen-Engel-Glotzer (`4000/4671`) double-dimer lower bound:

- **Major advance on Hilbert's 18th problem:** The certified empty-space fraction `1/500000 = 2 x 10^{-6}` improves Gravel, Elser, and Kallus (DCG 2011, `2.6 x 10^{-25}`) by more than `7.6 x 10^{18}x`, Chucheng Xiang (`hexagon:2612.01282v1`, 12 December 2026, `8.42091720 x 10^{-10}`) by more than `2375x`, and Yutong Zhang and Yaoran Yang (`hexagon:2612.02294v1`, 15 December 2026, `5 x 10^{-8}`) by `40x`.
- **Common five-radius signed disk certificate:** Building on the constant-chord radial projection kernel $K_r(y) = (\pi^2 \sqrt{r^2 - |y|^2})^{-1}$ and exact four-regime dihedral disk areas $B_t(d, s)$, certifies one universal local deficit inequality `985 D(.12) + 660 D(.18) + 1000 D(.30) + 970 D(.75) + 660 D(.90) >= 1` across all local piece counts by partitioning three- and four-piece neighborhoods into `99` and `279` signed branch leaves sharing a single positive allowance, using bilinear curvature interpolation over closed rectangles.
- **Continuously varying vertex-avoiding radius & variable-chord concavity:** Defines $b(p) = k \min(R, \min_w |p - w|)$ along trimmed edges (guaranteeing a pure two-plane reduction inside $B(p, b(p))$), charges the global squared-radius loss against one common sphere of radius $S = 0.117$ per indexed vertex ($\sum_J \int_J b(p)^2\,dp > 0.001944\,n$), and proves concavity of $t^2 b(p(s))^2 - |y - p(s)|^2 + (1 - k^2 t^2)s^2$ to establish $\int_J K_{t b(p)}(y - p)\,dp \le (\pi \sqrt{1 - k^2 t^2})^{-1}$ with multiplicity bounds $M_t = (5, 5, 5, 7, 7)$ and total weighted cost `< 25700`.

## Files

- `paper.pdf`: Compiled 8-page AMS journal (`amsart`) preprint PDF.
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard.
- `verify_tetra_packing.py`: Standalone zero-float exact Python 3 verifier (standard library only; SHA-256 `141e1c8f2263cfb1c9bd4f09c64c57c206032fc59b8f011716e3e2ed934d0891`; `194,601` exact checks, `0` failures, `5.68s` / `5.90s` under `-O`, peak RSS `27.3 MiB` under `RLIMIT_AS = 235,000,000` bytes).
- `REPLAY.md`: Reproducibility commands for exact verification and PDF compilation.

## Verification

```bash
prlimit --as=235000000:235000000 python3 -I -B verify_tetra_packing.py
prlimit --as=235000000:235000000 python3 -I -B -O verify_tetra_packing.py
```

## Disclosure

AI mathematical reasoning tools assisted with proof development, independent adversarial auditing, exposition, and exact verification scripting. Independent human specialist peer review remains pending, and the author takes full responsibility for the content as published.
