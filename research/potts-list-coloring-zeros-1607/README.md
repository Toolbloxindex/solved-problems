# Zero-Free Tubes for List Antiferromagnetic Potts Models Beyond 1.607 Delta and 1.42 Delta via the First-Matching-Neighbor Identity

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 1.0 (16 December 2026; DOI [10.5281/zenodo.25269340](https://doi.org/10.5281/zenodo.25269340); concept DOI [10.5281/zenodo.25269339](https://doi.org/10.5281/zenodo.25269339))
**Canonical research page:** [www.tomdco.com/research/potts-list-coloring-zeros-1607](https://www.tomdco.com/research/potts-list-coloring-zeros-1607)

## Summary

Proves graph-uniform multivariate complex zero-free tubes containing the entire antiferromagnetic interval $[0, 1]$ and deterministic Barvinok-Patel-Regts FPTAS algorithms for the list Potts partition function $Z_G(\mathbf{w}) = \sum_{\sigma \in \prod_v L_v} \prod_{uv \in E : \sigma_u = \sigma_v} w_{uv}$ on finite simple graphs of maximum degree at most $\Delta \ge 3$ with arbitrary vertex lists $|L_v| \ge q$ and independent complex edge activities $w_e \in \mathbb{C}$:

- **General bounded-degree graphs (all $\Delta \ge 3$):** zero-freeness holds whenever $q > \Delta + (\Delta - 1)/\sqrt{e} \approx 1.606531\Delta$ (with explicit rational tubes at $q \ge \Delta + 0.607(\Delta - 1)$ and $q \ge \Delta + 0.606531(\Delta - 1)$ and tube width $\Omega(\Delta^{-1})$), improving Liu-Sinclair-Srivastava (`2 Delta`), Bencs-Berrekkal-Regts (`TheoretiCS` Jan 2026, `1.998 Delta`), Vigoda (`11/6 Delta`), Chen-Feng-Guo-Zhang-Zou (`FOCS 2025`, `1.809 Delta`), and Shao-Shi (`arXiv:2610.12456`, Oct 2026, `11/6 Delta` and `1.809 Delta` for $\Delta \ge 125$) by over $0.20\Delta$.
- **Triangle-free (including bipartite) graphs:** zero-freeness holds for $q \ge 71\Delta/50 = 1.42\Delta$ (`1,096` exact rational 2D boxes), shattering the $1.763\Delta$ barrier by $0.343\Delta$.
- **Small maximum degrees $\Delta = 3, 4, 5, 6, 7, 8$:** exact rational 3D box covers certify $q \ge 4, 6, 7, 9, 11, 12$ on general graphs (and $q \ge 10, 11$ at $\Delta = 7, 8$ on triangle-free graphs), achieving the sharp optimal uniform threshold $q = 4$ for subcubic graphs.
- **Deterministic FPTAS:** Barvinok-Patel-Regts interpolation yields a deterministic FPTAS across $[0, 1]$ (including proper list coloring counts at $w_e = 0$) even with unbounded explicit list sizes.

## Files

- `paper.pdf`: Compiled 7-page AMS journal (`amsart`) preprint PDF.
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard.
- `verify_potts_counting.py`: Standalone zero-float exact Python 3 verifier (standard library only; SHA-256 `235486d07736e35ca735c91b0190d5fe3b1b3c057b171314a5e4b05252648559`; `11,866` exact checks, `0` failures, `2.97s`, peak RSS `13.3 MiB`, enforcing `RLIMIT_AS = 235,000,000` bytes).
- `REPLAY.md`: Reproducibility commands for exact verification and PDF compilation.

## Verification

```bash
python3 -I -B verify_potts_counting.py
python3 -I -B -O verify_potts_counting.py
```

## Disclosure

AI mathematical reasoning tools assisted with proof development, independent adversarial auditing, exposition, and exact verification scripting. Independent human specialist peer review remains pending, and the author takes full responsibility for the content as published.
