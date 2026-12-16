# Six Exact-Integer Certified Lower Bounds for Oriented Percolation in Dimensions Two, Three, and Four

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 1.0 (16 December 2026; DOI [10.5281/zenodo.25263476](https://doi.org/10.5281/zenodo.25263476); concept DOI [10.5281/zenodo.25263475](https://doi.org/10.5281/zenodo.25263475))
**Canonical research page:** [www.tomdco.com/research/oriented-percolation-d234-exact](https://www.tomdco.com/research/oriented-percolation-d234-exact)

## Summary

Establishes six rigorous exact-integer lower bounds for the critical probabilities of oriented bond and site percolation on the positive hypercubic lattices $\mathbb{L}^d$ in dimensions $d = 2, 3, 4$:

- 2D Bond ($2^{60}$ states, $k = 60$): $p_c^{\mathrm{bond}}(\mathbb{L}^2) \ge 16800000/26199083 > 0.64124381$
- 2D Site ($2^{56}$ states, $k = 56$): $p_c^{\mathrm{site}}(\mathbb{L}^2) \ge 68000000/96997769 > 0.70104705$
- 3D Bond ($2^{21}$ states, $|W| = 21$): $p_c^{\mathrm{bond}}(\mathbb{L}^3) \ge 806410375/2169397123 > 0.37172095$
- 3D Site ($2^{21}$ states, $|W| = 21$): $p_c^{\mathrm{site}}(\mathbb{L}^3) \ge 1055702179/2512727509 > 0.42014192$
- 4D Bond ($2^{18}$ states, $|W| = 18$): $p_c^{\mathrm{bond}}(\mathbb{L}^4) \ge 615747836/2344545589 > 0.26262992$
- 4D Site ($2^{18}$ states, $|W| = 18$): $p_c^{\mathrm{site}}(\mathbb{L}^4) \ge 15810755/54068513 > 0.29242074$

Unifies a general $d$-dimensional competing-parent finite-window operator and pathwise thinning theorem with two exact-integer certification engines: (i) joint adaptive prefix-tree MPS+PSD backward chains with an exact shifted-seminorm bound in $d = 2$, and (ii) a universally acyclic in-place topological DAG factorization with monotone integer-ceiling sweeps in $d = 3, 4$.

## Files

- `paper.pdf`: Compiled 6-page AMS journal (`amsart`) preprint PDF.
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard.
- `verify_oriented_percolation_d234.py`: Standalone standard-library Python 3 exact-integer verifier with embedded SHA-256-checked binary witnesses (SHA-256 `20945569eb5679674a42e9d2efb96c25d2713e861f03c11189f9cae14c434b6a`; all 6 certificates pass with 0 failures in 412.5s, `VmPeak 111,788 kB`, peak RSS `102,208 kB`, enforcing `RLIMIT_AS <= 240,000,000` bytes).
- `REPLAY.md`: Reproducibility commands for exact verification and PDF compilation.

## Verification

```bash
python3 -I -B verify_oriented_percolation_d234.py
```

## Disclosure

AI mathematical reasoning tools assisted with numerical witness search, theorem exposition, independent cross-family adversarial auditing (7,680 dense matrix entries, independent C++ 3D/4D sweep reimplementation, 25,600 pathwise inclusion checks, and interval-adjacency tree coverage), and exact verification scripting. Independent human specialist peer review remains pending, and the author takes full responsibility for the content as published.
