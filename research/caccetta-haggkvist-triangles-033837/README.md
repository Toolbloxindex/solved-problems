# Directed Triangles Below 0.33837, Short Directed Cycles, and Minimum-Outdegree Second Neighborhoods

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 1.0 (16 December 2026; DOI [10.5281/zenodo.25261975](https://doi.org/10.5281/zenodo.25261975); concept DOI [10.5281/zenodo.25261974](https://doi.org/10.5281/zenodo.25261974))
**Canonical research page:** [www.tomdco.com/research/caccetta-haggkvist-triangles-033837](https://www.tomdco.com/research/caccetta-haggkvist-triangles-033837)

## Summary

Proves that every finite simple loopless directed graph on $n$ vertices with no directed cycle of length at most $3$ satisfies $\delta^+(G)/n < 33837/100000 = 0.33837$ (improving both Hladký-Král'-Norin's $0.3465$ and Xiang's $0.3385$ order-6 flag-algebra certificate) via an elementary Farkas-duality weighted missing-pair inequality $d^2 \le \frac{\rho}{1-\rho} w^\top M w$, reoptimized exact-integer order-6 flag Gram matrices, and exact sampling with replacement; tightens short-cycle thresholds to $0.282521$ ($m=4$), $0.22957$ ($m=5$), $0.18662$ ($m=6$), $0.163652$ ($m=7$), and $0.143652$ ($m=8$) with uniform girth multiplier $1.14941$ (breaking $1.15$, and $1.136$ for $m \ge 40$); and determines sharp prescribed minimum-outdegree second-neighborhood factors ($1/2$ generally and $1 - \rho > 0.66163$ for triangle-free oriented graphs).

## Files

- `paper.pdf`: Compiled 9-page AMS journal (`amsart`) preprint PDF.
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard.
- `verify_caccetta_triangle_seymour.py`: Standalone exact Python 3 verification script (standard library only; 181,529 exact checks, 0 failures, peak RSS 70,908 KiB under 235 MB RLIMIT_AS).
- `REPLAY.md`: Reproducibility commands for exact verification and PDF compilation.

## Verification

```bash
python3 -I -B verify_caccetta_triangle_seymour.py
```

## Attribution and Disclosure

Small-flag basis indexing and cone array naming in `verify_caccetta_triangle_seymour.py` are adapted from Chucheng Xiang's public order-6 flag-algebra archive ([Zenodo 24792731](https://doi.org/10.5281/zenodo.24792731), CC BY 4.0), with shortened basis, newly constructed 43 Gram factors and multipliers, and our self-contained Missing-Pair Lemma replacing CKLS. AI-assisted mathematical reasoning with independent two-family adversarial audit and standalone exact Python verification. Independent human specialist peer review remains pending, and the author takes full responsibility for the content as published.
