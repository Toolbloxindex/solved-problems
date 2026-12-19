# A Lower Bound Above 1.774 for the Real Grothendieck Constant

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-4142](https://orcid.org/0009-0002-4052-4142); `research@tomdco.com`)  
**Domain:** Functional Analysis / Quantum Information  
**Zenodo DOI (v1.0):** `10.5281/zenodo.25422849` (Concept DOI: `10.5281/zenodo.25422848`)  
**Paper:** [paper.pdf](paper.pdf) (5 pages, `amsart`) and [paper.tex](paper.tex)  
**Canonical research page:** [www.tomdco.com/research/grothendieck-real-17740](https://www.tomdco.com/research/grothendieck-real-17740)

## Summary

Proves for the unrestricted infinite-dimensional real Grothendieck constant:

$$K_G^{\mathbb{R}} \ge \frac{62500}{35231} > 1.774005847123272,$$

surpassing `1.774` and improving Kawane's December 2026 archived lower bound (`10^15 / 563933885555270 = 1.773257514...`) by `1486784720437500/1986795472199771737 > 0.000748`, over `11.6%` of the open gap `[1.773258, 1.779666]`. Introduces a **weighted degree-1 Gaussian projection inequality** paired with a reoptimized degree-21 odd Hermite operator, 14 new fibre quadratic forms, two-observable conditioning (`880` exact cube-relaxation plans across `575` unique knot panels), and `197` gap-free continuum segments with `106,932` strictly positive rational Schur-complement pivots.

## Verification

```bash
ulimit -v 1600000
bash verify/replay.sh
```

- **Primary exact dyadic-interval verifier (`verify/certificate/replay.sh`, `H = 2^288`):** Exited `0` in `98.68 s` (`419,448 KiB` peak RSS); `106,932` positive pivots (min lower endpoint `> 5.8e-14`); `18/18` adversarial controls rejected.
- **Independent clean-room blind referee (`verify/verify_kg_blind.py`, `H = 2^384`):** Zero shared code; full single-process replay verified all `946` input pivots + `105,986` segment pivots (`106,932` total) in `1,282.74 s` (`141,180 KiB` RSS); `10/10` adversarial controls rejected in `8.99 s`.

## Disclosure

AI mathematical reasoning tools assisted with operator optimization, discovery of the weighted Gaussian projection inequality, certificate construction, proof drafting, independent cross-family adversarial auditing, and exact verification scripting. No computer-assisted bound from external preprints is assumed. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the mathematical content.
