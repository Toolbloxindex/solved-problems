# Cut-Dependent Alignment Angles and Two Smaller Convex Covers for Lebesgue's Universal Covering Problem

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-4142](https://orcid.org/0009-0002-4052-4142); `research@tomdco.com`)  
**Domain:** Discrete and Convex Geometry  
**Edition:** Version 2.0 (24 December 2026; DOI `10.5281/zenodo.25602381`; Concept DOI: `10.5281/zenodo.25422841`; supersedes v1.0 `10.5281/zenodo.25422842`)  
**Paper:** [paper.pdf](paper.pdf) (4 pages, `amsart`) and [paper.tex](paper.tex)  
**Canonical research page:** [www.tomdco.com/research/lebesgue-universal-cover-upper-08440809-sprague](https://www.tomdco.com/research/lebesgue-universal-cover-upper-08440809-sprague)

## Summary

Constructs two explicit compact convex universal covers $\Omega_S$ and $\Omega$ for Lebesgue's 1914 universal covering problem:

$$a_S < \frac{844137708434651418369097}{10^{24}}, \qquad a_E < \frac{844080985437035556235718}{10^{24}}.$$

- **Proper motions $SE(2)$ (strictly $\det = +1$, zero reflections):** Removes two disjoint 121-line convex corner envelopes (`242` cuts total) from Sprague's 1936 cover, excising exact rational area $\Delta_S \in (5.46152524970104 \times 10^{-13}, 5.46152524970105 \times 10^{-13})$, **`49.5376x` larger** than Edition v1.0's `11025/10^18` removal. Introduces a cut-dependent sign-transfer mechanism across `484` cut LP duals and `1,152` closed angular cells (all `6` cyclic choices, `7` integer triples) without assuming simple or isolated zeros.
- **Full Euclidean isometries $E(2)$:** Refines all `6` parameters and both signed affine LP-dual certificates across `256` order-9 curve cells and `512` rotation cells, reducing v1.0's cover area by a further `3.310068e-14` (`-1.339020e-7` below PR 1219).

## Verification

```bash
ulimit -v 1600000
bash verify/replay.sh
```

- **Primary exact integer-interval verifier (`verify/certificate/replay.sh`, `SCALE = 10^48`):** Exited `0` in `4.56 s` (`14,768 KiB` peak RSS); `24/24` breaking adversarial mutations rejected in Striker R3 hostile audit.
- **Independent clean-room blind referee (`verify/verify_leb_step3_blind.py`, `S = 2^320`):** Zero shared code, zero `math`/`numpy`/`scipy`/`decimal`/`fractions`, zero floats, zero `/` AST nodes; verified `13,148` strict inequalities (`14.42 s` main check + `23.20 s` negative controls, `48,904 KiB` peak RSS), explicit $M^\top M = I$ and $\det = +1$ checks on every $SE(2)$ motion, and `13/13` negative controls (including illegal reflection $\det = -1$) rejected.

## Disclosure

AI mathematical reasoning tools assisted with parameter optimization, discovery of the cut-dependent sign-transfer mechanism and two-alignment-angle linking obstruction, proof drafting, independent cross-family adversarial auditing, and exact verification scripting. No computer-assisted theorem from external preprints is assumed. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the mathematical content.
