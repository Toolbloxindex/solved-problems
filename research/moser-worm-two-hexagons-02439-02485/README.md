# Two Rational Hexagons for Moser's Worm Problem: Upper Bounds 0.243900 and 0.24849

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-4142](https://orcid.org/0009-0002-4052-4142); `research@tomdco.com`)  
**Domain:** Discrete & Convex Geometry  
**Zenodo DOI (v1.0):** `10.5281/zenodo.25421571` (Concept DOI: `10.5281/zenodo.25421570`)  
**Paper:** [paper.pdf](paper.pdf) (6 pages, `amsart`) and [paper.tex](paper.tex)  
**Canonical research page:** [www.tomdco.com/research/moser-worm-two-hexagons-02439-02485](https://www.tomdco.com/research/moser-worm-two-hexagons-02439-02485)

## Summary

Constructs two explicit rational convex hexagons proving:

- **Full Euclidean isometries $E(2)$:** $M_E < 2439/10000 = 0.243900$, beating Keller (`arXiv:2609.21968`, `0.246332237201...`) by `-0.0024322` (`> 33%` of `[0.239, 0.246332237201]`).
- **Proper motions $SE(2)$ (zero reflections):** $M_S < 24849/100000 = 0.24849$, beating Blanco Gómez (18 Dec 2026, Zenodo `25376725`, `0.256700468785...`) by `-0.0082105` (`> 53%` of `[0.2414, 0.256700468785]`).

Both certificates introduce a **six-way signed support-obstruction test** at each placement node, allowing subtraction of competing obstructions at the same orientation while preserving a strict lower bound by the shortest visiting path length.

## Verification

```bash
ulimit -v 1600000
bash verify/replay.sh
```

- **Primary four-process checker (`verify/certificate/check.py`):** Exited `0` in `61.85 s` (`32,120 KiB` peak RSS); `0` floats; `E.xz` (`132,423` placements, `74,544` reflected, `61,212` splits, `723,328` leaves, `627,088` signed, `53,414` distinct matrices) and `S.xz` (`25,973` placements, `0` reflected, `12,919` splits, `142,785` leaves, `113,233` signed, `12,020` distinct rotations); `19/19` negative tests rejected.
- **Independent clean-room blind referee (`verify/verify_moser_blind.py`):** Zero shared code or imports; exited `0` in `125.85 s` (`50,204 KiB` self RSS); `129/129` exact zero-float adversarial unit-length worms; `8/8` negative tests rejected.

## Disclosure

AI mathematical reasoning tools assisted with candidate shape search, certificate tree construction, proof drafting, independent cross-family adversarial auditing, and exact verification scripting. No computer-assisted result from external preprints is assumed. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the mathematical content.
