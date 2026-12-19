# Two Smaller Convex Covers for Lebesgue's Universal Covering Problem

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-4142](https://orcid.org/0009-0002-4052-4142); `research@tomdco.com`)  
**Domain:** Discrete & Convex Geometry  
**Zenodo DOI (v1.0):** `10.5281/zenodo.25422842` (Concept DOI: `10.5281/zenodo.25422841`)  
**Paper:** [paper.pdf](paper.pdf) (5 pages, `amsart`) and [paper.tex](paper.tex)  
**Canonical research page:** [www.tomdco.com/research/lebesgue-universal-cover-upper-08440809-sprague](https://www.tomdco.com/research/lebesgue-universal-cover-upper-08440809-sprague)

## Summary

Constructs two explicit compact convex universal covers for Lebesgue's 1914 problem:

- **Full Euclidean isometries $E(2)$:** $a_E < 0.8440809854371$, beating Tiruviluamala PR 1219 (`0.844081119339`) by `1.339019e-7` and crossing `0.8440810`, via two independently selected alignment angles and signed affine LP-dual obstructions linking their failure cases.
- **Proper motions $SE(2)$ (zero reflections):** $a_S < 0.84413770843518655$, removing exact total area `11025/10^18 = 1.1025e-14` from Sprague's 1936 cover (unrounded area in `(0.84413770843519757, 0.84413770843519758)`), proving strictly that Sprague's 90-year-old cover is not optimal even under proper motions alone.

Together with our independent companion lower bound $a_E > 0.8382$ (`10.5281/zenodo.25420203`), we hold both sides of Lebesgue's 1914 constant simultaneously.

## Verification

```bash
ulimit -v 1600000
bash verify/replay.sh
```

- **Primary exact integer verifier (`verify/certificate/verify.py`):** Exited `0` in `6.84 s` (`12,964 KiB` RSS); `0` floats; `12/12` adversarial controls rejected.
- **Independent clean-room 80-digit blind referee (`verify/verify_leb_upper_blind.py`):** Zero shared code; explicit `det = +1` checks on every `SE(2)` motion; exited `0` in `19.33 s` (`26,128 KiB` RSS); `9/9` negative controls rejected.

## Disclosure

AI mathematical reasoning tools assisted with parameter search, discovery of the two-alignment-angle linking obstruction and consecutive-zeros proper-motion argument, proof drafting, independent cross-family adversarial auditing, and exact verification scripting. No computer-assisted theorem from external preprints is assumed. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the mathematical content.
