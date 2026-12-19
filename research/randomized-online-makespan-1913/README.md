# A 1.913-Competitive Randomized Online Algorithm for Makespan Minimization on Identical Machines

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-4142](https://orcid.org/0009-0002-4052-4142); `research@tomdco.com`)
**Edition:** Version 2.0 (19 December 2026; Complete Lean 4 machine-checked formalization; DOI [10.5281/zenodo.25408312](https://doi.org/10.5281/zenodo.25408312); Concept DOI [10.5281/zenodo.25277657](https://doi.org/10.5281/zenodo.25277657))
**Canonical research page:** [www.tomdco.com/research/randomized-online-makespan-1913](https://www.tomdco.com/research/randomized-online-makespan-1913)

## Summary

Breaks Susanne Albers's 24-year-old STOC 2002 upper bound (`1.916`) for non-preemptive randomized online makespan minimization on $m$ identical parallel machines against an oblivious adversary, and gives an explicit finite-rounding refinement of Jianan Lin's November 2026 lower bound. In v2.0, every theorem, corollary, ODE enclosure, interval cover, and packing proof is machine-checked end-to-end in Lean 4:

- **Randomized upper bound `1913/1000 = 1.913` for all $m \ge 10{,}000$:** Improves Albers (STOC 2002, `1.916`) by `0.003` (nearly doubling the randomization advantage over Fleischer-Wahl `1.9201` and crossing Albers's noted `1.915` simple-bias barrier). Uses an `11/20` vs `9/20` mixture of two coordinated schedules where schedule $B$'s dynamic load cap couples to the sum of the largest $(1 - k)m$ loads in updated schedule $A$, analyzed via a variable-omitted-excess potential $F_j$, synchronized critical-crossing charging, and a zero-float ODE interval cover (`188` direct + `88` joint outer intervals).
- **Explicit finite-rounding lower bound for all $m \ge 10{,}000$:** Tunes Jianan Lin's November 2026 branching construction (`arXiv:2611.38209v1`, valid for $m \ge 10^8$) with rational parameters `U = 0.038228, V = 0.060663` and explicit rounding bounds to certify `R_m >= 9896104151/6250000000 - 1/m = 1.58337666416 - 1/m` for every $m \ge 10{,}000$.
- **Complete Lean 4 formalization (`verify/lean4/`):** `46` Lean files, `11,328` lines (`leanprover/lean4:v4.37.0-rc1` + Mathlib `31ce06ea`), `-DwarningAsError=true`, `6,703` Lake jobs, `0` `sorry`, `0` `admit`, `0` `native_decide` (all `276` outer intervals and `5,417` inner boxes checked by pure kernel `rfl`), with all `14` audited declarations depending exclusively on standard axioms `[propext, Classical.choice, Quot.sound]`.

## Files

- `paper.pdf`: Compiled 7-page AMS journal (`amsart`) preprint PDF (v2.0).
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard.
- `verify/lean4/`: Complete Lean 4 formalization (`lake build` and `lake env lean RandomizedMakespan1913/Audit.lean`).
- `verify_randomized_makespan.py`: Standalone zero-float exact Python 3 verifier (SHA-256 `99cc0e98aaf8649b301cc6544553a39c4282ed2425d15e67971998852cc9c3a5`; `203,515` exact checks, `0` failures).
- `REPLAY.md`: Reproducibility commands for Lean 4, Python verification, and PDF compilation.

## Disclosure

AI mathematical reasoning tools assisted with proof development, independent adversarial auditing, exposition, verification scripting, and Lean 4 formalization. Independent human specialist peer review remains pending, and the author takes full responsibility for the content as published.
