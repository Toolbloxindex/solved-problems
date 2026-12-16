# A Deterministic (4/9 - epsilon)-Approximation for Non-Monotone Submodular Maximization under a Matroid Constraint

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 1.0 (16 December 2026; DOI [10.5281/zenodo.25274803](https://doi.org/10.5281/zenodo.25274803); concept DOI [10.5281/zenodo.25274802](https://doi.org/10.5281/zenodo.25274802))
**Canonical research page:** [www.tomdco.com/research/deterministic-submodular-matroid-4-9](https://www.tomdco.com/research/deterministic-submodular-matroid-4-9)

## Summary

Designs a deterministic polynomial-time `(4/9 - epsilon)`-approximation algorithm for maximizing an arbitrary nonnegative, not necessarily monotone, submodular set function subject to an arbitrary matroid independence constraint (including cardinality constraints) in the exact value and independence oracle model:

- **Deterministic `(4/9 - epsilon)` matroid & cardinality guarantee:** For every integer $q \ge 3$, returns an independent set $I \in \mathcal{I}$ satisfying $f(I) \ge R_q \max_{J \in \mathcal{I}} f(J)$ with $R_q = \frac{4}{9}(1 - 1/q)(1 - 2/q)$ in deterministic time $2^{O(q^6)} \operatorname{poly}(n, q)$ (polynomial bit complexity for each fixed $q$); setting $q = 30{,}000$ gives $R_{30000} = 449955001/1012500000 > 1111/2500 = 0.4444$.
- **Improvement over prior deterministic frontier:** Surpasses the previous strongest deterministic matroid guarantee (`0.401`, Chen, Lin, Sun, and Zhang, `arXiv:2610.16785v1`, 12 October 2026) by more than `+0.0434`, closing over `68%` of the remaining gap to the strongest randomized guarantee (`2 sqrt(3) - 3 approx 0.4641016`, Aggarwal and Du, November 2026).
- **Fixed-count shared-slot derandomization:** Packs all $n$ elements into $O(q^6)$ shared fixed-count slot blocks (independent of $n$), eliminating multilinear extension sampling; combines capacity-constrained greedy on small coordinates ($x_i < 1/q$), an observable lower/upper chain $4/9$ comparison on large coordinates ($x_i \ge 1/q$), fixed-count to independent Bernoulli coupling, Harris-decoupled extended pipage rounding with a self-contained integer submodular minimizer, and deterministic Frank-Wolfe approximate projection.

## Files

- `paper.pdf`: Compiled 9-page AMS journal (`amsart`) preprint PDF.
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard.
- `verify_submodular.py`: Standalone zero-float exact Python 3 verifier (standard library only; SHA-256 `cd6682481854e9a9810e93a5168e0801d9f32d7847377d0fd48e6b0243de1b68`; `173,064` exact checks, `0` failures, `1.7s`, peak RSS `14.6 MiB`, enforcing `RLIMIT_AS = 235,000,000` bytes).
- `REPLAY.md`: Reproducibility commands for exact verification and PDF compilation.

## Verification

```bash
python3 -I -B verify_submodular.py
python3 -I -B -O verify_submodular.py
```

## Disclosure

AI mathematical reasoning tools assisted with proof development, independent adversarial auditing, exposition, and exact verification scripting. Independent human specialist peer review remains pending, and the author takes full responsibility for the content as published.
