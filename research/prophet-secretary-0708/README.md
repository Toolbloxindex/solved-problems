# A Certified 0.708 Competitive Ratio for the Prophet Secretary Problem via Coupled Arrival-Time Clocks

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 1.0 (16 December 2026; DOI [10.5281/zenodo.25270329](https://doi.org/10.5281/zenodo.25270329); concept DOI [10.5281/zenodo.25270328](https://doi.org/10.5281/zenodo.25270328))
**Canonical research page:** [www.tomdco.com/research/prophet-secretary-0708](https://www.tomdco.com/research/prophet-secretary-0708)

## Summary

Proves that the universal competitive ratio $C_{\mathrm{PS}}$ of the Prophet Secretary problem satisfies $C_{\mathrm{PS}} \ge 177/250 = 0.708$ for every finite collection of independent nonnegative random variables $X_1, \dots, X_n$ with arbitrary known distributions (allowing atoms, ties, and non-vanishing winning probabilities) arriving in uniformly random order with identities revealed upon arrival:

- **Universal lower bound (`177/250 = 0.708`):** improves the prior general guarantee (`0.7000149`, Li, Dec 13 2026) by `+0.0079851`, closing more than `35%` of the remaining gap to `0.722637`. On finite supports, coupled backward arrival-time clocks select each item $i$ conditional on every supported value $v$ with probability exactly `(177/250) Pr(i wins offline | X_i = v)`, avoiding Poisson approximations; an exact offline-win measure identity, single-item schedule response bootstrap, and complete integer box cover (`312` empty, `76` direct, `71` DAG-potential leaves) certify clock length $T \le 0.999731 < 1$.
- **Independent companion enclosures (zero-float):** independently brackets the December 14, 2026 finite $250{,}001$-item upper-bound instance (Zenodo `25213527`) in `(0.7226367132, 0.7226367133)`, the classical i.i.d. Hill-Kertz constant $\Gamma_*$ in `(0.74544033, 0.74544034)` (clarifying the inaccuracy of the folklore `0.745133` figure with a self-contained finite-law obstruction), and the Correa-Saona-Ziliotto two-test blind optimum $B_*$ in `(0.675006, 0.675007)`.

## Files

- `paper.pdf`: Compiled 7-page AMS journal (`amsart`) preprint PDF.
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard.
- `verify_prophet_bounds.py`: Standalone zero-float exact Python 3 verifier (standard library only; SHA-256 `d3dfe592382afc5fe50525cf5a8eda41ef48ccacd759ad93c05907ad84313851`; `6,639,788` exact checks, `0` failures, `33.54s`, peak RSS `25.9 MiB`, enforcing `RLIMIT_AS = 235,000,000` bytes).
- `REPLAY.md`: Reproducibility commands for exact verification and PDF compilation.

## Verification

```bash
python3 -I -B verify_prophet_bounds.py
python3 -I -B -O verify_prophet_bounds.py
```

## Disclosure

AI mathematical reasoning tools assisted with proof development, independent adversarial auditing, exposition, and exact verification scripting. Independent human specialist peer review remains pending, and the author takes full responsibility for the content as published.
