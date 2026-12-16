# Improved Bounds and Exact Small-Size Thresholds for Quadratic Sign Probabilities and the Vector Tomaszewski Problem

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 1.0 (16 December 2026; DOI [10.5281/zenodo.25262578](https://doi.org/10.5281/zenodo.25262578); concept DOI [10.5281/zenodo.25262577](https://doi.org/10.5281/zenodo.25262577))
**Canonical research page:** [www.tomdco.com/research/vector-tomaszewski-r2-hilbert](https://www.tomdco.com/research/vector-tomaszewski-r2-hilbert)

## Summary

Proves that every finite nonzero real symmetric hollow quadratic form $Q_A(\varepsilon) = \varepsilon^T A \varepsilon$ in independent uniform Rademacher signs satisfies both $\Pr(Q_A > 0) > 3/44$ and $\Pr(Q_A < 0) > 3/44$ (improving the $1/16$ benchmark), extending identically to nonconstant centered degree-$2$ polynomials and finite Hilbert-space sums (with weak bounds for square-summable countable sums). For planar sums ($\mathbb{R}^2$ or $\mathbb{C}^1$), establishes a leverage-based row energy bound $R \ge (3/10)\lambda^4$ for every positive eigenvalue $\lambda$ of $D - G$, raising the interior probability bound to $\Pr(\|S\| \le L) > 77/1000$ (and strict $\Pr(\|S\| < L) > 77/1000$ when the norm is nonconstant). Also settles exact small-size minima through $n \le 8$: sharp $1/4$ for the planar closed ball through $n \le 6$, sharp $3/16$ for the Hilbert closed ball for $5 \le n \le 8$ together with a rank-$3$ realization, sharp $1/8$ for strict signs for $4 \le n \le 8$, and a complete classification of hollow rank-$2$ forms (minimum $1/8$, next attainable value $5/32$).

## Files

- `paper.pdf`: Compiled 11-page AMS journal (`amsart`) preprint PDF.
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard.
- `verify_tomaszewski_r2_hilbert.py`: Standalone exact Python 3 verification script (standard library only; 327,445 checks, 0 failures, peak RSS 106,132 KiB under 235 MB RLIMIT_AS).
- `REPLAY.md`: Reproducibility commands for exact verification and PDF compilation.

## Verification

```bash
python3 -I -B verify_tomaszewski_r2_hilbert.py
```

## Disclosure

AI-assisted mathematical reasoning with independent two-family adversarial audit and standalone exact Python verification. Independent human specialist peer review remains pending, and the author takes full responsibility for the content as published.
