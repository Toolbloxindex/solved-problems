# Four Sampling Rates and a Second Exchange Offer for Matroid Prophets

- **Author:** Tomás Correia (ORCID [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
- **Edition:** v1.0 (18 December 2026)
- **Zenodo DOI:** [10.5281/zenodo.25364274](https://doi.org/10.5281/zenodo.25364274) (Concept DOI: [10.5281/zenodo.25364273](https://doi.org/10.5281/zenodo.25364273))
- **Verification Tier:** Cross-Family Checked (Codex proof + Hostile Independent Neon audit + standalone exact float-free Python Bernstein verifier)

## Main Results

Improves both matroid competitive guarantees of Esfandiari and Hajiaghayi (`arXiv:2611.06891v2`) for every finite matroid:

1. **I.I.D. Matroid Prophet Inequality (Theorem 1):** For independent identically distributed nonnegative weights arriving in any fixed hidden order (or uniform random order), achieves competitive ratio $125/183 \approx 0.683060$ in the ideal model and $0.68306$ in worst-case polynomial time for explicit finite rational laws (improving $0.676741$ by $+0.006319$), via a signed four-rate rank potential with negative intermediate weights controlled by biased edge-isoperimetric monotonicity and a $35$-case integral-indicator Bernstein certificate.
2. **General Matroid Prophet Secretary (Theorem 2):** For arbitrary independent nonnegative weights arriving in uniform random order, achieves competitive ratio $0.632508$ in the ideal model and $0.632507 > 1 - 1/e + 3.864 \times 10^{-4}$ in worst-case polynomial time (enlarging the additive margin above $1 - 1/e$ by more than $338\times$ relative to $1.14 \times 10^{-6}$), via a second exchange offer on $[1 - \delta, 1]$ whose absent-label ODE cancels $s_i(t)$ identically and directly monetizes overlap mass $H$ linearly.

## Files

- `paper.pdf`: 8-page AMS journal (`amsart`) preprint PDF (SHA-256 `f52386b7f9a9c76223e63a9d58e9a3951257c5081a67c6a67f7770d8dd9b3bf3`).
- `paper.tex`: Complete LaTeX source matching our monochrome `amsart` house standard.
- `verify_matroid_prophet.py`: Standalone exact float-free, `ast.Div`-free, assertion-free Python 3 stdlib Bernstein verifier (248 lines; SHA-256 `99c22f73d6fc9d266602e997eb29e1a271c2f9ffb06e43fa76bca52037d56756`).
- `REPLAY.md`: Exact isolated replay log and cryptographic receipts.

## Disclosure

AI mathematical reasoning tools assisted with proof development, independent adversarial auditing, exposition, and verification scripting. Independent human specialist peer review and proof-assistant formalization remain pending.
