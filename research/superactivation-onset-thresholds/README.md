# Finite-Blocklength Superactivation Thresholds: Routed Side Channels, Cloning Converses, and a Signed Qubit Code

- **Author:** Tomás Correia ([www.tomdco.com](https://www.tomdco.com), ORCID `0009-0002-4052-0142`)
- **Date:** 16 December 2026 (Edition v1.0)
- **Zenodo DOI:** [`10.5281/zenodo.25296654`](https://doi.org/10.5281/zenodo.25296654) (Concept DOI: `10.5281/zenodo.25296653`)
- **Canonical Research Page:** [tomdco.com/research/superactivation-onset-thresholds](https://www.tomdco.com/research/superactivation-onset-thresholds)
- **Domain:** Physics (`81 Quantum Theory`, `quant-ph`)

## Summary

We determine sharp finite-blocklength thresholds for the superactivation of quantum capacity in the channel-fidelity framework of Parentin, Bergh, Datta, and Wilde (`arXiv:2604.27042v2`), where $n$ joint uses of two zero-capacity channels must strictly beat every finite number of uses of either channel alone.

1. **One-shot superactivation ($n_* = 1$) for PPT + antidegradable channels:** In every target dimension $d \ge 2$, pairing flat-Fourier Horodecki PPT private channels $\mathcal{P}_s^{\otimes 2r}$ with an antidegradable two-register routed side channel $\mathcal{A}$ achieves $1$-shot superactivation with fidelity arbitrarily close to $1$ (already $\sqrt{10}/(1 + \sqrt{10}) > 3/4$ for qubits at $s = 10$).
2. **Exact minimum $n_* = 2$ for PPT + single half-erasure $\mathcal{E}_q$:** Combining the exact individual supremum $\sup_m F_c(\mathcal{E}_q^{\otimes m}, d) = (1 + 1/d)/2$ (binary-block adaptation of Castro-Landolt, Ahmed, and Smith `arXiv:2611.30902v2`), universal $1$-shot impossibility $F_c(\mathcal{P} \otimes \mathcal{E}_q, d) \le (1 + 1/d)/2$, and $2$-shot attainment proves $n_* = 2$ is exact in every $d \ge 2$; for qubits, exact $4\times 4$ SDP duality gives the closed-form optimal CPTP-decoder fidelity for a two-angle encoder family and certifies exact minimum shield dimension $s = 20$ ($\mathcal{P}_{20} \otimes \mathcal{E}_{40}$ has $n_* = 2$).
3. **Unrestricted cloning converse & $16$-use asymmetric signed code for the fixed Smith-Yard pair:** An unrestricted weak-measurement cloning converse proves $F_n(p_2) < 3/4$ for $1 \le n \le 4$ ($n_*(\widetilde{\mathcal{N}}_{p_2}) \ge 5$) and $F_2(p_s) < 3/4$ for $s \le 10$, while an explicit asymmetric $2$-Kraus signed code and $120$ exact integer-specified CPTP decoders certify $F_{16}(\sqrt{2} - 1) > 75000963/10^8 > 3/4$, improving `n_* <= 17` to `2 <= n_* <= 16` overall (`5 <= n_* <= 16` effective). We also prove that $F_n(p)$ are continuous, strictly decreasing, $(n/2)$-Lipschitz semialgebraic curves with unique algebraic crossings $\pi_n \nearrow 1/2$.

## Contents

- `paper.pdf`: Typeset standalone preprint (9 pages, `amsart`, SHA-256 `db0f7d1b054b5a30cfab1ae02c14c2452a444a6ecf032e165fa733a6d99d9753`).
- `paper.tex`: Complete LaTeX source.
- `verify_superactivation_onset.py`: Standalone exact integer/rational Python verifier (432 lines, stdlib `collections`/`fractions`/`functools`/`math` only; 0 floats, 0 true-divisions, 0 asserts; SHA-256 `18c7f586a881f4fb8c38562d1b9a303f25656f1c9e269122b6ea8342435103f7`).
- `REPLAY.md`: Exact reproduction commands and SHA-256 verification receipts.
