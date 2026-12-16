# Entangling Rotations Chosen by Both Endpoints: Classical Approximation Ratios 0.6305, 0.6315, and 0.8535 for Qubit Quantum Max-Cut

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 1.0 (16 December 2026; DOI [10.5281/zenodo.25266013](https://doi.org/10.5281/zenodo.25266013); concept DOI [10.5281/zenodo.25266012](https://doi.org/10.5281/zenodo.25266012))
**Canonical research page:** [www.tomdco.com/research/quantum-maxcut-qubit-06305](https://www.tomdco.com/research/quantum-maxcut-qubit-06305)

## Summary

Establishes three classical polynomial-time approximation ratios from the bare level-2 Pauli moment SDP relaxation for qubit Quantum Max-Cut (outputting succinct descriptions of pure quantum states with classically computable energy):

- **General weighted graphs:** `1261/2000 = 0.6305` (ideal `0.63052`, improving ESA 2025 `0.611`, Bakshi et al. `0.614`, and Eriksson Dec 2026 `0.62156`)
- **Triangle-free weighted graphs:** `1263/2000 = 0.6315` (ideal `0.63152`, improving `0.61383` and `0.62568`)
- **Bipartite weighted graphs (deterministic explicit state):** `1707/2000 = 0.8535` (ideal `0.85352`, improving Apte et al. ESA 2026 `0.839511`; note bipartite value estimation without explicit states already admits an FPRAS by Chen and Liu)

Uses an exact level-2 scalar star-budget characterization at every vertex, commuting rotations $\exp(\mathrm{i}\phi_{ij} X_i X_j / 2)$ chosen by a dual-endpoint minimum proposal rule $q_{ij} = \min(q_i(x_{ij}), q_j(x_{ij}))$, vertex-adaptive local transverse Gaussian frames, and a closed-form meridional Kampé de Fériet kernel.

## Files

- `paper.pdf`: Compiled 6-page AMS journal (`amsart`) preprint PDF.
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard.
- `verify_quantum_maxcut.py`: Standalone zero-float exact Python 3 verifier (standard library only; SHA-256 `7c99ce639b9387082f574f1d256fb33e5667736f37af49f73cb0d07269478907`; `235,846` exact checks across `58,647` rational interval boxes and small-Hamiltonian simulations, `0` failures, `1.68s`, peak RSS `16,600 KiB`, enforcing `RLIMIT_AS = 235,000,000` bytes).
- `REPLAY.md`: Reproducibility commands for exact verification and PDF compilation.

## Verification

```bash
python3 -I -B verify_quantum_maxcut.py
python3 -I -B -O verify_quantum_maxcut.py
```

## Disclosure

AI mathematical reasoning tools assisted with proof discovery, independent two-family adversarial auditing, exposition, and exact verification scripting. Independent human specialist peer review remains pending, and the author takes full responsibility for the content as published.
