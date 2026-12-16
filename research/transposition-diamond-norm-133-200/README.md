# A Uniform 133/200 Transposition Bound for Trace-Annihilating Quantum Perturbations

- **Zenodo v1.0:** [10.5281/zenodo.25294622](https://doi.org/10.5281/zenodo.25294622) (Concept DOI: [10.5281/zenodo.25294621](https://doi.org/10.5281/zenodo.25294621))
- **Research Page:** [tomdco.com/research/transposition-diamond-norm-133-200](https://www.tomdco.com/research/transposition-diamond-norm-133-200)
- **Classification:** Flagship (quant-ph, v1.0)
- **Preprint PDF SHA-256:** `3100eb79e8c71578bbf8f0ba00f9d60b2a74539a798fb69dc3d7b74e30b6d623` (8 pages)
- **Standalone Verifier:** [`verify_transposition_diamond.py`](verify_transposition_diamond.py) (160 lines, Python 3 stdlib `fractions` and `math` only, SHA-256 `5fead0869630f60ef1634546e9f34d17935b6a2845621ede2ff848bfe80c2718`)

## Summary

Proves the improved universal diamond-norm transposition submultiplicativity bound `2/pi <= alpha_*^ch <= alpha_*^HPTA <= 133/200 = 0.665 < 2/3` for all quantum channel differences `id - T` (`T` CPTP) and all Hermiticity-preserving trace-annihilating (HPTA) maps on `M_d(C)` (`d >= 2`), slashing Cha and Lee's `1/sqrt(2)` (`arXiv:2602.17748v3`, Sep 2026) and Zixuan He's `sqrt(899/1800)` (`Zenodo 24666457`, Nov 30, 2026) by more than `0.0417` and closing over `59.7%` of the remaining gap to `2/pi`.

Also establishes the exact unitary-channel constant `c_d = d^-1 cot(pi/(2d))`, the exact qubit constant `alpha_2^ch = alpha_2^HPTA = 1/2`, the qutrit upper bound `alpha_3^HPTA <= 7/11 < 2/pi`, sharpened bounds for `d = 4, 5, 6` (`1299/2000`, `131/200`, `329/500`), an enlarged triangle-inequality transposition converse threshold `eps < 100/133` (transparently distinguished from the stronger `eps < 1` asymptotic Holevo-Werner converse), and sharpened negativity continuity for bipartite states sharing a marginal (with an explicit `1/sqrt(2)` saturation witness when no marginal is shared).

## Files

- `paper.pdf`: 8-page standalone preprint (`amsart`)
- `paper.tex`: Complete LaTeX source
- `verify_transposition_diamond.py`: Standalone pure-rational verifier (zero floats, zero true-divisions, zero `assert` statements)
- `REPLAY.md`: Deterministic verification commands, digests, timings, and memory bounds
