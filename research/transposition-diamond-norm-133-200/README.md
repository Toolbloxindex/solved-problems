# A Uniform 0.6578 Transposition Bound for Trace-Annihilating Quantum Perturbations and Unitary Maximizer Classification (Version 3.0)

- **Author:** Tomás Correia ([ORCID 0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
- **Version:** 3.0 (18 December 2026; supersedes Version 2.0 `10.5281/zenodo.25344657` and Version 1.0 `10.5281/zenodo.25294622`)
- **Zenodo DOI:** [10.5281/zenodo.25365219](https://doi.org/10.5281/zenodo.25365219) (Concept DOI: `10.5281/zenodo.25294621`)
- **Portfolio Page:** [www.tomdco.com/research/transposition-diamond-norm-133-200](https://www.tomdco.com/research/transposition-diamond-norm-133-200)
- **Classification:** Major Breakthrough (Tri-Family Audited + Complete Zero-Sorry Lean 4 Formalization)

## Main Results (Version 3.0)

1. **Universal `0.6578` Bound (IQOQI Open Quantum Problem 37 / Cha-Lee `arXiv:2602.17748v3` Problem 1):** Proves `2/pi <= alpha_CPTP^* <= alpha_HPTA^* <= 3289/5000 = 0.6578 < 2/3 < 1/sqrt(2)`, closing over `69.95%` of the gap from `1/sqrt(2)` to `2/pi` and sharpening Version 1.0 (`133/200 = 0.665`) via a Hahn-Banach marginal identity, quadratic leading-vector discrepancy inequality, and weighted product-unitary second moment certified by two exact degree-8 rational Bernstein polynomials on `[0, 0.1065]` and `[0.1065, 0.2]`.
2. **Exact Operator Reductions and Unitary Maximizer Classification:** Proves `alpha_CPTP(d) = beta_1(d)` and `alpha_HPTA(d) = beta(d)` in every dimension `d >= 2` (including singular marginals), determines the exact unitary and rank-two value `k_d = cot(pi/(2d))/d` and exact individual unitary diamond norms `2 lambda_max(Sigma_sin)` and `2 sqrt(1 - nu^2)`, and classifies all maximizing unitary channels for `d >= 3` as precisely those whose implementing unitary has spectrum equal to a rotated regular `d`-gon (with exact qubit constant `1/2` for all non-identity qubit unitaries).
3. **Sharper Finite-Dimensional Bounds and Consequences:** Tightens finite-dimensional bounds for `d = 3, 4, 5, 6` to `0.63275 < 2/pi`, `0.64568`, `0.65122`, and `0.65402` via adaptive rational interval covers; enlarges the triangle-inequality Holevo-Werner converse threshold to `eps < 2500/3289` (contrasted transparently with the direct swap test `d(1 - eps) <= g^n` for `eps < 1`); and sharpens shared-marginal negativity continuity to `C = 3289/5000 = 0.6578`.
4. **Complete Zero-Sorry Lean 4 Formalization (`verify/lean4/`):** Every definition, reduction, classification, optimality theorem, adaptive interval cover (`188` dyadic intervals via pure-kernel `decide`), weighted second moment, degree-8 Bernstein certificate, and corollary is machine-checked end to end in Lean 4 (`leanprover/lean4:v4.37.0-rc1` + Mathlib, `18,779` lines across `14` files, `0` `sorry`, `0` warnings under `-DwarningAsError=true`, all `74` audited declarations depending exclusively on `[propext, Classical.choice, Quot.sound]`).

## Machine-Checked Lean 4 Replay

See [verify/lean4/VERIFICATION.md](verify/lean4/VERIFICATION.md) and [verify/lean4/STATEMENT_CHECK.md](verify/lean4/STATEMENT_CHECK.md). Inside `verify/lean4/`:

```bash
lake build
lake env lean -DwarningAsError=true TranspositionAlpha/AxiomsCheck.lean
```

## Standalone Exact-Arithmetic Replay

See [REPLAY.md](REPLAY.md). Run:

```bash
prlimit --as=235000000:235000000 python3 -I -B verify_transposition_alpha.py
prlimit --as=235000000:235000000 python3 -I -B -O verify_transposition_alpha.py
```

Both modes exit with code `0`, `0` bytes stderr, and byte-identical `19`-line, `1,092`-byte stdout (SHA-256 `dddf2a5e72e334458345f1e66c88bde8a1d64b43d19a894d8d09f3c7afaa6caf`). The archived Version 1.0 script `verify_transposition_diamond.py` is retained for provenance.
