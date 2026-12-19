# Improved Uniqueness and Phase-Coexistence Bounds for the Hard-Core Lattice Gas on the Square Lattice

**Author:** Tomas Correia (`research@tomdco.com`, ORCID `0009-0002-4052-4142`)
**Date:** 19 December 2026
**Zenodo DOI (v1.0):** `10.5281/zenodo.25417852` (Concept DOI: `10.5281/zenodo.25417851`)
**Status:** Standalone v1.0 preprint + zero-float exact integer verification suite (independent human peer review and Lean 4 formalization pending)

## Main Results

**Theorem 1 (Uniqueness and Exponential Strong Spatial Mixing through `2.780`).** For every activity $0 \le \lambda \le 139/50 = 2.780$ (including the endpoint), the nearest-neighbor hard-core lattice gas on $\mathbb{Z}^2$ has a unique infinite-volume Gibbs measure and satisfies one-site exponential strong spatial mixing with decay rate $(1 - 10^{-6})^d$. This improves the 9-year-old $2.538$ record of Sinclair, Srivastava, Stefankovic, and Yin (2017) by $+0.242$.

**Theorem 2 (Phase Coexistence from `4.725`).** For every activity $\lambda \ge 189/40 = 4.725$ (including the endpoint), the even-boundary and odd-boundary infinite-volume Gibbs limits on $\mathbb{Z}^2$ are distinct (with strictly higher occupation at the even origin under the even limit). This improves the 7-year-old $5.3506$ record of Blanca, Chen, Galvin, Randall, and Tetali (2019) by $-0.6256$.

Together, Theorems 1 and 2 narrow the unresolved real-activity window from $[2.538, 5.3506]$ (width $2.8126$) to $[2.780, 4.725]$ (width $1.945$), cutting **$30.85\%$** off the remaining uncertainty interval for $\lambda_c(\mathbb{Z}^2)$.

## Verification

Run the standalone zero-float, zero-solver Python 3.10+ verification suite (`9.4 MB` total with `.xz` witnesses):

```bash
bash verify/replay.sh
```

See `REPLAY.md` for full module inventory, SHA-256 digests, and exact certified outputs matched identically by both `verify/certificate/` and the independent clean-room verifier `verify/verify_hardcore_z2_blind.py`.
