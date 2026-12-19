# Reed's Inequality and Locally Sparse Bounds for Correspondence Coloring

**Author:** Tomas Correia (`research@tomdco.com`, ORCID `0009-0002-4052-4142`)
**Date:** 19 December 2026
**Zenodo DOI (v1.0):** `10.5281/zenodo.25414828` (Concept DOI: `10.5281/zenodo.25414827`)
**Status:** Standalone v1.0 preprint + zero-float exact rational verification suite (independent human peer review and Lean 4 formalization pending)

## Main Results

**Theorem 1 (Correspondence-coloring Reed bound at $2/25$).** For every finite simple graph $G$ with $D = \Delta(G) + 1 \ge D_0 = 10^{10^6}$ and every clique number $\omega(G)$ (including bounded integer gaps $D - \omega(G)$),
$$\chi(G) \le \chi_\ell(G) \le \chi_{\mathrm{DP}}(G) \le D - \left\lfloor \frac{2}{25}\bigl(D - \omega(G)\bigr) \right\rfloor.$$
This raises the convex-combination coefficient beyond Delcourt and Postle's $1/13 \approx 0.07692$ list-coloring record to $2/25 = 0.08$ directly for the strictly stronger correspondence-coloring (DP-coloring) parameter $\chi_{\mathrm{DP}}$.

**Theorem 2 (Locally sparse correspondence coloring).** For every finite simple graph $G$ with $D = \Delta(G) + 1 \ge D_0 = 10^{10^6}$ and $10^{-12} \le s \le 1$ (extendable to any fixed constant $a_0 \in (0, 1]$ by enlarging $D_0$) in which every open neighborhood spans at most $(1 - s)\binom{\Delta}{2}$ edges,
$$\chi(G) \le \chi_\ell(G) \le \chi_{\mathrm{DP}}(G) \le \left\lfloor \bigl(1 - 0.42s + 0.125s^2\bigr)\Delta \right\rfloor.$$
This surpasses the prior unrestricted list-coloring saving curve $s(0.315 - 0.082s)$ (Zenodo `10.5281/zenodo.25306287`) across the entire range $s \in (0, 1]$ by $s(0.105 - 0.043s)$, even for arbitrary twisted correspondence covers.

## Verification

Run the standalone zero-float, zero-solver Python 3.10+ verification suite:

```bash
bash verify/replay.sh
```

See `REPLAY.md` for full module inventory and certified margins from both `verify/certificate/check.py` and the independent clean-room Taylor-series verifier `verify/verify_dp_reed_blind.py`.
