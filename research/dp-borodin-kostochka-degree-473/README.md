# The Borodin-Kostochka Inequality for Correspondence Coloring from Maximum Degree 473

**Author:** Tomas Correia (`research@tomdco.com`, ORCID `0009-0002-4052-4142`)
**Date:** 19 December 2026
**Zenodo DOI (v1.0):** `10.5281/zenodo.25412735` (Concept DOI: `10.5281/zenodo.25412734`)
**Status:** Standalone v1.0 preprint + zero-float exact rational verification suite (independent human peer review and Lean 4 formalization pending)

## Main Result

**Theorem 1.** For every integer $D \ge 473$, every finite simple graph $G$ of maximum degree at most $D$ with no $K_D$ satisfies $\chi_{\mathrm{DP}}(G) \le D - 1$. Consequently, for every finite simple graph $G$ with maximum degree $\Delta(G) \ge 473$ and clique number $\omega(G)$,
$$\chi(G) \le \chi_\ell(G) \le \chi_{\mathrm{DP}}(G) \le \max\{\omega(G),\, \Delta(G) - 1\}.$$

This lowers the explicit maximum-degree threshold for the correspondence-coloring (DP-coloring) Borodin-Kostochka conjecture by a factor of **$6{,}342{,}494\times$** from the March 2026 bound of $3 \cdot 10^9$ (Dvorak, Kang, and Miksanik, `arXiv:2603.14427`), lowers the list-coloring threshold from $10^{20}$ (Choi, Kierstead, and Rabern 2023) by $> 2 \cdot 10^{17}\times$, and beats even the prior December 2026 ordinary-coloring threshold of $750$ by $277$ degrees for the strictly stronger correspondence parameter.

## Verification

Run the standalone zero-float, zero-solver Python 3.10+ verification suite:

```bash
bash verify/replay.sh
```

See `REPLAY.md` for full module inventory and certified margins.
