# Sharp Bounds for Block Sensitivity versus Exact and Approximate Degree of Boolean Functions

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 1.0 (16 December 2026; DOI [10.5281/zenodo.25285613](https://doi.org/10.5281/zenodo.25285613); concept DOI [10.5281/zenodo.25285612](https://doi.org/10.5281/zenodo.25285612))
**Canonical research page:** [www.tomdco.com/research/boolean-degree-block-sensitivity-b6](https://www.tomdco.com/research/boolean-degree-block-sensitivity-b6)

## Summary

Proves five exact, self-contained results on the relationship between block sensitivity $\operatorname{bs}(f)$, exact real multilinear degree $\deg(f)$, and $1/3$-approximate degree $\widetilde{\deg}_{1/3}(f)$ of total Boolean functions $f : \{0, 1\}^n \to \{0, 1\}$, certified without floating-point arithmetic:

- **Degree-6 exclusion ($18 \le B_6 \le 19$):** Excludes $n = 20$ at degree $6$ unconditionally, improving Wellens (*Discrete Analysis* 2022, $B_6 \le 21$) and Wei (2026 Lean formalization, $B_6 \le 20$). An exact Fourier energy-loss identity $J = 12 - 16(q + p + 13t) - (Z_0 - 28)(Z_0 - 29)$ forces vanishing odd Walsh coefficients and quadruple excess $X \le 30$, whereas an explicit $34$-row integer $3$-uniform hypergraph flag-algebra sum-of-squares certificate verified across all $2^{20} = 1{,}048{,}576$ labelled six-vertex $3$-graphs (`2,136` orbits, minimum slack `874,912`) forces $X \ge 63049904113/1562500000 > 40$.
- **Uniform quadratic bounds:** Proves $\operatorname{bs}(f) \le \frac{3}{5}(\deg(f)^2 + 1)$ for all total Boolean functions (with $\operatorname{bs}(f) \le \frac{3}{5}\deg(f)^2$ for all $\deg(f) \ge 4$) and $\operatorname{bs}(f) \le \frac{317}{100}\,\widetilde{\deg}_{1/3}(f)^2$ (sharpening Nisan-Szegedy `6`, Wellens `5`, Proskurin $\sqrt{101/6} \approx 4.103$, and Eriksson's unreviewed Dec 2026 `3.175` working paper) via `251` exact rational interpolation duals for $d \le 127$ and a shifted Chebyshev comparison with one extremum aligned at an exact integer ($b = 2$ exact, $b = 6$ approximate) for all $d \ge 128$.
- **Asymptotic upper bound for $\mathrm{OR}_n$:** A single-pole Chebyshev perturbation proves $\limsup_{n\to\infty} \widetilde{\deg}_{1/3}(\mathrm{OR}_n)^2 / n \le 1083/2500 = 0.4332$, placing the optimal asymptotic ratio $\widetilde{\deg}_{1/3}^2 / \operatorname{bs}$ inside $[100/317, 1083/2500]$.
- **Low-degree obstructions ($13 \le B_5 \le 14$, $B_4 = 9$):** Reduces the open $14$-bit degree-$5$ frontier from `29` Parseval profiles to `10` explicit layer profiles via layer-agreement bounds, a self-contained binary-field $3/2$-support gap (Kasami-Tokura), and an exact Fourier alignment contradiction at $(q, p, m) = (0, 2, 16)$; alongside Amano's (2010) eight-variable obstruction ($B_4 = 9$), constructs an explicit unimodularly reduced rank-$75$ basis of the entire homogeneous integer lattice (triple projection index $2^{48}$) for the $(10, 4)$ system.

## Files

- `paper.pdf`: Compiled 8-page AMS journal (`amsart`) preprint PDF.
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard.
- `verify_proskurin_deg_bs.py`: Standalone zero-float exact Python 3 verifier (standard library only; SHA-256 `f2138c381a49a994017b3c0408ea97b849749e5a6489d09290db2e19d7a9d834`; `0` floats, `0` asserts, `3.90s` / `4.13s` under `-O`, peak RSS `72.1 MiB` under `RLIMIT_AS = 235,000,000` bytes).
- `REPLAY.md`: Reproducibility commands for exact verification and PDF compilation.

## Verification

```bash
prlimit --as=235000000:235000000 python3 -I -B verify_proskurin_deg_bs.py
prlimit --as=235000000:235000000 python3 -I -B -O verify_proskurin_deg_bs.py
```

## Disclosure

AI mathematical reasoning tools assisted with proof development, independent adversarial auditing, exposition, and exact verification scripting. Independent human specialist peer review remains pending, and the author takes full responsibility for the content as published.
