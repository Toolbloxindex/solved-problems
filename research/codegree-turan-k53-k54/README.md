# Seven-Vertex Codegree Turán Bounds for Five-Cliques in 3-Graphs and 4-Graphs

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 1.0 (16 December 2026; DOI [10.5281/zenodo.25276366](https://doi.org/10.5281/zenodo.25276366); concept DOI [10.5281/zenodo.25276365](https://doi.org/10.5281/zenodo.25276365))
**Canonical research page:** [www.tomdco.com/research/codegree-turan-k53-k54](https://www.tomdco.com/research/codegree-turan-k53-k54)

## Summary

Proves two exact zero-float seven-vertex minimum-codegree Turán upper bounds for five-cliques in $3$-graphs and $4$-graphs, explicit finite-size bounds for all $n \ge 7$, strict separation between $\gamma$ and $\pi$ for $K_5^{(4)}$, and six exact rational primal limitations of finite flag-algebra relaxations:

- **Asymptotic and finite codegree records:** Establishes $\gamma(K_5^{(3)}) \le 1467/2000 = 0.7335$ (improving Balogh, Clemen, and Lidický's `0.74` by `13/2000 = 0.0065`) and $\gamma(K_5^{(4)}) \le 429/625 = 0.6864$ (improving the ordinary averaging implication from Corrêa, Zenodo `23605788`, `79844220976433/115448720916480 < 0.691600`, by `> 0.005199`), together with explicit finite bounds $\delta_{r-1}(G) \le \lfloor t_r(n - 6) + c_r \rfloor$ for all $n \ge 7$ with exact $c_3 = 1617973134090253/294712504400932 \le 11/2$ and $c_4 = 34716968720301/8500669561448 \le 41/10$.
- **Strict separation for $K_5^{(4)}$:** Subtracting from Giraud's construction ($\pi(K_5^{(4)}) \ge 11/16 = 0.6875$) establishes $\pi(K_5^{(4)}) - \gamma(K_5^{(4)}) \ge 11/10000 = 0.0011$ (alongside $\pi(K_5^{(3)}) - \gamma(K_5^{(3)}) \ge 33/2000 = 0.0165$).
- **Exact primal relaxation obstructions:** Exhibits six exact rational exchangeable distributions passing all ordinary squares plus first-order vertex stationarity (justified via finite blow-up Lagrangians) or codegree-weighted squares across $40$ exact PSD moment matrices, including sharp order-six $4$-graph optima ($3/4, 3/4, 1/2$), order-six $3$-graph bounds ($96/125, 739/1000$), and a seven-vertex stationary distribution for $\pi(K_5^{(4)})$ at `69159/100000 = 0.69159` leaving `< 0.000010` below Corrêa's bound.

## Files

- `paper.pdf`: Compiled 9-page AMS journal (`amsart`) preprint PDF.
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard.
- `verify_turan_k5.py`: Standalone zero-float exact Python 3 verifier (standard library only; SHA-256 `c21787ef32aa9812d501777e06b34adbaba2a12f69dfad3fe20cdb9269e452a3`; zero floating-point operations, zero division operators, zero `assert` statements; exhaustive check across all `6,870,284` unlabelled seven-vertex $K_5^{(3)}$-free $3$-graphs and `3,908,438` unlabelled seven-vertex $K_5^{(4)}$-free $4$-graphs, independent Burnside censuses, `40` exact PSD moment matrices, `11,465,888` checks, `0` failures, `86.64s` / `80.53s` under `-O`, peak RSS `164.3 MiB`, enforcing `RLIMIT_AS = 235,000,000` bytes).
- `REPLAY.md`: Reproducibility commands for exact verification and PDF compilation.

## Verification

```bash
python3 -I -B verify_turan_k5.py
python3 -I -B -O verify_turan_k5.py
```

## Disclosure

AI mathematical reasoning tools assisted with proof development, independent adversarial auditing, exposition, and exact verification scripting. Independent human specialist peer review remains pending, and the author takes full responsibility for the content as published.
