# Spectral Thresholds, Absolute Separability, Maximal Witness Negativity, and Volumes of Absolutely PPT States

**Author:** Tomás Correia (Independent researcher, Delft, The Netherlands; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 1.0 (17 December 2026; DOI [10.5281/zenodo.25362643](https://doi.org/10.5281/zenodo.25362643); concept DOI [10.5281/zenodo.25362642](https://doi.org/10.5281/zenodo.25362642))
**Canonical research page:** [www.tomdco.com/research/as-appt-spectral-thresholds](https://www.tomdco.com/research/as-appt-spectral-thresholds)

## Main Results

1. **Coincidence of AS and APPT on all one-outlier three-level spectra (Theorem 1):** Proves a simultaneous Schmidt-basis upper bound on total negativity $N(W) \le \sum_{i<j}\sqrt{t_i t_j}$ and largest negative magnitude $\alpha(W) \le \sqrt{t_1 t_2}$ for every unit-trace block-positive operator $W$, yielding an explicit $m \times m$ positive-semidefinite sufficient test for absolute separability ($\mathrm{AS}_{m,n}$) that matches the necessary $\mathrm{APPT}_{m,n}$ test on $(A, B^{[h-1]}, C^{[d-h]})$ for all $r \le h \le d - s$. In particular, every three-level counterexample to the Ahiable-Kothakonda-Winter purity conjecture constructed by Tran (`arXiv:2611.01492v1`) and Jung (`Zenodo 24733682`) is absolutely separable, and $\max_W (p\alpha(W) + qN(W))$ is evaluated exactly (Proposition 2.2).
2. **Complete characterization of maximal witness negativity and resolution of Song-Chen Conjectures 12 and 13 (Corollary 5.1):** Proves that a trace-one block-positive operator on $\mathbb{C}^m \otimes \mathbb{C}^n$ attains $N(W) = (m-1)/2$ if and only if it is a convex combination of partial transposes of maximally entangled projectors on mutually orthogonal $m$-dimensional subspaces of $\mathbb{C}^n$. Hence every such witness is decomposable (resolving Conjecture 12 of Song and Chen, `arXiv:2508.11308v2`), and every $m(m-1)/2$-dimensional subspace of $\mathbb{C}^m \otimes \mathbb{C}^m$ with maximal Schmidt coefficient at most $1/\sqrt{2}$ is locally unitarily equivalent to the antisymmetric subspace (resolving Conjecture 13 for all $m \ge 2$).
3. **Local coincidence and exact asymptotic simplex volumes (Theorem 2, Theorem 5, Proposition 4.2):** Proves matrix-level local coincidence ($Y^\Gamma \succeq 0 \implies Y$ separable) near every $mI - S$ with $\|S\|_\infty \le 1$, implying local coincidence $\mathrm{AS} = \mathrm{APPT}$ (and exclusion of ordinary PPT entanglement) in a ratio band $\lambda_1/\lambda_d \le (m+1)/(m-1) + \varepsilon_{m,n}$; and establishes the quantitative witness stability bound $\|W\|_\infty \le 1/m + 7\sqrt{\delta}$ ($2DG \ge 49 m E^2 \implies \mathrm{AS}$), proving $V_{\mathrm{AS}}/V_{\mathrm{CAS}} = V_{\mathrm{APPT}}/V_{\mathrm{CAS}} = \beta_m(1 + O_m(d^{-1}))$ with $\beta_m = r^r s^{s-1}/(r!(s-1)!)$ as $n \to \infty$, plus the exact strictly positive first-order relative loss $\gamma_m > 0$ of $\mathrm{APPT}$ from the single-row outer polytope.
4. **Exact maximum purity for all $4 \le m \le 10$ and all $n \ge m$ (Theorem 3):** Proves $\mathrm{AS}_{m,n}$ and $\mathrm{APPT}_{m,n}$ share the same maximum purity and unique ordered maximizer across all $4 \le m \le 10$ and all $n \ge m$: exact transitions from $o$ to $c$ at $n = 14, 19, 23, 27, 31, 35$ for $m = 4, \dots, 9$, and for $m = 10$, $o$ through $n = 37$, $c$ from $n = 41$ onward, and exact isolated quartic-root maximizers on $(3, 4)$ at $n = 38, 39, 40$ ($h = 148, 154, 161$).
5. **Exact eventual purity threshold (Theorem 4):** Proves $n_0(m) = 1 + \lfloor (m^2 + 5m + 7)/4 \rfloor$ for all sufficiently large $m$, for both $\mathrm{APPT}$ and $\mathrm{AS}$.

## Files

- `paper.pdf`: 14-page AMS journal (`amsart`) preprint PDF (SHA-256 `e21829064f81da42064901604143ddb524bc17ffb8310797357e237bb575c9ff`).
- `paper.tex`: Complete LaTeX source matching our monochrome `amsart` house standard.
- `verify_as_appt.py`: Standalone float-free, division-free, assertion-free Python 3 stdlib verifier (637 lines; SHA-256 `a9383459820b8e56d466b9d49b131a0138b9c42596f9138d2806226332e3ab9d`).
- `REPLAY.md`: Exact isolated replay log and cryptographic receipts.

## Disclosure

AI mathematical reasoning tools assisted with proof development, independent adversarial auditing, exposition, and verification scripting. Independent human specialist peer review and proof-assistant formalization remain pending.
