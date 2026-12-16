# Sharp Bias-Sensitive Level-One Bounds, Improved Cubic Bases, and Multi-Block Symmetry for Fourier Growth of Binary Polynomial Phases

- **Author:** Tomás Correia (ORCID [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
- **Release:** v1.0 (16 December 2026)
- **Zenodo DOI:** [10.5281/zenodo.25290317](https://doi.org/10.5281/zenodo.25290317) (Concept DOI: [10.5281/zenodo.25290316](https://doi.org/10.5281/zenodo.25290316))
- **Web Summary:** [tomdco.com/research/fourier-growth-f2-polynomials](https://www.tomdco.com/research/fourier-growth-f2-polynomials)

## Summary

This release establishes three quantitative advances on the level-$k$ absolute Fourier weight $L_k(f) := \sum_{|S| = k} |\widehat{f}(S)|$ of binary polynomial phases $f = (-1)^p : \mathbb{F}_2^n \to \{-1, 1\}$ of multilinear degree at most $d \ge 1$ (while the general $O(d^2)$ level-two and $(C d)^k$ all-levels conjectures remain open):

1. **Polynomial-matrix rank inequality and sharp bias-sensitive level one (Theorem 1):** Via an orthogonal-subspace filtration for $\mathbb{F}_2$-polynomial matrices $A(x)$ of entry degree at most $d$, proves $\sum_{i=1}^n |\widehat{r}(\{i\})| \le d\,\mathbb{E} r$ for $r(x) = \operatorname{rank}_{\mathbb{F}_2}(A(x))$, immediately yielding the exact universal bias-sensitive level-one bound $L_1(f) \le d(1 - |\mathbb{E} f|)$, attained by $\mathrm{AND}_d$ for every $d \ge 1$, and extending to $\sum_{S \in \mathcal{I}} |\widehat{f}(S)| \le d(1 - |\mathbb{E} f|)$ for every linearly independent frequency family $\mathcal{I} \subset \mathbb{F}_2^n$.
2. **Improved cubic and higher-degree exponential bases (Theorem 2):** Separating high-marginal coordinates in the derivative-intersection recurrence via marginal-preserving product type classes improves the universal cubic Fourier growth base below the $3 + 2\sqrt{2} \approx 5.8284$ benchmark of Lee, Lovett, Nareddy, and Viola (ECCC TR26-251, Oct 2026) combined with Becker, Slote, Volberg, and Zhang (`arXiv:2412.10842`) down to $B_3 = 5731/1000 = 5.731$, yielding $Z_f(1/B_d) \le 1$ and $L_k(f) \le (1 - |\mathbb{E} f|) B_d^k$ with $B_d = (6731/1000) 2^{d - 3} - 1$ for all $d \ge 3$, and proves $L_2(f) < 53/5 = 10.6$ for every cubic phase using a self-contained proof of quadratic level-$4$ extrema ($715/64$) that avoids a small-dimension caveat in `[BSVZ24, Lemma 5]`.
3. **Multi-block symmetric polynomials with arbitrarily many blocks (Theorem 3):** When $p$ is invariant under independent permutations within $m$ blocks of sizes at least $N \ge 1$, dyadic conditional pairing and multi-scale Krawtchouk telescoping prove $L_k(f) \le (1032 d)^k \exp(\min(k, m)^2 d^2 / N)$, establishing $L_2(f) \le (9288 d)^2$ uniformly in the number of blocks $m$ whenever $N \ge d^2$ (with matching shifted-step lower bound $L_k \ge (d/16)^k$ at block size $d^2$).

## Contents

- `paper.pdf` (5 pages, `amsart` [10pt,a4paper,reqno]; SHA-256 `6f06568e1f80793c054a8f44790b0f991c97d2de18df582600b3e8b142cd4b2c`)
- `paper.tex` (complete LaTeX source)
- `verify_fourier_growth_f2.py` (standalone float-free Python 3 certificate, 405 lines; SHA-256 `ea5a733ba31b4965ccffe6e094552ffe5a81c24c824a471ccf639c59c76c825c`)
- `REPLAY.md` (independent replay instructions and recorded SHA-256 / RSS logs)
