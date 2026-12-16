# Path-Minimality of Positive Adjacency Energy for All Connected Graphs and All Real Exponents at Least Two

- **Author:** Tomás Correia (ORCID [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
- **Release:** v1.0 (16 December 2026)
- **Zenodo DOI:** [10.5281/zenodo.25287117](https://doi.org/10.5281/zenodo.25287117) (Concept DOI: [10.5281/zenodo.25287116](https://doi.org/10.5281/zenodo.25287116))
- **Web Summary:** [tomdco.com/research/positive-p-energy-path-minimality](https://www.tomdco.com/research/positive-p-energy-path-minimality)

## Summary

This release completely and unconditionally resolves Conjecture 4.6 of Tang, Liu, and Wang (*Discrete Applied Mathematics* 388, 2026; `arXiv:2410.09830v4`) for every finite simple connected graph $G$ on $n \ge 1$ vertices and every real exponent $p \ge 2$:

$$S_p(G) := \sum_{\lambda_i(G) > 0} \lambda_i(G)^p \ge S_p(P_n) = \sum_{j=1}^{\lfloor n/2 \rfloor} \left(2 \cos\frac{j\pi}{n+1}\right)^p,$$

with equality if and only if $G$ is a tree when $p = 2$, and if and only if $G \cong P_n$ when $p > 2$. Previously this was known only for bipartite graphs, line graphs, odd integers $p \ge 3$, $p = 2$, and $p = 4$, leaving all even integers $p = 2k \ge 6$ and all non-integer real exponents $p > 2$ open on general non-bipartite connected graphs.

Key components of the self-contained proof:
1. **Self-contained $p = 2$ and tree minimality ($p > 2$):** Compact doubly nonnegative folding + leaf-clique twin proof of $S_2(G) \ge n - 1$ (equality iff $G$ is a tree), plus a self-contained matching-polynomial and second divided-difference proof that $S_p(T) > S_p(P_n)$ for every non-path tree $T$ and every real $p > 2$.
2. **Critical window $2 \le p \le 3$:** Introduces the square-energy-subtracted functional $F_h(G) = (S_{2+h}(G) - C(1-h) S_2(G))/(h C)$ ($C = (1 + h/2)e^{3h/10}$, $h = p - 2 \in (0, 1]$), yielding a single $h$-independent logarithmic vertex-jump lower bound $L_v$, certified by 22 explicit rational dual integral rows for $2 \le d \le 319$, a spectral-radius pinching bound for $d \ge 320$, and a $32/25$ surplus induction on components with $\Delta \ge 16$ (giving $F_h(G) - F_h(P_n) \ge 1/100$ for every cyclic connected graph).
3. **Regime $p \ge 3$:** Strict all-order cycle squared-eigenvalue prefix majorization, odd closed-walk lifts, bathtub ($\Delta \le 4$) and repeated-squaring bounds, infinite-tree root-walk envelopes, and Poisson-summation Fourier path-cost bounds across four audited regimes.
4. **Small-order classification ($3 \le n \le 9$):** Exact non-bipartite minimizers of $S_p(G)$ across the full continuum $p \in [2, 3]$, with unique Sturm-certified crossing intervals $(j/16384, (j+1)/16384)$ for $n = 7, 8, 9$.

## Contents

- `paper.pdf` (7 pages, `amsart` [10pt,a4paper,reqno]; SHA-256 `f5e7092a3ae1cd633c2e60e3e62b2e55029176bf97a494ef7c6a34b469bcf625`)
- `paper.tex` (complete LaTeX source)
- `verify_positive_p_energy.py` (standalone float-free Python 3 certificate, 812 lines; SHA-256 `2bdfbf2a9ab4d8e17ad8dfb16b9520f9e6c4056c915f087b8149450f096399a3`)
- `REPLAY.md` (independent replay instructions and recorded SHA-256 / RSS logs)
