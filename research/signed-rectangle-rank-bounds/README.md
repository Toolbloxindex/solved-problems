# Signed Rectangle Rank: Coupled Lattice Bounds, Linear Separation, Exact Small-Rank Classification, and Cartesian Power Dichotomy

- **Author:** Tomás Correia (ORCID [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
- **Release:** v1.0 (16 December 2026)
- **Zenodo DOI:** [10.5281/zenodo.25288703](https://doi.org/10.5281/zenodo.25288703) (Concept DOI: [10.5281/zenodo.25288702](https://doi.org/10.5281/zenodo.25288702))
- **Web Summary:** [tomdco.com/research/signed-rectangle-rank-bounds](https://www.tomdco.com/research/signed-rectangle-rank-bounds)

## Summary

This release establishes quantitative lower bounds, coupled-lattice upper bounds, exact small-rank classifications, and structural thresholds for the signed rectangle rank $s(M) = \operatorname{srr}(M)$ of Boolean matrices of real rank $r$, advancing Question 1.5 of Hambardzumyan, Lovett, and Shirley (CCC 2026, `arXiv:2510.02583v3`), which remains open in general:

1. **First constant-factor linear separation:** Letting $F(r) = \max_{r(M) = r} \operatorname{srr}(M)$, proves $(1 + 1/3047) r - O(1) \le F(r)$ using Cartesian row powers $P_k$ of the 386-point rank-11 hyperplane gadget $X = \{x \in \{0, 1\}^{12} : 2(x_1 + \cdots + x_7) = 3(x_8 + \cdots + x_{12})\}$ ($11k + \lceil k/277 \rceil \le s(P_k) \le 12k$) via an inverse concentration lemma, block decoupling, and two-prime ($\mathbb{F}_2$ and $\mathbb{F}_3$) modular obstructions.
2. **Coupled row-and-column lattice upper bound and exact sharpness of the two-sided HLS procedure:** Proves $s(M) \le 2 d$ with $4^d \le (2\pi e/3)^r \binom{d}{r} (D/G)$ (where $D, G$ are the maximum and gcd of absolute $r$-minors), yielding $F(r) \le \frac{1}{2} r \log_2 r + r \log_2 \log_2 r + O(r)$, linear $O(r)$ whenever $D/G \le C^r$, and $O(r \log(2 + w))$ for row/column weight $\le w$. Proves that the leading coefficient $1/2$ is exact for the two-sided maximal dissociated-set procedure via tagged Lindström detecting blocks ($H(M) = (1/2 + o(1)) r \log_2 r$ while $s(M) = (1 + o(1)) r$).
3. **Exact small ranks ($r \le 5$) and complementary-literal asymptotics:** Proves $(F(0), \ldots, F(5)) = (0, 1, 2, 4, 6, 7)$, classifies all reduced extremizers at ranks $3$ ($E_2^-, E_2$) and $4$ ($E_3$) with $s(E_4) = 7$, and proves the exact asymptotic order $s(E_k) = k + \Theta((k^2 \log k)^{1/3})$ (versus $p(E_k) = 2k$) combining concentration lower bounds with a Spencer-discrepancy signed-Boolean box-covering lemma.
4. **Cartesian row-power dichotomy:** For any fixed nonzero zero-row Boolean table $A$ of rank $d$, proves $s(A^{[k]}) = d k + o(k)$ if and only if some $d$ nonzero Boolean vectors in the real column span of $A$ generate every column of $A$ over $\mathbb{Z}$ (excess $O_A(k^{3/4}\sqrt{\log(2k)})$ vs $\Theta_A(k)$), alongside unequal-mode tensor bounds, an exact $2^{\ell-1}$ order-dependent parity separation, a $d_+(M) \le s + q$ cross-intersecting refinement, and $\gamma_2$/Grothendieck/counting barriers.

## Contents

- `paper.pdf` (6 pages, `amsart` [10pt,a4paper,reqno]; SHA-256 `2fb95c9e629721fae73523f302c9603587b34693c7e534e4ed8d380710879ce6`)
- `paper.tex` (complete LaTeX source)
- `verify_srr.py` (standalone float-free Python 3 certificate, 502 lines; SHA-256 `776de80076d8e18ee6b7a74b1afdd65cebc644521ee4370f8ae27bb05a2bf93e`)
- `REPLAY.md` (independent replay instructions and recorded SHA-256 / RSS logs)
