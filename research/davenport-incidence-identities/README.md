# Coding-Theoretic Zero-Sum Incidence Identities, Characteristic-$p$ Exactness, and Exact Thresholds for Elementary Abelian $2$-Groups

- **Author:** Tomás Correia (ORCID [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
- **Edition:** v1.0 (18 December 2026)
- **Zenodo DOI:** [10.5281/zenodo.25364066](https://doi.org/10.5281/zenodo.25364066) (Concept DOI: [10.5281/zenodo.25364065](https://doi.org/10.5281/zenodo.25364065))
- **Verification Tier:** Cross-Family Checked (Pure-Neon proof + Blind Anthropic Claude Opus Co-Lead audit + standalone exact float-free Python verifier)

## Main Results

Building on Pop, Rad, and Turcas (`arXiv:2611.20197v1`), this work establishes a computer-free algebraic and coding-theoretic framework for degree-$t$ zero-sum incidence identities:

1. **Characteristic-$p$ exactness and iterated transfer (Theorem 1):** Proves $\kappa_s(Q \oplus H; \mathbb{F}_p) \le \kappa_{s + D(H) - 1}(Q; \mathbb{F}_p)$ for all $s \ge 0$ and all finite abelian $p$-groups $H$, evaluates $\kappa_t(H; \mathbb{F}_p) = D(H) + t$ exactly for every $p$-group $H$ and $t \ge 0$, and proves $\kappa_t(Q; K) \ge m_r t + D^*(Q)$ whenever $\operatorname{char}(K) \nmid m_r$.
2. **Cyclotomic-Fourier and binary covering-radius criterion (Theorem 2):** Constructs explicit integral $I_t$-identities via $\mathbb{Z}$-linear retractions $\pi : \mathbb{Z}[\zeta_m] \to \mathbb{Z}$, yielding a sphere-packing volume bound, a $\{\pm 1\}$-weighted binary covering-radius criterion, and the hyperplane-Fourier identity $c_E = (-1)^{|E|+1}$ for $N \ge 2^{r-1} + t + 1$ distinct elements of $C_2^r$.
3. **Universal Hamming-simplex lower bound and exact $\kappa_1(C_2^r; K)$ (Lemma 5.1, Theorem 3):** Evaluates $|\det(M_{m,t})| = 2^{2t^2 + (m-3)t + 1}$ in closed form, proving $\kappa_t(C_2^r; K) \ge 2t + r + m - 1$ for $r \ge 2^m - 1 - m$, $m \ge 3$, $\operatorname{char}(K) \neq 2$, and determining $\kappa_1(C_2^r; K) = \min\{N \ge 1 : 2^r(N+1) < 2^N\} = r + m(r) + 1$ for every $r \ge 1$.
4. **Complete rank-four hierarchy for $C_2^4$ (Theorem 4, Corollary 4.1):** Determines $\kappa_t(C_2^4; K)$ completely for all $t \ge 0$ and all fields $K$ ($5$ at $t=0$; $2t+6$ for $\operatorname{char}(K) \neq 2, t \ge 1$; $t+5$ for $\operatorname{char}(K) = 2$), proving $D(C_2^4 \oplus H) \le 2D(H) + 4$ for every nontrivial odd $p$-group $H$ (strictly beating Freeze-Schmid's $2D(H) + 5$ and yielding $D^*(G) \le D(G) \le D^*(G) + 1$ whenever $\operatorname{rank}(H) \le 4$).
5. **General rank-$r$ hierarchy and square-root bound (Lemma 7.1, Theorem 5):** Constructs an integral hierarchy of length $2t + c_r$ over $C_2^r$ with $c_r \le \lceil \sqrt{(2\ln 2)r}\, 2^{r/2} \rceil$, improving Freeze-Schmid's $\Omega(2^r)$ disjoint-blocks barrier exponentially (exact $c_2..c_{12} = 3, 4, 6, 10, 16, 26, 41, 63, 96, 145, 219$).

## Files

- `paper.pdf`: 12-page AMS journal (`amsart`) preprint PDF (SHA-256 `7d83881c755fbd980ce9696a5d47ae226321a6b2fb317b0ec199f78ad1e4a857`).
- `paper.tex`: Complete LaTeX source matching our monochrome `amsart` house standard.
- `verify_davenport_incidence.py`: Standalone exact float-free, `ast.Div`-free, assertion-free Python 3.10+ stdlib verifier (643 lines; SHA-256 `e276b866ab33570c506386a341e46210f3a82d7b5709318f7d932f44b9880aac`).
- `REPLAY.md`: Exact isolated replay log and cryptographic receipts.

## Disclosure

AI mathematical reasoning tools assisted with proof development, independent adversarial auditing, exposition, and verification scripting. Independent human specialist peer review and proof-assistant formalization remain pending.
