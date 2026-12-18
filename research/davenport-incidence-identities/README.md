# Coding-Theoretic Zero-Sum Incidence Identities, Characteristic-$p$ Exactness, and Exact Thresholds for Elementary Abelian $2$-Groups

- **Author:** Tomás Correia (ORCID [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142))
- **Edition:** v2.0 (18 December 2026)
- **Zenodo DOI:** [10.5281/zenodo.25393943](https://doi.org/10.5281/zenodo.25393943) (Concept DOI: [10.5281/zenodo.25364065](https://doi.org/10.5281/zenodo.25364065); supersedes v1.0 [10.5281/zenodo.25364066](https://doi.org/10.5281/zenodo.25364066))
- **Verification Tier:** Machine-Checked Lean 4 Verified + Cross-Family Checked (Pure-Neon proof + Blind Anthropic Claude Opus Co-Lead audit + 8,240-line zero-sorry Lean 4 formalization + standalone exact float-free Python verifier)

## Main Results

Building on Pop, Rad, and Turcas (`arXiv:2611.20197v1`), this work establishes a computer-free algebraic and coding-theoretic framework for degree-$t$ zero-sum incidence identities:

1. **Characteristic-$p$ exactness and iterated transfer (Theorem 1):** Proves $\kappa_s(Q \oplus H; \mathbb{F}_p) \le \kappa_{s + D(H) - 1}(Q; \mathbb{F}_p)$ for every $s \ge 0$, determines $\kappa_t(H; \mathbb{F}_p) = D(H) + t$ for every finite abelian $p$-group $H$ and $t \ge 0$, and proves $\kappa_t(Q; K) \ge m_r t + D^*(Q)$ whenever $\operatorname{char}(K) \nmid m_r$.
2. **Cyclotomic-Fourier and coding-theoretic criteria (Theorem 2):** Proves a cyclotomic-Fourier integral identity criterion, a sphere-packing volume bound, a $\{\pm 1\}$-weighted binary covering-radius criterion, and the hyperplane-Fourier identity $c_E = (-1)^{|E|+1}$.
3. **Exact $4t \times 4t$ simplex determinant and exact $\kappa_1(C_2^r; K)$ (Lemma 4.1 & Theorem 3):** Proves $|\det(M_{m, t})| = 2^{2t^2 + (m - 3)t + 1}$ and $\kappa_t(C_2^r; K) \ge 2t + r + m - 1$ ($\operatorname{char}(K) \neq 2$), determining $\kappa_1(C_2^r; K) = \min\{N \ge 1 : 2^r(N + 1) < 2^N\} = r + m(r) + 1$ for every $r \ge 1$.
4. **Complete rank-four hierarchy for $C_2^4$ (Theorem 4 & Corollary 4.1):** Determines $\kappa_t(C_2^4; K)$ for all $t \ge 0$ and all fields $K$, proving $D(C_2^4 \oplus H) \le 2 D(H) + 4$ and $D^*(G) \le D(G) \le D^*(G) + 1$ whenever $\operatorname{rank}(H) \le 4$.
5. **General rank-$r$ integral hierarchy (Lemma 6.1 & Theorem 5):** Constructs integral $I_t$-identities of length $2t + c_r$ with $c_r \le \lceil \sqrt{(2 \ln 2) r}\, 2^{r/2} \rceil$, exponentially improving Freeze and Schmid's $\Omega(2^r)$ additive barrier.
6. **Complete end-to-end Lean 4 formalization (`verify/lean4/`):** Version 2.0 machine-checks every lemma, theorem, and corollary in `DavenportIncidence` (`8,240` lines across `11` files under `leanprover/lean4:v4.37.0-rc1` + Mathlib `31ce06ea`, `6,877` Lake jobs, `0` `sorry`, `0` `admit`, `0` `native_decide`, `-DwarningAsError=true`, `autoImplicit = false`, all `53` audited declarations depending solely on `[propext, Classical.choice, Quot.sound]`, master theorem `DavenportIncidence.davenport_incidence_master`).

## Files

- `paper.pdf`: Compiled 12-page AMS journal (`amsart`) preprint PDF (SHA-256 `2a46a1a87e7ca4a81a9d1dc38e0bba910a6b64eb1f3ae0b7e573882902141746`).
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard.
- `verify/lean4/`: Portable Lean 4 formalization (`DavenportIncidence.lean`, `DavenportIncidence/*.lean`, `lakefile.toml`, `lean-toolchain`).
- `verify_davenport_incidence.py`: Standalone zero-float exact Python 3 verifier (SHA-256 `e276b866ab33570c506386a341e46210f3a82d7b5709318f7d932f44b9880aac`).
- `REPLAY.md`: Reproducibility instructions for Lean 4 formal verification, Python certification, and PDF compilation.
