# Exact Polynomiality and Disproof of Readdy's Conjecture on the Hilbert Series of the Moduli Space $\overline{\mathcal{M}}_{0,n}$

**Author:** Tomás Correia (Independent Researcher, Delft, The Netherlands; ORCID `0009-0002-4052-0142`; `research@tomdco.com`)
**Target Conjecture:** M. A. Readdy, *Enumerative and asymptotic analysis of a moduli space*, *Adv. in Appl. Math.* **47**(3) (2011), 575-588 (`doi:10.1016/j.aam.2010.12.001`, `arXiv:1009.4938v2`), **Conjecture 4.1** (Section 4, Eq. (4.1), p. 13).
**Outcome:** Full Resolution and Disproof for every $k \ge 2$ (even without degree restriction), paired with the Exact Degree-$3k$ Positive Replacement Theorem for every $k \ge 0$ and the exact $k \in \{0, 1\}$ dichotomy.

## Overview of Results

Readdy (2011) introduced diagonal exponential generating functions $f_j(x) = \sum_{i \ge 0} \alpha_{i,j} x^{i+2}/(i+2)!$ for the graded Hilbert series of $H^*(\overline{\mathcal{M}}_{0, n+3})$ and conjectured (Conjecture 4.1, Eq. (4.1)) that for every $k \ge 0$ the shifted normalized exponential-polynomial coefficient $Q_k(s, t)$ in
$$[x^{2s-k} e^{tx}] f_{s+t-1}(x) = (-1)^s \frac{t^{2s+2t-2k-2}}{2^{s-k} (s-k)! (t-k)!}\, Q_k(s, t)$$
is a polynomial of total degree $k$ on $\{(s, t) \in \mathbb{Z}^2 : s, t \ge k\}$.

Working purely algebraically via formal generating functions, we resolve Conjecture 4.1 completely:

1. **Quasilinear PDE, Global Implicit Curve & Formal Lagrange Inversion:** Setting $g_j(x) = I^j(f_j)(x)$ and $G(x, u) = \sum_{j \ge 0} g_j(x) u^j$ converts Readdy's iterated-integral recursion into $(1 - u G) G_x = x + (1 + u) G$ ($G(0, u) = 0$). Writing $W(x, u) = 1 + x + G(x, u)$ yields the exact global implicit curve $W(x, u)^u - u^2 W(x, u) = (1 - u)(1 + u + u x)$ (simultaneously recovering Manin's Poincaré-polynomial equation and Readdy's Lambert $W$ limit as $u \to 1$), which inverts explicitly by formal Lagrange-Burmann inversion in $\mathbb{Q}[x][e^x][[u]]$.
2. **Exact Positive Replacement Theorem (Theorem 1):** Assigning each monomial $x^a u^b$ its defect $\mathrm{def} = 2b - a \ge 0$ proves that under the unshifted normalization $2^s s! t!$, for every $k \ge 0$ there exists a unique bivariate polynomial $R_k(s, t) \in \mathbb{Q}[s, t]$ of exact total degree $3k$ with top homogeneous component $\frac{1}{k!}(\frac{2}{3} s t (5s + 9t))^k$ and exact divisibility $s^{\underline{\lceil k/2 \rceil}} t^k \mid R_k(s, t)$ such that $[x^{2s-k} e^{tx}] f_{s+t-1}(x) = (-1)^s \frac{t^{2s+2t-2k-2}}{2^s s! t!} R_k(s, t)$ for all $s \ge 0$, $t \ge 1$ with $2s \ge k$.
3. **Complete Disproof of Conjecture 4.1 for All $k \ge 2$ & Prime Poles:** Passing to Readdy's shifted normalization $Q_k(s, t) = R_k(s, t)/(2^k s^{\underline{k}} t^{\underline{k}})$ agrees with a polynomial on $\{s, t \ge k\}$ if and only if $k \in \{0, 1\}$. For every $k \ge 2$, non-vanishing of $R_k$ along each horizontal line $t = j$ ($1 \le j \le k - 1$) and each vertical line $s = i$ ($\lceil k/2 \rceil \le i \le k - 1$) leaves $\lfloor 3k/2 \rfloor - 1 \ge 2$ non-cancelling simple pole lines. Along $t = 2$, $Q_2(s, 2) = (50 s^2 + 197 s + 288)/18 + 11/(s - 1)$ exhibits irreducible prime denominators $p = s - 1$ for every prime $p \notin \{2, 3, 11\}$.

**Version:** 2.0 ([Zenodo `10.5281/zenodo.25068635`](https://doi.org/10.5281/zenodo.25068635); previous v1.0: `10.5281/zenodo.25053167`; concept DOI `10.5281/zenodo.25053166`) · [Canonical research page](https://www.tomdco.com/research/readdy-moduli-space-hilbert-asymptotics)

## Lean 4.33.1 Formal Verification (v2.0)

Version 2.0 integrates an end-to-end machine-checked Lean 4.33.1 formalization against Mathlib (`8,228` library LOC across 10 files plus `65` audit LOC = `8,293` total LOC, `0` `sorry`, `0` warnings under `-DwarningAsError=true`, `46/46` declarations strictly on `[propext, Classical.choice, Quot.sound]`, `72.54s` clean rebuild), formally verifying the symmetrized Keel recursion and Readdy Lemma 2.3, algebraic injectivity of exponential polynomials, formal Lagrange-Burmann inversion, the quasilinear PDE and formal implicit curve $W^u - u^2 W = A$, defect grading and master finite sum $R_k(s, t)$, the Positive Replacement Theorem (uniqueness, exact total degree $3k$, top homogeneous component, exact divisibility $s^{\underline{\lceil k/2 \rceil}} t^k \mid R_k(s, t)$, and $[s^{2k}]/[t^{2k}]$ leading coefficients), explicit closed forms for $k = 0, 1, 2$, partial-fraction pole decomposition along $t = 2$ and the infinite prime-pole theorem, non-divisibility on all $\lfloor 3k/2 \rfloor - 1$ pole lines, complete disproof of Conjecture 4.1 (even without degree restriction) for every $k \ge 2$, the exact $k \in \{0, 1\}$ dichotomy, and Table 1-2 non-vacuity controls.

- [Lean 4 verification (`8,228` LOC)](verify/lean4/) · [Statement check (50 lines)](verify/lean4/STATEMENT_CHECK.md) · [Lean 4 audit report](verify/lean4/VERIFICATION.md)
- Polished v2.0 PDF (16 pages, `643,640` bytes, SHA-256 `cd08d5e4236d252771773e7e0ceb80a3a641d9b8bcf52a46726f7614ca10933f`) archived on [Zenodo `25068635`](https://doi.org/10.5281/zenodo.25068635).

## Repository Contents

- `verify/lean4/`: Complete Lean 4.33.1 formalization (`8,228` library LOC + `65` audit LOC), `STATEMENT_CHECK.md`, and `VERIFICATION.md`.
- `verify/verify_readdy_moduli.py`: Self-contained exact-rational Python verification suite (Python 3 standard library only, 4 verification suites).
- `verify/2026-12-10-verify-readdy-moduli-audit.py`: Clean-room independent exact-rational audit verifier (Python 3 standard library only, 8 audit suites A-H).
- `VERIFICATION.md`: Detailed summary of all exact computational certifications and manuscript hygiene checks.

## Reproducing the Verification

```bash
python3 verify/verify_readdy_moduli.py
python3 verify/2026-12-10-verify-readdy-moduli-audit.py
cd verify/lean4 && lake exe cache get && lake build && lake env lean -DwarningAsError=true scripts/audit_axioms.lean
```
