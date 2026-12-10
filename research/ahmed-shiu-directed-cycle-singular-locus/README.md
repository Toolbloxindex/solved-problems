# Singular-Locus Hyperplanes of Directed-Cycle Linear Compartmental Models: Disproof and Complete Dichotomy

**Author:** Tomás Correia (Independent Researcher, Delft, The Netherlands; ORCID `0009-0002-4052-0142`; `research@tomdco.com`)
**Target Conjecture:** Saber Ahmed, Natasha Crepeau, Paul R. Dessauer Jr., Alexis Edozie, Odalys Garcia-Lopez, Tanisha Grimsley, Jordy Lopez Garcia, Viridiana Neri, and Anne Shiu, *Identifiability of directed-cycle and catenary linear compartmental models*, *SIAM J. Appl. Dyn. Syst.* **25**(1) (2026), 304-350 (`doi:10.1137/25M1728636`, `arXiv:2412.05283v3`), **Conjecture 4.6** (Section 4.1, p. 24).
**Outcome:** Full Resolution and Sharp Dichotomy across all single-input, single-output leak-interlacing $n$-compartment directed-cycle models ($n \ge 3$, $\mathrm{In} = \{1\}$, $\mathrm{Out} = \{p\}$, $1 \le p \le n$): infinite-family refutation when $\mathrm{Leak} = \{p\}$ ($2 \le p \le n$) via an exact signed Vandermonde-Lagrange maximal Jacobian minor, and complete positive proof via explicit polynomial Jacobian nullvectors whenever $\mathrm{Leak} \cap [p-1] \ne \varnothing$.

## Overview of Results

Ahmed et al. (2026) characterized generic local identifiability of single-input, single-output directed-cycle linear compartmental models by the leak-interlacing condition and conjectured (Conjecture 4.6) that for every leak-interlacing model $\mathcal{M} = (G, \{1\}, \{p\}, \mathrm{Leak})$, every non-leak upstream compartment $a \in [p-1] \setminus \mathrm{Leak}$, and every leak $\ell \in \mathrm{Leak} \cap [p]$, the singular locus $\mathcal{S}_{\mathcal{M}}$ contains the hyperplane $H_{a,\ell} = \{k_{\ell+1,\ell} + k_{0\ell} = k_{a+1,a}\}$.

We resolve Conjecture 4.6 completely with an exact necessary-and-sufficient dichotomy:

1. **Infinite-Family Disproof for $\mathrm{Leak} = \{p\}$ (Theorem 1.1(a) & Theorem 1.2(a)-(b)):** For every $n \ge 3$ and $2 \le p \le n$ with $\mathrm{Leak} = \{p\}$, an explicit $(n+1) \times (n+1)$ maximal submatrix $M$ of the Jacobian obeys the exact signed factorization in $\mathbb{Z}[k_{21}, \dots, k_{1n}, k_{0p}]$:
   $$\det M = -\kappa^{n-p+1} \Bigl(\prod_{j=p+1}^n z_j\Bigr) \Delta(z)\,\Delta(x)\,P_{p-1}(x_1, \dots, x_{p-1}; y),$$
   where $P_m$ is an explicit degree-$(m-1)$ symmetric polynomial. Restricting to any predicted hyperplane $H_{a,p} = \{y = x_a\}$ collapses $P_{p-1}$ to $\kappa / x_a$, yielding an explicit strictly positive integer point and a nonempty principal Zariski-open subset of $H_{a,p}$ outside $\mathcal{S}_{\mathcal{M}}$. Thus $H_{a,p} \not\subseteq \mathcal{S}_{\mathcal{M}}$ for every $a \in [p-1]$.
2. **Affirmative Resolution for $\mathrm{Leak} \cap [p-1] \ne \varnothing$ (Theorem 1.1(b)):** Whenever at least one leak strictly precedes the output compartment $p$, every predicted hyperplane $H_{a,\ell}$ ($a \in [p-1] \setminus \mathrm{Leak}$, $\ell \in \mathrm{Leak} \cap [p]$) satisfies $H_{a,\ell} \subseteq \mathcal{S}_{\mathcal{M}}$, certified directly by explicit three-column ($\ell < p$) and four-column ($\ell = p$) polynomial Jacobian nullvectors together with two-column constant boundary nullvectors on $k_{a+1,a} = 0$.
3. **Complete Dichotomy, Boundary Hyperplane & Nonlinear Irreducibility (Theorem 1.1(c), Theorem 1.2(c), Theorem 1.3):** Combining both regimes with generic local identifiability yields the exact biconditional: Conjecture 4.6 holds if and only if $\mathrm{Leak} \cap [p-1] \ne \varnothing$. The same exact-minor and nullvector constructions settle the boundary hyperplane $a = p \notin \mathrm{Leak}$ (explaining Example 4.2 of Ahmed et al.) and, at $p = n$, determine the full singular locus of every single-leak model, proving that $P_{n-1}$ is irreducible over $\mathbb{C}$ and meets $\mathbb{R}_{>0}^{n+1}$ in smooth points for all $n \ge 4$.

**Version:** 2.0 ([Zenodo `10.5281/zenodo.25068397`](https://doi.org/10.5281/zenodo.25068397); previous v1.0: `10.5281/zenodo.25053826`; concept DOI `10.5281/zenodo.25053825`) · [Canonical research page](https://www.tomdco.com/research/ahmed-shiu-directed-cycle-singular-locus)

## Lean 4.33.1 Formal Verification (v2.0)

Version 2.0 integrates an end-to-end machine-checked Lean 4.33.1 formalization against Mathlib (`3,714` library LOC across 7 files plus `196` audit LOC = `3,910` total LOC, `0` `sorry`, `0` warnings under `-DwarningAsError=true`, `36/36` declarations strictly on `[propext, Classical.choice, Quot.sound]`, `45.96s` clean rebuild), formally verifying all four anti-loophole bridges (characteristic polynomial of the compartmental matrix, analytic derivative match, rank-deficiency nullvector equivalence, and generic local identifiability implying leak-interlacing), Theorem 1.1(a)-(c) (complete disproof for $\mathrm{Leak} = \{p\}$ with strictly positive integer witnesses and Zariski-openness, three-column, four-column, and two-column boundary nullvectors for $\mathrm{Leak} \cap [p-1] \ne \varnothing$, and the exact $\mathrm{Leak} \cap [p-1] \ne \varnothing$ dichotomy), Theorem 1.2(a)-(c) (division-free signed Vandermonde-Lagrange minor factorization in $\mathbb{Z}[\theta]$, $H_{a,p}$ specialization, irreducibility of $P_m$ over $\mathbb{C}$ for all $m \ge 2$, and exact singular locus at $p = n$), and all concrete non-vacuity controls.

- [Lean 4 verification (`3,714` LOC)](verify/lean4/) · [Statement check (58 lines)](verify/lean4/STATEMENT_CHECK.md) · [Lean 4 audit report](verify/lean4/VERIFICATION.md)
- Polished v2.0 PDF (18 pages, `788,315` bytes, SHA-256 `724b74dba2c814802f165fefe3cdf7b08d7473f43eaefc8820277fef0072d5dc`) archived on [Zenodo `25068397`](https://doi.org/10.5281/zenodo.25068397).

## Repository Contents

- `verify/lean4/`: Complete Lean 4.33.1 formalization (`3,714` library LOC + `196` audit LOC), `STATEMENT_CHECK.md`, and `VERIFICATION.md`.
- `verify/verify_ahmed_shiu.py`: Self-contained exact-rational Python verification suite (Python 3 standard library only, `1,158` exact checks across all 4 suites).
- `verify/2026-12-10-verify-ahmed-shiu-audit.py`: Clean-room independent SymPy symbolic algebra and Groebner saturation audit suite over $\mathbb{Z}/\mathbb{Q}$.
- `VERIFICATION.md`: Detailed summary of all exact computational certifications and manuscript hygiene checks.

## Reproducing the Verification

```bash
python3 verify/verify_ahmed_shiu.py
python3 verify/2026-12-10-verify-ahmed-shiu-audit.py
cd verify/lean4 && lake exe cache get && lake build && lake env lean -DwarningAsError=true scripts/audit_axioms.lean
```
