# Exact Braid-Fusion Positivity Cone and TASEP Limit for the Multi-State Asymmetric Simple Exclusion Process

**Author:** Tomás Correia (Independent Researcher, Delft, The Netherlands; ORCID `0009-0002-4052-0142`; `research@tomdco.com`)
**Target Conjectures:** Chihiro Matsui, *Multi-state asymmetric simple exclusion processes*, *Journal of Statistical Physics* **158**(1) (2015), 158-191 (`doi:10.1007/s10955-014-1121-9`, `arXiv:1311.7473v3`), **Conjecture 1** (Sec. 3.2, Eqs. (34)-(35); `arXiv:1311.7473v3`, p. 13) and **Conjecture 2** (Sec. 3.3.2, Eq. (41); `arXiv:1311.7473v3`, pp. 15-16).
**Outcome:** Full Resolution of both conjectures for every spin parameter $\ell \ge 1$ and every real asymmetry parameter $q > 0$ (disproof of Conjecture 1 as stated for all $\ell \ge 2$ and $0 < q < 1$, exact characterization of the $\ell$-dimensional simplicial positivity cone via an exact Hecke braid-fusion identity, and exact resolution of Conjecture 2 with $O(q^2)$ TASEP convergence and refutation of the conjectured rates, sign parity, and independent parameter controllability).

## Overview of Results

Matsui (2015) constructed a $U_q(\mathfrak{sl}_2)$-invariant $(\ell + 1)$-state asymmetric simple exclusion process (ASEP) on $V_{\ell/2} \otimes V_{\ell/2}$ as an $\ell$-parameter linear combination $M_{i,i+1}^{(\ell)} = \sum_{r=1}^{\ell} \genfrac{[}{]}{0pt}{}{\ell}{r}_q \widetilde{b}_r^{(\ell)} M_{i,i+1}^{(\ell;r)}$ of similarity-transformed fused Temperley-Lieb generators, and formulated Conjectures 1 and 2 for its stochastic positivity region and $q \to 0^+$ totally asymmetric (TASEP) limit.

Writing $c_r := (-1)^{r-1} \widetilde{b}_r^{(\ell)}$ and $\widetilde{q} := \min(q, q^{-1}) \in (0, 1]$, we resolve both conjectures completely:

1. **Exact Boundary Rates and Disproof of Conjecture 1 (Theorem 1):** We derive a single-sum closed form for all matrix elements of $e_i^{(\ell;r)}$ and $M_{i,i+1}^{(\ell;r)}$, proving that the boundary rate $\langle 0, i+s | M_{i,i+1}^{(\ell)} | i, s \rangle$ carries weight $q^{-(\ell-s+1)k} \genfrac{[}{]}{0pt}{}{s}{k}_q$ rather than $q^{(s-1)k} \genfrac{[}{]}{0pt}{}{s}{k}_q$. For every $\ell \ge 2$, every $0 < q < 1$, and every $\gamma \in (q^\ell, 1)$, the geometric family $\widetilde{b}_r^{(\ell)} = (-1)^{r-1} \gamma^{r-1}$ strictly satisfies every inequality of Conjecture 1 while producing a strictly negative off-diagonal rate $\langle 0, 2 | M_{i,i+1}^{(\ell)} | 1, 1 \rangle < 0$.
2. **Exact Braid-Fusion Identity (Theorem 2):** Letting $T_p = q^{-1} I - e_p$ be the entrywise nonnegative Hecke generator ($0 < q \le 1$) and $\widehat{\mathbf{B}}_m = (Y^{(\ell)} \otimes Y^{(\ell)}) \mathbf{B}_m (Y^{(\ell)} \otimes Y^{(\ell)})$ the restricted $m^2$-crossing rectangular Hecke braid operator, we prove
   $$\widehat{\mathbf{B}}_m = \sum_{k=0}^{m} (-1)^k q^{-m(m-k)} \genfrac{[}{]}{0pt}{}{m}{k}_q e_i^{(\ell;k)} \qquad (m = 1, \dots, \ell).$$
3. **Exact Simplicial Positivity Cone Theorem (Theorem 3):** For every $\ell \ge 1$ and $q > 0$, $M_{i,i+1}^{(\ell)}(c; q)$ is a valid continuous-time Markov generator if and only if $c$ lies in the $\ell$-dimensional simplicial cone $\mathcal{C}_\ell(q)$ defined by the $\ell$ irredundant top-row facets
   $$L_{\ell - i, i}(c; \widetilde{q}) = \sum_{k=0}^{\ell - i} (-1)^k \widetilde{q}^{-(i+1)k} \genfrac{[}{]}{0pt}{}{\ell - i}{k}_q c_{i+k} \ge 0 \qquad (i = 1, \dots, \ell).$$
   All $\binom{\ell}{2}$ lower boundary inequalities are redundant; strict positivity holds precisely on the open interior $\mathcal{C}_\ell^\circ(q)$; the $\ell$ extreme rays $c_i^{(m)}(\widetilde{q}) = \widetilde{q}^{-m(m-i)} \genfrac{[}{]}{0pt}{}{\ell - i}{m - i}_q \mathbf{1}_{i \le m}$ are realized by the fused Hecke braids $\widehat{\mathbf{B}}_m$ (and by site-swap symmetry for $q \ge 1$); and at $q = 1$, they reduce to $m$-slot hypergeometric block-swap generators.
4. **Complete Resolution of Conjecture 2 (Theorem 4):** Under Matsui's reparametrization $c_r = q^{r\ell} a_r$ ($a_r = (-1)^{r-1} \widetilde{b}_r^{(\ell)}$), every matrix element converges as $q \to 0^+$ at rate $O(q^2)$ to a finite multi-state TASEP with vanishing rightward rates and capacity-truncated leftward rates $a_x - \mathbf{1}_{x < \min(s, \ell - r)} a_{x+1}$. Stochasticity holds if and only if $a_1 \ge a_2 \ge \dots \ge a_\ell \ge 0$ (strict positivity on $a_1 > \dots > a_\ell > 0$), refuting Conjecture 2's claimed rates, sign parity, and independent parameter controllability, while identifying the genuinely independent batch-channel rates $\mu_m = a_m - a_{m+1}$ ($1 \le m < \ell$) and $\mu_\ell = a_\ell$.

**Version:** 2.0 ([Zenodo `10.5281/zenodo.25065010`](https://doi.org/10.5281/zenodo.25065010); previous v1.0: `10.5281/zenodo.25058675`; concept DOI `10.5281/zenodo.25058674`) · [Canonical research page](https://www.tomdco.com/research/matsui-multistate-asep-positivity-tasep)

## Lean 4.33.1 Formal Verification (v2.0)

Version 2.0 integrates an end-to-end machine-checked Lean 4.33.1 formalization against Mathlib (`11,243` library LOC across 8 files plus `57` audit LOC = `11,300` total LOC, `0` `sorry`, `0` warnings under `-DwarningAsError=true`, `40/40` declarations strictly on `[propext, Classical.choice, Quot.sound]`, `59.68s` clean rebuild), formally verifying Lemmas 2.1 and 5.1, Propositions 2.2-2.3, Corollary 2.4, Theorem 1(a)-(b) disproving Conjecture 1 for all $\ell \ge 2$ and $0 < q < 1$, Lemmas 4.1-4.3 and Theorem 2 (Exact Braid-Fusion Identity) uniformly for all $q > 0$, Theorem 3 (exact simplicial positivity cone, facet irredundancy, and lower-facet redundancy), Corollary 5.2 ($q = 1$ hypergeometric kernel), Lemma 6.1, Theorem 4(a)-(c) ($O(q^2)$ TASEP limit, sharp monotone simplex, Conjecture 2 refutation, and batch-channel decomposition), Corollary 6.2 (mirror TASEP), and all non-vacuity controls.

- [Lean 4 verification (`11,243` LOC)](verify/lean4/) · [Statement check (54 lines)](verify/lean4/STATEMENT_CHECK.md) · [Lean 4 audit report](verify/lean4/VERIFICATION.md)
- Polished v2.0 PDF (19 pages, `734,765` bytes, SHA-256 `6c4dd5145f8160313ee5d0d2e2d9900e0633657a5812436ef5abaedf0ec26e87`) archived on [Zenodo `25065010`](https://doi.org/10.5281/zenodo.25065010).

## Repository Contents

- `verify/lean4/`: Complete Lean 4.33.1 formalization (`11,243` library LOC + `57` audit LOC), `STATEMENT_CHECK.md`, and `VERIFICATION.md`.
- `verify/verify_matsui_asep.py`: Self-contained exact-rational Python verification suite (Python 3 standard library only, `fractions.Fraction`).
- `VERIFICATION.md`: Detailed log and summary of all `47,147/47,147` exact rational checks.

## Reproducing the Verification

```bash
python3 verify/verify_matsui_asep.py
cd verify/lean4 && lake exe cache get && lake build && lake env lean -DwarningAsError=true scripts/audit_axioms.lean
```
