# Unconditional LDU Decomposition of the Five-Parameter ASEP Bimoment Matrix and Resolution of the Brak-Moore Conjecture

**Author:** Tomás Correia (Independent Researcher, Delft, The Netherlands; ORCID `0009-0002-4052-0142`; `research@tomdco.com`)
**Target Conjecture:** R. Brak and W. Moore, *Bi-orthogonal polynomials and the five parameter asymmetric simple exclusion process*, preprint (February 2019), `arXiv:1902.06373v1`, **Conjecture 1** (Sec. 3, p. 9), together with its three-parameter specialization in R. Brak and W. Moore, *J. Phys. A: Math. Theor.* **48** (2015), no. 31, 315205 (`doi:10.1088/1751-8113/48/31/315205`, `arXiv:1412.7235`).
**Outcome:** Full Unconditional Resolution of Conjecture 1 over an arbitrary field $\mathbb{K}$ satisfying $q \ne 0$ and $1 - abcd q^m \ne 0$ ($m \ge -2$), rendering all ten dependent results (Corollaries 1-3 and Theorems 3-9, including the Askey-Wilson $q$-Pochhammer determinant formula) unconditional.

## Overview of Results

Brak and Moore (2019) derived an explicit unit-lower-triangular factor $\mathbf{L}$ (Eq. (3.14)), diagonal factor $\mathbf{D}_n = \prod_{k=0}^{n-1} g_k$, and unit-upper-triangular factor $\mathbf{U}$ for the infinite bimoment matrix $\mathbf{B}_{i,j} = \mathcal{L}(\mathbf{d}^i \mathbf{e}^j)$ of the five-parameter open asymmetric simple exclusion process (ASEP), conjecturing $\mathbf{B} = \mathbf{L}\mathbf{D}\mathbf{U}$ (Conjecture 1) on which ten subsequent theorems and corollaries depended.

Working over any field $\mathbb{K}$ with $(q, a, b, c, d) \in \mathbb{K}^5$ satisfying $q \ne 0$ and $1 - abcd q^m \ne 0$ for all $m \ge -2$, we resolve Conjecture 1 unconditionally:

1. **Square-Root-Free Tridiagonal Operator Realization:** We construct explicit tridiagonal operators $\mathsf{d}, \mathsf{e}$ on $V = \bigoplus_{k \ge 0} \mathbb{K} e_k$ using only the rational sequences $d'_k, e'_k, g_k$ (without adjoining $\sqrt{g_k}$), remaining well-defined even when $g_k = 0$, $ac = 0$, or $bd = 0$, and directly realizing $(\mathbf{L}\mathbf{D}\mathbf{U})_{i,j} = e_0^T \mathsf{d}^i \mathsf{e}^j e_0$.
2. **Five-Diagonal Commutator & Boundary Identities:** Exact linear-combination factorizations and rational involution symmetry $\sigma(X) = q/(abcd X)$ establish $\mathsf{d}\mathsf{e} - q\mathsf{e}\mathsf{d} = (1 - q)I$ and both boundary vector equations in $\mathbb{Z}[q, q^{-1}, a, b, c, d, X]$, specializing directly to any field $\mathbb{K}$.
3. **Division-Free Uniqueness & Unconditional LDU Theorem (Theorem 1):** A division-free derivation of the boundary $q$-difference recurrences proves uniqueness of the matrix-product linear functional $\mathcal{L}$ on $\mathbb{K}\langle \mathbf{d}, \mathbf{e} \rangle$, forcing $\mathcal{L}(w(\mathbf{d}, \mathbf{e})) = e_0^T w(\mathsf{d}, \mathsf{e}) e_0$, $\mathbf{B} = \mathbf{L}\mathbf{D}\mathbf{U}$, and the Askey-Wilson $q$-Pochhammer formula for $\det \mathbf{B}^{(n)}$.
4. **Explicit Two-Sided Inverses, Eq. (3.26) Diagnostic & Three-Parameter Limit:** We verify explicit two-sided inverses $\mathbf{L}^{-1}, \mathbf{U}^{-1}$ (unlocking Corollary 1(a)), identify and bypass a printed factor typo ($g_m$) in Eq. (3.26) with exact discrepancy $-bdq^m(1 - g_m)D_{m+1}$, and recover the three-parameter ASEP specialization ($c = d = 0$) of Brak and Moore (2015).

**Version:** 2.0 ([Zenodo `10.5281/zenodo.25065813`](https://doi.org/10.5281/zenodo.25065813); previous v1.0: `10.5281/zenodo.25052876`; concept DOI `10.5281/zenodo.25052875`) · [Canonical research page](https://www.tomdco.com/research/brak-moore-five-parameter-asep-bimoment-ldu)

## Lean 4.33.1 Formal Verification (v2.0)

Version 2.0 integrates an end-to-end machine-checked Lean 4.33.1 formalization against Mathlib (`2,878` library LOC across 7 files plus `66` audit LOC = `2,944` total LOC, `0` `sorry`, `0` warnings under `-DwarningAsError=true`, `53/53` declarations strictly on `[propext, Classical.choice, Quot.sound]`, `41.11s` clean rebuild), formally verifying all five-diagonal commutator and boundary rational identities, the square-root-free tridiagonal operator realization on `FreeAlgebra`, division-free functional uniqueness, Theorem 1 (unconditional $\mathbf{B} = \mathbf{L}\mathbf{D}\mathbf{U}$ and the Askey-Wilson $q$-Pochhammer determinant formula over any non-degenerate field $\mathbb{K}$), LDU uniqueness, explicit two-sided inverses and Corollary 1(a), the corrected Eq. (3.26) recursion and exact printed discrepancy, generic $\mathbb{Q}(q, a, b, c, d)$ and concrete $\mathbb{Q}$/physical benchmarks, and the 3-parameter specialization to Brak and Moore (2015).

- [Lean 4 verification (`2,878` LOC)](verify/lean4/) · [Statement check (58 lines)](verify/lean4/STATEMENT_CHECK.md) · [Lean 4 audit report](verify/lean4/VERIFICATION.md)
- Polished v2.0 PDF (18 pages, `740,566` bytes, SHA-256 `cd30f72987d65274ecc9f81fbea103d74e21445fa2093b869b0005a13741223f`) archived on [Zenodo `25065813`](https://doi.org/10.5281/zenodo.25065813).

## Repository Contents

- `verify/lean4/`: Complete Lean 4.33.1 formalization (`2,878` library LOC + `66` audit LOC), `STATEMENT_CHECK.md`, and `VERIFICATION.md`.
- `verify/verify_brak_moore.py`: Self-contained exact 6-variable Laurent polynomial and rational Python verification suite (Python 3 standard library only).
- `verify/2026-12-10-verify-brak-moore-audit.py`: Clean-room independent audit script (`477/477` exact checks across symbolic ring, rational tuples, adversarial edge cases, and negative controls).
- `VERIFICATION.md`: Detailed summary of all exact computational certifications and manuscript hygiene checks.

## Reproducing the Verification

```bash
python3 verify/verify_brak_moore.py
python3 verify/2026-12-10-verify-brak-moore-audit.py
cd verify/lean4 && lake exe cache get && lake build && lake env lean -DwarningAsError=true scripts/audit_axioms.lean
```
