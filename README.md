# Three-spin centralizers: generic Askey-Wilson presentations, a Casimir repair, and counterexamples to the quantum block and classical Racah conjectures

This Lean 4.37.0-rc1 formalization settles Conjectures 4.1 and 4.2 of N. Crampe, L. Vinet, and M. Zaimi (*Ann. Henri Poincare* 22, 2021, 3499-3528; `arXiv:2008.04905`) for threefold $U_q(\mathfrak{sl}_2)$ centralizers, and Conjecture 2.1 of N. Crampe, L. Poulain d'Andecy, and L. Vinet (*Trans. Amer. Math. Soc.* 373, 2020, 4907-4932; `arXiv:1905.06346`) for classical $\mathfrak{su}(2)$ Racah centralizers, using literal `FreeAlgebra` quotient presentations.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25004900](https://doi.org/10.5281/zenodo.25004900) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/crampe-vinet-zaimi-askey-wilson-centralizer/verify/lean4) · [MIT license](LICENSE)

## Statements

Spins $j \in \tfrac{1}{2}\mathbb{N}$ are encoded in doubled units $tj = 2j \in \mathbb{N}$. [Challenge.lean](Challenge.lean) defines the literal `FreeAlgebra` quotients `AWFull` (Definition 4.1), `AWBlock` (Definition 4.2), `AWBlockRepaired` (Definition 4.2 + Casimir relation (4.17)), `RacahQuotient` (Conjecture 2.1), and `RacahBlock`, together with the explicit tridiagonal centralizer matrices `awAmat`, `awBmat`, `awDmat`, `awDpmat`, `clAmat`, `clBmat`.

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `theorem_1_generic_presentations` | Over `RatFunc ℂ` at indeterminate `qRF`, and for every complex non-root of unity outside a finite exceptional set, the unique canonical centralizer homomorphisms out of `AWFull` and every admissible `AWBlock` are bijective. |
| `theorem_2_quantum_conjecture_4_2_disproof` | For every $m \ge 3$, there exists a real $q > 1$ at which the equal-spin $j = m + \tfrac{1}{2}$ block `AWBlock` has a 1D character $\chi(A) = \chi_{2m+2}$, its canonical centralizer map is surjective but not injective, and $(2m+2)^2 < \dim_{\mathbb{C}}(\mathrm{AWBlock})$. |
| `theorem_3_classical_racah_conjecture_2_1_disproof` | For every odd $n \ge 3$, the Pell family $(4s+2) + (2x+1)\sqrt{3} = (2+\sqrt{3})^n$ (starting at $(s,x) = (6,7)$) gives positive integers where both canonical centralizer maps out of `RacahBlock s` and `RacahQuotient (2s) (2s) (2s)` are surjective but not injective, with $(2s+1)^2 < \dim_{\mathbb{C}}(\mathrm{RacahBlock}\ s)$. |
| `theorem_4_exact_casimir_repair` | Over any field $K$ and every non-root of unity $q \in K^\times$, adjoining the Askey-Wilson Casimir relation (4.17) makes the unique canonical homomorphism `AWBlockRepaired → Mat_{d_k}(K)` bijective for all admissible spins. |
| `theorem_4_separation_conjecture_4_1_vs_4_2` | There exists $q \in (6531/5000, 130621/100000)$ for three spin-$7/2$ factors where `AWFull` and `AWBlockRepaired` are bijective while `AWBlock` admits a 1D character with $\chi(\Omega) \neq \omega_k$, fails injectivity, and has $\dim_{\mathbb{C}} > 64$. |

## Scope

All five theorems are proved from first principles using only `[propext, Classical.choice, Quot.sound]`. Behavior of the original joint-difference presentation `AWFull` across arbitrary exceptional parameters outside the co-finite generic locus and the explicit $j = 7/2$ separation witness is outside the claimed scope.

## Verification

```bash
lake build Challenge Solution
lake comparator --config=comparator-crampe-vinet-zaimi-askey-wilson.json
```
