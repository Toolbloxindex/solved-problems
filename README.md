# Unconditional LDU decomposition of the five-parameter ASEP bimoment matrix

This Lean 4 formalization unconditionally resolves Conjecture 1 of R. Brak and W. Moore (*Bi-orthogonal polynomials and the five parameter asymmetric simple exclusion process*, `arXiv:1902.06373v1`) over an arbitrary field `K` satisfying `q != 0` and `1 - a b c d q^m != 0` for every integer `m >= -2`. Using square-root-free tridiagonal operators on `FreeAlgebra K Gen` and a division-free uniqueness argument, it proves unique existence of the five-parameter ASEP linear functional `L`, the entrywise and leading-submatrix LDU factorization `B = L D U`, the Askey-Wilson `q`-Pochhammer determinant formula, LDU uniqueness under `g_k != 0`, explicit two-sided inverses `L⁻¹` and `U⁻¹` (Corollary 1(a)), the corrected Eq. (3.26) recursion with its exact printed discrepancy, generic non-vacuity over `Q(q, a, b, c, d)`, and the three-parameter ASEP determinant collapse (Brak and Moore 2015).

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25065813](https://doi.org/10.5281/zenodo.25065813) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/brak-moore-five-parameter-asep-bimoment-ldu/verify/lean4) · [MIT license](LICENSE)

## Statements

The non-degeneracy structure `NonDeg`, rational sequences `d'`, `e'`, `g`, recursive triangular factors `LMat`, `UMat`, `LInv`, `UInv`, diagonal sequence `DSeq`, `q`-Pochhammer symbol `qpoch`, free algebra `Alg K`, functional predicate `IsASEPFunctional`, tridiagonal operator homomorphism `evalOp`, leading submatrices `BSub`, `LSub`, `DSub`, `USub`, `LInvSub`, `UInvSub`, and `LBEntry`, `eq326PrintedRHS` are defined verbatim in [Challenge.lean](Challenge.lean).

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `brak_moore_conjecture_one` | Theorem 1: unique existence and tridiagonal operator realization of `L`, entrywise and leading-submatrix LDU factorization `B = L D U`, and the Askey-Wilson `q`-Pochhammer formula for `det B^(n)`. |
| `brak_moore_ldu_unique` | Uniqueness of the unit-triangular LDU decomposition whenever `g_k != 0` for all `k`. |
| `brak_moore_explicit_inverses` | Corollary 1(a): unconditional invertibility and explicit two-sided inverses `LInvSub`, `UInvSub` on every leading submatrix. |
| `brak_moore_eq326_correction_and_discrepancy` | Remark 4.2: exact corrected `(L⁻¹ B)_{r+2, m}` recursion and exact printed Eq. (3.26) discrepancy `-b d q^m (1 - g_m) D_{m+1}`. |
| `brak_moore_generic_and_three_param` | Generic five-parameter non-vacuity over `Q(q, a, b, c, d)` and the three-parameter ASEP determinant collapse (`c = d = 0`). |

[BrakMooreASEP/Defs.lean](BrakMooreASEP/Defs.lean) and [BrakMooreASEP/RationalIdentities.lean](BrakMooreASEP/RationalIdentities.lean) establish the five-diagonal commutator and boundary identities. [BrakMooreASEP/Operators.lean](BrakMooreASEP/Operators.lean) and [BrakMooreASEP/Functional.lean](BrakMooreASEP/Functional.lean) construct the tridiagonal realization and prove division-free functional uniqueness. [BrakMooreASEP/MainTheorem.lean](BrakMooreASEP/MainTheorem.lean) and [BrakMooreASEP/NonVacuity.lean](BrakMooreASEP/NonVacuity.lean) assemble Theorem 1, explicit inverses, Eq. (3.26) diagnostics, and non-vacuity controls.

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With dependencies available, run:

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=2 lake build Challenge Solution
lake comparator --config=comparator-brak-moore-asep-bimoment-ldu.json
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the five theorem proofs open for Comparator verification. [Solution.lean](Solution.lean) imports [BrakMooreASEP](BrakMooreASEP.lean) and prints the axiom dependencies of each theorem. The [Comparator configuration](comparator-brak-moore-asep-bimoment-ldu.json) permits only `propext`, `Classical.choice`, and `Quot.sound`.
