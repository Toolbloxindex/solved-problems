# Determinant-normalized spin-one-half evaluation of an existing universal K-matrix for the centrally extended q-Onsager algebra

Over any field $K$ of characteristic not $2$ with a non-root-of-unity deformation parameter $q \in K^\times$, square root $q^{1/2}$, and nonzero boundary parameters $k_+, k_-$, this formalization proves that the spin-$1/2$ formal Laurent evaluation of any nonzero universal $K$-matrix for the alternating central extension of the $q$-Onsager algebra factorizes as $\mathbf{K}(u) = \nu(u) K_0(u)$, where $\nu(u) \in Z(B)[[u^{-2}]]^\times$ is an invertible even central power series fixed uniquely up to sign by the quantum-determinant normalization equation $\mu_{1/2}(q u^2) \nu(u) \nu(u q) \Gamma(u) = 1$.

This settles Conjecture 3.1 of Baseilhac, Gainutdinov, and Lemarthe (`arXiv:2511.15876v3`) and the all-spin fusion factorization and evaluated coaction consequences of Conjecture 6.1 of Lemarthe, Baseilhac, and Gainutdinov (*SIGMA* 22 (2026), 026) under the explicit universal-existence hypothesis. Existence of a universal $K$-matrix in a completion admitting the source evaluations remains a hypothesis.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25012300](https://doi.org/10.5281/zenodo.25012300) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/baseilhac-gainutdinov-lemarthe-q-onsager-universal-k/verify/lean4) · [MIT license](LICENSE)

## Statements

Definitions of the parameter package (`QOnsagerParams`), noncommutative formal Laurent series (`LaurentNC`, `scaleArg`, `matrixLaurentEquiv`), evaluated coactions (`D0`, `D1`), Terwilliger structural properties (`TerwilligerAlgebra`), the quantum determinant (`quantumDet`) and scalar universal $R$-matrix factor (`muHalfQU2`), and the evaluation structures (`UniversalKSetup`, `FusionHierarchy`, `CoactionSetup`) are given in [Challenge.lean](Challenge.lean).

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `theorem_1_bgl_conjecture_3_1` | Over any field $K$ containing a square root $r_0$ of $F_0^{-1}$, proves $e = 1$, unique power-series invertibility of $K_0(u)$, factorization $\mathbf{K}(u) = \nu(u) K_0(u)$ with $\nu \in Z(B)[[u^{-2}]]^\times$, and exact two-solution uniqueness $\pm \nu$ in $Z(B)((u^{-1}))$. |
| `theorem_1_bgl_conjecture_3_1_complex` | Unconditional specialization of Theorem 1 over $\mathbb{C}$ using algebraic closure to eliminate the square-root hypothesis. |
| `corollary_2_fusion_factorization` | All-spin fusion propagation $\mathbf{K}^{(j)}(u) = \nu^{(j)}(u) K^{(j)}(u)$ with $\nu^{(j)} \in Z(B)[[u^{-2}]]^\times$ for every spin $j = (n+1)/2$, plus invertibility of the Lax-current product and the evaluated coaction identity for $\delta_w(\nu(u))$ without assuming centrality. |
| `exists_nonvacuous_universal_k_model` | Non-vacuity certificate: existence of rational parameters `p : QOnsagerParams ℚ` and a concrete model `S : UniversalKSetup p` satisfying every hypothesis of Theorem 1. |

The self-contained proof library lives in [BaseilhacQOnsager](BaseilhacQOnsager.lean): [LaurentMatrix.lean](BaseilhacQOnsager/LaurentMatrix.lean) constructs noncommutative Hahn-series Laurent rings, recursive two-sided inversion, matrix-Laurent isomorphism, and coaction matrices; [Commutant.lean](BaseilhacQOnsager/Commutant.lean) proves polynomial-center rigidity, parameter-scaling transport, the unrestricted common commutant theorem, and central scalar factorization; [QuantumDet.lean](BaseilhacQOnsager/QuantumDet.lean) proves counit normalization, opposite-coproduct singlet triviality, the noncommutative reflection-flip identity, explicit $\mu_{1/2}(q u^2)$, and exact two-solution classification; and [MainTheorem.lean](BaseilhacQOnsager/MainTheorem.lean) proves Theorem 1, Corollary 2, and five concrete controls including the non-vacuous rational model.

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With dependencies available, run:

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=2 lake build Challenge Solution
lake comparator --config=comparator-baseilhac-q-onsager-universal-k.json --inadvisably-no-sandbox
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the four theorem proofs open for comparison. [Solution.lean](Solution.lean) imports [BaseilhacQOnsager](BaseilhacQOnsager.lean) and prints the axiom dependencies of each proved theorem. The [Comparator configuration](comparator-baseilhac-q-onsager-universal-k.json) permits only `propext`, `Classical.choice`, and `Quot.sound`.
