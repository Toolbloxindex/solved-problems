# Nonnegative coefficients of all multivariate q,t-Kostka polynomials

For every order $r \ge 1$ and every tuple of integer partitions $(\lambda_1, \ldots, \lambda_r)$ of total size $n$, this Lean 4 formalization realizes the normalized modified Macdonald cumulant as the bigraded Frobenius characteristic of a finite-dimensional bigraded $S_n$-representation concentrated in $t$-degrees $0 \le \deg_t \le \sum_i n(\lambda_i)$. Converting to Macdonald's integral form $J_\alpha(X; q, t) = t^{n(\alpha)} \widetilde{H}_\alpha[X(1 - t); q, t^{-1}]$ proves Maciej Dołęga's Conjecture 1.6 (*J. Algebraic Combin.* 46, 2017): every multivariate $(q, t)$-Kostka coefficient in the plethystic Schur expansion belongs to $\mathbb{Z}_{\ge 0}[q, t]$.

Mark Haiman's (2001) Procesi-bundle theorem on $\mathrm{Hilb}^m(\mathbb{A}^2)$ is passed explicitly as a minimal 2-field Lean structure (`HaimanProcesiBundleChallenge`) with zero global postulates. Arbitrary base change, disjoint-union splitting, global freeness, functorial stratum inclusions, punctured acyclicity, Koszul depth induction, and the bigraded Frobenius characteristic calculation are all proved unconditionally inside the library.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.24986683](https://doi.org/10.5281/zenodo.24986683) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/dolega-multivariate-qt-kostka/verify/lean4) · [MIT license](LICENSE)

## Statements

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `dolega_theorem_1_main` | For every $r \ge 1$ and $(\lambda_1, \dots, \lambda_r)$, conditional on `HaimanProcesiBundleChallenge`, there exists a finite-dimensional bigraded $S_n$-representation $M$ with $\deg_t(M) \le \sum_i n(\lambda_i)$ and $\mathrm{Frob}_{q,t}(M)$ equal to the normalized modified Macdonald cumulant (Theorem 1). |
| `dolega_conjecture_1_6` | For every $r \ge 1$ and $(\lambda_1, \dots, \lambda_r)$, the normalized integral-form Macdonald cumulant expands uniquely in $\{s_\nu[X(1 - t)]\}$ with every coefficient in $\mathbb{Z}_{\ge 0}[q, t]$ (Corollary 2, Dołęga Conjecture 1.6). |
| `dolega_remark_1_strong_factorization` | The unnormalized integral-form Macdonald cumulant is divisible by $(q - 1)^{r - 1}$ with plethystic Schur quotient coefficients in $\mathbb{Z}_{\ge 0}[q, t]$ (Remark 1, strong factorization). |
| `dolega_remark_1_equal_inputs_Sr_Sn_action` | For $r \ge 1$ equal inputs $\alpha$, the bigraded cumulant representation admits a commuting $S_r \times S_n$-action extending the $S_n$-action (Remark 1). |
| `dolega_procesi_nonvacuity_controls` | Unconditional `HasPerfectPairing` witnesses on rank-1 and rank-2 product Procesi quotients over any commutative ring $S$, and on empty-block and single-box-block Procesi quotients over `BaseRing r`. |

The library [Dolega](Dolega.lean) spans 17 submodules covering integer and set partitions ([Partitions.lean](Dolega/Partitions.lean)), Specht modules and Schur functions ([SpechtFrobenius.lean](Dolega/SpechtFrobenius.lean)), bigraded representations and plethysm ([SymmetricFunctions.lean](Dolega/SymmetricFunctions.lean)), Koszul depth acyclicity ([DepthAcyclicity.lean](Dolega/DepthAcyclicity.lean)), the partition-chain complex ([ChainComplex.lean](Dolega/ChainComplex.lean)), Procesi quotients and disjoint splitting ([Procesi.lean](Dolega/Procesi.lean)), collision families ([CollisionFamilies.lean](Dolega/CollisionFamilies.lean)), global freeness ([PartAlgFreenessCore.lean](Dolega/PartAlgFreenessCore.lean), [PartAlgFreeness.lean](Dolega/PartAlgFreeness.lean)), stratum inclusions ([CollisionInclusionsCore.lean](Dolega/CollisionInclusionsCore.lean), [CollisionInclusions.lean](Dolega/CollisionInclusions.lean)), the main theorems ([MainTheorem.lean](Dolega/MainTheorem.lean), [SrAction.lean](Dolega/SrAction.lean)), the odd free Lie filtered quasi-isomorphism ([OddFreeLie.lean](Dolega/OddFreeLie.lean), [OddFreeLieQI.lean](Dolega/OddFreeLieQI.lean)), non-vacuity examples ([Examples.lean](Dolega/Examples.lean)), and the Comparator challenge bridge ([ChallengeBridge.lean](Dolega/ChallengeBridge.lean)).

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With dependencies available, run:

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=2 lake build Challenge Solution
lake comparator --config=comparator-dolega-multivariate-qt-kostka.json --inadvisably-no-sandbox
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the five theorem proofs open for comparison. [Solution.lean](Solution.lean) imports [Dolega](Dolega.lean) and prints the axiom dependencies of every theorem, strictly within `propext`, `Classical.choice`, and `Quot.sound`.
