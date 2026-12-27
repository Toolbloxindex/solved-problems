# Sharp maximum of three positive steady states and bistability in odd-order fully open sequestration networks

For every odd number of species $n \ge 3$, every integer production factor $m \ge 2$, and every strictly positive mass-action rate vector, the fully open sequestration network $\widetilde{K}_{m,n}$ has at most three positive steady states. Whenever three distinct positive steady states occur, all three are nondegenerate; ordered by increasing first concentration, the outer two are Hurwitz stable and the middle one has a strictly positive real eigenvalue. Explicit positive rate vectors attain three steady states for every odd $n \ge 3$ and $m \ge 2$, settling Conjecture 1 of Xiaoxian Tang and Jie Wang (*Discrete Contin. Dyn. Syst. Ser. B* 26(3), 2021, 1337-1357) and establishing the equivalence of multistationarity and bistability in this family.

Even orders $n$ and closed or partially open network variants are outside the scope of this formalization.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25002955](https://doi.org/10.5281/zenodo.25002955) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/tang-wang-sequestration-three-steady-states/verify/lean4) · [MIT license](LICENSE)

## Statements

Definitions of the physical mass-action network (`SequestrationNetwork`), reduced chain parameters (`ChainParams`), literal ODE vector field (`vectorField`), positive steady-state set (`posSteadyStates`), Jacobian matrix (`jacobian`), Hurwitz stability (`IsHurwitz`), linear instability (`HasPosRealEigenvalue`), positive chain domain (`domChain`), and extended anchored secant slope (`anchoredSecant`) are given in [Challenge.lean](Challenge.lean).

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `tang_wang_at_most_three_steady_states` | For every odd $n \ge 3$, $m \ge 2$, and positive `N : SequestrationNetwork n m`, `N.posSteadyStates` is finite of cardinality $\le 3$. |
| `tang_wang_three_spectral_stability` | Whenever `N.posSteadyStates` has cardinality 3, its states ordered by $x_1(0) < x_2(0) < x_3(0)$ are all nondegenerate ($\det Df \ne 0$) with stability pattern (`IsHurwitz`, `HasPosRealEigenvalue`, `IsHurwitz`). |
| `tang_wang_three_attained_all_odd` | For every odd $n \ge 3$ and $m \ge 2$, there exists a positive `N : SequestrationNetwork n m` attaining exactly 3 distinct nondegenerate positive steady states with stability pattern (`IsHurwitz`, `HasPosRealEigenvalue`, `IsHurwitz`). |
| `tang_wang_sublevel_convex` | For every odd $n \ge 3$, positive `P : ChainParams n`, anchor $t_0 \in \mathrm{domChain}(P)$, and $\gamma \in \mathbb{R}$, the strict lower sublevel set $\{t \in \mathrm{domChain}(P) \mid H_{t_0}(t) < \gamma\}$ is convex. |
| `tang_wang_jacobian_is_literal_deriv` | Entry $(i, j)$ of `N.jacobian` equals the literal partial derivative $\partial(N.\mathrm{vectorField}(\cdot)_i)/\partial x_j$ at every $x \in \mathbb{R}^n$. |

The proof library lives in [TangWang](TangWang.lean): [CrntCore.lean](TangWang/CrntCore.lean) provides univariate Rolle and inflection-sign root counting together with third-order derivative helpers; [PositiveChain.lean](TangWang/PositiveChain.lean) establishes the monotone chain bijection and endpoint limits; [InflectionInduction.lean](TangWang/InflectionInduction.lean) proves the third-order inflection sign theorem ($G'' = 0 \implies G''' > 0$); [SteadyStates.lean](TangWang/SteadyStates.lean) proves the cardinality bound, literal Jacobian determinant identity, Hurwitz and instability spectral theorems, Corollary 3, and explicit all-odd-order attainment; and [MainTheorem.lean](TangWang/MainTheorem.lean) exports the headline theorems.

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With dependencies available, run:

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=2 lake build Challenge Solution
lake comparator --config=comparator-tang-wang-sequestration-steady-states.json --inadvisably-no-sandbox
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the five theorem proofs open for comparison. [Solution.lean](Solution.lean) imports [TangWang](TangWang.lean) and prints the axiom dependencies of each proved theorem. The [Comparator configuration](comparator-tang-wang-sequestration-steady-states.json) permits only `propext`, `Classical.choice`, and `Quot.sound`.
