# The minimally bistable ERK network has at most three positive steady states per compatibility class

Every stoichiometric compatibility class $(S, E, F)$ of the minimally bistable 12-species, 13-reaction ERK phosphorylation mass-action subnetwork has at most 3 distinct positive steady states, and 3 are attained at exact rational rates, proving Conjecture 6.2 of Conradi, Obatake, Shiu, and Tang (*J. Math. Biol.* 82, 2021). In addition, the full 18-reaction ERK network has at most 5 distinct positive steady states per compatibility class (improving the mixed-volume bound 7 to 5), while the full network with either rebinding rate $k_{\mathrm{on}} = 0$ or $l_{\mathrm{on}} = 0$ has sharp maxima of 3 positive steady states and at most 2 exponentially stable positive steady states (Conjecture 5.10 of Obatake, Shiu, Tang, and Torres, *J. Math. Biol.* 79, 2019).

The exact maximum number of positive and exponentially stable steady states for the full 18-rate network with both $k_{\mathrm{on}} > 0$ and $l_{\mathrm{on}} > 0$ remains open.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25002165](https://doi.org/10.5281/zenodo.25002165) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/conradi-obatake-shiu-tang-erk-three-steady-states/verify/lean4) · [MIT license](LICENSE)

## Statements

Definitions of the 18 mass-action rate constants (`ErkRates`) and parameter regimes (`IsMinimal`, `IsFull`, `IsFullNoLon`, `IsFullNoKon`), the literal 12-species mass-action ODE vector field (`erkVectorField`), the three conservation laws (`substrateTotal`, `kinaseTotal`, `phosphataseTotal`), positive steady states (`erkPosSteadyStates`), the explicit 12x12 Jacobian (`erkJacobian`), and stoichiometric exponential stability (`IsExpStable`, `erkExpStableSteadyStates`) are given in [Challenge.lean](Challenge.lean).

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `conradi_erk_conj_6_2_upper_bound` | Every compatibility class $(S, E, F)$ of the minimally bistable ERK subnetwork (`R.IsMinimal`) has a finite set of positive steady states of cardinality $\le 3$. |
| `conradi_erk_conj_6_2_attained` | `minimalWitnessRates` satisfies `IsMinimal` and attains 3 pairwise distinct positive steady states at $(S, E, F) = (46, 13, 13)$ with exact cardinality $3$. |
| `full_erk_at_most_five` | Every compatibility class $(S, E, F)$ of the full 18-rate ERK network (`R.IsFull`) has a finite set of positive steady states of cardinality $\le 5$. |
| `full_erk_no_kon_sharp_three` | Every compatibility class of the full ERK network with $k_{\mathrm{on}} = 0$ or $l_{\mathrm{on}} = 0$ has $\le 3$ positive steady states, and 17-positive-rate $k_{\mathrm{on}} = 0$ parameters attain exact cardinality $3$ at $(46, 13, 13)$. |
| `erk_at_most_two_exp_stable` | `erkJacobian R x` is the literal Fréchet derivative of `erkVectorField R` at every $x$, and every compatibility class for `IsMinimal`, `IsFullNoLon`, or `IsFullNoKon` has $\le 2$ exponentially stable positive steady states. |

The self-contained proof library lives in [ConradiErk](ConradiErk.lean): [PolyRootCore.lean](ConradiErk/PolyRootCore.lean) develops real polynomial root-counting, IVT forced-inadmissible-root subtraction, multiplicity-2 factor cancellation, and monic Hurwitz sign constraints; [RatioReduction.lean](ConradiErk/RatioReduction.lean) formalizes the literal 12-species ODEs, kinase-phosphatase involution, and exact enzyme-ratio bijection; [MainTheorem.lean](ConradiErk/MainTheorem.lean) proves the master $2m + 1$ bound, Theorem 1, and Theorem 2 steady-state counts and rational witnesses; and [Stability.lean](ConradiErk/Stability.lean) proves the unconditional zero-Brouwer-degree exponential stability bounds via an exact 9x9 Schur complement.

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With dependencies available, run:

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=2 lake build Challenge Solution
lake comparator --config=comparator-conradi-erk-three-steady-states.json --inadvisably-no-sandbox
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the five theorem proofs open for comparison. [Solution.lean](Solution.lean) imports [ConradiErk](ConradiErk.lean) and prints the axiom dependencies of each proved theorem. The [Comparator configuration](comparator-conradi-erk-three-steady-states.json) permits only `propext`, `Classical.choice`, and `Quot.sound`.
