# At most three positive steady states in fully open mass-action networks with one reversible reaction

Every fully open mass-action chemical reaction network on $n$ species consisting of inflows and outflows $0 \leftrightarrow X_i$ (positive rates $p_i, q_i$) and a single reversible non-flow reaction $\sum a_i X_i \leftrightarrow \sum b_i X_i$ (positive rates $k_+, k_-$, arbitrary nonnegative integer stoichiometries $a_i, b_i$) admits at most three distinct positive steady states. The bound holds in every dimension without nondegeneracy assumptions and is attained by a one-species network, resolving Conjecture 4.1 of Elisenda Feliu and Martin Helmer (2019).

The library formalizes the full proof end-to-end in Lean 4 without `sorry`, reducing the steady-state system to a scalar flux equation and applying Rolle's theorem via strict concavity of a scaled logarithmic derivative. Stability and networks with more than one non-flow reaction are outside the scope of the theorem.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.24996497](https://doi.org/10.5281/zenodo.24996497) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/feliu-helmer-fewnomial-crnt-three/verify/lean4) · [MIT license](LICENSE)

## Statements

For species count $n$, stoichiometries $a, b : \mathrm{Fin}\,n \to \mathbb{N}$, positive reaction rate constants $k_+, k_-$, and positive inflow/outflow rates $p, q : \mathrm{Fin}\,n \to \mathbb{R}$, `IsPosSteadyState a b k_pos k_neg p q x` asserts that $x_i > 0$ and $(b_i - a_i)(k_+ x^a - k_- x^b) + p_i - q_i x_i = 0$ for every $i$, and `posSteadyStates a b k_pos k_neg p q` is the set of all such $x$, as defined in [Challenge.lean](Challenge.lean).

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `feliu_helmer_conjecture_4_1_upper_bound` | For all $n$, $a, b$, $k_+, k_- > 0$, and $p_i, q_i > 0$, the positive steady-state set $S$ is finite and satisfies `S.ncard <= 3`. |
| `feliu_helmer_no_four_distinct_steady_states` | No four pairwise distinct positive steady states can exist for any such network. |
| `feliu_helmer_bound_attained` | For $n = 1$, $a_0 = 2$, $b_0 = 3$, $k_+ = 6$, $k_- = 1$, $p_0 = 6$, $q_0 = 11$, there exist three pairwise distinct positive steady states ($x_0 = 1, 2, 3$) and `S.ncard = 3`. |

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With the dependencies available, run

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=1 nice -n 12 lake build
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the three proofs open for comparison. [Solution.lean](Solution.lean) imports the complete [FeliuHelmer](FeliuHelmer.lean) library and prints the axiom dependencies of each proof. The [Comparator configuration](comparator-feliu-helmer-crnt-three-steady-states.json) permits only `propext`, `Classical.choice`, and `Quot.sound`.
