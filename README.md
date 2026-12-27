# The exact stationary denominator of the disordered asymmetric Glauber chain

In the 1D disordered asymmetric Glauber chain on $\{0, 1\}^L$ with fixed left boundary spin $\eta_0 = 0$, site $i$ flips at rate $\alpha_i$ when $\eta_i \neq \eta_{i-1}$ and at rate $\beta_i$ when $\eta_i = \eta_{i-1}$. For every positive chain length $L \ge 1$, this development proves that the exact least common polynomial denominator of the unique stationary distribution over $\mathbb{Z}[\alpha_1, \dots, \alpha_L, \beta_1, \dots, \beta_L]$ is

$$
Z_L(\alpha, \beta) = \prod_{i=1}^L (\alpha_i + \beta_i) \prod_{1 \le i < j \le L} (\alpha_i + \beta_i + \alpha_j + \beta_j),
$$

and that the scaled stationary weights $w_L(\eta) = Z_L v_L(\eta)$ form the unique globally primitive integer polynomial stationary vector with positive sum, proving Arvind Ayyer's Conjecture 1 (J. Stat. Mech. 2011, P02034, Eq. 26).

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25023319](https://doi.org/10.5281/zenodo.25023319) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/ayyer-disordered-asymmetric-glauber-partition-function/verify/lean4) · [MIT license](LICENSE)

## Statements

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `ayyer_stationary_dist_exists_unique` | For every $L \in \mathbb{N}$, the column-stochastic generator $M_L$ over $\operatorname{Frac}(\mathbb{Z}[\alpha, \beta])$ has a unique stationary distribution $v_L$ with $M_L v_L = 0$ and $\sum_\eta v_L(\eta) = 1$. |
| `ayyer_conjecture_1_partition_function` | For every $L \ge 1$, $w_L = Z_L v_L$ is a globally primitive integer polynomial vector in $\mathbb{Z}[\alpha, \beta]^{2^L}$ satisfying $M_L w_L = 0$, $\sum_\eta w_L(\eta) = Z_L$, exact least-common-denominator minimality ($Z_L \mid D$ whenever $D v_L$ is integral), and uniqueness among primitive positive-sum stationary vectors. |
| `ayyer_partition_poly_eval_pos` | For all positive real rates $\alpha_i, \beta_i > 0$, $Z_L(\alpha, \beta)$ evaluates to the product formula above and is strictly positive. |

The proof in [AyyerGlauber](AyyerGlauber.lean) combines the Hadamard spin-moment recurrence ([MarkovModel.lean](AyyerGlauber/MarkovModel.lean)), a triangular skew-symmetric Pfaffian representation and collision involution ([Pfaffian.lean](AyyerGlauber/Pfaffian.lean)), rank-two exterior-algebra residues bounding every hyperplane pole ([Residues.lean](AyyerGlauber/Residues.lean)), primitive occupation-moment localization and Gauss's lemma removing the $2^L$ Hadamard denominator ([Localization.lean](AyyerGlauber/Localization.lean)), and factor primality and non-cancellation ([MainTheorem.lean](AyyerGlauber/MainTheorem.lean)).

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With dependencies available, run:

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=2 lake build Challenge Solution
lake comparator --config=comparator-ayyer-asymmetric-glauber-partition.json --inadvisably-no-sandbox
```

[Challenge.lean](Challenge.lean) imports only Mathlib and defines the literal Markov chain model. [Solution.lean](Solution.lean) proves the three exported theorems via `AyyerGlauber` and prints their axiom dependencies, strictly within `propext`, `Classical.choice`, and `Quot.sound`.
