# A uniform 0.6578 transposition bound for trace-annihilating quantum perturbations and unitary maximizer classification

For every dimension $d \ge 2$, the normalized diamond-norm transposition constants satisfy $\cot(\pi/(2d))/d = \alpha_{\mathrm{unitary}}(d) \le \alpha_{\mathrm{CPTP}}(d) = \beta_1(d) \le \alpha_{\mathrm{HPTA}}(d) = \beta(d) < 3289/5000 = 0.6578$. Universally across all dimensions, $2/\pi \le \alpha_{\mathrm{CPTP}}^* \le \alpha_{\mathrm{HPTA}}^* \le 3289/5000 < 2/3 < 1/\sqrt{2}$, closing more than $69.95\%$ of the gap between $1/\sqrt{2}$ and $2/\pi$.

The six compared statements cover Theorem 1 (Eq. 1.1 and Parts (i)-(iii)), the gap-closure estimate, Corollary 1.1 (Holevo-Werner converse), and Corollary 1.2 (shared-marginal negativity continuity) of Version 3.0 of the manuscript. Determining the exact optimal values of $\alpha_{\mathrm{CPTP}}^*$ and $\alpha_{\mathrm{HPTA}}^*$ remains open.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25365219](https://doi.org/10.5281/zenodo.25365219) · [Main repository formalization](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/transposition-diamond-norm-133-200/verify/lean4) · [MIT license](LICENSE)

## Statements

Let $\Theta_d : M_d(\mathbb{C}) \to M_d(\mathbb{C})$ be matrix transposition, $\Gamma = \Theta_d \otimes \mathrm{id}_d$ partial transposition on the first subsystem, $\operatorname{Tr}_1$ and $\operatorname{Tr}_2$ the partial traces, $k_d = \cot(\pi/(2d))/d$, and

$$
a(\Phi) = \frac{\|\Theta_d \circ \Phi\|_\diamond}{d \|\Phi\|_\diamond}.
$$

The constants $\alpha_{\mathrm{unitary}}(d)$, $\alpha_{\mathrm{CPTP}}(d)$, $\alpha_{\mathrm{HPTA}}(d)$, $\alpha_{\mathrm{CPTP}}^*$, $\alpha_{\mathrm{HPTA}}^*$, $\beta(d)$, $\beta_1(d)$, and $\beta_{\mathrm{rank2}}(d)$ are defined in [Challenge.lean](Challenge.lean) using Schatten-1 trace norm and finite-ancilla diamond norm.

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `transposition_dimension_chain` | For every $d \ge 2$, $k_d = \alpha_{\mathrm{unitary}}(d) \le \alpha_{\mathrm{CPTP}}(d) = \beta_1(d) \le \alpha_{\mathrm{HPTA}}(d) = \beta(d) < 3289/5000$. |
| `transposition_unitary_classification` | For every $d \ge 3$, a non-identity unitary channel $\operatorname{Ad}_U$ achieves $a(\mathrm{id} - \operatorname{Ad}_U) = k_d$ iff $\sigma(U)$ is a rotated regular $d$-gon; $\beta_{\mathrm{rank2}}(d) = k_d$; and every rank-two extremizer consists of two maximally entangled vectors linked by such a unitary. |
| `transposition_low_dim_bounds` | At $d = 2$, all constants equal $1/2$ (attained by every non-identity qubit unitary). For $3 \le d \le 6$, $\beta(3) < 0.63275 < 2/\pi$, $\beta(4) < 0.64568$, $\beta(5) < 0.65122$, and $\beta(6) < 0.65402$. |
| `transposition_universal_bound` | $2/\pi \le \alpha_{\mathrm{CPTP}}^* \le \alpha_{\mathrm{HPTA}}^* \le 3289/5000 < 2/3 < 1/\sqrt{2}$, and $(1/\sqrt{2} - 3289/5000)/(1/\sqrt{2} - 2/\pi) > 6995/10000$. |
| `transposition_holevo_werner_converse` | For CPTP channel $M$, encoder $E$, decoder $D$, and $\alpha_{\mathrm{CPTP}}(d) \le C$, $d(1 - 2C\varepsilon) \le g^n$ with the matching rate bound for $\varepsilon < 1/(2C)$. |
| `transposition_negativity_continuity` | For bipartite density matrices $\rho_1, \rho_2$ sharing a marginal on either subsystem and $\beta(d) \le C$, partial-transpose trace norm, negativity, and log-negativity satisfy the Lipschitz bounds with constant $\min(Cd, \sqrt{r_\Gamma/2})$. |

The proof library spans 14 modules under [TranspositionAlpha](TranspositionAlpha.lean): [Defs.lean](TranspositionAlpha/Defs.lean), [MatrixAnalysis.lean](TranspositionAlpha/MatrixAnalysis.lean), and [Bipartite.lean](TranspositionAlpha/Bipartite.lean) build the operator definitions and foundations; [Reduction.lean](TranspositionAlpha/Reduction.lean) proves both operator reductions and the qubit identity; [Unitary.lean](TranspositionAlpha/Unitary.lean) and [UnitaryClass.lean](TranspositionAlpha/UnitaryClass.lean) classify unitary and rank-two extremizers; [Optimality.lean](TranspositionAlpha/Optimality.lean), [Quadratic.lean](TranspositionAlpha/Quadratic.lean), [ScalarBounds.lean](TranspositionAlpha/ScalarBounds.lean), [SecondMoment.lean](TranspositionAlpha/SecondMoment.lean), and [Bernstein.lean](TranspositionAlpha/Bernstein.lean) certify the finite-dimensional covers and the universal $3289/5000$ bound; and [Consequences.lean](TranspositionAlpha/Consequences.lean) proves the channel and negativity applications.

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With the dependencies available, run

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=1 nice -n 12 lake build
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the six proofs open for comparison. [Solution.lean](Solution.lean) imports the complete [TranspositionAlpha](TranspositionAlpha.lean) library and prints the axiom dependencies of each proof. The [Comparator configuration](comparator-transposition-diamond-norm.json) permits only `propext`, `Classical.choice`, and `Quot.sound`.
