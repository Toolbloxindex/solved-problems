# Statement comparison

The namespace is `EvoMoranAsymptotics`. Import `EvoMoranAsymptotics` to access the results. The requested topics are split into small files. A qualified name below starts in this namespace.

## Model

| Requirement | Lean result |
| --- | --- |
| Simple undirected graph on the labelled vertex set | `Graph n` abbreviates `SimpleGraph (Fin n)`. `Valid G` requires connectivity and order at least two. |
| Fitness and transition probabilities | `total`, `fit`, `copySite`, `kernel`, `kernel_nonneg`, `kernel_sum`, `step_kernel` |
| Exact harmonic system | `Harmonic`, `fixation_spec`, `fixation_exists_unique` for all positive real fitnesses |
| Uniform initialization and minimum | `initialMean`, `rho`, `p_min`, `minimum_attained` |

The equations sum over all possible next states. The generator is the one-step change multiplied by total fitness. Only a crossing edge can change the state. The minimum uses a finite image of the connected graphs. Its fallback on an empty image is irrelevant for the stated orders by the attainment theorem.

## Comparisons

`gen_cut`, `score_gen`, `score_step` and `cut_identity` establish the cut calculation, including the contribution from edges internal to the mutant set. `upper_drift_test` assumes a nonempty target and fitness at least one, as needed for its boundary comparison and the internal-edge sign. It also bounds fixation from arbitrary initial sets. `lower_drift_test` uses the real power of the negative reciprocal-degree sum for fitness greater than one. `fixation_mono` covers nested states and increasing positive fitnesses. `rho_mono` gives the uniform corollary.

## Suppression

| Requirement | Lean result |
| --- | --- |
| Quadratic root and standard integral | `u`, `A`, `I`, `I_pos`, `profile_integral` |
| Universal sharp lower bound | `sharp_ancestry_lower` gives a single positive constant for every graph of every order at least two. |
| Optimal graph for each sufficiently large order | `sharp_layer_upper` gives the threshold, constant and existence of a connected graph on exactly the requested number of vertices. |
| Two-sided estimate on the minimum | `sharp_min_fixation_asymptotics` sandwiches the minimum between positive constant multiples of `sharpScale n r`. |
| Sequence independent of fitness | `universalGraph`, `universal_connected`, `universal_suppression`, `universal_rate` |
| Two-fitness constant | `I₂_formula` uses the clipped root. `two_fitness_separation` proves strict separation for every pair with 1 < r < R. |
| Polynomial rigidity | `two_fitness_rigidity` gives a positive uniform exponent and the finite-order disjunction for all sufficiently large orders. `optimal_forces_polynomial` gives the requested limit implication. |

The choice for the rigidity requirement is the polynomial implication in the task. The stronger variational optimization over two fitnesses in the manuscript is outside this choice. The universal sequence has no fitness argument. Its quantitative inequality bounds the logarithm of the excess by 64 times the square root of the product of the logarithm and iterated logarithm of the order, eventually at each fixed fitness.

## Time

`absorption_spec` and `absorption_exists_unique` give the unit reward recurrence with zero values at both absorbing states. `joint_spec` uses fixation as the running reward. `conditional_spec` and `conditional_exists_unique` give the conditional recurrence multiplied by the probability of fixation. Positivity on nonempty states is `fix_pos`. The convention at the empty state is zero. `fixTime_mean` accounts for the change in the initial distribution under conditioning. Both time definitions include holding steps.

For any positive lower bound c on fixation, `amplifier_lower` gives both lower bounds when the order times the square of c is at least four. The extinction probability in its denominator is the graph's actual `1 - rho G r`. The constants for these lower bounds are independent of the graph. `absorption_cut_bound` is the statewise upper estimate under the cut hypothesis of Section 9.3.

| Matching requirement | Lean result |
| --- | --- |
| Explicit graph on exactly n vertices | `Amplifier.network B n` uses the construction `Amplifier.blueprint`. Its inputs are the parameter and order. The auxiliary choice of clique level leaves the graph unchanged by `Amplifier.same_graph`. |
| Uniform matching estimates | `Amplifier.matching_amplifiers` gives positive constants and one threshold for $B$. For all larger $B$ and all $n\ge B^2(B+3)$ it proves validity, two bounds proportional to $1/B$ on extinction and two bounds proportional to $nB^2\log n$ on each time. |
| Actual extinction scale | `strong_amplification_tradeoff` states both time bounds directly with $\epsilon=1-\rho$ and scale $n\log n/\epsilon^2$. |
| Vanishing extinction | `vanishing_extinction` covers every sequence $B(n)\to\infty$ satisfying the order constraint eventually. |
| Edge count of this family | `Amplifier.network_edges` bounds $nB$ by $52224$ times the edge count and bounds that count by $103nB$ for $B\ge512$ and the stated order condition. |

The construction differs from the specific graph in the manuscript. It uses cliques of gates and a dyadic division of the groups. Its expansion, cut, extinction and time estimates are proved for this graph. The matching family is independent of fitness. The constants and thresholds may depend on fitness. The construction is mathematical and uses finite choices, including the choice of a family of permutations passing a combinatorial test.

## Entry points

The public imports are `Model`, `Drift`, `SharpSuppression`, `UniversalRigidity` and `AmplifierSpeed` under `EvoMoranAsymptotics`. The root module also includes the dependency audit. These statements cover the listed core objectives. The separate computational certificates and finite-order case studies of the manuscript are outside the task.
