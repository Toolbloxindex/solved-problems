# No bad configurations above four-fifths bias in one-dimensional random walk in random scenery

Consider a lazy nearest-neighbor random walk on $\mathbb{Z}$ with holding probability $\varepsilon \in [0, 1)$, rightward step probability $(1 - \varepsilon) p$, and leftward step probability $(1 - \varepsilon)(1 - p)$, observing an independent fair binary scenery. Whenever $4/5 < p \le 1$ and $0 \le \varepsilon < 1$, the finite-horizon conditional probabilities $g_n(w) = \mathbb{P}(Y_0 = 1 \mid Y_{1:n} = w)$ satisfy an exponential cylinder-continuity bound $|g_n(w) - g_n(w')| \le e^{-cm}$ whenever $w$ and $w'$ agree on their first $m$ symbols. Consequently, there are no bad configurations (every future color record is good) and $g_n$ converges uniformly to a globally continuous version $g_\infty : \{0, 1\}^{\mathbb{N}} \to \mathbb{R}$, proving Conjecture 1.4 and Condition (EG2) of Blachère, den Hollander, and Steif (*Ann. Probab.* 39(5), 2011, 2018-2041).

The boundary value $p = 4/5$ and the low-bias regime $p < 4/5$ with positive holding probability remain open.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.24990469](https://doi.org/10.5281/zenodo.24990469) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/blachere-hollander-steif-scenery/verify/lean4) · [MIT license](LICENSE)

## Statements

Definitions of walk increments (`Step`, `stepProb`), lattice paths (`Path`, `Path.walkProb`), the literal finite-horizon independent RWRS product probability space (`SiteBox`, `observedColor`, `sceneryProb`, `rwrsProb`), finite cylinder probabilities (`cylinderProb`, `cylinderProb0`, `g_n`), prefix words (`prefixWord`), and bad configurations (`IsBadConfiguration`) are given in [Challenge.lean](Challenge.lean).

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `theorem1_cylinder_continuity` | For all $4/5 < p \le 1$ and $0 \le \varepsilon < 1$, there exists $c > 0$ such that for all $1 \le m \le n$ and words $w, w'$ agreeing on their first $m$ symbols, $|g_n(w) - g_n(w')| \le e^{-cm}$. |
| `theorem1_no_bad_configurations` | For all $4/5 < p \le 1$ and $0 \le \varepsilon < 1$, every infinite color record $\eta : \mathbb{N} \to \mathrm{Bool}$ satisfies `¬ IsBadConfiguration p eps η`. |
| `theorem1_continuous_version` | For all $4/5 < p \le 1$ and $0 \le \varepsilon < 1$, there exist $c > 0$ and a globally continuous $g_\infty : (\mathbb{N} \to \mathrm{Bool}) \to \mathbb{R}$ with uniform exponential convergence $|g_n(\eta_{1:m}) - g_\infty(\eta)| \le e^{-cm}$ and exponential modulus of continuity. |
| `g_n_one_eq` | At $p = 1$ and $0 \le \varepsilon < 1$, $g_n(1, \varepsilon, w) = \varepsilon \cdot \mathbf{1}_{w_0 = \mathrm{true}} + (1 - \varepsilon) / 2$ for every $n \ge 1$ and word $w$. |
| `cylinder_prob_pos` | For all $0 < p \le 1$, $0 \le \varepsilon < 1$, and finite word $w$, `0 < cylinderProb p eps w`. |

The proof library lives in [BlachereScenery](BlachereScenery.lean): [Model.lean](BlachereScenery/Model.lean) constructs the finite-horizon RWRS model, exact scenery marginalization, tower averaging, and the exact $p = 1$ formula; [Unfolding.lean](BlachereScenery/Unfolding.lean) formalizes the Hammersley-Welsh alternating extremal unfolding; [CutInsertion.lean](BlachereScenery/CutInsertion.lean) proves the cut-insertion injection and new-cut multiplicity bound; [MissingCuts.lean](BlachereScenery/MissingCuts.lean) establishes the exponential missing-cut bound via an MGF differential inequality and Grönwall integration; and [MainTheorem.lean](BlachereScenery/MainTheorem.lean) proves exponential cylinder continuity, absence of bad configurations, and the continuous version on $\{0, 1\}^{\mathbb{N}}$.

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With dependencies available, run:

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=2 lake build Challenge Solution
lake comparator --config=comparator-blachere-hollander-steif-scenery.json --inadvisably-no-sandbox
```

[Challenge.lean](Challenge.lean) imports only Mathlib and leaves the five theorem proofs open for comparison. [Solution.lean](Solution.lean) imports [BlachereScenery](BlachereScenery.lean) and prints the axiom dependencies of each proved theorem. The [Comparator configuration](comparator-blachere-hollander-steif-scenery.json) permits only `propext`, `Classical.choice`, and `Quot.sound`.
