# Finite-time disentanglement occurs exactly when a continuous bipartite quantum evolution leaves local unitary conjugations

For every finite-dimensional bipartite quantum system $\mathbb{C}^{d_A} \otimes \mathbb{C}^{d_B}$ with $d_A, d_B \ge 2$ and every continuous one-parameter family of completely positive trace-preserving (CPTP) maps $\Lambda_t$ ($t \ge 0$) starting at $\Lambda_0 = \operatorname{id}$, this development proves Conjecture 2 of Drumond, Duarte, Terra Cunha, and Nemes (*Phys. Rev. A* 93, 022313, 2016): $\Lambda_t$ avoids finite-time disentanglement if and only if every $\Lambda_t$ is a local unitary conjugation $X \mapsto (U_A(t) \otimes U_B(t)) X (U_A(t) \otimes U_B(t))^\dagger$.

[Tomás Correia](https://orcid.org/0009-0002-4052-0142) · [Zenodo paper, DOI 10.5281/zenodo.25025785](https://doi.org/10.5281/zenodo.25025785) · [Original Lean 4.33.1 development](https://github.com/Toolbloxindex/solved-problems/tree/1f43f2f56d7e04782698f1c5e02177b4b6489d57/research/drumond-terra-cunha-finite-time-disentanglement/verify/lean4) · [MIT license](LICENSE)

## Statements

| Theorem in [Solution.lean](Solution.lean) | Certified statement |
| --- | --- |
| `drumond_universality_of_ftd` | For all $d_A, d_B \ge 2$ and every continuous CPTP path $\Lambda_t$ with $\Lambda_0 = \operatorname{id}$, local unitarity, entanglement preservation, absence of mixed-state finite-time disentanglement, and avoidance of $\operatorname{int}(\mathrm{Sep})$ are pairwise equivalent. |
| `drumond_dim_one_separable` | When $d_A = 1$ or $d_B = 1$, every density operator is separable. |
| `drumond_white_noise_boundary` | Lemma 2: for $d_A, d_B \ge 2$, $(I + 2\omega)/(D + 2)$ is separable for every density operator $\omega$, and lies on $\partial\mathrm{Sep}$ iff $\omega \in M_2$. |
| `drumond_gksl_characterization` | Corollary 4: a time-homogeneous GKSL semigroup avoids finite-time disentanglement iff all jump operators are scalar multiples of the identity and $H = H_A \otimes I + I \otimes H_B$. |
| `drumond_prop5_and_nonvacuity` | Proposition 5 Weyl-Bell witness-state trace identity for every $d \ge 2$, plus explicit $2 \times 2$ local-unitary and depolarizing non-vacuity witnesses. |

The proof in [DrumondTerraCunha](DrumondTerraCunha.lean) combines bipartite operator geometry, Caratheodory compactness, and Schmidt decomposition ([Basic.lean](DrumondTerraCunha/Basic.lean)), the finite 6-Pauli 2-design white-noise boundary characterization ([Lemma2.lean](DrumondTerraCunha/Lemma2.lean)), Choi-Kraus representations and superoperator topology ([Channel.lean](DrumondTerraCunha/Channel.lean)), Weyl twirling and local unitary rigidity near the identity ([Lemma3.lean](DrumondTerraCunha/Lemma3.lean)), and the connected-path globalization, GKSL semigroup characterization, and Proposition 5 trace identity ([MainTheorem.lean](DrumondTerraCunha/MainTheorem.lean)).

## Local verification

The project pins Lean 4.37.0-rc1 and [Mathlib at `31ce06e`](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8). With dependencies available, run:

```bash
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=2 lake build Challenge Solution
lake comparator --config=comparator-drumond-finite-time-disentanglement.json --inadvisably-no-sandbox
```

[Challenge.lean](Challenge.lean) imports only Mathlib and specifies the literal bipartite quantum channels and separability predicates. [Solution.lean](Solution.lean) proves all five theorems via `DrumondTerraCunha` and prints their axiom dependencies, strictly within `propext`, `Classical.choice`, and `Quot.sound`.
