# The minimally bistable ERK network has at most three positive steady states per compatibility class

The minimally bistable ERK model can have at most three positive steady states with the same conserved totals, and three occur.

## Result

The maximum number of positive steady states in one stoichiometric compatibility class is three for the minimally bistable ERK model. For the full network with kinase rebinding removed, the maxima are three positive steady states and two exponentially stable positive steady states. For the full network with both rebinding reactions present, the upper bound on the number of positive steady states is five.

## Source and scope

Carsten Conradi, Nida Obatake, Anne Shiu and Xiaoxian Tang posed the minimally bistable problem as Conjecture 6.2. The bounds also settle the case with kinase rebinding removed in Conjecture 5.10 of Nida Obatake, Anne Shiu, Xiaoxian Tang and Angélica Torres. The exact maxima for the full model with both rebinding reactions present remain open. [Conjecture 6.2](https://arxiv.org/pdf/1910.14452v2#page=19), [Conjecture 5.10](https://arxiv.org/pdf/1903.02617v1#page=26).

## Proof

Write $r$ for the ratio of free kinase to free phosphatase. At a positive steady state, the two enzyme balances reconstruct the free substrate and enzyme concentrations from $r$, except possibly when $r$ equals the ratio of the two conserved enzyme totals. Substitution into the substrate balance gives a quintic for the minimally bistable network, or a septic for the full network.

The polynomial has positive constant and leading coefficients, so it has an even number of positive roots counted with multiplicity. When the two linear balances have nonzero determinant at the ratio of the totals, the polynomial is negative there. The interval up to the nearest zero of the reconstruction numerator on one side, or to the end of the positive axis on that side, has positive polynomial value at its far end. The intermediate value theorem gives a positive root there, and reconstruction would require negative free substrate. Removing that root gives the bounds three and five.

At the exceptional ratio the polynomial has a double factor. After its removal the same parity count applies to all other ratios, and strict increase of the substrate balance allows exactly one positive state over the exceptional ratio. Three disjoint rational intervals certify attainment in the minimally bistable network. The paper gives the reconstructed concentrations, the explicit sign certificate and the degree argument for the stability assertion.

## Verification

Written proof with independent AI review and exact rational replay. Human specialist review and Lean kernel verification are pending.

## References

- Conradi, Obatake, Shiu and Tang, *Dynamics of ERK regulation in the processive limit*, Proposition 3.1 and Conjecture 6.2. [Journal article](https://doi.org/10.1007/s00285-021-01574-6).
- Obatake, Shiu, Tang and Torres, *Oscillations and bistability in a model of ERK regulation*, Proposition 3.1, Theorem 4.6 and Conjecture 5.10. [Journal article](https://doi.org/10.1007/s00285-019-01402-y).

## Credits and license

The conjectures and effective steady-state equations are due to the authors above. OpenAI Codex (GPT-6, 9 December 2026) derived the proof, wrote the rational arithmetic replay and drafted the manuscript. Gemini 4 Neon independently reviewed the proof and ran separate exact checks. OpenAI Codex (GPT-6) prepared the paper and website edition. The author takes responsibility for the content as published. Text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
