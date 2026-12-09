# A sharp maximum of three positive steady states and equivalence of multistationarity and bistability in fully open sequestration networks of odd order at least three and integer production factor at least two

Fully open odd-order sequestration networks with production factor at least two have at most three positive steady states, and the bound is sharp.

## Result

Fix an odd number of species at least three and an integer production factor at least two. For every choice of strictly positive mass-action rate constants, the fully open sequestration network has at most three distinct positive steady states. Whenever three occur, all are nondegenerate. In order of increasing first concentration, the first and third are locally exponentially stable and the second is unstable. Positive rates attaining the maximum exist for each order and production factor in this range.

## Source and scope

The result settles both clauses of Tang and Wang's journal Conjecture 1. Tang and Wang proved attainment in Theorem 4.4 and established bistability capacity in Theorems 4.5–4.6 and Section 5.2. The uniform upper bound and the stability pattern whenever three states occur follow from the proof here. Multistationarity and bistability are equivalent in the sense of Definitions 4.2 and 4.3. The first edition, published on 9 December 2026 as *The sharp maximum of three positive steady states in fully open five-species sequestration networks*, contributes three results retained in this edition. [Tang and Wang, Conjecture 1](https://wangjie212.github.io/jiewang/research/seqnetworks.pdf#page=9), [first version](https://doi.org/10.5281/zenodo.25002955).

## Proof

The first concentration parametrizes the solutions of all but the last steady-state equation on one positive interval. The last equation equates the terminal loss to an affine function. A third-order expansion at any point in the interval gives an induction along the chain. At any zero of the second derivative of the terminal loss, the third derivative is positive. Thus the loss has at most one inflection and intersects the affine function at most three times. If three intersections occur, each is simple. The signed Jacobian has a positive left eigenvector for its spectral abscissa, whose sign equals the sign of the scalar residual derivative. This gives the two stable outer states and the unstable middle state. [Complete proof](https://www.tomdco.com/research/tang-wang-sequestration-three-steady-states.pdf).

## Verification

The proof is analytic. An exact symbolic replay checks eight polynomial identities, and a separate expansion of the normalized mass-action equations checks 720 rational cases. Analytic proof with independent AI mathematical review and exact arithmetic cross-checks. Human specialist review and Lean formalization are pending.

## References

- Badal Joshi and Anne Shiu. *A survey of methods for deciding whether a reaction network is multistationary*. 2015. [Journal article](https://doi.org/10.1051/mmnp/201510504).
- Xiaoxian Tang and Jie Wang. *Bistability of sequestration networks*. 2021. [Journal article](https://doi.org/10.3934/dcdsb.2020165).

## Credits and license

Xiaoxian Tang and Jie Wang posed the conjecture and proved attainment. OpenAI Codex (GPT-6, 9 December 2026) derived the proof, wrote and ran the exact checks, reviewed the literature and prepared the exposition. An independent OpenAI Codex session checked the proof and wrote a separate exact replay. Gemini 4 Neon independently audited the argument and checked the induction identities. OpenAI Codex prepared the final paper and website summary. The author takes responsibility for the content as published. Text and PDF CC BY 4.0. Code Apache-2.0.
