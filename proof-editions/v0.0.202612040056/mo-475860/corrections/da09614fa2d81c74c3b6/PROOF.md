# Moving-sum exit formulas, a counterexample to determination by mean and variance, and failure of the scaled process to be a martingale

For real i.i.d. observations, the common law gives exact unconditional exit probabilities and bounds on the mean, which is finite exactly when a single window can fail. At every positive window length, the same two laws with equal means and variances give almost-sure infinite exit time under one law and almost-sure finite exit time with finite mean under the other, in a common interval. With independent square-integrable real observations, positive variance of the first observation, and window length greater than one, the specified scaled process fails to be a martingale in the window-sum filtration for every centering parameter. Supporting results for the MathOverflow problem credited in the catalogue to user3141592. The formulas average over the initial history, the examples have different initial-sum distributions, and the martingale conclusion uses the centering term in Lean. Upstream repository commit 7f5e0bbdd1037c502ba75c1568f45719830447b6, statement credited to @strickvl. Scope: Auxiliary. Importance tier: D. Precedence: Independent.

D cap for the unresolved writer FLAG.

Corrected 2026-12-04. The proof gives exit formulas averaged under a product initial law. It does not state the exit probability conditional on the observed initial register.

[Source problem](https://mathoverflow.net/questions/475860) · [Archived proof and verification files](https://github.com/Toolbloxindex/solved-problems/tree/v0.0.202612040056/results/mo-475860)
