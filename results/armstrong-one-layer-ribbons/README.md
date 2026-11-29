# A ribbon extension that preserves prescribed endpoints

## In brief

Drew Armstrong asks whether the Young diagrams in each of certain slices can be partitioned into saturated chains of a fixed length. In the three-column slice, a diagram is determined by its three sorted column heights. Fixing the largest height leaves an inner box of triples whose chains we can try to extend as the box grows. [Armstrong’s Conjecture 10.2](https://link.springer.com/article/10.1007/s00026-026-00819-9)

For example, from a suitable inner partition at parameter 11, shift each triple by one, add a point to each end of every chain, and partition the remaining two faces into new chains of 13 points. Sorting the remaining points by middle coordinate at each rank gives an explicit construction. It preserves the precise rule for where chains begin and end.

The construction works for every step from $6t+5$ to $6t+7$ whenever the smaller partition has the prescribed endpoints. It gives a conditional result for the three-column slice and its reflected slice. Finding prescribed bases and a transition across the other residue-class gap remains open.

## What this settles

For every nonnegative integer $t$, an inner-box partition into $6t+5$-point ribbons with both prescribed endpoint sets extends to a $6t+7$-point partition with both sets prescribed, yielding Armstrong’s sum-three slice and its reflection at $6t+7$ under that hypothesis, while unconditional existence and the $6t+7$ to $6t+11$ step remain open.

## Why it matters

Focused contribution

The construction extends equal-length chains while preserving both endpoint sets, a condition that the earlier decompositions into symmetric chains do not address.

## Proof and review

The derivation in [PROOF.md](PROOF.md) determines the rank counts, shell paths and both endpoint sets. [REVIEW.md](REVIEW.md) gives the source correspondence and an independent mathematical check. AI assisted the proof and separate review.

The existing sum-two partition covers the largest-column face. The closest classical constructions are symmetric chain decompositions of the three-column box, with one center rank and varying lengths. Armstrong proves all cuts for parameters 3 and 4 and reports finding all cuts at parameter 5 computationally. Subsequent germ-positivity checks concern rank counts. [Published sum-two proof](https://github.com/Toolbloxindex/solved-problems/tree/v1.13.0/results/armstrong-odd-two-ribbons) · [Lindström](https://doi.org/10.1016/S0195-6698(80)80022-9) · [Geometric symmetric chains](https://arxiv.org/abs/1703.10954) · [Recent symmetric chain construction](https://doi.org/10.37236/12950) · [Finite germ checks](https://doi.org/10.5281/zenodo.24223951)
