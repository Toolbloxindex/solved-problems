# Log-concavity in the first columns and second diagonal of the type B q-Stirling arrays

Strict adjacent log-concavity in second-kind column one has threshold rank six for ranks at least two. The first-kind rising-side midpoint inequality holds in column one, and both families satisfy the parity inequality on the second diagonal. At rank five the only interior equality in second-kind column one is at degree one. The all-column conjecture remains open.

## First-kind lower parity and peak

Write c(r) = r(r−1)/2. At rank r+1, the product of the column-one coefficients at degrees d−2 and d+2 is at most the square of the coefficient at d whenever d ≤ c(r) or d+1 < c(r+1). The coefficients are weakly increasing up to some degree p in the closed interval [c(r), c(r+1)] and weakly decreasing thereafter.

## Support in both arrays

For rank n and column 0 ≤ k ≤ n, the first-kind degree bound is n(n−1)−k(k−1), and the second-kind bound is 2k(n−k). For each array the integer coefficient at degree d is positive exactly when d lies between zero and the corresponding bound, inclusive. It vanishes exactly outside that interval.

Tomás Correia directed the AI-assisted development with Codex. The two tagged releases contain the proofs, examples, and original statements.

- https://github.com/Toolbloxindex/solved-problems/tree/v1.0.0/results/first-column
- https://github.com/Toolbloxindex/solved-problems/tree/v1.3.0/results/sagan-swanson-column-one

Build with `lake build`. Challenge.lean states the seven results with their defining recurrences. Solution.lean identifies those recurrences with the published coefficients and applies the proofs from the two releases. Run `lake comparator` with the pinned toolchain and comparator.json.
