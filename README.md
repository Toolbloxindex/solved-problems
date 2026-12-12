# The sharp negative Jacobi-Stirling cutoff and the double zero at parameter minus one

Lin and Zeng (arXiv:1309.4237) established real-rootedness of the diagonal generating-series numerators for Jacobi-Stirling numbers on the parameter interval `[-1, 1]`. This formalization extends the negative range below `-1` to the exact threshold where real-rootedness fails and characterizes the boundary behavior at `u = -1`.

## Mathematical summary

- **Rank indexing:** The natural-number parameter `m : N` indexes rank `m + 1` (so `m = 0` is rank 1 and `m = 1` is rank 2). The formal power series `diagonalSeries u m` has coefficients `diagonal u (m + 1) n`, and its polynomial numerator is `sourceNumerator u m = X * inverse (2*m + 1) (projective u m)`, which satisfies `(sourceNumerator u m : R[[X]]) = (1 - X)^(3*(m + 1) + 1) * diagonalSeries u m`.
- **Sharp rank-two cutoff (`JacobiNegativeGap.sharp_negative_source_series`):** For negative parameters `u < 0`, all rank `m + 1` diagonal numerators split over `R` if and only if `l <= u`, where `l in (-1.21, -1.20)` is the unique negative root of the rank-two cubic discriminant `disc l = 0` (`disc u = cubicDisc (2*(2-u)*(1-u)) (21 - 6*u - 3*u^2) (14 + 10*u) ((1+u)^2)`). The rank-two (`m = 1`) numerator governs the entire negative flank: below `l`, rank-two real-rootedness already fails.
- **Double zero at `u = -1` (`JacobiNegativeGap.sourceNumerator_at_negOne`):** At the left endpoint `u = -1` of Lin and Zeng's interval, the rank `m + 1` diagonal generating-series numerator `sourceNumerator (-1) m` factors as `X^2 * p` with `p` real-rooted (`p.Splits`) and `0 < p.eval 0`, showing that the zero at the origin has exact multiplicity two for every rank `m + 1`.

[Mathematical source (Lin & Zeng, arXiv:1309.4237)](https://arxiv.org/abs/1309.4237) · [Pinned Lean edition](https://github.com/Toolbloxindex/solved-problems/tree/1a10e3cc3c6dea053c82e5206508a678d2b901a0/results/jacobi-stirling-negative-interval)

The comparator checks `JacobiNegativeGap.sharp_negative_source_series` and `JacobiNegativeGap.sourceNumerator_at_negOne`. AI assistance was used. Run `lake build`.
