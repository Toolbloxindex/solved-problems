# The sharp negative Jacobi-Stirling cutoff and the double zero at parameter minus one

Lin and Zeng (arXiv:1309.4237) established real-rootedness of the diagonal generating-series numerators for Jacobi-Stirling numbers on the parameter interval `[-1, 1]`. This formalization extends the negative range below `-1` to the sharp all-ranks real-rootedness cutoff and characterizes the boundary behavior at `u = -1`.

## Mathematical summary

- **Rank indexing:** The natural-number parameter `m : N` indexes rank `m + 1` (so `m = 0` is rank 1 and `m = 1` is rank 2). The formal power series `diagonalSeries u m` has coefficients `diagonal u (m + 1) n`, and its polynomial numerator is `sourceNumerator u m = X * inverse (2*m + 1) (projective u m)`, which satisfies `(sourceNumerator u m : R[[X]]) = (1 - X)^(3*(m + 1) + 1) * diagonalSeries u m`.
- **Sharp all-ranks negative cutoff (`JacobiNegativeGap.sharp_negative_source_series`):** There exists `l in (-1.21, -1.20)` with `disc l = 0` (`disc u = cubicDisc (2*(2-u)*(1-u)) (21 - 6*u - 3*u^2) (14 + 10*u) ((1+u)^2)`) such that, for every negative parameter `u < 0`, all rank `m + 1` (`m >= 0`) diagonal numerators split over `R` if and only if `l <= u`. In particular, for every parameter `u < l`, at least one rank has a diagonal numerator that fails to be real-rooted. (Internally, outside the compared statements, `Solution.lean` establishes the threshold via the non-compared helper declarations `JacobiRankTwo.disc_interval`, `JacobiRankTwoSource.splits_iff_factors`, `JacobiRankTwo.factors_iff_disc`, and `JacobiNegativeGap.literal_negative_flank_iff_rank_two`, which tie `0 <= disc u` to splitting at rank two `m = 1` and propagate splitting across all ranks for `u < -1`.)
- **Double zero at `u = -1` (`JacobiNegativeGap.sourceNumerator_at_negOne`):** At the left endpoint `u = -1` of Lin and Zeng's interval, the rank `m + 1` diagonal generating-series numerator `sourceNumerator (-1) m` factors as `X^2 * p` with `p` real-rooted (`p.Splits`) and `0 < p.eval 0`, showing that the zero at the origin has exact multiplicity two for every rank `m + 1`.

[Mathematical source (Lin & Zeng, arXiv:1309.4237)](https://arxiv.org/abs/1309.4237) · [Pinned Lean edition](https://github.com/Toolbloxindex/solved-problems/tree/1a10e3cc3c6dea053c82e5206508a678d2b901a0/results/jacobi-stirling-negative-interval)

The comparator checks `JacobiNegativeGap.sharp_negative_source_series` and `JacobiNegativeGap.sourceNumerator_at_negOne`. AI assistance was used. Run `lake build`.
