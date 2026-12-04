# Hardin’s tableaux at positive aspect ratio

## In brief

Hardin’s array counts rectangular fillings that increase along rows, columns and both downward diagonals. What happens when the number of rows grows in proportion to the width? For example, in rectangles eight times as wide as they are tall, the logarithm of the count relative to ordinary tableaux has a definite limit after the prescribed normalization, and the row lengths exposed halfway through a random filling have a predictable distribution.

The proof divides a tableau at a half-rank. When the row lengths there are distinct, two shifted hook formulas give the cut’s exact weight. Those weights lead to a variational problem with a density cap, and deleting an empty or full edge row bounds the contribution from repeated lengths. A polynomial change of variables around the semicircle gives the quartic coefficient $-1/32$ as the limiting aspect tends to zero.

## What this settles

For Hardin’s four-direction tableaux with $n\to\infty$ and $r/n\to\rho\in(0,1/8]$, this proves the normalized logarithmic count limit, identifies the unique limiting empirical row-length measure at either the binomial or deterministic half-rank, and gives quartic coefficient $-1/32$ after the positive-aspect limit, with larger aspect ratios and the general exact count outside the result.

## Why it matters

Substantial advance

The preceding square-root result describes narrower growing rectangles, while this theorem determines the leading count and the typical halfway profile for a fixed positive range of proportions.

## Source and prior work

Hardin published the array in 2010. Sun and Vera López and collaborators established shifted-strip formulas, and the latter authors gave the reflected decomposition used for the cut. Chan treats fixed periodic patterns, and Dal Zovo gives an open-exclusion enumeration of the same finite strips. The preceding edition proves a multiplicative correction at square-root height and a uniform logarithmic bound at small aspect ratio. [Hardin](https://oeis.org/A181196/internal) · [Sun](https://arxiv.org/abs/1506.07256) · [Vera López et al.](https://doi.org/10.1016/j.laa.2017.05.027) · [Chan](https://arxiv.org/abs/1803.05594) · [Dal Zovo](https://arxiv.org/html/2605.29520v1) · [Square-root edition](https://www.tomdco.com/research/v1.75.0/a181196-growing-height)

Related limit theorems treat ordinary skew shapes, shifted staircase shapes and shifted straight shapes attached to strict partitions. The full equal-row strip here has extending right endpoints in its shifted coordinates. [Morales, Pak and Tassy](https://www.math.ucla.edu/~pak/papers/exdi.pdf) · [Linusson, Potka and Sulzgruber](https://arxiv.org/abs/1804.01795) · [Matsumoto and Śniady](https://doi.org/10.1007/s00029-020-0535-2)

## Proof and reproduction

The argument is a written proof prepared with AI assistance. It includes the strict-cut weight, a relative error estimate for all remaining cuts, the capped continuum variational problem, and the asymptotic transport calculation. The companion program uses only the Python standard library. Run `python3 independent_checks.py` to reproduce the finite arithmetic and cell-poset comparisons. [Proof](PROOF.md) · [Companion program](independent_checks.py) · [Replay output](independent-replay.txt)
