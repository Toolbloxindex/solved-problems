# Hardin's rectangular tableaux at sublinear heights

## In brief

R. H. Hardin counted rectangular fillings that increase along rows, columns and both downward diagonals. This proof compares their number with the ordinary standard-tableau count, which requires only rows and columns to increase. It gives the leading logarithm of the normalized ratio for every growing height smaller than the width by a factor tending to infinity. For example, at height $r=\lfloor n^{2/3}\rfloor$, the logarithm of the ratio after multiplication by $4^{\binom r2}$ is asymptotic to $n/4$. One step controls clusters near the ends by observing that at most two sites lie at any given positive distance from a fixed site. Heights comparable to the width are outside the estimate. [Source array](https://oeis.org/A181196/internal)

## What this settles

For Hardin's diagonal-increasing $r$ by $n$ tableaux, the normalized logarithmic count $\log(4^{\binom r2}T(r,n)/H(r,n))$ is asymptotic to $r^3/(4n)$ whenever $n\to\infty$, $r\to\infty$ and $r=o(n)$, with heights comparable to the width and exact enumeration outside this result.

## Why it matters

Substantial advance

The estimate extends the earlier two-sided bound from heights below the square-root scale to every growing sublinear height.

## Prior work

The preceding edition proves the cubic limit, the logarithmic equivalent under $r^2\log n=o(n)$ and the sublinear lower bound. It also establishes Kotešovec's fixed-five-row asymptotic. The shifted-tableau decomposition is due to Vera López and collaborators, and the binomial cut of an ordinary rectangle is the classical Krawtchouk ensemble. Chan gives asymptotics for fixed periodic patterns, and Dal Zovo's independent preprint counts the solid strips by open exclusion-process walks. [Preceding edition](https://github.com/Toolbloxindex/solved-problems/tree/v1.73.0/results/a181196-growing-height) · [2017 decomposition](https://doi.org/10.1016/j.laa.2017.05.027) · [Ordinary ensemble](https://arxiv.org/abs/2111.12426) · [Chan](https://arxiv.org/abs/1803.05594) · [Dal Zovo](https://arxiv.org/html/2605.29520v1)

## Proof and reproduction

The written proof gives the full stated range. The companion program uses Python 3.9 or later and the standard library. From this edition's directory run `python3 -I independent_checks.py`. It prints the exact endpoint mass and the counts of tests, then `PASS`. The proof and these optional checks were developed with AI assistance. [Proof](PROOF.md) · [Exact finite checks](independent_checks.py)
