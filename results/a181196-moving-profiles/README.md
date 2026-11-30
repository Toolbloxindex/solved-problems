# How Hardin’s tableaux grow at deterministic ranks

## In brief

Hardin’s array counts fillings of a rectangle with $r$ rows and $n$ columns by consecutive integers that increase along rows, columns and both downward diagonals. In a random filling, reveal the entries in order and record how much of each row has appeared. How are these row lengths distributed as the number of rows and columns grows?

When the row lengths at a cut are distinct, the same cut splits the count into two shifted hook formulas. A binomially chosen cut cancels the rank factorials in their product. At a fixed positive aspect ratio this leads to a family of equilibrium measures for the central ranks. In a growing thin rectangle, the row lengths at any deterministic interior fraction of the labels follow a semicircle after centering and rescaling. For example, at one quarter of the labels their center is one quarter of the width and their scale is $\sqrt{3nr}/2$.

## What this settles

For the four-direction tableaux counted by OEIS A181196, this proves uniform convergence of the empirical row-length profiles over rank fractions $`[9/20,11/20]`$ when $`r/n\to\rho\in(0,1/8]`$, and the semicircle law at every sequence of deterministic interior rank fractions bounded away from zero and one when $r\to\infty$ and $r=o(n)$, leaving the profile at larger positive aspect ratios or beyond the stated central interval open here.

## Why it matters

Substantial advance

The earlier half-rank analysis describes a single stage of growth, and these limits show how the rows evolve across central ranks and how their spread scales in every growing thin rectangle.

## Source and prior work

Vera López and collaborators established the finite reflected decomposition for Hardin’s strips. Sun and Chan studied recurrences for the counts, and Dal Zovo identified the finite open-exclusion walk model. The closest classical limit results treat ordinary rectangles, straight shifted shapes or shifted staircases. The Gaussian logarithmic equilibrium theorem supplies the semicircle once the shifted-strip weights have been controlled. [Hardin’s array](https://oeis.org/A181196) · [Reflected cuts](https://doi.org/10.1016/j.laa.2017.05.027) · [Sun](https://arxiv.org/abs/1506.07256) · [Chan](https://arxiv.org/abs/1803.05594) · [Dal Zovo](https://arxiv.org/abs/2605.29520) · [Pittel–Romik](https://arxiv.org/abs/math/0405190) · [Matsumoto–Śniady](https://arxiv.org/abs/1906.07937) · [Linusson–Potka–Sulzgruber](https://doi.org/10.5802/alco.133)

## Proof and replay

The written argument gives both convergence theorems, the exact limiting distance between central profiles and the entropy formula for a prescribed mean. An exact standard-library Python program checks the finite cut formulas against the original cell order. Run `python3 profile_checks.py` from this directory and compare the output with the recorded replay. AI research assistance was used in the derivations and their review. [Full proof](PROOF.md) · [Program](profile_checks.py) · [Replay](profile-replay.txt)
