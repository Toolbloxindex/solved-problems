# Hardin’s tableaux at square-root height

## In brief

R. H. Hardin counted rectangular fillings that increase to the right, down and along both downward diagonals. Comparing these with ordinary tableaux gives a proportion with a known leading exponential term. This proof determines the factor left after that term is removed when the height is at most a constant times the square root of the width. For example, at height $r=\lfloor\sqrt n\rfloor$, the residual factor tends to $e^{-1/32}$, about $0.9692$. The proof cuts the tableau at a random rank and calculates how the fluctuations of the cut shape change the count. The multiplicative asymptotic at faster-growing heights remains open here. [Hardin’s array](https://oeis.org/A181196/internal)

## What this settles

For Hardin’s four-direction tableaux of positive integer height $r$ and width $n$, the ratio to ordinary tableaux multiplied by $4^{\binom r2}\exp(-(r^3-r)/(4n))$ tends to $e^{-c^4/32}$ whenever $n\to\infty$ and $r/\sqrt n\to c\in[0,\infty)$, with multiplicative asymptotics at faster-growing heights and the source’s fixed-width recurrence questions outside this result.

## Why it matters

Substantial advance

The proof identifies the multiplicative factor that the earlier logarithmic asymptotic leaves undetermined at square-root height.

## Prior work

The preceding work gives the leading logarithm at every growing sublinear height. Sun and Vera López and collaborators developed the earlier shifted-tableau enumeration and rank decomposition. Chan gives asymptotics for fixed periodic patterns. Dal Zovo’s independent preprint counts the same solid strips with open exclusion-process walks. The Krawtchouk law for an ordinary binomialized rectangle and the general recurrence-matrix fluctuation theorem supply prior ensemble results. [Earlier published edition](https://github.com/Toolbloxindex/solved-problems/tree/ba0e18361457fc26ec034db64c70dc8655a96577/results/a181196-growing-height) · [Sun](https://arxiv.org/abs/1506.07256) · [Vera López and collaborators](https://doi.org/10.1016/j.laa.2017.05.027) · [Chan](https://arxiv.org/abs/1803.05594) · [Dal Zovo](https://arxiv.org/html/2605.29520v1) · [Ordinary ensemble](https://arxiv.org/abs/2111.12426) · [Breuer and Duits](https://arxiv.org/abs/1309.6224)

## Proof and reproduction

The written proof also bounds the absolute logarithmic error by a constant times $r^4/n^2$ uniformly for sufficiently small $r/n$. Run `python3 -I critical_checks.py` in this edition’s directory using Python 3.9 or later. It checks both parities against direct subset and cell-poset counts and prints rounded logarithms of exact rational strict-cut contributions along three square-root scales, followed by `PASS`. The proof and the finite checks were developed with AI assistance. [Written proof](PROOF.md) · [Finite checks](critical_checks.py) · [Replay](independent-replay.txt)
