# How often do rectangular tableaux increase along both diagonals?

## In brief

A standard rectangular tableau increases across every row and down every column. Hardin counted how many such tableaux also increase along both downward diagonals. For an $r$ by $n$ rectangle, the proof splits a tableau at a random rank and counts the two pieces with hook formulas. At width $n=r^3$, the fraction passing the diagonal test, multiplied by $4^{\binom r2}$, tends to $e^{1/4}$. The same method gives a logarithmic estimate for a wider range of heights and proves the conjectured leading constant for five rows.

## What this settles

For Hardin's rectangles with $r\ge2$ rows and width $n\to\infty$, the fraction multiplied by $4^{\binom r2}$ tends to $e^{\lambda/4}$ whenever $r^3/n\to\lambda<\infty$, and its logarithm is asymptotic to $r^3/(4n)$ when $r\to\infty$ and $r^2\log n=o(n)$, with a lower bound in the remaining sublinear range.

## Why it matters

Substantial advance

Earlier counts and growth estimates for fixed strip patterns leave the behavior of growing rectangles open, and the proof shows how the chance of satisfying both diagonal rules changes at the cubic width scale.

## Source and proof

R. H. Hardin's 2010 array specifies the fillings and tabulates their counts. The fixed-height limit gives the leading term that Václav Kotešovec conjectured in 2023 for the five-row counts. The four- and five-row recurrence conjectures have separate proofs. [OEIS A181196](https://oeis.org/A181196) · [Five-row asymptotic conjecture](https://oeis.org/A181199/internal) · [Four-row recurrence proof](https://www.tomdco.com/proofs/v1.68.0/a181198-order-two) · [Five-row recurrence proof](https://www.tomdco.com/proofs/v1.70.0/a181199-two-winding-reduction)

Read the [written proof](PROOF.md) and run the [independent spot checks](independent_checks.py) with `python3 -I independent_checks.py`. The research and its separate mathematical review used AI assistance.
