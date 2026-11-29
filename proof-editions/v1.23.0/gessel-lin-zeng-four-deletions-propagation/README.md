# A wider exterior guard for the four-deletion comparison

## In brief

Gessel, Lin and Zeng asked whether the polynomials that count Jacobi–Stirling words by descents always have real zeros when summed over every way to remove a fixed number of barred letters. Ma and Wang reduced the case of four removals to an interlacing test. In that test, each gap between consecutive zeros of an undeleted polynomial must contain a zero of a particular polynomial formed from the four-removal sum. [Original conjecture](https://arxiv.org/html/1201.0622v2#S5) · [Ma–Wang Remark 1](https://arxiv.org/html/2610.03111v1#S4)

A quartic polynomial gives a lower bound on the sign test near one end of the zero range. Exact rational enclosures show that this bound stays positive on the enlarged interval. The central part then uses a test polynomial of degree 6,798, down from 399,998 in the previous proof. A direct expansion further reduces the degree needed for the remaining exterior interval.

For every rank $`n\ge 2^{1{,}300{,}000}`$, strict interlacing at rank $`n-1`$ now implies strict interlacing at rank $`n`$. Establishing the comparison at the predecessor of that threshold remains an open step toward four-deletion real-rootedness at all ranks.

## What this settles

For Ma–Wang’s equal-weight four-deletion comparison, strict interlacing at rank $`n-1`$ implies strict interlacing at every integer rank $`n\ge 2^{1{,}300{,}000}`$, with the comparison at the threshold’s predecessor still open.

## Why it matters

Substantial advance

The new bounds cut the base-two logarithm of the previously proved propagation threshold by more than a factor of six.

## Prior work and verification

Ma and Wang prove the lower-deletion comparisons and state the exact four-deletion comparison used here. The prior conditional theorem covers ranks $`n\ge2^{2^{23}}`$ and proves the residue-moment estimates used in this proof. The new argument extends the exterior test and lowers the approximation degrees. The rational certificate runs with <code>python3 -IB verify.py</code>. [Ma–Wang](https://arxiv.org/abs/2610.03111) · [Earlier propagation theorem](https://github.com/Toolbloxindex/solved-problems/tree/v1.22.0/results/gessel-lin-zeng-four-deletions-propagation)
