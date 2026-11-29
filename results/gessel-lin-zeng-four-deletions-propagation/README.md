# A cubic moment estimate for four-deletion propagation

## In brief

Gessel, Lin and Zeng asked whether the polynomials that count Jacobi–Stirling words by descents always have real zeros when summed over every way to remove a fixed number of barred letters. For four removals, Ma and Wang identified an interlacing test. Each gap between consecutive zeros of an undeleted polynomial must contain a zero of a particular polynomial formed from the four-removal sum. [Original conjecture](https://arxiv.org/html/1201.0622v2#S5) · [Ma–Wang Remark 1](https://arxiv.org/html/2610.03111v1#S4)

The proof follows a positive finite measure obtained from the preceding interlacing comparison. A cubic bound on the moment error makes it possible to compare this measure with its limit at much smaller ranks. The proof also shows that the limiting measure is positive throughout its support, so a lower bound from two short intervals around a test point suffices for the middle range.

For every rank $`n\ge2^{4600}`$, strict interlacing at rank $`n-1`$ implies strict interlacing at rank $`n`$. The comparison at the predecessor of this threshold remains open.

## What this settles

For Ma–Wang’s equal-weight four-deletion comparison, strict interlacing at rank $`n-1`$ implies strict interlacing at every integer rank $`n\ge2^{4600}`$, with the comparison at the threshold’s predecessor still open.

## Why it matters

Substantial advance

The cubic estimate and positive limiting measure lower the base-two logarithm of the reviewed propagation threshold from 130,000 to 4,600.

## Prior work and verification

Ma and Wang prove the lower-deletion comparisons and state the four-deletion comparison used here. The initial conditional proof supplies the residue laws and reflected identities, and the later directional refinement supplies the inner exterior comparison. The new argument bounds the profile moment errors and lowers the compact polynomial degree to 2,278. Replay the interval and rational checks with <code>python3 -IB verify.py</code>. [Ma–Wang](https://arxiv.org/abs/2610.03111) · [Pinned initial proof](https://github.com/Toolbloxindex/solved-problems/blob/v1.22.0/results/gessel-lin-zeng-four-deletions-propagation/PROOF.md) · [Tagged directional refinement](https://github.com/Toolbloxindex/solved-problems/tree/v1.25.0/results/gessel-lin-zeng-four-deletions-propagation)
