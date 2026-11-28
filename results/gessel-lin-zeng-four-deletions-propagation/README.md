# Directional bounds for four-deletion propagation

## In brief

Gessel, Lin and Zeng asked whether the polynomials that count Jacobi–Stirling words by descents always have real zeros when summed over every way to remove a fixed number of barred letters. For four removals, Ma and Wang identified an interlacing test. Each gap between consecutive zeros of an undeleted polynomial must contain a zero of a particular polynomial formed from the four-removal sum. [Original conjecture](https://arxiv.org/html/1201.0622v2#S5) · [Ma–Wang Remark 1](https://arxiv.org/html/2610.03111v1#S4)

Near one end of the zero range, the proof separates the terms of a positive sum into a central window and two tails. Lower and upper estimates for successive terms show that both tails contribute little. Extending this estimate lets the proof use a polynomial of degree 6,144 in the adjoining range.

For every rank \(n\ge2^{130{,}000}\), strict interlacing at rank \(n-1\) implies strict interlacing at rank \(n\). The comparison at the predecessor of this threshold remains open.

## What this settles

For Ma–Wang’s equal-weight four-deletion comparison, strict interlacing at rank \(n-1\) implies strict interlacing at every integer rank \(n\ge2^{130{,}000}\), with the comparison at the threshold’s predecessor still open.

## Why it matters

Substantial advance

The directional estimates lower the base-two logarithm of the last tagged propagation threshold from 1,300,000 to 130,000.

## Prior work and verification

Ma and Wang prove the lower-deletion comparisons and state the exact four-deletion comparison used here. The initial propagation theorem at \(n\ge2^{2^{23}}\) supplies the residue and reflection estimates. The refinements to \(n\ge2^{1{,}300{,}000}\) and \(n\ge2^{345{,}000}\) widen the exterior ranges. The latter was independently reviewed with a separate correction to its coarse label count. The present proof moves that join to \(2^{-19}\). Replay the exact interval and rational certificate with <code>python3 -IB verify.py</code>. [Ma–Wang](https://arxiv.org/abs/2610.03111) · [Initial conditional theorem](https://github.com/Toolbloxindex/solved-problems/tree/v1.22.0/results/gessel-lin-zeng-four-deletions-propagation) · [Tagged refinement](https://github.com/Toolbloxindex/solved-problems/tree/v1.23.0/results/gessel-lin-zeng-four-deletions-propagation)
