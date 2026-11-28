# An explicit propagation threshold for four Jacobi–Stirling deletions

## In brief

Gessel, Lin and Zeng ask whether counting descents after deleting barred labels gives a polynomial with only real zeros. For four deletions, Ma and Wang reduce this to fitting one root between each consecutive pair of roots of an undeleted polynomial. At large ranks, the previous comparison supplies a positive distribution on an intermediate set of roots. For example, a polynomial concentrated around a gap bounds the contribution of nearby roots and gives the required sign there. We prove that above an explicit threshold a successful comparison at one rank forces the next. A comparison just below the threshold has yet to be established.

## What this settles

For Ma–Wang’s equal-weight four-deletion comparison, strict interlacing at rank \(n-1\) implies strict interlacing at rank \(n\) for every integer \(n\ge 2^{2^{23}}\), with the comparison at the threshold’s predecessor still open.

## Why it matters

Substantial advance

The earlier endpoint theorem located roots in growing collections of gaps near the two ends, and this result gives a single conditional step that covers every gap at each rank above an explicit threshold.


## Source and replay

The threshold is conditional on the exact equal-weight interlacing at the preceding rank. The proof applies to the reduced descent polynomials of Ma–Wang and keeps the degree-one difference in the comparison. The original Gessel–Lin–Zeng polynomials include the terminal descent. Ma–Wang establish the arbitrary nonnegative-weight guarantee for three deletions. The earlier growing-gap result treats the two ends of the equal-weight comparison. [Ma–Wang Remark 1](https://arxiv.org/html/2610.03111v1#S4) · [Gessel–Lin–Zeng Conjecture 15](https://arxiv.org/html/1201.0622v2#S5) · [Growing-gap proof](https://github.com/Toolbloxindex/solved-problems/tree/v1.20.0/results/gessel-lin-zeng-four-deletions-endpoints)

Run `python3 -IB verify.py` to check the exact density, source coefficient specializations, and numerical bounds used in the analytic argument. The independent review describes the additional checks and the precise scope of the result.
