# Independent review of the moving far-end denominator

## Exact claim

For the reduced equal-weight Ma–Wang polynomials, let
$`H_n=D_{3n-3}A_{n-1,0}`$, where
$`D_L f=(1+Lx)f+x(1-x)f'`$. Compactify $`H_n`$ and $`A_{n,0}`$
by their own degrees at $`x=-t/(1-t)`$.
At a root $`t`$ of compact $`A_{n,0}`$, put $`u=1-t`$ and
$`D_t=3n-1+\sum_s s(1-s)/(t-s)^2`$, using all compact roots
$`s`$ of $`H_n`$. The reviewed claim is $`uD_t/n^2\to1`$
along every sequence with $`u\to0`$ and $`n\sqrt u\to\infty`$.
[Ma–Wang, Remark 1](https://arxiv.org/html/2610.03111v1#S4)

## Closest prior work

The prior endpoint proof treats growing windows of the
four-deletion comparison. Durán, Pérez and Varona prove
neighboring GKP interlacing and study extreme zeros of
related recurrences. The 29 November source and repository
check found no match for this moving insertion derivative.
[Endpoint result](https://github.com/Toolbloxindex/solved-problems/tree/v1.20.0/results/gessel-lin-zeng-four-deletions-endpoints) ·
[GKP preprint](https://arxiv.org/abs/2607.06578) ·
[Davis research comparison](https://github.com/1337isnot1337/solved-conjectures/compare/520984d6c9c5ac5cfd8f839075c5d254ccfd8617...12d53c8fc329b3f4df8a6f9e97ef03336f14c24a)

## Weakest step

The derivative contour must stay on the same inverse branch
as the positive real center when its imaginary displacement
grows. The independent AI review reconstructed the exterior
inverse and its overlap with the right-half-plane branch.
The rotated line supplies a fixed radial margin and integrable
decay. The horizontal cuts give the relative fractional-power
remainder on the smaller scale $`X/d`$. Rouché on phase disks
gives one real comparator zero per grid cell.

## Independent check

The review reconstructed comparator alternation and the
positive-series tail bound. The Cauchy quotient and finite
reciprocal calculations were checked separately. In compact
coordinates, division of $`t(1-t)`$ by $`t-s`$ gives
$`1-t-s+s(1-s)/(t-s)`$. Thus the negative derivative of the
consecutive quotient has constant $`d+\kappa=3n-1`$.
At rank two the compact polynomials are $`1-7t+8t^2`$
and $`1-17t+52t^2-40t^3`$. At $`t=1/2`$ the negative
quotient derivative is $`12`$, with constant $`5`$ and
root-dependent part $`7`$. The proof corrects the constant
to $`3n-1`$, and the exact re-review confirmed that single
change and the unchanged README.

## Verdict

Passed as a written proof with independent AI mathematical
review. The finite replay supports the normalization. The
asymptotic conclusion follows from the contour, phase count
and signed reciprocal sum. The four-deletion sign comparison
remains open.
