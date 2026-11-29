# Independent written review

Reviewer role: the deep research lane, reviewing the standalone manuscript prepared by the separate short research lane.

## Exact claim

For the equal-weight reduced Jacobi–Stirling word polynomials, whose descents are internal, set $`M=3n-3`$, $`q=D_M A_{n-1,0}`$, $`p=D_MD_{M-1}A_{n,4}`$, and $`A=p(1)/q(1)`$, with $`D_L f=(1+Lx)f+x(1-x)f'`$. At the $`j`$-th greatest compact pole $`s_{n,j}`$, take the residue of $`p(t/(t-1))/[A(t-1)q(t/(t-1))]`$. For $`n\to\infty`$ and all integers $`1\le j\le\sqrt n(\log n)^{1/5}`$, its uniform equivalent is $`64j(H_n-H_j)^3/(27n^2)`$. It exceeds $`5/(4n^2)`$ eventually throughout this window. The source asks a comparison with the full final partner at every $`k=n+2\ge5`$. [Ma–Wang, Remark 1, 2 October 2026](https://arxiv.org/html/2610.03111v1#S4)

## Closest prior work

Ma–Wang's Corollary 2 supplies the earlier three-deletion case. The 28 November endpoint theorem gives a logarithmic far-side interlacing window for the final partner. The current manuscript concerns a normalized residue at an intermediate pole. The reviewer's renewed source and terminology search, together with the dated branch and preprint readbacks, found no matching residue estimate. [Ma–Wang](https://arxiv.org/abs/2610.03111) · [Earlier endpoint proof](https://github.com/Toolbloxindex/solved-problems/tree/v1.20.0/results/gessel-lin-zeng-four-deletions-endpoints)

## Weakest step

At the largest retained cutoff order, the two successive bound ratios have powers $`(\log n)^{-3/5}`$ and $`(\log n)^{-1/10}`$. These follow by inserting $`p_0=O(J/\log n)`$ into $`p_0 J/n`$ and $`\sqrt{p_0}J^{3/2}/n`$, respectively. Summation therefore retains the first-order power saving $`n^{-1/4+o(1)}`$. The head budget has leading constants $`\pi`$ and $`64/10`$, with $`64/10-\pi>3`$. The tail above the cutoff uses $`R/K^2=n^{-1/5+o(1)}`$, and the rising factors above $`n`$ are canceled by the factorial majorant to yield a geometric bound. The common analytic lower amplitude is $`n^{-o(1)}`$; the correction after division is still smaller than $`H_n^{-1}`$. The marked product retains both signs in a single shifted sine, so the quadratic and higher marker terms lose only logarithmic powers after division.

## Independent check

The exact recurrence replay from the pinned files agreed byte for byte at ranks 4, 5 and 8. For the analytical overlap, the signed first moment of $`S-1`$ controls the linear term and its second moment bounds the quadratic term by $`O(j/n)`$. At $`j\le\sqrt n/\log n`$ this is $`O(1/(jH_n^2))`$. At the larger ordinals, the narrow-box gamma error is superpolynomially small outside the box and $`n^{-1/2+o(1)}`$ inside it in the stated units. The compact Jacobian gives $`1/(n^2-z_j)`$ and the fourth-marker cotangent residue gives $`j(H_n-H_j)^3/(6E)`$. Together with the exact normalization $`A=9(n-1)(n-2)(n-3)/128`$, these give $`64/27`$ with positive orientation.

## Verdict

Pass for the written theorem and eventual floor on the stated ordinal window. The replay supplies finite coefficient evidence. The contour estimates supply the uniform theorem. Larger ordinals and the full four-deletion comparison remain open within this release.

## Publication formatting

The publisher converted the reviewed Markdown to GitHub math formatting. The verification manifest records both the original review digests and the release digests.
