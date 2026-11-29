# Exact near-zero manuscript review

Reviewer role: deep research reviewer of the short lane's consolidated manuscript at controller pin 5a07298ec2538d9a18679b07299b893485b3d0b4. The short lane separately audited the frozen precursor. This review concerns the submitted proof and article.

## Exact claim

For equal-weight deletion sets of four distinct barred labels, use the reduced internal-descent polynomials $`P_n=A_{n,0}`$ and $`B_n=D_{3n-1}A_{n+1,4}`$ with $`D_L=(1+Lx)+x(1-x)\partial_x`$. At every sequence of negative roots $`\alpha_n`$ of $`P_n`$ with ranks tending to infinity and $`\alpha_n\to0`$, the quotient $`B_n(\alpha_n)/[(-\alpha_n)P'_n(\alpha_n)\binom{n+1}{4}]`$ is eventually strictly positive. I matched the barred-letter order, internal descent convention, coefficients and insertion index to the primary source. [Ma–Wang, definitions and Remark 1](https://arxiv.org/html/2610.03111v1)

## Closest prior work

Ma–Wang prove the three-deletion comparison, and the earlier theta-window proof gives a quotient asymptotic at ordinals bounded by any fixed multiple of $`\sqrt{n\log n}`$. The present result controls every sequence tending to zero, including sequences outside all such ordinal windows. The 29 November targeted search and short-lane branch and preprint readback found no matching earlier result in the inspected material. [Ma–Wang](https://arxiv.org/html/2610.03111v1#S4) · [Earlier theta theorem](https://github.com/Toolbloxindex/solved-problems/tree/v1.28.0/results/gessel-lin-zeng-near-zero-theta-window)

## Weakest step

The fourth-marker error must be relative to the rotated first-mode modulus at scale $`o(1/n)`$. On the fixed marker circle its uncentered bound is $`O(1/n+r_0^{-2})`$, and Cauchy's estimate in the saddle variable divides this bound by $`r_0`$. The shift to the first complex center has size $`O(r_0/\Lambda)`$. The resulting error is $`O((n\Lambda)^{-1}+\Lambda/n^2)`$; gamma displacement adds $`O(\Lambda/n^{3/2})`$. Both are $`o(1/n)`$ all the way to the theta boundary. A large fixed overlap multiplier absorbs the polynomial losses of the omitted odd modes since $`u/\Lambda^2\gg\log n`$ there. The relative Euler bound and the polynomial growth arguments use the same $`e^{\chi\Re r}`$ envelope on the rotated rays.

## Independent check

The partial-fraction denominator factors into $`(r-1)!(m-r)!`$ and a rising factorial with the single factor $`2r+y`$ removed. The remaining series converges absolutely on a small fixed bidisk: for fixed rank the top summands are bounded by a polynomial in $`r`$ times a fixed exponential, and the absolute hypergeometric sum costs at most $`\exp(C|x|r)`$. Multiplying by $`m=r+a`$ in the source series therefore gives $`rK+h\partial_hK`$. The shared factor $`-h^{-1}`$ and source denominator cancel at a literal root. In the frozen gamma model the exact rotated moments of $`1/r`$ and $`r`$ are $`(\Lambda-i\pi)/(u-1)`$ and $`u/(\Lambda-i\pi)`$. Their centered imaginary parts have the signs needed for the positive quotient $`(\Lambda^2+\pi^2)/(u(u-1))`$. In the variable amplitude proof the corresponding values multiply the same first-mode integral, whose real part is negligible because the full pivot sum vanishes. At $`j=\lfloor2B\sqrt{n\log n}\rfloor`$, the exact top-coefficient ratio gives $`\Lambda\sim B^{-1}\sqrt{n/\log n}`$. Monotonicity places every pole beyond the Fourier boundary within the reviewed theta count.

## Verdict

Pass for the exact consolidated manuscript and the sequential near-zero claim. The exact proof SHA-256 is 9ed6f9bc7b7e031a89745a1c9f0697f61b7d1e5f2e31df3a267bcc1baa75022c. The finite source sign checks support normalization and remain computations. This is a written proof of the zero-endpoint result. The compact and far pivot regimes and the full comparison are outside this release.
