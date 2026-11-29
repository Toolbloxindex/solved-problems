# Independent formal source review

## Exact claim

For real $`u<0`$, set $`A_k(x;u)=(1-x)^{3k+1}\sum_{n\ge0}\mathop{\mathrm{JS}}\nolimits(n+k,n;u)x^n`$ for each integer $`k\ge1`$, using the second-kind triangle with weight $`n(n+u)`$ at column $`n`$. All $`A_k`$ split over $`\mathbb R`$ exactly when $`u\ge\ell`$, where $`\ell\in(-121/100,-6/5)`$ is the negative cutoff defined by the rank-two discriminant. For every $`k\ge1`$, $`A_k(x;-1)=x^2B_k(x)`$, with $`B_k`$ split and $`B_k(0)>0`$. This includes the collision parameter and quantifies simultaneously over positive ranks. [Lin–Zeng (1.2), (2.1), (2.2), (2.6)](https://arxiv.org/html/1309.4237v2#S2)

The declarations use $`m=k-1`$. The recurrence definition starts at the all-ones main diagonal and sums the differences $`f_k(n)-f_k(n-1)=n(n+u)f_{k-1}(n)`$ with $`f_k(0)=0`$. Equality in the power-series ring determines the source polynomial uniquely because the polynomial embedding is injective. Splitting includes repeated roots. A cofactor with positive constant term excludes a third origin factor.

## Closest prior work

Lin and Zeng's revision of 17 October 2013 established nonpositive roots over $`[-1,1]`$ and stated distinctness at the endpoints. At $`u=-1`$ the double origin follows already from the original triangle. The project's reviewed written proof of 28 November 2026 gave the exact negative cutoff, the collision and the corrected origin multiplicity, with additional parity and Pólya-frequency conclusions. The two advertised Lean declarations formalize its cutoff and origin assertions. [Lin–Zeng §2](https://arxiv.org/html/1309.4237v2#S2) · [Pinned written proof](https://github.com/Toolbloxindex/solved-problems/blob/4a69a4ed03f603a2b4b42ff378693f38afae1805/results/jacobi-stirling-negative-interval/PROOF.md)

Ma and Wang's separate October 2026 preprint concerns fixed parameter coefficients, and the November 2026 weighted Euler-transform theorem assumes nonpositive-rooted inputs. Alexandersson's 9 October Euler-bidiagonal result on adjacent triangle rows treats a different recurrence and hypothesis. These are related preservation results. [Ma–Wang Theorem 2](https://arxiv.org/html/2610.03111v1#S4) · [Weighted Euler-transform theorem](https://arxiv.org/abs/2611.17839) · [Euler-bidiagonal proof and Lean work](https://github.com/PerAlexandersson/RealRooted/issues/1324)

## Weakest step

I traced the sufficiency direction at discriminant zero separately from the strictly positive discriminant branch. The reduced rank-two cubic has one double negative root and one distinct simple negative root. The endpoint inner operator counts four distinct roots, carrying the double root once and locating the other roots in two negative intervals and in $`(0,1)`$. The outer operator starts the rank-three state with one positive reduced root. The odd-to-even step then uses the negative roots' reciprocal coordinates to find two distinct roots in the last negative gap, with the correct nearest negative root chosen by monotonicity of $`-1/r`$ on $`r<0`$. This gives the needed sign count along with the remaining intervals and exhausts the degree. At rank two the converse uses polynomial-to-series injectivity and the cubic discriminant criterion. At rank one the reduced polynomial has degree one.

## Independent check

As the independent AI reviewer, I reconstructed the original array by rows and extracted the first numerator coefficients using the binomial denominator. In $`e=-1-u`$, the cubic coefficients in decreasing order are $`2(3+e)(2+e),24-3e^2,4-10e,e^2`$. The discriminant has degree six in $`e`$, with all nonconstant coefficients negative. It decreases strictly on $`e>0`$, is positive at $`407/2000`$, and negative at $`509/2500`$. On this bracket all cubic coefficients are positive, and $`b^2-3ac>23^2-3\cdot15\cdot4>0`$. The discriminant test and this derivative bound give exactly one negative double root and a distinct simple negative root at the collision. Further below the cutoff, the cubic leading coefficient remains positive and the negative discriminant gives a nonreal pair.

For an all-rank check of multiplicity, the second-kind diagonal is the complete homogeneous symmetric polynomial of degree $`k`$ on $`j(j+u)`$ for $`1\le j\le n`$, by the triangle recurrence. At $`u=-1`$ its first weight vanishes and the rest are the $`u=1`$ weights with the index shifted down one. Hence $`f_k(n;-1)=f_k(n-1;1)`$ for $`n\ge1`$, so $`A_k(x;-1)=xA_k(x;1)`$. For positive rank $`A_k(x;1)`$ has constant coefficient zero and linear coefficient $`2^k`$, giving $`[x^2]A_k(x;-1)=2^k>0`$. This check uses the source triangle and bypasses projective inversion. In particular $`A_1(x;-1)=2x^2`$, explicitly contradicting distinctness at that endpoint.

## Verdict

Passed for the two stated declarations. The cutoff is parameterized by the discriminant **of a cubic**, which is a **sextic in the parameter**. The prior README's phrase “cubic threshold” should be read with that distinction. The independent recurrence controls provide exact specializations, and the all-rank assertions use the pinned proofs.
