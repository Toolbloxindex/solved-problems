# Sharp negative Jacobi–Stirling root threshold

## In brief

For a fixed real parameter $u$, the Jacobi–Stirling triangle has a generating series for each diagonal. Its numerator is a polynomial. The question is when every numerator has only real zeros.

At rank two the numerator is $x$ times a cubic. As $u$ moves below $-1$, two negative roots of the cubic meet, then become a nonreal pair. To prove real-rootedness up to that collision, the proof counts roots between successive zeros at each higher rank. At odd ranks an explicit test point finds two needed roots in the last negative gap.

For negative parameters, all positive ranks have only real zeros exactly from that collision up to zero, with the collision included. At $u=-1$ each numerator has exactly a double zero at the origin. This project formalizes the cutoff and the origin multiplicity from the written result. [Written proof](https://github.com/Toolbloxindex/solved-problems/tree/v1.15.0/results/jacobi-stirling-negative-interval)

## What this settles

For every real $`u<0`$, all positive-rank second-kind Jacobi–Stirling diagonal numerators in Lin and Zeng's normalization have only real zeros exactly when $u$ is at or above the rank-two cutoff, and at $u=-1$ all have origin multiplicity two.

## Why it matters

Substantial advance

The theorem extends Lin and Zeng's real-zero range below $-1$ and shows that the collision seen in the second diagonal sets the cutoff for every rank. [Lin–Zeng](https://arxiv.org/html/1309.4237v2#S2)

## Source and verification

For $k\ge1$ and real $u$, the numerator is $`A_k(x;u)=(1-x)^{3k+1}\sum_{n\ge0}\mathop{\mathrm{JS}}\nolimits(n+k,n;u)x^n`$ for the second-kind triangle with weight $n(n+u)$. The cutoff lies in $(-121/100,-6/5)$. Its defining polynomial is the discriminant of the reduced rank-two cubic, a sextic in the parameter. The two Lean declarations establish the same cutoff and origin multiplicity as the written proof. The written parity counts and Pólya-frequency corollary remain available at the earlier tag. [Lin–Zeng, §2](https://arxiv.org/html/1309.4237v2#S2) · [Written proof v1.15.0](https://github.com/Toolbloxindex/solved-problems/tree/v1.15.0/results/jacobi-stirling-negative-interval)

The [independent review](REVIEW.md) reconstructs the rank-two polynomial directly from the triangle and checks the all-rank origin multiplicity by shifting the triangle weights. The accompanying Lean manifest lists the source modules and final declarations.
