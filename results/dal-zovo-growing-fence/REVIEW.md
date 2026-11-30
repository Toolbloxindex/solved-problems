# Independent review of the growing two-cell strip

## Exact claim

For the strip with $r$ rows of two cells translated by $(1,-1)$ in Dal Zovo’s coordinatewise order, let $d=2r$ and let $s$ count labels in excess of $d$. Each cell must occur, and every occurrence of a smaller cell must precede every occurrence of a larger one. The manuscript gives one generating function over all heights and label counts. Its relative estimate holds as even $d$ tends to infinity, uniformly for integer $0\le s\le Bd$ for each fixed finite $B\ge0$. The wider strips and unbounded excess per cell remain open in this edition. [Dal Zovo, §2.2, equations (2), (4)–(6), and §4](https://arxiv.org/html/2605.29520v1)

## Closest prior work

Luoto’s alternating ordered partitions are these same objects when occurrence sets are read in geometric path order. The squarefree part of Matsumura’s skew determinant and Chan and Pflueger’s Schur expansion already count them. I checked the companion's reduction of Matsumura's upper Hessenberg determinant. Deleting its first row contributes a power of the constant subdiagonal, and shifting the Laurent variable by one half gives the cosine denominator in (1). At zero excess the secant generating function and its integral operator are classical. The advance is the uniform relative asymptotic for growing excess, including its first correction at square-root excess. [Luoto, §4, 2007](https://arxiv.org/abs/0704.0836) · [Matsumura, Theorem 4.7, 2017](https://arxiv.org/abs/1701.03561) · [Chan and Pflueger, 2019](https://arxiv.org/abs/1909.12833) · [Elkies, 2001](https://arxiv.org/abs/math/0101168)

## Weakest step

At zero tilt, a local approximation that assumes a positive limiting ratio $s/d$ could lose all fixed excesses. At positive tilt, using the number of vertices in place of the number of edges could change the leading constant. I checked the latter directly with the symmetric kernel in the companion. Write $a=t/2$ and $-k\cot k=a$. Projection onto $\sin(k(1-x))$ gives the squared overlap with $e^{ax}$ divided by the squared norm and by one eigenvalue, because a $d$-vertex path has $d-1$ edges. The resulting factor is $2\lambda k^2/(k^2+a^2+a)$, in particular $4/\pi$ at zero tilt. The energy integral for the boundary value problem excludes nonreal and nonpositive squared frequencies for $a>-1$, covering negative perturbations of zero in the Gaussian argument.

## Independent check

In a separate AI review session I recovered the uniform coefficient correction by Fourier inversion. Under the tilted volume measure of the manuscript, take an integer $N$ which, conditional on the coordinate sum $S$, is Poisson with mean $tS$. Write $y=L'(t)$, so $s=dty$. The exact probability of $N=s$, divided by the probability that a Poisson variable of mean $s$ equals $s$, is the normalized moment in the proof. If $s$ is bounded, take a subsequence of fixed integer $s$. Then $tS$ tends in probability to $s$, and the probability ratio tends to one, including at $s=0$.

If $s$ tends to infinity, put $\theta=u/\sqrt{s}$ in the Fourier integral. On a subsequence with $t$ tending to $t_0$, the term linear in the centered coordinate sum has multiplier $iu\sqrt{t/y}$ on $(S-dy)/\sqrt d$. The conditional Poisson noise contributes $-u^2/2$ in the exponent. Thus the limiting Gaussian variance in this integral is $1+t_0L''(t_0)/L'(t_0)$. For the tails, (6) with a small fixed negative increment in $t$ gives $\Pr(S<dy/2)\le e^{-cd}$ for a common $c>0$ on the compact tilt interval. This follows by Taylor expansion and the positive uniform lower bound on $y$. On the complementary event, the modulus of the conditional characteristic function is at most $\exp(-s(1-\cos\theta)/2)$. After rescaling, it has integrable Gaussian tails on $|u|\le\pi\sqrt{s}$, and the discarded event costs at most $2\pi\sqrt{s}e^{-cd}$. Fourier inversion and Stirling's formula now give precisely the inverse square root in (3), also when $s$ grows but $s/d$ tends to zero.

For a numerical check I rationalized the two exponentials in the trigonometric denominator and extracted each height before taking label coefficients. This integer computation agreed with direct chronological counting in 155 cases. At 256 cells the exact-to-asymptotic ratios were $0.9999944$ for two extra labels and $0.9993589$ for 256 extra labels. The frozen companion separately reproduced its 225 determinant comparisons, the singleton and two-cell chain controls, and all 40 one-extra-label identities. [Written proof](PROOF.md) · [Prior formula and prefactor](PRIOR-FORMULAS.md) · [Reproducible companion](check_counts.py)

## Verdict

Passed independent written review. The uniform estimate across sparse and positive excess per cell is a substantial advance over exact fixed-shape formulas for this family. The numerical checks supplement the all-height written argument. A full Lean formalization of the moving-tilt result remains open.
