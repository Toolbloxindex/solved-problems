# Independent mathematical review

## Exact claim

Let $T(r,n)$ count bijections from an $r$ by $n$ rectangle to the labels $1,\ldots,rn$ increasing to the right, down and along both downward diagonals. Let $H(r,n)$ count ordinary standard tableaux in that rectangle. For every integer sequence with $n\to\infty$, $r\to\infty$ and $r/n\to0$, the reviewed theorem gives

$$
\log\!\left(4^{\binom r2}T(r,n)/H(r,n)\right)\sim r^3/(4n).
$$

This includes sequences on which the right side vanishes, stays bounded or diverges. For example, $r=\lfloor n^{2/3}\rfloor$ gives a logarithm asymptotic to $n/4$. Heights comparable to the width and general exact enumeration remain open in this result. [Original array](https://oeis.org/A181196/internal)

## Closest prior work

The preceding edition gave the two-sided estimate when $r^2\log n=o(n)$ and the lower bound throughout $r=o(n)$ with $r\to\infty$. The matching upper bound throughout that latter range is the advance here. The preceding edition also proved the five-row leading constant conjectured by Kotešovec. [Earlier proof at its public commit](https://github.com/Toolbloxindex/solved-problems/blob/7f59ffc7ecabf3b5f0d1d597c9192e2b00397264/results/a181196-growing-height/PROOF.md)

Sun and Vera López and collaborators give the shifted-strip enumeration and the rank decomposition. Nazarov, Postnova and Scrimshaw describe the ordinary binomialized cut as a Krawtchouk ensemble. Chan's asymptotic keeps a periodic pattern fixed. Dal Zovo's independent May 2026 preprint gives a finite transition formula using an open exclusion process. The recent independent five-row path calculation concerns a fixed-height recurrence. I found no earlier proof of the normalized equivalent over all growing sublinear heights in these sources. [Sun](https://arxiv.org/abs/1506.07256) · [Vera López et al.](https://doi.org/10.1016/j.laa.2017.05.027) · [Ordinary cut](https://arxiv.org/abs/2111.12426) · [Chan](https://arxiv.org/abs/1803.05594) · [Dal Zovo](https://arxiv.org/abs/2605.29520) · [Independent five-row calculation](https://github.com/minimumnz/open-math-agents/tree/8299a4ce2eceff23d134fffb9f5b73c3cd73bf38/research/five-row-tableaux)

## Weakest step

The determinant estimate must retain the coefficient $1/4$ when the quadratic weight becomes large. With $d=r+\lfloor\epsilon r\rfloor$, a degree walk starting and ending below $r$ needs at least $2(d-r+1)$ steps to visit degree $d$. The compressed even powers through order $2(d-r)$ therefore agree, including their off-diagonal entries. At the next even power the out-and-back walk from degree $r-1$ has strictly positive weight.

The sum of the remaining compressed full even powers is positive semidefinite and dominates the difference between the compressed exponentials. The truncated exponential is at least the identity. By the min-max principle, the log determinant of its compression is bounded by the sum of the largest $r$ eigenvalue logarithms of the uncompressed truncated exponential. This is at most $a$ times the full truncated trace of $J^2$. The trace error is bounded by a convergent geometric tail starting above $\epsilon r$. Its order $O(r^3/n^2)$ is negligible even when $r^3/n$ vanishes. One first fixes $\epsilon$, takes the upper limit and only then decreases $\epsilon$.

The strict-cut calculation uses an ordinary rectangle of width $n-r+1$. For tied cuts the proof deletes the bottom empty or top full row of the original width-$n$ rectangle. Each smaller tableau permits at most $\binom{rn}{n}$ interleavings. Mixing the cut ranks retains a fraction $2^{-n}$ of interleavings for a designated row entirely on one side. The hook formula gives the stated coefficient multiplying $R(r-1,n)$. The maximum over smaller heights is controlled for bounded maximizing heights and along subsequences where they diverge. This justifies the iteration without a uniformity assumption.

## Independent check

I derived a separate quadratic moment bound using the exterior power of the degree basis. There $J^2$ has diagonal and double-step entries. Ordering the degrees by parity makes every legal double step a move to an adjacent degree of the same parity, so its exterior sign is positive. Replacing the binomial Jacobi edges $\sqrt{j(n+1-j)}/2$ by the Gaussian edges $\sqrt{nj}/2$ increases all path weights. The Gaussian exterior density is proportional to the squared Vandermonde times a Gaussian density. Scaling that integral shows that the sum of the squared centered sites satisfies

$$
\mathbb E\exp\left(a\sum_i y_i^2\right)\le (1-na/2)^{-r^2/2},\qquad 0\le a<2/n .
$$

At $a=t(r-2)/n^2$ for fixed positive $t$, the logarithm of the upper bound is asymptotic to $t r^3/(4n)$. The exact first moment gives the matching lower bound. This verifies the coefficient independently of truncating the degree matrix.

I enumerated 38 small ensembles directly and compared the first five moments of the quadratic statistic with parity-ordered walks and with the Gaussian moments. Another test checked the first escaping walk for 273 choices of width, height and truncation. The endpoint check gave $5/16$ at height two and width three. Direct counting checked the deletion bound on 35 rectangles. For clusters of extreme sites each positive distance from one occupied site occurs at most twice. The resulting factorial in the bound costs only $o(n)$ in the logarithm per extreme site, while the mean occupation of the extreme sites is exponentially small in $n$. Both statements hold when several sites occur at both ends. The frozen companion passed its own exact checks.

## Verdict

Pass for both sides of the logarithmic equivalent throughout growing sublinear height. This is a written proof. Finite calculations independently check its identities and boundary cases.
