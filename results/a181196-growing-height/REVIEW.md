# Independent mathematical review

## Exact claim

For positive integer widths $n$ and heights $r$, let $R=4^{\binom r2}T/H$, where $T$ counts all bijections of the rectangle increasing right, down and in both downward diagonal directions and $H$ counts ordinary standard tableaux. If $n\to\infty$ and $r/\sqrt n\to c$ for any finite $c\ge0$, then $R\exp(-(r^3-r)/(4n))\to\exp(-c^4/32)$. There are also absolute constants $C,\eta>0$ such that the absolute error in $\log R-(r^3-r)/(4n)$ is at most $Cr^4/n^2$ for every sufficiently large $n$ and $1\le r\le\eta n$. The estimates include bounded and nonmonotone height sequences. Multiplicative equivalents at faster-growing heights and the general exact array remain open in this edition. [Hardin’s original array](https://oeis.org/A181196/internal)

## Closest prior work

The preceding tagged edition gave a logarithmic equivalent throughout growing sublinear height. At $r=\lfloor\sqrt n\rfloor$ its leading logarithm grows as $\sqrt n/4$, so its error allowance leaves the constant factor undetermined. Earlier finite formulas and cut decompositions by Sun and by Vera López and collaborators supply the combinatorial background. Chan works with a fixed periodic pattern. Dal Zovo’s independent May 2026 preprint relates the exact strip count to exclusion walks. The independent five-row proof on minimumnz’s research branch treats a fixed height. My source comparison found no earlier joint multiplicative limit among these results. [Previous edition](https://github.com/Toolbloxindex/solved-problems/blob/ba0e18361457fc26ec034db64c70dc8655a96577/results/a181196-growing-height/PROOF.md) · [Sun](https://arxiv.org/abs/1506.07256) · [Vera López et al.](https://doi.org/10.1016/j.laa.2017.05.027) · [Chan](https://arxiv.org/abs/1803.05594) · [Dal Zovo](https://arxiv.org/abs/2605.29520) · [Independent five-row calculation](https://github.com/minimumnz/open-math-agents/tree/8299a4ce2eceff23d134fffb9f5b73c3cd73bf38/research/five-row-tableaux)

Breuer and Duits already give Gaussian fluctuations from a Laurent right limit of the recurrence matrix. Stanley gives the commutation rule for the Young lattice used in the manuscript’s direct proof. The new tableau estimate needs exponential control of the entire reciprocal product, including particles near either endpoint, to determine its expectation. [Breuer and Duits, Corollary 2.2](https://arxiv.org/pdf/1309.6224) · [Stanley](https://math.mit.edu/~rstan/pubs/pubfiles/77.pdf)

## Weakest step

I checked the passage from convergence in distribution to an expectation. Write $`U=(r-2)p_2/n^2`$ and let $F$ be the reciprocal product for a strict cut. In the second-moment estimate the factor $2$ must remain in all three Hölder terms. A pair reaching an extreme site costs in logarithm at most $\log((2n)^{r-1}/(r-1)!)$ per occupied extreme site. This follows by ordering the distances to other distinct sites, with at most two at each positive distance. The compressed determinant bounds the whole product of these one-site charges by the exponential of their occupation-weighted excess. This remains valid with several occupied sites at both ends. For the middle range $v=y^2/n$, the charge has order $rv^2/n^2$. With the Hölder exponent six, its exponential times the one-site tail is bounded by a polynomial in $v$ times $e^{-av/2}$ after decreasing the absolute aspect-ratio cutoff. For the extreme range the occupation costs $e^{-an/16}$ while six times the logarithmic charge is at most $an/32$.

For $r\ge2$ the Gaussian exterior comparison bounds the remaining quadratic factor by a scaled chi-square moment generating function with $r^2$ degrees of freedom. With the exact mean restored the logarithm of the second moment obeys
$$
\log\mathbb E\big[(F e^{-\mathbb E U})^2\big]\le O(r/n+r^4/n^2).
$$
Indeed the leading term $2(r-2)r^2/(4n)$ cancels, the exact centering correction is $O(r^4/n^2)$ and the rank-square term costs $O(r/n)$. Along any fixed bounded $r/\sqrt n$ this gives uniform integrability. The case $r=1$ has $R=1$. For $c=0$ the uniform logarithmic estimate alone gives the result.

## Independent check

As an independent reviewer, I computed the finite cumulants from $\log\det A(t)$, where $A(t)$ compresses multiplication by $\exp(4t y^2)$ to degrees below $r$. Differentiating the Krawtchouk generating polynomial gives the two neighbors of each degree. Expanding $D(t)A(t)=A'(t)$ calculates the cumulants by traces using one-particle matrices. All four cumulants matched direct enumeration in 60 finite ensembles. For $d=r(n+1-r)$ the exact variance of the centered $`p_2/(nr)`$ is $d(d-1)/(8n^2r^2)$. The two double steps crossing the projection have squared weights $`a_r^2a_{r-1}^2`$ and $`a_r^2a_{r+1}^2`$. Keeping both gives the limit $1/8$.

There is also an independent all-orders check. The entries of $J/\sqrt{nr}$ at any fixed offset from degree $r$ converge to the two off-diagonals $1/2$. The symbol for its square is $(z^2+2+z^{-2})/4$. The right-limit variance is thus $2(1/4)^2=1/8$. Every fixed-order cumulant above the mean uses a bounded neighborhood of the projection edge, which is eventually interior to the finite degree interval. This agrees with the manuscript’s two Young lattices and their empty-state generating function $\exp(t^2/16)$. [Recurrence-matrix fluctuation theorem](https://arxiv.org/pdf/1309.6224)

On the typical window the sixth-order remainder in the pair coordinates is $O(r^5/n^3)=o(1)$. The quartic contribution is $5c^4/32$, its Gaussian exponential correction is $c^4/16$, and the exact mean and normalization contribute $-c^4/6$ and $-c^4/12$. Their sum is $-c^4/32$. The tied-cut deletion uses the original width $n$, while the ordinary strict-cut ensemble uses width $n-r+1$. The exponentially small deletion cost absorbs the smaller rectangle’s $\exp(O(\sqrt n))$ normalized count. I replayed the frozen companion and reproduced all 54 comparisons of literal tableaux, subsets and Pfaffians, including odd heights and tied cuts.

## Verdict

Pass for the uniform absolute logarithmic error and the multiplicative limit at every finite square-root aspect. This is an independently reviewed, AI-assisted written proof. The finite computations test the identities and examples. The tail estimates and fluctuation argument establish the limits.
