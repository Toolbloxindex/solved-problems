# Independent mathematical review

## Exact claim

For uniform bijective fillings increasing right, down and along both downward diagonals, the manuscript proves two limits for the empirical distribution of revealed row lengths. If the height divided by the width tends to a number in $`(0,1/8]`$, the convergence in Wasserstein distance holds in probability simultaneously over deterministic rank fractions in $`[9/20,11/20]`$. The limiting path has distance $`|p-q|`$ between fractions $p$ and $q$. Its constrained energy loses exactly the aspect ratio times the Bernoulli relative entropy from one half. If $r\to\infty$ and $r=o(n)$, the limiting law of the row lengths centered at $np$ and divided by $2\sqrt{nrp(1-p)}$ is the semicircle on $`[-1,1]`$. Here the supremum of the failure probabilities tends to zero on each compact interior interval of deterministic biases. These are profile theorems for the objects of A181196. The general exact enumeration remains open. [Hardin’s definition](https://oeis.org/A181196)

## Closest prior work

Vera López and collaborators give the finite reflected decomposition. The preceding growing-height theorem identifies the positive-aspect profile at the midpoint. Sun and Chan study counts in strips. Dal Zovo gives a finite exclusion-process construction. The present argument derives the cut law directly from the four source inequalities. Pittel and Romik treat ordinary rectangles, and the limit theorems of Linusson, Potka and Sulzgruber and of Matsumoto and Śniady concern other shifted terminal shapes. The Krawtchouk ensemble and the Gaussian equilibrium measure are classical inputs. The advance here is control of the actual four-direction cut weights across central times and throughout growing sublinear height. [Reflected decomposition](https://doi.org/10.1016/j.laa.2017.05.027) · [Sun](https://arxiv.org/abs/1506.07256) · [Chan](https://arxiv.org/abs/1803.05594) · [Dal Zovo](https://arxiv.org/abs/2605.29520) · [Ordinary rectangles](https://arxiv.org/abs/math/0405190) · [Shifted staircases](https://doi.org/10.5802/alco.133) · [Strict partitions](https://arxiv.org/abs/1906.07937)

## Weakest step

When $n$ grows as fast as $\lceil\exp(r^3)\rceil$, selecting a single lattice tuple or conditioning on one value of a binomial rank can cost more than the entire concentration estimate. I checked the cancellation of the width-dependent Stirling prefactor against the Gaussian grid spacing $a=1/(2\sqrt{nrp(1-p)})$. The grid has total reference mass at most $\sqrt\pi+2a$ by monotone integral bounds on its two sides. Each quantile interval of radius $1/(4r)$ has mass at least $c/r$ uniformly in the grid translation, since $ra\to0$. The spacing bound from the semicircle density controls the logarithmic singularity for every choice in those intervals. Thus their total negative log cost is $O(r\log r)$. The global quadratic confinement supplies tight second moments on an event of probability tending to one, which also controls the first absolute moment required by Wasserstein convergence.

## Independent check

I repeated the lower bound with the roots of the monic polynomials satisfying $`P_0=1`$, $`P_1=z`$ and $`P_{j+1}=zP_j-jP_{j-1}/(4r)`$. The Hermite differential equation and the Dirichlet inequality on each root interval give spacing greater than $1/r$. The squared Vandermonde at these nodes is

$$
r^r\prod_{j=1}^{r-1}\left(\frac{j}{4r}\right)^j.
$$

The sum of squared nodes is $(r-1)/4$. The normalized energy therefore tends to $-3/4-\log 2$. Allowing every node to vary within radius $1/(10r)$ changes the log Vandermonde by $O(r\log r)$. This recovers the sharp lower bound without quantile-energy approximation. Independent exact arithmetic checked the discriminant and the quadratic moment at all 18 tested sizes.

For the same tableau at ranks $J$ and $k=\lfloor rnp\rfloor$, every row changes in the same direction. Matching row indices attains the difference of the means, giving the exact optimal transport cost. Its exact second moment is

$$
\mathbb E[W_1^2]=\frac{1}{4r^2}\left(1+\frac{\{rnp\}^2}{rnp(1-p)}\right).
$$

The bound is uniform on each interior bias interval. I checked the identity against 288 exact binomial distributions including nonintegral mean ranks. At positive aspect the corresponding uncentered cost between fixed ranks is exactly their difference divided by $rn$. This gives uniform convergence on the central interval by a finite mesh. Exponential control of tied cuts uniformly under both signs of the tilt gives the same limiting pressure as the binomial rank. Substituting the exact mean of a deterministic cut recovers the stated entropy loss.

I replayed the frozen companion in an isolated Python invocation. It reproduced all 9,000 finite cut and bias checks, including the strict exponential margin at aspect $1/8$. For a two-row, three-column rectangle, the two possible central profiles have equal weight under the source order and weights four to one under the ordinary order. The finite computations test the source and normalization. The manuscript supplies the proofs of convergence. [Finite checks](profile_checks.py) · [Recorded output](profile-replay.txt)

## Verdict

Passed independent written review by a separate AI reviewer for both profile theorems and the central distance and entropy identities. The result is a substantial advance over the single midpoint profile and a partial result relative to the general array. The edition contains the written proof and its computational companion. A full Lean formalization and an independent human review remain open.
