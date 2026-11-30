# Independent mathematical review

## Exact claim

For Hardin's array A181196 let $T(r,n)$ count bijections onto the cells of an $r$ by $n$ rectangle from $1,\ldots,rn$ with strict increases along rows, columns and both downward diagonals. Let $H(r,n)$ count the same fillings with row and column comparisons alone. Write $R=4^{\binom r2}T/H$. The limit $R\to e^{\lambda/4}$ is claimed for every integer sequence $r\ge2$ with $n\to\infty$ and $r^3/n\to\lambda<\infty$, including bounded and nonmonotone heights. The logarithmic equivalent $\log R\sim r^3/(4n)$ requires $r\to\infty$ and $r^2\log n=o(n)$. The weaker lower limit of $(4n/r^3)\log R$ is at least one for $r\to\infty$ and $r=o(n)$. Stirling's formula then recovers the leading constants recorded for three rows and conjectured for five rows. [Hardin's array and fixed-width formulas](https://oeis.org/A181196/internal) · [Three rows](https://oeis.org/A181197/internal) · [Five rows](https://oeis.org/A181199/internal)

## Closest prior work

The two most direct comparators on this poset are the shifted-tableau decompositions of Vera López, Martínez, Vera Pérez, Vera Pérez and Basova (2017, Definition 3.1, Theorem 3.9 and Table 1) and Dal Zovo's open-TASEP correspondence (28 May 2026, Theorem 1 and the empty-state closed-walk specialization). Sun's 2015 preprint gives recurrences for three rows and widths four and five. Chan's 2018 preprint, revised in 2020 and published in the 2023 journal volume, gives a Perron–Frobenius equivalent in the number of copies of a fixed pattern, with the strip width a parameter of the fixed pattern. Kotešovec's 2013 three-row asymptotic and 2023 five-row conjecture give the same constants as the corresponding fixed-height cases. The mathematical proof of the five-row recurrence had already been published separately. [2017 decomposition](https://doi.org/10.1016/j.laa.2017.05.027) · [Dal Zovo](https://arxiv.org/html/2605.29520v1#S3.SS1) · [Sun](https://arxiv.org/abs/1506.07256) · [Chan, Theorem 5.11](https://arxiv.org/pdf/1803.05594) · [Five-row recurrence proof](https://www.tomdco.com/proofs/v1.70.0/a181199-two-winding-reduction)

The symmetric Krawtchouk ordinary cut law and its moment machinery are earlier work. The new comparison puts the two shifted-hook denominators into the reciprocal product under that law and controls its expectation when the height grows. A dated search of the source references, independent preprints, public research archives and catalogue branches located no earlier matching joint limit or growing-height logarithmic equivalent. [Ordinary rectangle law](https://arxiv.org/abs/2111.12426) · [Krawtchouk moment formulas](https://arxiv.org/abs/1907.12884)

## Weakest step

The clipping can be used only on the event $`Y\le L_0`$. For the four sites $0,1,63,64$ at width $64$, a cutoff of $16$ gives clipped $U=1/2$ and $V=0$, whereas $F=281474976710656/270467604225>1000$. The same-end pairs give both largest possible reciprocal factors simultaneously. At either end the worst allowed pair sum is $1$ or $2n-1$, so the factor is $n^2/(2n-1)$ and never singular. The manuscript keeps the two discarded bands separate. On the intermediate band its logarithmic factor is at most $Cr^2 L^2/n^2$ against an exponent of order $-L^2/n$. On the furthest band the entire product is bounded by $n^{\binom r2}$ against $e^{-an/16}$, which yields exponential decay under the assumed $r^2\log n=o(n)$ bound used here. The endpoint mass of tied cuts is a different term and its bound retains $4^{\binom r2}$.

## Independent check

A separate AI research session reconstructed the proof. The two binomial ranks have lengths $rn$ and $r(n-r+1)$. In the smaller rectangle the ordinary staircase shift changes the rank by $c=\binom r2$, and $rn/2-c=r(n-r+1)/2$. The reflected strict cut uses the reversed complement and omits a zero part with ratio one. Dividing the hook weights and then the ordinary counts leaves the product of $(n+i)!/(n-r+1+i)!$ divided by $n^{2c}$. Direct enumeration from the four literal cell comparisons confirms both cut distributions and the exceptional mass. In two rows the exact ratio $T/H=(n+1)/(2(2n-1))$ follows by removing the forced first upper-row and last lower-row letters to obtain a Catalan word. Thus $\log R\sim3/(2n)$ there, verifying why the wider logarithmic equivalent needs diverging height.

For a second variance derivation, represent the measure as the squared coordinates of the unit wedge of polynomial basis vectors of degrees $0,\ldots,r-1$, in the basis of the sites. The additive operation induced by $J^2$ on the wedge space has eigenvalues $`p_2`$ in the site basis. In the polynomial basis, replacing one occupied degree with another occupied degree gives zero, and the diagonal gives the mean. The variance is the squared norm of the centered operation on the initial wedge. The only surviving replacements are $r-2\mapsto r$ and $r-1\mapsto r+1$, and their resulting wedges are orthogonal, so the squared coefficients add to $`a_{r-1}^2a_r^2+a_r^2a_{r+1}^2`$. At $r=4,n=8$ the two contributions are $45/2$ and $25$. At that size the actual ordinary rank has length $20$, so the centered variance is $5$.

The determinant upper bound also follows directly by Hadamard's inequality for the positive weighted Gram matrix and $\log(1+v)\le v$ on each diagonal increment. For $b=r(n-r+1)$, a standard normal $G$ gives a distinct check of the rank-square bound by writing $`\mathbb E_*e^{t p_1^2/n^2}`$ as $`\mathbb E_G\cosh(\sqrt{2t}\,G/(2n))^b`$. Bounding the hyperbolic cosine gives $(1-bt/(2n^2))^{-1/2}=1+O(r/n)$ for bounded positive $t$ in the wider range. Together with Jensen and the two tail estimates, these upper bounds also recover the cubic limit directly from the means, including $\lambda=0$, without invoking the quadratic variance. The expectation errors are $O(n^{-3})$ and exponentially small, both $o(r^3/n)$ even when $r^3/n$ tends to zero.

The companion Python checks pass on 30 literal posets and 20 small ensembles. They compare every cut weight, the full binomial rank distribution, both variance terms, and rational clipped Gram determinants. The argument proves the asymptotics independently of these finite computations. [Replay code](independent_checks.py)

## Verdict

Pass for the written cubic limit, logarithmic equivalent and sublinear lower bound, with the exact hypotheses above. The five-row leading coefficient follows from the fixed-height limit and the ordinary hook formula. The two-sided logarithmic asymptotic at larger heights remains outside this result.

## Review of the frozen edition

The first independent review above reconstructed the arguments from the research manuscript. A second check of the resulting edition used the exact proof and companion script registered for review. Both the limiting statements and the five-row corollary have the same hypotheses in the proof and the article. The limiting assertion allows bounded and nonmonotone height. At five rows the ordinary hook constant, divided by $4^{10}$, is $9\sqrt{5}/(2^{17}\pi^2)$, and the power of the width in the denominator is twelve. These agree with Kotešovec’s conjecture of 27 February 2023. [Five-row source](https://oeis.org/A181199/internal)

I checked the weakest probability estimate a different way. Write $Y$ for the largest absolute centered site and $`\phi_k`$ for the normalized elementary symmetric polynomial of degree $k$ in the $n$ signs. Under independent fair signs let $y$ be half their sum. For any real $s$, pairs of monomials whose index sets differ by $j$ exchanges give

$$
\mathbb E\bigl[\phi_k^2 e^{sy}\bigr]
=\cosh(s/2)^n\sum_{j=0}^{\min(k,n-k)}
  \binom{k}{j}\binom{n-k}{j}\tanh(s/2)^{2j}.
$$

For each first set there are $\binom{k}{j}\binom{n-k}{j}$ possible second sets. The $2j$ signs in the symmetric difference each acquire tilted mean $\tanh(s/2)$. Bounding the binomials by powers divided by factorials and using $`\sum_j z^{2j}/(j!)^2\le e^{2z}`$ for $z\ge0$ gives an upper bound $\exp(ns^2/8+|s|\sqrt{nk})$. Summing over the first $r$ orthonormal polynomials bounds the expected number of sites beyond a threshold on either side. Optimizing $s$ gives

$$
\mathbb P_*(Y\ge L)\le 2r\exp\bigl(-2(L-\sqrt{nr})^2/n\bigr)
\qquad (L\ge\sqrt{nr}).
$$

This independently supplies the tail rate used on both discarded ranges in the manuscript. On the central event the clipped multiplier agrees with the quadratic statistic, and its positive compression bounds the log of the expectation by its trace. The discarded expectation is $O(n^{-3})$ plus an exponentially small term, which remains negligible even when $r^3/n$ tends to zero with $r$ growing.

Exact rational evaluation checked the tilt identity at 476 parameter choices. Removing the one-exchange term failed at every internal degree tested with nonzero tilt. As a separate scale check, the published five-row recurrence gives ratios to the asserted leading term of $1.078294321$ at width $128$, $1.018951164$ at width $512$ and $1.004700000$ at width $2048$. The manuscript’s proof establishes the limit. The independent review of this written edition passes.
