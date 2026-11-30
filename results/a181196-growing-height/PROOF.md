# A growing-height limit for Hardin's rectangular tableaux

Let $r,n$ be positive integers. Let $H(r,n)$ be the number of standard tableaux of the $r$ by $n$ rectangle, increasing to the right and down. Let $T(r,n)$ count those that also increase along both downward diagonals, as in Hardin's array. Put $c=\binom r2$ and $R(r,n)=4^cT(r,n)/H(r,n)$. [OEIS A181196](https://oeis.org/A181196)

**Theorem.** As $n\to\infty$, for any integer sequence $r=r(n)\ge2$, if $r^3/n\to\lambda<\infty$ then $R(r,n)\to e^{\lambda/4}$. If $r\to\infty$ and $r^2\log n=o(n)$, then $\log R(r,n)\sim r^3/(4n)$. For every sequence $r\to\infty$ with $r=o(n)$ one has

$$
\liminf_{n\to\infty}\frac{4n}{r^3}\log R(r,n)\ge 1.
$$

For fixed $r\ge2$, the first assertion and Stirling's formula give

$$
T(r,n)\sim
\frac{\sqrt r\,\prod_{i=0}^{r-1} i!}{4^{\binom r2}(2\pi)^{(r-1)/2}}\,
\frac{r^{rn}}{n^{(r^2-1)/2}}.
$$

In the hook formula for $H(r,n)$, Stirling gives $(rn)!/(n!)^r\sim \sqrt r\,r^{rn}/(2\pi n)^{(r-1)/2}$ and each ratio $(n+i)!/n!$ is asymptotic to $n^i$ for fixed $i$. For $r=5$ the coefficient is $9\sqrt 5/(2^{17}\pi^2)$, as conjectured by Václav Kotešovec in February 2023. To check it, the product of factorials is $288$, the power of $4$ is $4^{10}$, and the remaining denominator is $(2\pi)^2$. For $r=3$ the formula gives the constant recorded by Kotešovec in July 2013. [Five-row conjecture](https://oeis.org/A181199/internal) · [Three-row formula](https://oeis.org/A181197/internal)

## The random cut

Cut each restricted tableau at an independent rank with law $\mathrm{Bin}(rn,1/2)$, giving total weight one to each tableau. In any cut the row lengths are weakly decreasing. If two adjacent lengths are tied at some $u$ with $0<u<n$, the last filled cell of the lower row would require the next cell of the upper row by the downward-left comparison. Thus ties occur only at $0$ or $n$.

For a strict cut $`x_1>\cdots>x_r`$, the positive lengths form a strict partition. Shift row $i$ right by $i-1$ cells. The horizontal and downward-left comparisons then become the row and column comparisons in the straight shifted diagram. They imply the other comparisons of the original array. In fact, for a lower cell in original column $j$, the upper row has a cell in column $j+1$ because the cut is strict, and the horizontal comparison to this cell followed by the downward-left comparison gives the original vertical comparison. Horizontal and vertical comparisons give each downward-right comparison. Conversely every strict length tuple in the rectangle is an order ideal, since the upper row above any included lower cell contains all its immediate predecessors. Rotation by $180^\circ$ and reversal of the label order give the same prefix analysis for the suffix, with lengths $`n-x_r,\ldots,n-x_1`$. A zero part can be omitted in either hook formula since its factors all equal one.

Write $`\Delta(x)=\prod_{i<j}(x_i-x_j)`$. The two shifted hook counts, multiplied by the binomial rank weight, give the weighted count at this cut as

$$
\frac{(rn)!}{2^{rn}(n!)^r}\,
\frac{\Delta(x)^2\prod_i\binom{n}{x_i}}
{\prod_{i<j}(x_i+x_j)(2n-x_i-x_j)}.
$$

Here the prefix and suffix factorials cancel against the denominator of the rank weight. The shifted hook formula and decomposition into shifted pieces are classical. [Sun, Eq. (1)](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v24i2p41) · [Vera López et al., Theorem 3.9](https://doi.org/10.1016/j.laa.2017.05.027)

Let $`E_{\mathrm{bad}}`$ be the weighted count of the remaining cuts. Encode each tableau as the word of row indices of its entries in increasing order. A tied cut has a row missing from the prefix or from the suffix. Among all $r^{rn}$ unconstrained row words, the proportion with a specified row missing from a binomial-length prefix is $(1-1/(2r))^{rn}$. The suffix has the same rank law. The union bound gives

$$
0\le E_{\mathrm{bad}}\le 2r\,r^{rn}e^{-n/2}.
$$

For $n\ge r-1$ let $m=n-r+1$. The empty rectangle has one tableau, so $H(r,0)=1$. Make an independent $\mathrm{Bin}(rm,1/2)$ cut in a uniform ordinary $r$ by $m$ tableau. The cut shapes $\mu$ are weakly decreasing and correspond bijectively to strict tuples in $\{0,\ldots,n\}$ via $`x_i=\mu_i+r-i`$. The reversed complement has shifted coordinates $`n-x_r,\ldots,n-x_1`$. Applying the ordinary dimension formula to both shapes, the unnormalized count at this cut is

$$
\frac{(rm)!}{2^{rm}(n!)^r}\,\Delta(x)^2\prod_i\binom{n}{x_i}.
$$

The sum is $H(r,m)$ by construction. Denote this probability measure by $`\mathbb P_*`$, with expectation $`\mathbb E_*`$. It is the symmetric Krawtchouk ensemble. Write $`y_i=x_i-n/2`$. The ordinary rectangle formula $`H(r,n)=(rn)!\prod_{i=0}^{r-1}i!/(n+i)!`$ gives the identity

$$
R(r,n)=P_r(1/n)\,\mathbb E_*F+\frac{4^c E_{\mathrm{bad}}}{H(r,n)},\qquad
F=\prod_{i<j}\left(1-\frac{(y_i+y_j)^2}{n^2}\right)^{-1},\qquad
P_r(t)=\prod_{i=0}^{r-1}\prod_{j=0}^{r-2}\bigl(1+(i-j)t\bigr).
$$

Indeed, after division by the ordinary counts, the ratio of the two factorial constants is $`\prod_i(n+i)!/(m+i)!`$, and scaling the shifted pair denominators contributes $n^{-2c}$. Also, $`p_1=\sum_i y_i`$ is exactly the ordinary cut rank minus $rm/2$, so $`p_1`$ has the law of a centered $\mathrm{Bin}(rm,1/2)$ variable. [Earlier binomialized rectangle law, Nazarov–Postnova–Scrimshaw §5](https://arxiv.org/abs/2111.12426)

When $r=o(n)$, the linear terms of $`\log P_r(1/n)`$ sum to $c/n$, and the sum of squared arguments is $O(r^4/n^2)$. Thus $`\log P_r(1/n)=c/n+O(r^4/n^2)`$. The balanced multinomial coefficient $(rn)!/(n!)^r$ is the largest coefficient in $`(z_1+\cdots+z_r)^{rn}`$. There are at most $(rn+1)^r$ coefficients, and the hook factors give

$$
\frac{r^{rn}}{H(r,n)}\le (rn+1)^r(n+r)^c.
$$

It follows that $`4^cE_{\mathrm{bad}}/H(r,n)`$ is exponentially small in $n$ throughout $r^2\log n=o(n)$, which includes the cubic scale.

## Moments and the large-coordinate tail

For the weight $w(x)=2^{-n}\binom nx$, let $`q_k(x)`$ be the $k$th elementary symmetric function of $x$ signs equal to $+1$ and $n-x$ signs equal to $-1$. With independent fair signs, distinct square-free sign monomials are orthogonal. Thus $`q_k/\sqrt{\binom nk}`$ are orthonormal. Multiplying by $y=x-n/2$, half the sum of the signs, adds or removes one sign from each monomial. In this orthonormal basis multiplication by $y$ is a symmetric tridiagonal matrix $J$ with diagonal zero and squared edge weights

$$
a_k^2=k(n+1-k)/4,
$$

where edge $k$ joins degrees $k-1$ and $k$. Use $`a_0=a_{n+1}=0`$. The recurrence also shows that $`q_k`$ has degree $k$. If $P$ projects to degrees $0,\ldots,r-1$, the squared minors of the first $r$ orthonormal polynomial columns, after multiplying the row at $x$ by $\sqrt{w(x)}$, are precisely the probabilities of the sets of sites. Their sum is one by Cauchy–Binet and their common Vandermonde factor gives the weights above.

For any real function $g$ on the centered sites this same identity gives

$$
\mathbb E_*\exp\left(t\sum_i g(y_i)\right)
=\det\nolimits_{\mathrm{ran}P}\bigl(I+P(e^{t g(J)}-I)P\bigr).
$$

The coefficients through degree two in the logarithm give mean $\mathrm{tr}(Pg(J)P)$ and variance $\mathrm{tr}(Pg(J)(I-P)g(J)P)$. Put $`p_2=\sum_i y_i^2`$. The diagonal of $J^2$ gives the mean below. For the variance the only exits are from degree $r-2$ to degree $r$ and from $r-1$ to $r+1$, with an exit of weight zero if the destination lies beyond degree $n$.

$$
\mathbb E_*p_2=\frac{r^2n}{4}-\frac{r(r-1)(2r-1)}{12},
\qquad
\mathrm{Var}_*(p_2)=a_{r-1}^2a_r^2+a_r^2a_{r+1}^2.
$$

The centered binomial gives $`\mathbb E_*p_1^2=r(n-r+1)/4`$. The total of the squared pair sums is

$$
h=\sum_{i<j}(y_i+y_j)^2=(r-2)p_2+p_1^2.
$$

In particular $`\mathbb E_*h/n^2=r^3/(4n)+O(r^2/n+r^4/n^2)`$. The variance of $`(r-2)p_2/n^2`$ is $O(r^4/n^2)$. When $r^3/n\to\lambda<\infty$, this tends to zero and $`\mathbb E_*p_1^2/n^2=O(r/n)\to0`$. Chebyshev's and Markov's inequalities give convergence of $h/n^2$ to $\lambda/4$ in probability.

Let $`Y=\max_i|y_i|`$. For integer $k\ge1$, the mean identity with $g(y)=y^{2k}$ gives $`\mathbb E_*\sum_i y_i^{2k}=\mathrm{tr}(PJ^{2k}P)`$. Each closed walk contributing to this trace uses at most $r+2k$ as an edge index. Its crossings of each edge occur in pairs, and each pair contributes at most $n(r+2k)/4$. There are at most $4^k$ step sequences for each starting degree. Thus

$$
\mathbb E_*\sum_i y_i^{2k}\le r[n(r+2k)]^k.
$$

For $L^2/n\ge\max(32,16r)$ choose $k=\lfloor L^2/(16n)\rfloor$. Then $k\ge L^2/(32n)$ and $n(r+2k)/L^2\le 3/16$. Consequently, for $a=\log(16/3)/32>0$,

$$
\mathbb P_*(Y\ge L)\le r e^{-aL^2/n}.
$$

## Reciprocal factors and the cubic limit

Let $`L_0=A\sqrt{n(r+\log n)}`$ with a sufficiently large fixed $A$. Throughout $r^2\log n=o(n)$, eventually $`L_0<n/4`$. Partition $`L_0<Y\le n/4`$ into intervals starting at $`L=2^jL_0`$ and ending at $\min(2L,n/4)$. On such an interval each squared pair sum divided by $n^2$ is at most $1/4$. Since $-\log(1-s)\le 4s/3$ for $0\le s\le1/4$, one has $\log F\le Cr^2 L^2/n^2$ for an absolute $C$. Eventually $Cr^2/n\le a/2$, so the expectation of $F$ on this interval is at most $r e^{-aL^2/(2n)}$. The sum over all intervals is $O(n^{-3})$ upon increasing $A$. Indeed, the exponents grow by a factor of four, the first exponent is at least $(aA^2/2)\log n$, and $r\le n$.

For any distinct integer sites the pair sum is between $1$ and $2n-1$. Each reciprocal factor is at most $n^2/(2n-1)\le n$. Hence the expectation on $Y>n/4$ is at most $n^c r e^{-an/16}$, exponentially small in the same range. This bound applies even when near-extremal pairs occur at both ends of the lattice.

For $r^3/n$ bounded, the good event $`Y\le L_0`$ has probability tending to one. There $`\log F=h/n^2+O(r^2L_0^4/n^4)`$, with an error tending to zero, by the quadratic Taylor bound for $-\log(1-s)$. Also $`\log F=O(r^2L_0^2/n^2)=O(1)`$ there. The bounded good-event integrand converges in probability to $e^{\lambda/4}$ and therefore so does its expectation. The two discarded tails tend to zero. Since $`P_r(1/n)\to 1`$ and the exceptional cut term tends to zero, the first conclusion follows.

## Logarithmic estimate

Set $`U=(r-2)p_2/n^2`$ and $`V=p_1^2/n^2`$. Since $-\log(1-s)\ge s$ for $0\le s<1$, Jensen's inequality gives $`\log\mathbb E_*F\ge\mathbb E_*(U+V)`$. Combined with the nonnegative exceptional term and the prefactor estimate, this proves the claimed lower limit for every $r\to\infty$ with $r=o(n)$.

For the upper bound assume $r\to\infty$ and $r^2\log n=o(n)$. On $`Y\le L_0`$ one has $`\log F\le(1+\epsilon_n)(U+V)`$ with $`\epsilon_n=O((r+\log n)/n)=o(1)`$. Define the clipped site function $`f(y)=(r-2)\min(y^2,L_0^2)/n^2`$. It agrees with the summands of $U$ on this event, and $`\|f\|_\infty=O(r(r+\log n)/n)=o(1)`$. With $`t=2(1+\epsilon_n)`$, Cauchy–Schwarz bounds the good-event expectation of $F$ by

$$
\left(\mathbb E_*e^{t\sum_i f(y_i)}\right)^{1/2}
\left(\mathbb E_*e^{tV}\right)^{1/2}.
$$

The first expectation is $\det(I+B)$, where $B$ is the compression of multiplication by $e^{tf}-1$ in the orthonormal polynomial basis. Since $B$ is positive semidefinite, $\log\det(I+B)\le\mathrm{tr}B$. The trace is $`\mathbb E_*\sum_i(e^{tf(y_i)}-1)\le t(1+o(1))\mathbb E_*U`$ by the uniform smallness of $tf$ and $0\le f(y)\le(r-2)y^2/n^2$.

For the other factor put $b=rm$. The centered binomial has the same law as half the sum of $b$ independent fair signs. Its moment generating function is bounded by $e^{bs^2/8}$ at real $s$ since $\cosh(s/2)\le e^{s^2/8}$. Applying Markov's inequality at $s=4u/b$ gives $`\mathbb P_*(|p_1|>u)\le 2e^{-2u^2/b}`$. Integration gives

$$
\mathbb E_* e^{tV}=1+\int_0^\infty t e^{ts}\mathbb P_*(V>s)\,ds
\le 1+\frac{2t}{2n^2/b-t}
=1+O(r/n).
$$

Here the denominator is eventually positive because $r=o(n)$. The logarithm of the good-event upper bound is at most $(1+o(1))r^3/(4n)$, using the explicit mean of $`p_2`$ and $r/n=o(r^3/n)$. The discarded expectation is $O(n^{-3})$ plus an exponentially small term. We can add these to an upper bound of size at least one and then take a logarithm with extra error at most $O(n^{-3})$. The prefactor contributes $O(r^2/n+r^4/n^2)=o(r^3/n)$. After this multiplication an exponentially small exceptional term still changes the upper bound on the logarithm by $o(r^3/n)$, since $`P_r(1/n)=e^{o(1)}`$ in this range. This proves the logarithmic equivalent also when $r^3/n\to0$.

## Prior work and checks

Hardin defined and tabulated the source counts in 2010. Sun's 2015 preprint and 2017 paper give exact recurrences for three rows and several fixed widths. Vera López and collaborators gave shifted-tableau decompositions and fixed cases in 2017. Chan's preprint, first posted in 2018, develops transfer matrices and asymptotics when the repeated strip pattern is fixed. Dal Zovo's 2026 preprint identifies the same strip counts with closed walks in open TASEP. The Krawtchouk ensemble and its moment methods predate the argument here. The estimates above concern the ratio to the ordinary rectangular count as the two dimensions vary together. [Hardin](https://oeis.org/A181196) · [Sun](https://arxiv.org/abs/1506.07256) · [Vera López et al.](https://doi.org/10.1016/j.laa.2017.05.027) · [Chan](https://arxiv.org/abs/1803.05594) · [Dal Zovo](https://arxiv.org/abs/2605.29520) · [Ensemble moments](https://arxiv.org/abs/1907.12884)

The companion [independent checks](independent_checks.py) enumerate cut weights directly from the cell posets and check both variance terms, the complete binomial rank law and the behavior at the two endpoints in small cases. The README gives the replay command.
