# A near-zero interlacing window for four Jacobi–Stirling deletions

Use the reduced descent polynomials $`A_{k,i}`$ of Ma–Wang, with equal
weight on all sets of $`i`$ deleted barred labels. Set $`P_n=A_{n,0}`$,
$`B_n=D_{3n-1}A_{n+1,4}`$, where
$`D_L=(1+Lx)+x(1-x)\partial_x`$. Write $`\alpha_{n,j}`$ for the
$`j`$-th negative zero of $`P_n`$ counted from zero. Then for every
fixed $`b>0`$, uniformly for $`1\le j\le b\sqrt{n\log n}`$,

```math
\frac{B_n(\alpha_{n,j})}
 {(-\alpha_{n,j})P_n'(\alpha_{n,j})\binom{n+1}4}
 =\frac{1+o(1)}{j(j+1)}.
```

In particular, for all sufficiently large $`n`$, each consecutive
gap with both endpoints in this range contains a zero of $`B_n`$.
The rank threshold may depend on $`b`$.
[Ma–Wang, Remark 1](https://arxiv.org/html/2610.03111v1#S4)

## Forward coefficients and marking

Put $`N=n+1`$. In the series with common denominator
$`(1-x)^{3n+1}`$, write $`p_m`$ and $`a_m`$ for the coefficients of
$`x^{m-1}`$ for $`P_n`$ and $`B_n`$, respectively. The source diagonal
identity gives

```math
p_m=h_n(r^2:r\le m),\qquad
 a_m=m[u^4]h_N(r(r+u):r\le m).
```

Indeed $`x\partial_x`$ on the series with the unreduced numerator
$`xA_{N,4}(x)`$ multiplies its coefficient of $`x^m`$ by $`m`$.
After removing the common factor $`x`$, the insertion is $`D_{3n-1}`$.
The denominator exponent increases from $`3n`$ to $`3n+1`$.
The zeros of $`P_n`$ are simple and negative by the undeleted
insertion chain. Equivalently, its compact transform is generated
by successive $`(1-\kappa t)+t(1-t)\partial_t`$ with $`\kappa>1`$.
The logarithmic root equation decreases from positive to negative
infinity on each gap, including the two intervals at the ends.

For a fixed $`m`$, let $`K_r`$, $`1\le r<m`$, be independent geometric
counts with ratios $`p_r^*=(r/m)^2`$, and let $`K=\sum_{r<m}K_r`$.
Separating the occurrences of $`m`$ gives

```math
p_m=m^{2n}Z_m\Pr(K\le n),\qquad
 Z_m=\prod_{r<m}(1-p_r^*)^{-1}=\frac{m^{2m-1}}{(2m-1)!}.
```

After removing $`m^{2n-1}Z_m`$ from $`a_m`$, the remainder is the
expected elementary symmetric sum of order four of $`N`$ entries
$`m/r`$, with $`K_r`$ entries of type $`r<m`$ and $`N-K`$ entries
of type $`m`$, restricted to $`K\le N`$. Expand each entry as
$`1+(m/r-1)`$. For $`\ell`$ excess factors, the untruncated expected
elementary symmetric sum of those factors is
$`h_\ell(f_r:r<m)`$, where $`f_r=r/(m+r)`$. Indeed
$`\mathbb E\binom{K_r}{k}=(p_r^*/(1-p_r^*))^k`$, and multiplying
by $`(m/r-1)^k`$ changes this power to $`f_r^k`$.
The binomial choice of the other entries is $`\binom{N-\ell}{4-\ell}`$.

For $`m\ge2`$, the tilt $`1/(4m)`$ gives
$`\mathbb E e^{K/(4m)}\le m^{O(1)}`$. To verify it, the tilted
geometric denominators are bounded below by a constant times
the original ones, since $`1-p_r^*\ge1/m`$. The total original
mean is $`O(m\log m)`$, and integrating the mean up to the tilt
gives the bound. At $`m=1`$ the sum is empty. The discarded
$`\ell`$-th excess moment is bounded by
$`m^\ell\mathbb E[K^\ell{\bf1}_{K>n}]`$, exponentially small
up to polynomial factors for $`m\le 2b\sqrt{n\log n}+2`$
by the smaller tilt $`1/(8m)`$. Define $`R_m=a_m/(\binom N4 p_m)`$.
In that range $`R_m`$ equals, up to this exponentially small error,

```math
\frac1m\sum_{\ell=0}^{4}
 \frac{\binom{N-\ell}{4-\ell}}{\binom N4}\,h_\ell(f_r:r<m).
 \tag{1}
```

For every $`m`$, including those outside the range, the untruncated
upper majorants for $`p_m`$ and $`a_m/\binom N4`$ are
$`m^{2n}Z_m`$ and $`m^{2n-1}Z_m(1+O(m/n))^4`$, respectively.
Here the latter follows by bounding $`h_\ell(f_r:r<m)\le m^\ell`$;
the constants are absolute.

## Centering at the adjacent terms

Set $`r_j=p_j/p_{j+1}`$, let $`x=-r_j u`$, and divide the pivot series
by $`p_jx^{j-1}`$. Its $`k`$-th Laurent term has coefficient
$`(-1)^k(p_{j+k}/p_j)r_j^k`$. Write $`F`$ for this Laurent
series and $`G`$ for the similarly normalized partner after dividing
by $`\binom N4`$ and subtracting $`R_j`$ times the pivot. Thus the
terms of $`G`$ have the extra factor $`R_{j+k}-R_j`$.
At a zero of $`F`$ the claimed quotient is exactly $`G/(-\mathcal D F)`$,
where $`\mathcal D=u\,d/du`$. The derivative of the removed monomial
and the common denominator make no contribution at a zero.

The consecutive ratios of $`Z_m`$ are bounded above and below by
positive constants. Thus the undeleted terms beyond the adjacent pair
$`m=j,j+1`$ are bounded geometrically on $`r_j/2\le |x|\le2r_j`$,
when $`j=o(\sqrt n)`$. The common ratio can be taken as
$`\tau=O(\exp(-a n/(j+1)^2))`$ for an absolute $`a>0`$.
For the upper tail, the first relative power factor is
$`(1-1/(j+1)^2)^{2n}`$, and later ratios decrease. The lower
tail has the same bound walking down in $`m`$.
The upper majorants above apply even beyond the range in (1).
They have bounded adjacent correction factors, and multiplication by
$`|m-j|`$ preserves geometric summability. On $`j/2<m\le2j+2`$,
equation (1) gives
$`|R_m-R_j|=O(|m-j|/j^2+1/n)`$.
Below this interval use bounded ratios and at least
$`\lceil j/2\rceil`$ steps of suppression. Above it use the marked
upper majorant and the unmarked majorant times $`R_j`$.
The suppression in both outer ranges absorbs the factor $`j^2`$,
since $`j^2\tau^{\lceil j/2\rceil-1}`$ is bounded for $`\tau\le1/2`$.
The centered partner tails are therefore $`O(\tau/j^2)`$ relative
to the first main term. The two circles give $`j-1,j`$ roots by
comparison with their dominant monomials. At the $`j`$-th root the
adjacent terms cancel up to $`O(\tau)`$, the centered negative
derivative is $`1+O(\tau)`$, and the centered partner is
$`1/[j(j+1)]+O(1/n+\tau/j^2)`$. This proves the equivalent for
$`j=o(\sqrt n)`$, including fixed $`j`$.

## Relative theta approximation

For $`j/\sqrt n`$ bounded away from zero and
$`j\le b\sqrt{n\log n}`$, put $`\lambda=2n/j^2`$, $`q=e^{-\lambda}`$.
The comparison series is

```math
\Theta(u)=\sum_{k\in\mathbb Z}(-1)^k u^k q^{k(k-1)/2}
          =(1-u)L_\lambda(u),\qquad
 L_\lambda(u)=\prod_{\ell\ge1}(1-q^\ell)(1-uq^\ell)(1-u^{-1}q^\ell).
 \tag{2}
```

The equality is Jacobi's triple product. The lower bound on
$`j/\sqrt n`$ stays fixed in the estimates below.

Fix an integer $`M>\pi^2b^2/4+1`$ and put $`L=\lceil(\log n)^2\rceil`$.
On the cutoff $`|k|\le L`$ there are polynomials $`V(k)`$, $`W(k)`$
of degree bounded in terms of $`M`$ with the following properties.
The literal pivot coefficient equals its coefficient in (2) times
$`V(k)+O(n^{-M}(\log n)^K)`$, and

```math
j^2(R_{j+k}-R_j)=W(k)+O(n^{-M}(\log n)^K).
```

All coefficients of $`V-1`$ and $`W+k`$ are
$`O(n^{-1/2}(\log n)^K)`$. The fixed exponent $`K`$ may change
between estimates.

For the pivot, subtract the adjacent secant from $`2n\log(j+k)`$.
Its quadratic is $`-\lambda k(k-1)/2`$, and later coefficients start
at $`O(n/j^3)`$. Expanding through degree $`2M+4`$ leaves an error
$`O(n(1+L)^{2M+5}/j^{2M+5})`$.
Stirling's expansion for $`Z_m`$ starts with an affine term and
$`-\frac12\log m`$. Its nonlinear terms after subtracting the secant
start at $`O(j^{-2})`$, and it can be expanded through precision
$`O(j^{-2M-4})`$. The geometric probability errors are exponentially
small up to polynomial factors. Exponentiate the remaining small
polynomial through order $`2M+4`$, with remainder
$`O(n^{-M-5/2}(\log n)^K)`$. This yields $`V`$.

For $`W`$, retain all four excess orders in (1). Each $`h_\ell`$
is a polynomial in the power sums of $`f_r=r/(m+r)`$. Euler–Maclaurin
for the smooth functions $`(x/(1+x))^p`$ gives each power sum a
finite expansion in $`m`$ and $`1/m`$ starting at order $`m`$.
Expand through precision $`O(m^{-2M-10})`$, then expand the powers
of $`j+k`$ through degree $`2M+4`$. An error in one power sum can
gain at most $`O(m^3)`$ from the other factors in the polynomial,
which still leaves the required error after multiplying by $`j^2`$.
For excess order $`\ell\ge1`$, the leading power of $`h_\ell/m`$
is $`m^{\ell-1}`$. Its differenced coefficients after multiplication
by $`j^2`$ and the binomial prefactor are $`O((j/n)^\ell)`$.
The order-zero term $`1/m`$ gives $`-k`$ and corrections
starting at order $`1/j`$. This yields $`W`$.

On $`j/2\le j+k\le2j`$, the log curvature of the pivot power gives
a secant-subtracted exponent at most $`-a k(k-1)/\log n`$ for
some $`a>0`$. Bounded consecutive $`Z_m`$ ratios cost $`O(|k|)`$
in the logarithm. At $`|k|>L`$ this still leaves tails smaller
than any fixed inverse power of $`n`$. Outside the central interval
the boundary terms are $`e^{-\Omega(n)}`$, and outward adjacent
ratios decay at least as fast as $`O(e^{-a n/j})`$.
These estimates apply with a derivative multiplier and with
the marked upper majorant, whose extra polynomial factor has
bounded adjacent ratios. They also apply on the annulus
$`e^{-\lambda/2}\le|u|\le e^{\lambda/2}`$.
Summing the expansions gives

```math
F=V(\mathcal D)\Theta+O(E_n),\quad
 -\mathcal D F=-\mathcal D V(\mathcal D)\Theta+O(E_n),\quad
 j^2G=(VW)(\mathcal D)\Theta+O(E_n),
 \qquad E_n=n^{-M}(\log n)^K.
 \tag{3}
```

The summation of the coefficient errors costs only a power of
$`\log n`$, since $`\lambda^{-1}=O_b(\log n)`$.

On the two annulus circles and the disk $`|u-1|\le a_0\lambda`$
with a sufficiently small fixed $`a_0>0`$, the product satisfies

```math
|L_\lambda(u)|\ge a_1\lambda^{a_2}e^{-\pi^2/(2\lambda)}
```

with positive constants depending at most on the fixed lower
bound for $`j/\sqrt n`$. In fact each of the three products is
bounded below by $`\prod_{\ell\ge1}(1-e^{-\lambda(\ell-1/2)})`$.
For $`f(x)=-\log(1-e^{-x})`$, decreasing on $`x>0`$, the sum of
$`f(\lambda(\ell-1/2))`$ is at most
$`f(\lambda/2)+\lambda^{-1}\int_0^\infty f(x)\,dx`$.
The integral is $`\pi^2/6`$ by integrating the positive
exponential series. This gives the bound.

For fixed-order derivatives, logarithmic differentiation of the
product on $`e^{-3\lambda/4}\le|u|\le e^{3\lambda/4}`$ gives
$`|L_\lambda'/L_\lambda|=O(\lambda^{-1}(1+|\log\lambda|))`$.
Indeed the summands are bounded by a constant times
$`e^{-\lambda(\ell-3/4)}/(1-e^{-\lambda(\ell-3/4)})`$,
which can be summed by splitting at $`1/\lambda`$.
Cauchy's estimate on disks of radius a small constant times
$`\lambda`$ gives fixed-derivative bounds relative to $`\Theta`$
on the counting circles, and relative to $`L_\lambda`$ in the
small disk. To see this, integrate the logarithmic derivative
on each disk to bound the ratio of product values by a power
of $`1/\lambda`$. On the counting circles $`|1-u|\gg\lambda`$.
In the small disk use the factor $`1-u`$ directly.
In both cases the relative derivative bounds are powers of
$`1/\lambda`$.

The polynomial corrections in (3) are therefore relatively
$`o(1)`$ on the counting circles and the small disk boundary.
The absolute error $`E_n`$ is also relatively $`o(1)`$, since
$`e^{-\pi^2/(2\lambda)}\ge n^{-\pi^2b^2/4}`$ and $`|1-u|\gg\lambda`$
on these contours. The theta winding numbers on the inner and
outer circles are zero and one: only the factor $`1-u`$ changes
its winding. Restoring the removed monomial gives $`j-1`$ and
$`j`$ zeros of the literal pivot inside the circles, by the
argument principle. The small disk contains exactly one zero
by Rouché's theorem and lies between the circles. Hence it
contains the literal $`j`$-th root $`u_*`$.

At that root (3) and the disk product bound give
$`|1-u_*|\le n^{-1/2}(\log n)^K+E_n/|L_\lambda(u_*)|`$.
It follows that $`-\mathcal D\Theta(u_*)=L_\lambda(u_*)(1+o(1))`$.
The last two series in (3) have this same leading value, so
the quotient is $`(1+o(1))/j^2`$, equivalent to the claimed
$`(1+o(1))/[j(j+1)]`$ in this regime. Together with the two-term
proof, a subsequence argument gives uniformity: every sequence
of ordinals either has a subsequence with $`j/\sqrt n\to0`$ or
one bounded away from zero. Alternating signs of $`P_n'`$ at
its simple zeros now give the claimed gap signs.

## Prior result and verification scope

The reviewed endpoint proof covers order $`\sqrt{n/\log n}`$
near-zero gaps and a separate far window. The present comparison
uses the equal-weight marked partner and makes no assumption on
preceding ranks. The uniform argument is analytic. Exact finite
tests check the source normalization and signs at several ranks.
The GKP exterior-zero preprint treats neighboring polynomials
of a single recurrence. The comparison here uses a marked partner
of the undeleted sequence. [Reviewed endpoint proof](https://github.com/Toolbloxindex/solved-problems/tree/v1.20.0/results/gessel-lin-zeng-four-deletions-endpoints) ·
[Durán–Pérez–Varona, 2 July 2026](https://arxiv.org/abs/2607.06578)
