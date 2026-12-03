# The four-deletion sign quotient is eventually positive along roots tending to zero

## Source and exact scope

Ma–Wang’s 2026 Remark 1 concerns interlacing for the equal-weight four-deletion comparison. Write $A_{k,i}(x)$ for the polynomial counting internal descents after deleting $i$ distinct barred labels from Jacobi–Stirling words, summed equally over the deletion sets. The order is $\bar1<1<\bar2<2<\cdots$. Each entry between the two copies of an unbarred label is greater than that label. The polynomial counting the terminal descent is $xA_{k,i}(x)$. [Ma–Wang, Remark 1](https://arxiv.org/html/2610.03111v1#S4)

Set $P_n=A_{n,0}$ and $B_n=D_{3n-1}A_{n+1,4}$, where $D_L f=(1+Lx)f+x(1-x)f'$.

**Theorem.** For any sequence of integer ranks $n_j\to\infty$ and negative roots $\alpha_j$ of $P_{n_j}$ such that $\alpha_j\to0$, the quotient
$$
\frac{B_{n_j}(\alpha_j)}{(-\alpha_j)P'_{n_j}(\alpha_j)\binom{n_j+1}{4}}
$$
is strictly positive for all sufficiently large $j$. The proof writes $n$ and $\alpha$ for the rank and root along this sequence.

## Proof

### Source identities

By the source diagonal identity, the coefficients of $x^{m-1}$ in $P_n/(1-x)^{3n+1}$ and $B_n/(1-x)^{3n+1}$ are $h_n(r^2:r\le m)$ and $m[y^4]h_{n+1}(r(r+y):r\le m)$. Here $h_N$ denotes the degree-$N$ complete homogeneous polynomial. The second identity follows by applying $x\partial_x$ to $xA_{n+1,4}/(1-x)^{3n}$, then removing $x$. The simple negative zeros of $P_n$ and their reviewed theta-window estimates are in the [earlier theta-window proof](https://github.com/Toolbloxindex/solved-problems/blob/v1.28.0/results/gessel-lin-zeng-near-zero-theta-window/PROOF.md).

For $\lambda_r=r(r+y)$, the same partial fraction has differences $\lambda_r-\lambda_h=(r-h)(r+h+y)$. Factoring them gives the following identity near $x=y=0$:

$$
\mathcal H_N(x,y)=\sum_{m\ge1}h_N(\lambda_1,\ldots,\lambda_m)x^{m-1}
 =\sum_{r\ge1}
 \frac{(2r+y)\Gamma(r+1+y)\lambda_r^{N+r-1}}
      {\Gamma(r)\Gamma(2r+1+y)}
 x^{r-1} {}_0F_1(;2r+1+y;-\lambda_r x).
$$

Indeed the top term corresponds to $m=r$; adding $a=m-r$ multiplies it by $(-\lambda_r x)^a/(a!(2r+1+y)_a)$. The same absolute summation as in the unmarked case justifies the interchange on a sufficiently small fixed bidisk. The actual partner numerator over its common denominator is $[y^4](1+x\partial_x)\mathcal H_{n+1}(x,y)$, so the insertion acts on the hypergeometric amplitude as well as its monomial.

For $x=-h=-e^{-L}$, use $K(r,y)={}_0F_1(;2r+1+y;hr(r+y))$. After removing the monomial, the insertion is $rK+h\partial_hK$. The exact rank-change multiplier before the insertion, relative to the unmarked pivot prefactor, is

$$
r^2(1+y/(2r))\frac{\Gamma(r+1+y)\Gamma(2r+1)}
 {\Gamma(r+1)\Gamma(2r+1+y)}(1+y/r)^{n+r}.
$$

Set $H=\sqrt{1+h}$, $v_*=(H-1)/\sqrt h$, $f_h(v)=2\sqrt h\,v+2\log(1-v^2)$, $\chi=f_h(v_*)=2(H-1)+2\log(2/(1+H))$, $\Lambda=L-2+2\log2-\chi$, and $u=2n+1/2$. Expanding the exponential and taking beta moments gives

$$
K(r,y)=\frac{\Gamma(2r+1+y)}{\sqrt\pi\,\Gamma(2r+1/2+y)}
 \int_{-1}^{1}(1-v^2)^{2r+y-1/2}e^{2\sqrt{hr(r+y)}\,v}\,dv.
$$

The positive real saddle is $v_*$. By Stirling in a closed right sector, the raw pivot integrand is $r^{u-1}e^{-\Lambda r}A(r)/\sqrt\pi$ with $A(r)=H^{-1/2}(1+O(1/|r|))$ at large $|r|$, using the Euler estimate below. The three raw integrands in the proof are the pivot, the partner normalized by $\binom{n+1}4$, and the negative logarithmic derivative of the pivot.

### Complex Euler remainder by a real Gaussian coordinate

Fix a closed right sector strictly inside $|\arg r|<\pi/2$, $0\le h\le h_0$ with $h_0$ small, and $|y|\le1/4$. A separate derivation of the Euler estimate uses

$$
z=\mathop{\mathrm{sgn}}\nolimits(v-v_*)\sqrt{\chi-f_h(v)} .
$$

On a neighborhood of $v_*$ this coordinate and its inverse have uniformly bounded derivatives of each fixed order, by the nondegenerate Hessian and compactness in $\sqrt h$. Use a symmetric fixed $z$-interval inside that neighborhood. The exact residual amplitude before the change of variables is

$$
(1-v^2)^{y-1/2}
  \exp\!\left(2\sqrt h\,r\big(\sqrt{1+y/r}-1\big)v\right).
$$

Its first two $v$-derivatives are bounded on the local interval, and its value at $v_*$ differs from $(1-v_*^2)^{-1/2}e^{y\chi/2}$ by relative $O(1/|r|)$. In the new coordinate the linear Taylor term integrates to zero. The quadratic remainder has absolute integral $O(|r|^{-3/2})$ against $e^{-rz^2}$ by $\Re r\gg |r|$; the exact Gaussian integral has magnitude $\sqrt\pi|r|^{-1/2}$. Outside the local interval the real exponent loses $c\Re r$, with an integrable endpoint factor bounded by a constant times $(1-v^2)^{-3/4}$. The complex gamma prefactor is $(2r/\pi)^{1/2}(1+O(|r|^{-1}))$. Combining it with $dv/dz(0)=\sqrt{2/(-f_h''(v_*))}$ yields $H^{-1/2}$, using $-f_h''(v_*)=4(1+v_*^2)/(1-v_*^2)^2$. This proves the relative Euler error without expanding the cubic part of the exponent. Inserting the bounded amplitude $v$ in the same calculation gives $v_*+O(1/|r|)$ after division by the first integral. Multiplication by $\sqrt{h r(r+y)}$ then proves $h\partial_h K/K=r(H-1)+O(1)$, uniformly even at $h=0$.

For the fourth coefficient take the fixed circle $|y|=c r_0/n$ on a fixed fractional $r$-disk about the real or either rotated center, where $r_0=u/\Lambda$. These disks can be chosen with a fixed sector margin and $|r|\asymp r_0$ and slightly enlarged before applying Cauchy. The gamma rank ratio contributes $2^{-y}(1+O(|y|/|r|))$, and
$(1+y/r)^{n+r}=e^{ny/r}(1+O(r_0/n+n^{-1}))$.
The Euler factor and its insertion therefore make the full pre-extraction multiplier

$$
Hr^3e^{ny/r}\left(1+O(r_0/n+r_0^{-1})\right).
$$

Here the exponential $e^{y\chi/2}$ is included in the $O(r_0/n)$ term. The normalized contribution of the error on this fixed marker circle is at most
$O(r_0^3(r_0/n+r_0^{-1})(n/r_0)^4/\binom{n+1}4)=O(n^{-1}+r_0^{-2})$.
The main term is $H/r$ times $n^4/(24\binom{n+1}4)=1+O(1/n)$. The pivot amplitude is nonzero on the enlarged disks by the relative Euler estimate. Thus Cauchy in $r$ divides the total multiplier error by $r_0$, giving $O(1/(nr_0)+r_0^{-3})$ for its derivative. This is uniform for all Fourier sequences $\Lambda\to\infty$, $\Lambda\ll\sqrt{n/\log n}$, including fixed multiples of the upper scale.

### Poisson summation at the origin

Take the raw unmarked summand with $h^r$ in place of $x^{r-1}$, and use the corresponding raw normalized marked summand with $rK+h\partial_hK$. The actual source series at $x=-h$ are the alternating sums of these two summands, both multiplied by $-h^{-1}$ if the signs are $(-1)^r$. They share the polynomial denominator $(1-x)^{3n+1}$. At a literal pivot both derivatives of these common exterior factors multiply the vanishing pivot sum. Thus the denominator in the sign quotient is obtained by applying $-h\partial_h$ to the raw pivot summand. Its multiplier is $-r-h\partial_h\log K(r,0)$, with expansion $-Hr+O(1)$. In particular the multiplier used with the raw sum has no extra $+1$; that term in the logarithmic derivative of the unscaled series cancels at the root.

For a check at the origin, set the marker $y=rz$, with $z$ in a small fixed disk at fixed $n$. The gamma prefactor is $(2+z)r^2(1+O(|r|))$, the rank power is $r^{2n}(1+z)^n(1+O_n(|r\log r|))$, and the marked insertion is $r(1+O(|r|))$. Extracting the $z^4$ coefficient and multiplying by $r^{-4}$ gives the raw normalized marked summand

$$
r^{2n-1}\left(2-\frac4{n+1}+O_n(|r\log r|)\right).
$$

The leading constant follows from $2\binom n4+\binom n3$ divided by $\binom{n+1}4$. The unmarked raw summand instead starts at $2r^{2n}$. These powers hold on a fixed right sector, and Cauchy disks of radius proportional to $r>0$ give integrable first and second derivatives there on the real line. The large-radius Euler bound and the positive Laplace rate give integrable derivatives at infinity by fixed-width Cauchy disks. Extension by zero therefore has continuous first derivative and integrable second derivative. It is enough to periodize with period two. The difference of the periodization at 0 and 1 removes even Fourier coefficients and multiplies odd coefficients by two, canceling the factor $1/2$ from the period. This gives the exact odd-frequency sum, with absolute convergence from the two derivative bounds.

### Relative Fourier evaluation

Fix a sufficiently large constant $B$ and work with $\Lambda\to\infty$ and $\Lambda\le (2/B)\sqrt{n/\log n}$. Let $R$ denote the ratio of normalized marked and unmarked raw summands on the local saddle disks. Denote the negative derivative multiplier by $S=-r-h\partial_h\log K(r,0)=-Hr+O(1)$. Subtract $R(r_0)$ times the full raw pivot sum from the partner and subtract $S(r_0)$ times the full raw pivot sum from the derivative, with $r_0=u/\Lambda$. Both subtractions vanish at a literal root.

For positive frequency $\omega$ rotate into the upper sector, so $|e^{i\omega r}|=e^{-\omega\Im r}\le1$ on joining arcs. All connectors at zero vanish by the endpoint powers. At infinity the sector Euler bound gives the factor $e^{-\Lambda\Re r}$ and at most polynomial growth apart from that exponential. For negative frequencies use conjugacy. At $+\pi$ use $r=v/(\Lambda-i\pi)$ for real $v>0$, leaving exactly a shape-$u$ gamma integral with baseline $\Gamma(u)(\Lambda-i\pi)^{-u}$ after removing $1/\sqrt\pi$. At higher positive frequencies choose the common angle $\tan\theta=2\pi/\Lambda$, so $D_\omega=\Lambda\cos\theta+\omega\sin\theta$ is the effective decay rate. The higher frequency sum for a fixed shifted gamma power is at most its two-sided first term times $1+D_{3\pi}/(2\pi\sin\theta\,(u-c-1))$, for rate power $-u+c$, by integration of a decreasing arithmetic power tail.

### Uniform error at the theta boundary

The same Euler representation works throughout the Fourier band as $h\to0$, including the boundary where $\Lambda\asymp\sqrt{n/\log n}$. Write $r_0=u/\Lambda$, $r_+=u/(\Lambda-i\pi)$. On the fractional saddle disk the error $E=R-H/r$ satisfies $|E'|\ll 1/(nr_0)+r_0^{-3}$. Since $|r_+-r_0|\ll r_0/\Lambda$, its centered difference is

$$
O\!\left(\frac1{n\Lambda}+\frac{\Lambda}{n^2}\right)=o(1/n).
$$

The rotated gamma mean absolute displacement costs $O(\Lambda/n^{3/2})$ for the marked term, at most $O(1/(n\sqrt{\log n}))$ up to the upper Fourier boundary. The derivative's relative displacement is $O(\Lambda/\sqrt n)$ there. These estimates use the actual first-mode amplitude after factoring out the baseline gamma integral. Fixed fractional gamma tails are exponentially small, with polynomial factors from the global bounds below.

On any of the rotation rays, write $s=|r|$. The small marker circle $|y|=c s/(n+s)$ bounds $(1+y/r)^{n+r}$ uniformly. The normalized fourth extraction costs $O((s^{-1}+n^{-1})^4)$, including the binomial normalization. For $s\ge1$ the rank factor is $O(s^2)$, the gamma ratio is bounded, and the Euler insertion costs $O((1+s)e^{\chi\Re r})$. For $s\le1$ the exact prefactors are bounded by the powers $s^{2n}$ for the pivot and $s^{2n-1}$ for the normalized marker, uniformly on the rays. Centering costs at most $O(n)$ for the derivative and $O(1)$ for the normalized marker. Thus all mode tails can be bounded by fixed gamma moments and fixed polynomial factors in $n$, after pulling out $e^{-\Lambda\Re r}$. For example

$$
\frac{D_{3\pi}}{|\Lambda-i\pi|}
 =\frac{1+6a}{\sqrt{(1+4a)(1+a)}},
 \qquad a=\frac{\pi^2}{\Lambda^2}.
$$

Its logarithm is $7a/2+O(a^2)$. Since $u/\Lambda^2\ge (B^2/2+o(1))\log n$ at the upper boundary, any of these fixed polynomial losses is absorbed by choosing $B$ sufficiently large. The arithmetic frequency tail factor is bounded there via $D_{3\pi}/((u-c-1)\sin\theta)=O(\Lambda^2/n)$. The indexed theta location at $j=\lfloor 2B\sqrt{n\log n}\rfloor$ remains a factor two inside the upper boundary. This confirms the uniform centered error on the Fourier side and covers the join by the reviewed theta sign on the other side.

Let $I$ be the positive-frequency pivot integral in the common normalization with $1/\sqrt\pi$ removed and write $M_*=|\Gamma(u)(\Lambda-i\pi)^{-u}|(1+h)^{-1/4}$. Gamma rotation and the sector estimates give $|I|\sim M_*$. At a literal pivot the two conjugate integrals sum to zero up to higher-mode error, so $\Re I=o(M_*/n)$ and $|\Im I|\sim M_*$. Write $r_+=u/(\Lambda-i\pi)$, $r_0=u/\Lambda$. Compare the centered multiplier with its value at $r_+$ under the gamma expectation, retaining the $O(\sqrt n/\Lambda)$ mean absolute fluctuation. For the partner this costs $o(1/n)$; for the derivative it costs $o(\Im r_+)$. The leading imaginary parts are $-H\pi/u$ for $R(r_+)-R(r_0)$ and $-H\Im r_+$ for $S(r_+)-S(r_0)$, up to lower-order errors. The real parts of the two leading centered multipliers contribute only against the negligible $\Re I$. For the partner and negative derivative, the leading real sums are respectively $2(H\pi/u)\Im I$ and $2H\Im r_+\,\Im I$, up to the same common normalization. Their ratio is $(1+o(1))(\Lambda^2+\pi^2)/u^2>0$. This argument uses a literal root and needs no indexing of the two Fourier phases.

### Matching at the same indexed poles

Write $T_m=m^{2n}Z_m=2m^{2n+2m}/(2m)!$ for the top-label approximation in the earlier theta proof. On a window $a\sqrt{n\log n}\le j\le b\sqrt{n\log n}$ with $0<a<b<\infty$ fixed, the geometric-tail bounds give $p_m/T_m=1+o(1)$ uniformly for $m=j,j+1$. The reviewed local disk locates the literal pole at $h=-\alpha_{n,j}=(p_j/p_{j+1})(1+o(1))$. Taking logs and using the exact top-term ratio gives

$$
L=(2n+2j)\log(1+1/j)-
   \log\!\left(\frac{(2j+1)(2j+2)}{(j+1)^2}\right)+o(1)
   =2n/j+2-2\log2+o(1).
$$

In particular $\Lambda=L-2+2\log2-\chi=2n/j+o(1)$. Once $B$ is chosen for the omitted-mode bound, take $a=3B/2,\ b=2B$, so these literal poles lie strictly inside the Fourier range. At the same poles both estimates are for $B_n(\alpha)/[(-\alpha)P_n'(\alpha)\binom{n+1}4]$. The Fourier answer $(1+o(1))(\Lambda^2+\pi^2)/(2n+1/2)^2$ is $(1+o(1))/j^2$, and the reviewed theta answer is $(1+o(1))/[j(j+1)]$. Their leading constants agree. As a separate check, the Fourier loss relative to the real gamma value is

$$
\left(1+\pi^2/\Lambda^2\right)^{-(2n+1/2)/2}
 =\exp(-\pi^2 j^2/(4n)+o(1)),
$$

matching the exponential factor of the theta derivative product. This compares relative damping only, since the two methods factor out different unmarked scales.

The two regimes exhaust the claim: $\Lambda\to\infty$ whenever $\alpha_n\to0$. If a root lies above the upper Fourier boundary in $\Lambda$, then it is nearer zero than the literal root at $j_b=\lfloor 2B\sqrt{n\log n}\rfloor$ and lies within the reviewed theta window. Indeed $\Lambda$ decreases strictly with $h=-\alpha$. Inside the boundary the Fourier calculation applies directly at that same literal root. Each regime yields eventual strict positivity on its subsequence.

## Verification

[Verification record](https://github.com/Toolbloxindex/solved-problems/blob/v1.39.0/results/gessel-lin-zeng-moving-near-zero/WrittenVerification.json) · [Independently reviewed written proof](https://github.com/Toolbloxindex/solved-problems/blob/v1.39.0/results/gessel-lin-zeng-moving-near-zero/PROOF.md)
