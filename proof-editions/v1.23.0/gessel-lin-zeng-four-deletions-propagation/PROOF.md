# A wider exterior guard for the four-deletion comparison

For a positive integer $`r`$ and $`0\le i\le r`$, let $`A_{r,i}(x)`$ count internal descents of Jacobi–Stirling words after deleting $`i`$ barred labels from $`\{\bar1,1,1,\ldots,\bar r,r,r\}`$, weighting every deletion set equally. The order is $`\bar1<1<\cdots<\bar r<r`$, and each letter between the copies of an unbarred label $`h`$ must exceed $`h`$. The original Gessel–Lin–Zeng polynomial is $`xA_{r,i}(x)`$ because it counts the terminal descent. Put $`D_L f=(1+Lx)f+x(1-x)f'`$, $`P_n=A_{n,0}`$ and $`B_n=D_{3n-1}A_{n+1,4}`$. Write $`B\prec P`$ when $`P`$ has simple negative zeros, $`\deg B=\deg P-1`$ and $`B`$ has a zero in each consecutive gap. Ma–Wang's Remark 1 proposes $`B_n\prec P_n`$ for every integer $`n=k-2\ge3`$. It is sufficient for four-deletion real-rootedness at rank $`k`$. [Ma–Wang §4](https://arxiv.org/html/2610.03111v1#S4) · [Gessel–Lin–Zeng Conjecture 15](https://arxiv.org/html/1201.0622v2#S5)

**Theorem.** For every integer $`n\ge 2^{1{,}300{,}000}`$, $`B_{n-1}\prec P_{n-1}`$ implies $`B_n\prec P_n`$.

The earlier conditional theorem starts at $`n\ge2^{2^{23}}`$. The comparison at the new threshold's predecessor remains open. [Earlier propagation proof](https://github.com/Toolbloxindex/solved-problems/blob/v1.22.0/results/gessel-lin-zeng-four-deletions-propagation/PROOF.md)

## Established inputs

Use the source reduction and effective limiting moments of the earlier proof. Let $`M=3n-3`$, $`q=D_M P_{n-1}`$ and $`p=D_M(A_{n,3}+B_{n-1})`$. The insertion recurrence gives $`P_n=D_{M+1}q`$ and $`B_n=D_{M+2}p`$. The proof uses Ma–Wang's three-deletion comparison and the preceding interlacing $`B_{n-1}\prec P_{n-1}`$ to obtain a positive measure $`\mu_n`$ of mass 1. It assigns to $`s=-\alpha/(1-\alpha)`$, at a root $`\alpha`$ of $`q`$, mass proportional to $`p(\alpha)/[(1-\alpha)q'(\alpha)]`$. At a zero $`x`$ of $`P_n`$ put $`t=-x/(1-x)`$. The $`q`$-roots strictly interlace the $`P_n`$-roots, so $`s\ne t`$ at these pivots. The score

```math
S_n(t)=\int \frac{(1-s)^2}{(t-s)^2}\,d\mu_n(s)
```

satisfies $`qB_n=-xq^2[p(1)/q(1)](S_n(t)-1)`$ there. A score strictly above one at every pivot gives $`B_n`$ the alternating signs of $`q`$, which proves strict interlacing by the degree of $`B_n`$.

The limiting signed measure $`\mu_4`$ on $`[0,1]`$ has mass 1, variation at most 2 and Cauchy transform $`G_4`$. For $`j\ge1`$ the earlier proof gives

```math
|\mu_n(s^j)-\mu_4(s^j)|\le 2^{13+18j}/n.
\tag{1}
```

For any polynomial $`Q`$ of degree $`d`$, the integral error is thus at most $`2^{13+18d}\|Q\|_1/n`$, where the norm sums absolute monomial coefficients. The earlier near-zero test gives $`S_n(t)>1`$ for $`0<t\le1/8`$ at $`n\ge2^{334}`$. On the interior of $`[0,1]`$ the signed density is $`\sigma_4=-\mathop{\mathrm{Im}}\nolimits G_4(s+\mathrm i0)/\pi`$. With $`v=\sqrt{1-s}`$, $`L=\log((1-v^2)/v^2)`$, $`A=1-v\mathop{\mathrm{atanh}}\nolimits v`$ and $`b=\pi v/2`$, the boundary value is $`(L-\mathrm i\pi)^4/[27(A-\mathrm ib)^3]`$.

## Quartic limiting inequality

Set $`u=1-t`$ and $`R=u/(1-s+u)`$. The score kernel minus one is $`((1-R)/(1-2R))^2-1`$. Subtracting the quadratic minorant $`\phi=2R-4R^2`$ gives $`R^2(3-4R)^2/(1-2R)^2`$. Since $`(1-2R)^2\le1`$ for $`0\le R\le1`$, the quartic

```math
J(R)=\phi+R^2(3-4R)^2=2R+5R^2-24R^3+16R^4
```

is a minorant as well. Its remainder is $`4R^3(1-R)(3-4R)^2/(1-2R)^2`$. At pivots $`R\ne1/2`$ on the support, and positivity gives $`S_n(1-u)-1\ge\mu_n(J(R))`$.

Write $`g(u)=G_4(1+u)=L_u^4/(27D(u)^3)`$, with $`L_u=\log(1+1/u)`$ and $`D(u)=1-\sqrt u\arctan(1/\sqrt u)`$. The formula follows by using the uniform and beta transforms in the earlier proof. Differentiation under the limiting measure's integral gives $`\mu_4(R^{j+1})=(-1)^j u^{j+1}g^{(j)}(u)/j!`$. The rational certificate proves

```math
\frac{\mu_4(J(R))}{u g(u)}
 = \frac{2g-5ug'-12u^2 g''-(8/3)u^3 g'''}{g}
 \ \ge\ \frac2{25}\qquad (2^{-11}\le u\le1/128).
\tag{2}
```

For this check, enclose the first four Taylor coefficients at $`z=0`$ of $`L_{u(1+z)}`$ and $`D(u(1+z))`$. Write $`h=1/(1+u)`$ and $`a=1-h`$. The log coefficients for $`j\ge1`$ are $`(-1)^{j-1}(a^j-1)/j`$, by expanding $`\log(1+az)-\log(1+z)`$. The identity $`2uD'=D-h`$ gives the Taylor coefficient recursion $`2(j+1)d_{j+1}=(1-2j)d_j-(-a)^j h`$ for $`0\le j\le2`$. The zero-order coefficients $`L_u,D(u)`$ decrease with $`u`$ from their respective integral representations $`\int_0^1(u+w)^{-1}\,dw`$ and $`\int_0^1 v^2/(u+v^2)\,dv`$. Hence brackets at the cell endpoints enclose both zero-order coefficients. The checker brackets square roots by integer square root and uses the alternating series for $`\arctan\sqrt u=\pi/2-\arctan(1/\sqrt u)`$. It encloses $`\pi`$ by Machin's identity and uses dyadic scaling and the log series $`2\sum_{j\ge0}b^{2j+1}/(2j+1)`$, $`b=(x-1)/(x+1)`$, for $`1\le x\le2`$. The log error after $`c`$ terms is at most $`2b^{2c+1}/[(2c+1)(1-b^2)]`$. Interval operations round outward to step $`2^{-56}`$.

Taking the fourth power of the log Taylor series and dividing by the cubed $`D`$ series gives the coefficients $`f_j`$ of $`27g(u(1+z))`$. The interval evaluation uses $`2-(5f_1+24f_2+16f_3)/f_0`$. It checks 496 closed rational cells with contiguous union equal to the interval in (2). Endpoint brackets in millionths at $`u=2^{-11},1/128,1/64`$ are respectively $`(623869,623870),(85520,85521),(-63113,-63112)`$. Since $`D\le1`$ and $`L_u\ge7\log 2`$ in (2), $`g>1`$ there and $`\mu_4(J(R))>(2/25)u`$.

## Transfer to the finite exterior

For $`\lambda=\sqrt{u/(1+u)}`$, $`\rho=(1-\lambda)/(1+\lambda)`$, and $`X=2s-1`$, the Fourier geometric sum gives

```math
R=\lambda\left(1+2\sum_{k\ge1}\rho^k T_k(X)\right).
\tag{3}
```

Indeed the right side sums to $`\lambda(1-\rho^2)/(1-2\rho X+\rho^2)`$, which equals $`R`$. Here $`T_k`$ is the Chebyshev polynomial of the first kind. The truncation $`J_m`$ has uniform tail bounded by $`(1+\lambda)\rho^{m+1}`$, since $`|T_k(X)|\le1`$ and $`2\lambda/(1-\rho)=1+\lambda`$. Also $`\rho\le e^{-2\lambda}`$ by $`\mathop{\mathrm{atanh}}\nolimits\lambda\ge\lambda`$. The recurrence gives $`\|T_k(2s-1)\|_1\le7^k`$ from $`\|2s-1\|_1=3`$.

On $`2^{-11}\le u\le1/128`$ use $`m=2048`$. Here $`\lambda\le1/8`$ and $`2m\lambda>64`$, so the tail is less than $`2^{-64}`$ by a finite lower sum for $`e^{64}`$. The absolute sum of the Chebyshev weights of $`J_m`$ is at most 3. Thus $`J(J_m)`$ has degree at most $`4m=8192`$ and norm less than $`2^{11}7^{4m}`$, by the coefficients of $`J`$. On $`[-2,2]`$ the absolute derivative of $`J`$ is below 1024, and $`R,J_m`$ take values there. By (1) and the variation bounds, the integral error from $`\mu_4(J(R))`$ to $`\mu_n(J(R))`$ is at most

```math
3\cdot1024\cdot2^{-64}+2^{24+21(4m)}/n < (2/25)2^{-11}
```

at $`n\ge2^{1{,}300{,}000}`$. Thus $`S_n(1-u)>1`$ in the added band.

For $`2^{-26}\le u\le2^{-11}`$ use $`\phi=2R-4R^2`$. As in the earlier proof,

```math
\eta=-ug'/g=\frac4{(1+u)L_u}+\frac{3uD'}{D},\qquad
 \mu_4(\phi)=2ug(1-2\eta).
```

For $`u\le2^{-12}`$ one has $`D'<0`$ and $`L_u>12\log2`$, so $`\eta<99/200`$. For $`2^{-12}\le u\le2^{-11}`$ use
$`-uD'\ge\sqrt u(\pi/2-2\sqrt u)/2`$, from $`\arctan\sqrt u\le\sqrt u`$ and $`2uD'=D-1/(1+u)`$. Then $`\eta\le4/(11\log2)-69/2048<99/200`$, using $`D\le1`$ and $`1/64\le\sqrt u\le1/32`$. Thus $`\mu_4(\phi)>u/50`$, since $`g>1`$. For $`u\le2^{-25}`$ and $`u\le2^{-20}`$ respectively, $`L_u>25\log2`$ and $`L_u>20\log2`$ give $`\mu_4(\phi)>3500u`$ and $`\mu_4(\phi)>1000u`$ from $`\eta\le4/L_u`$ and the increase of $`2(1-8/L)L^4/27`$ for $`L>8`$.

Truncate the series for $`\phi`$ directly. The identity $`\phi=-2R+4u\,\partial_u R`$ and $`u\lambda'=\lambda(1-\lambda^2)/2`$, $`u\rho'=-\lambda\rho`$ show that each coefficient of (3) is multiplied by $`-2\lambda^2-4k\lambda`$. The differentiated series converges locally uniformly in $`u>0`$ and uniformly for $`s\in[0,1]`$. All resulting coefficients are negative. At $`s=1`$ every $`T_k(1)=1`$ and $`\phi=-2`$, so their absolute sum is two. Truncation at $`m=61440`$ has degree at most $`m`$ and norm at most $`2\cdot7^m`$. The sum of the absolute omitted coefficients is

```math
(1+\lambda)\rho^{m+1}
 \bigl(2\lambda^2+4\lambda(m+1)+2(1-\lambda)\bigr)
 \le (17/8)(1+Y)e^{-Y},\qquad Y=2\lambda(m+1).
```

Here $`\lambda\le1/16`$, and the exact expression follows by summing $`\rho^k`$ and $`k\rho^k`$ from $`k=m+1`$. The integral error is at most three times this tail bound plus $`2^{14+21m}/n`$, whose last term is less than $`2^{-40}`$ at the new threshold. At the left endpoints of $`[2^{-26},2^{-25}]`$, $`[2^{-25},2^{-20}]`$ and $`[2^{-20},2^{-11}]`$, the respective lower bounds on $`Y`$ are $`149/10`$, 21 and 100. Because $`Y`$ increases and $`(1+Y)e^{-Y}`$ decreases, finite lower sums for the exponentials certify that the errors are strictly below $`3500\cdot2^{-26}`$, $`1000\cdot2^{-25}`$ and $`2^{-20}/50`$, respectively. This proves the score inequality in the quadratic band.

## Compact band with increased weight

The checker gives $`\sigma_4\ge1/4`$ for $`1/256\le v\le31/32`$ and $`v^4\sigma_4\ge7/10000`$ for $`177/2048\le v\le31/32`$. In the boundary formula $`L,A`$ decrease with $`v`$, and rationalization gives denominator $`27(A^2+b^2)^3`$. The numerator for $`\sigma_4`$ is

```math
4L(L^2-\pi^2) A(A^2-3b^2)
 -(L^4-6\pi^2L^2+\pi^4)(v/2)(3A^2-b^2).
```

This follows by multiplying by $`(A+\mathrm i b)^3`$ in the numerator. The respective enclosures use 160 and 28 contiguous rational cells. The first implies nonnegative density for $`1/16\le s\le1-2^{-15}`$.

For $`1/8\le t\le1-1/128`$ use the earlier Fejér test with $`m=1700`$,

```math
Q_t(s)=m^2(1-s)^2 F_m(1-(s-t)^2)^2,\qquad
 F_m((1+\cos\theta)/2)=m^{-2}\left|\sum_{k=0}^{m-1}e^{\mathrm i k\theta}\right|^2.
```

The cosine expansion gives $`0\le F_m\le1`$ and $`1-F_m(z)\le(m^2-1)(1-z)/3`$ using $`1-\cos(k\theta)\le2k^2(1-z)`$. The geometric sum gives $`F_m(z)^2\le1/[m^4(1-z)^2]`$ for $`z<1`$. Together these bound $`Q_t(s)`$ above by the score kernel for $`s\ne t`$. On $`|s-t|\le1/(2m)`$ the coordinate $`v`$ is in the weighted interval. The squared Fejér factor is at least $`1-2m^2(s-t)^2/3`$, whose integral over the window is $`17/(18m)`$. The window therefore contributes at least $`(17/18)m(7/10000)=2023/1800`$. The rest of the positive collar contributes nonnegatively. Outside the collar, $`|s-t|\ge1/16`$ on the left, and $`|s-t|\ge1/256`$ and $`1-s\le2^{-15}`$ on the right. By variation the possible negative contribution, including endpoint masses, is at most $`2(2^{16}+2^2)/m^2=3277/72250`$.

The cosine expansion is a convex combination of $`T_k(1-2(s-t)^2)`$, $`k\le m-1`$. Since $`\|1-2(s-t)^2\|_1\le7`$, their norms are at most $`15^k`$. Thus $`\deg Q_t\le4m-2=6798`$ and $`\|Q_t\|_1\le4m^2 15^{2m-2}`$. Equation (1) gives integral error less than $`1/128`$ at the new rank. Subtracting both losses from the window contribution gives $`S_n(t)>1`$.

## Inner exterior and assembly

The earlier inner reflected proof for $`0<u\le2^{-26}`$ keeps its constants with $`a=\log n\ge890{,}000`$ in place of $`a\ge5{,}000{,}000`$. In its notation, $`v=n\sqrt{u/(1+u)}`$, $`\ell=\log(n/(1+v))`$, and $`M_0=\lceil8v\rceil+\lceil10a\rceil`$. The bounds $`v/n\le2^{-13}`$ and $`n\ge2^{13}`$ give $`\ell\ge12\log2>8.28`$. From $`e^a\ge a^3/6`$, one gets $`M_0/n\le8\cdot2^{-13}+72/a^2<1/1000`$ and $`(1+a)^4\le n^2`$. For $`v\le2^{21}a`$, the retained $`j<M_0`$ obey $`j+1\le17{,}000{,}000a`$. Integral comparison bounds both $`|L_j-\ell|`$ and $`a-\ell`$ by $`b(a)=\log(17{,}000{,}000a)+2`$, where $`L_j=\sum_{j<h\le n+j}1/h`$. At $`a=890{,}000`$, $`b<33`$ and $`(b+7)/(a-b)<40/(890{,}000-33)<1/1000`$. For larger $`a`$, the denominator is positive and increasing, and the derivative of the ratio has the sign of $`(a+7)/a-(b+7)<0`$. This yields the same relative harmonic loss as the earlier proof. For $`v>2^{21}a`$, the ratios in the earlier proof use $`v/n\le2^{-13}`$, $`j+1>v/8`$ in the coarse band and $`j+1>31v/20`$ in the refined band. On those bands $`v>2^{21}\cdot890{,}000`$ still gives each bound on constants divided by $`v`$ or by a retained index. The geometric tail exponents use $`v>2^{21}a`$, and $`20n^{-10},20n^{-8}`$ are still below $`10^{-4}`$. The earlier secant estimate $`G_n(1+u/2)/G_n(1+u)<5/4`$ therefore applies with its stated constants, where $`G_n`$ is the Cauchy transform of $`\mu_n`$. Convexity of this positive transform yields $`-uG_n'(1+u)/G_n(1+u)<1/2`$ and gives $`S_n(1-u)>1`$ by the quadratic minorant. [Earlier reflected argument](https://github.com/Toolbloxindex/solved-problems/blob/v1.22.0/results/gessel-lin-zeng-four-deletions-propagation/PROOF.md#the-last-exterior-range)

The near-zero bound applies at the new threshold. The bands share $`t=1/8`$ and $`u=1/128,2^{-11},2^{-26}`$, and cover every pivot. The resulting sign pattern proves the theorem. Replay the rational enclosures and scalar comparisons with <code>python3 -IB verify.py</code>. The moment, score and reflection inputs are earlier mathematical proofs. The finite computations here certify the new enclosures and the constants in their transfer.
