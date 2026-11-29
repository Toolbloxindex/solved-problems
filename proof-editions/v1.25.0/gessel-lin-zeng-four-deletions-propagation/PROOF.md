# Directional bounds for four-deletion propagation

For a positive integer $`r`$ and $`0\le i\le r`$, let $`A_{r,i}(x)`$ count internal descents of Jacobi–Stirling words after deleting $`i`$ barred labels from $`\{\bar1,1,1,\ldots,\bar r,r,r\}`$, weighting every deletion set equally. The order is $`\bar1<1<\cdots<\bar r<r`$, and each letter between the copies of an unbarred label $`h`$ must exceed $`h`$. The original Gessel–Lin–Zeng polynomial is $`xA_{r,i}(x)`$ because it counts the terminal descent. Put $`D_L f=(1+Lx)f+x(1-x)f'`$, $`P_n=A_{n,0}`$ and $`B_n=D_{3n-1}A_{n+1,4}`$. Write $`B\prec P`$ when $`P`$ has simple negative zeros, $`\deg B=\deg P-1`$ and $`B`$ has a zero in each consecutive gap. Ma–Wang's Remark 1 proposes $`B_n\prec P_n`$ for every integer $`n=k-2\ge3`$. It is sufficient for four-deletion real-rootedness at rank $`k`$. [Ma–Wang §4](https://arxiv.org/html/2610.03111v1#S4) · [Gessel–Lin–Zeng Conjecture 15](https://arxiv.org/html/1201.0622v2#S5)

**Theorem.** For every integer $`n\ge 2^{130{,}000}`$, $`B_{n-1}\prec P_{n-1}`$ implies $`B_n\prec P_n`$.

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

On $`2^{-11}\le u\le1/128`$ use $`m=512`$. Here $`1/46<\lambda\le1/8`$, so $`\rho<45/47`$. The uniform tail is bounded by $`(9/8)(45/47)^{513}<2^{-30}`$, using upward rational rounding for the geometric power. The absolute sum of the Chebyshev weights of $`J_m`$ is at most 3. Thus $`J(J_m)`$ has degree at most $`4m=2048`$ and norm less than $`2^{11}7^{4m}`$, by the coefficients of $`J`$. On $`[-2,2]`$ the absolute derivative of $`J`$ is below 1024, and $`R,J_m`$ take values there. By (1) and the variation bounds, the integral error from $`\mu_4(J(R))`$ to $`\mu_n(J(R))`$ is at most

```math
3\cdot1024\cdot2^{-30}+2^{24+21(4m)}/n < (2/25)2^{-11}
```

at $`n\ge2^{130{,}000}`$. Thus $`S_n(1-u)>1`$ in the added band.

For $`2^{-19}\le u\le2^{-11}`$ use $`\phi=2R-4R^2`$. As in the earlier proof,

```math
\eta=-ug'/g=\frac4{(1+u)L_u}+\frac{3uD'}{D},\qquad
 \mu_4(\phi)=2ug(1-2\eta).
```

For $`u\le2^{-12}`$ one has $`D'<0`$ and $`L_u>12\log2`$, so $`\eta<99/200`$. For $`2^{-12}\le u\le2^{-11}`$ use
$`-uD'\ge\sqrt u(\pi/2-2\sqrt u)/2`$, from $`\arctan\sqrt u\le\sqrt u`$ and $`2uD'=D-1/(1+u)`$. Then $`\eta\le4/(11\log2)-69/2048<99/200`$, using $`D\le1`$ and $`1/64\le\sqrt u\le1/32`$. Thus $`\mu_4(\phi)>u/50`$, since $`g>1`$. For $`u\le2^{-17}`$, $`L_u>17\log2`$ gives $`\mu_4(\phi)>400u`$ from $`\eta\le4/L_u`$ and the increase of $`2(1-8/L)L^4/27`$ for $`L>8`$.

Truncate the series for $`\phi`$ directly. The identity $`\phi=-2R+4u\,\partial_u R`$ and $`u\lambda'=\lambda(1-\lambda^2)/2`$, $`u\rho'=-\lambda\rho`$ show that each coefficient of (3) is multiplied by $`-2\lambda^2-4k\lambda`$. The differentiated series converges locally uniformly in $`u>0`$ and uniformly for $`s\in[0,1]`$. All resulting coefficients are negative. At $`s=1`$ every $`T_k(1)=1`$ and $`\phi=-2`$, so their absolute sum is two. Truncation at $`m=6144`$ has degree at most $`m`$ and norm at most $`2\cdot7^m`$. The sum of the absolute omitted coefficients is

```math
(1+\lambda)\rho^{m+1}
 \bigl(2\lambda^2+4\lambda(m+1)+2(1-\lambda)\bigr)
 \le (17/8)(1+2\lambda(m+1))\rho^{m+1}.
```

Here $`\lambda\le1/16`$, and the exact expression follows by summing $`\rho^k`$ and $`k\rho^k`$ from $`k=m+1`$. The envelope decreases in $`\lambda`$, since its logarithmic derivative is $`2(m+1)[1/(1+2\lambda(m+1))-1/(1-\lambda^2)]<0`$. The integral error is at most three times this tail bound plus $`2^{14+21m}/n`$. The last term is below $`2^{-40}`$ at the stated rank, since $`14+21m=129038`$. In the bands $`[2^{-19},2^{-17}]`$ and $`[2^{-17},2^{-11}]`$ use the respective endpoint lower bounds $`1/725`$ and $`1/363`$ for $`\lambda`$. Computing the geometric powers with upward rational rounding gives total errors below $`400\cdot2^{-19}`$ and $`2^{-17}/50`$, respectively. Each is strictly less than the limiting margin over its band. Hence $`\mu_n(\phi)>0`$ there, and $`S_n(1-u)>1`$.

## Compact band with increased weight

The checker gives $`\sigma_4\ge1/4`$ for $`1/256\le v\le31/32`$ and $`v^4\sigma_4\ge7/10000`$ for $`177/2048\le v\le31/32`$. In the boundary formula $`L,A`$ decrease with $`v`$, and rationalization gives denominator $`27(A^2+b^2)^3`$. The numerator for $`\sigma_4`$ is

```math
4L(L^2-\pi^2) A(A^2-3b^2)
 -(L^4-6\pi^2L^2+\pi^4)(v/2)(3A^2-b^2).
```

This follows by multiplying by $`(A+\mathrm i b)^3`$ in the numerator. The respective enclosures use 160 and 28 contiguous rational cells. The first implies nonnegative density for $`1/16\le s\le1-2^{-15}`$.

For $`1/8\le t\le1-1/128`$ use the earlier Fejér test with $`m=1600`$,

```math
Q_t(s)=m^2(1-s)^2 F_m(1-(s-t)^2)^2,\qquad
 F_m((1+\cos\theta)/2)=m^{-2}\left|\sum_{k=0}^{m-1}e^{\mathrm i k\theta}\right|^2.
```

The cosine expansion gives $`0\le F_m\le1`$ and $`1-F_m(z)\le(m^2-1)(1-z)/3`$ using $`1-\cos(k\theta)\le2k^2(1-z)`$. The geometric sum gives $`F_m(z)^2\le1/[m^4(1-z)^2]`$ for $`z<1`$. Together these bound $`Q_t(s)`$ above by the score kernel for $`s\ne t`$. On $`|s-t|\le1/(2m)`$ the coordinate $`v`$ is in the weighted interval. The squared Fejér factor is at least $`1-2m^2(s-t)^2/3`$, whose integral over the window is $`17/(18m)`$. The window therefore contributes at least $`(17/18)m(7/10000)=476/450`$. The rest of the positive collar contributes nonnegatively. Outside the collar, $`|s-t|\ge1/16`$ on the left, and $`|s-t|\ge1/256`$ and $`1-s\le2^{-15}`$ on the right. By variation the possible negative contribution, including endpoint masses, is at most $`2(2^{16}+2^2)/m^2`$.

The cosine expansion is a convex combination of $`T_k(1-2(s-t)^2)`$, $`k\le m-1`$. Since $`\|1-2(s-t)^2\|_1\le7`$, their norms are at most $`15^k`$. Thus $`\deg Q_t\le4m-2=6398`$ and $`\|Q_t\|_1\le4m^2 15^{2m-2}`$. Equation (1) gives integral error less than $`1/1024`$, since its numerator is at most $`2^{15+18(4m-2)+4(2m-2)+22}=2^{127993}`$. Subtracting both losses from the window contribution gives $`S_n(t)>1.0055`$.

## Wider inner exterior

For $`0<u\le2^{-19}`$, set $`y=u/(1+u)`$, $`v=n\sqrt y`$, $`a=\log n`$, and $`\ell=\log(n/(1+v))`$. At the claimed ranks, $`a>89000`$ and $`v/n<1/724`$. We use the reflected coefficient identities of the earlier proof, whose relevant features are as follows. Write $`e_j([H])`$ for the elementary symmetric function of order $`j`$ on $`h^{-2}`$ for $`1\le h\le H`$. The probability of index $`j\ge0`$ is proportional to $`b_j y^j`$, where

```math
b_j=(n+j)((n+j-1)!)^2e_j([n+j-1]).
```

For $`i=3,4`$, let $`R_{i,j}`$ be the expected $`e_i`$ of the weights $`h^{-1}`$ on the occupied labels, times the prefactor displayed below. The labels are $`[n+j]`$, and each set of $`j`$ holes has probability proportional to $`\prod_{h\text{ hole}}h^{-2}`$. The prefactor is

```math
(1+j/n)(1+j/(n+1))^{i-2}\frac{e_j([n+j])}{e_j([n+j-1])},
```

which is between 1 and $`(1+j/n)^i`$ by the earlier coefficient bound. Then the normalized finite Cauchy transform satisfies

```math
G_n(1+u)=\frac{c_n}{1+u}\bigl(\mathbb E_y R_{3,J}+(n+1)\mathbb E_y R_{4,J}\bigr),
 \qquad c_n>0
\tag{4}
```

with $`c_n`$ independent of $`u`$. Here $`\mathbb E_y`$ uses the $`b_jy^j`$ probabilities and $`R_{i,j}`$ includes the prefactor. [Reflected formula and coefficient bounds](https://github.com/Toolbloxindex/solved-problems/blob/v1.22.0/results/gessel-lin-zeng-four-deletions-propagation/PROOF.md#the-last-exterior-range)

### Coarse truncation

For $`z=j+1`$ and $`N=n-1+j`$, adding label $`n+j`$ to the elementary symmetric sum gives the exact adjacent-term ratio

```math
\frac{b_{j+1}y}{b_j}=(n+j+1)(n+j)y
       \left(\frac{e_z([N])}{e_{z-1}([N])}+\frac{1}{(n+j)^2}\right).
\tag{5}
```

Let $`U`$ be a finite set of positive integer labels with weights $`h^{-2}`$. For $`1\le z\le |U|`$, write $`w(S)=\prod_{h\in S}h^{-2}`$. Counting each $`z`$-set once for each of its $`z`$ labels gives the unused-weight identity

```math
z\,e_z(U)=
 \sum_{\substack{S\subset U\\ |S|=z-1}} w(S)\sum_{h\in U\setminus S}h^{-2}.
```

For $`U=[N]`$ and $`N\ge2z`$, each $`S`$ leaves at least $`2z-(z-1)=z+1`$ labels in $`[1,2z]`$, whose weights are each at least $`1/(4z^2)`$. Hence $`z e_z([N])\ge (z+1)e_{z-1}([N])/(4z^2)`$, which gives $`e_z([N])/e_{z-1}([N])\ge 1/(4z^2)`$.

For the upper bound with $`z\ge2`$, let $`q=\lfloor z/2\rfloor`$. Every $`z`$-set contains at least $`z-q`$ labels above $`q`$. Counting only these labels in the same identity gives $`(z-q)e_z(U)\le e_{z-1}(U)\sum_{h>q}h^{-2}\le e_{z-1}(U)/q`$. Since $`q(z-q)\ge z^2/5`$, this yields $`e_z(U)/e_{z-1}(U)\le5/z^2`$, also for sets $`U`$ with omitted labels. If $`z=1`$, the whole reciprocal-square sum is at most 2.

Applying these bounds in (5) yields the upper bound $`6(v/z+\sqrt y)^2`$ and the lower bound $`v^2/(4z^2)`$ when $`z\le n-2`$, since then $`N=n+z-2\ge2z`$.

Write $`M_0=\lceil8v\rceil+\lceil10a\rceil`$. Since $`e^a\ge a^3/6`$, we have $`M_0/n\le8/724+66/a^2<0.012`$ and $`(1+a)^4\le n^2`$. Also $`a^3/6\le n`$ gives $`1/n<0.001\,2^{-19/2}`$. Thus $`1+v\le1.001n\,2^{-19/2}`$ and $`\ell\ge(19/2)\log2-\log(1.001)>6.58`$. For $`j\ge\lceil8v\rceil`$ the adjacent ratio is below $`1/4`$. Normalizing by the single term at $`\lceil8v\rceil`$, the tail $`j\ge M_0`$, with the weight $`(1+j/n)^4`$, is at most $`2(1+M_0/n)^4\,4^{-\lceil10a\rceil}<4n^{-10}`$. This uses that the fourth-power weight grows by a factor less than two per step. When $`v>2^{21}a`$, additionally discard $`j\le\lfloor v/8\rfloor`$ by comparison with the term at $`\lfloor v/4\rfloor`$. The lower ratio is at least 4 until that term, giving weighted tail at most $`(1+M_0/n)^4(4/3)4^{1-v/8}<12n^{-10}`$. Globally $`i!R_{i,j}\le(1+j/n)^i(1+a)^i`$ since there are $`n`$ occupied labels and their total weight is at most $`1+a`$.

### Small $`v`$

For $`v\le2^{21}a`$, retain all $`j<M_0`$. Both $`j+1`$ and $`v+1`$ are at most $`17{,}000{,}000a`$. Put $`L_j=\sum_{h=j+1}^{n+j}h^{-1}`$. Integral comparison gives $`a-\log(j+1)\le L_j\le a+1`$. Hence both $`|L_j-\ell|`$ and $`a-\ell`$ are at most $`b(a)=\log(17{,}000{,}000a)+2`$. At $`a=89000`$, the ratio $`(b(a)+7)/(a-b(a))<1/1000`$. Its denominator is increasing and positive, and the ratio decreases because its derivative has the sign of $`(a+7)/a-b(a)-7`$.

The occupied harmonic sum $`H`$ lies between $`L_j`$ and $`L_j+X`$, where $`X`$ is the sum of occupied $`h^{-1}`$ for $`h\le j`$. For $`j>0`$, after conditioning on earlier distinct marks, the probability of occupying $`h`$ is at most $`5h^2/j^2`$, by the elementary upper bound in (5) applied after deleting those marks and the tested label. Expanding $`X^4`$ according to the multiplicities of its distinct labels thus gives $`\mathbb E X^4\le5+7\cdot5^2+6\cdot5^3+5^4<7^4`$, because $`\sum_{h=1}^j 5h/j^2\le5`$ and $`h^{-k}\le h^{-1}`$ for each positive integer $`k`$. For $`j=0`$ take $`X=0`$. Ordering the choices of marks gives $`(H-3)^i\le i!e_i\le H^i`$, since one loses at most three unit weights and $`H\ge L_j>3`$ on this window. The triangle inequality in $`L^i`$ bounds the upper $`i`$-th root of the expected numerator by $`L_j+7`$. On this branch, $`j/n\le17{,}000{,}000a/e^a\le24(17{,}000{,}000)/a^3<0.001`$ by $`e^a\ge a^4/24`$. The prefactor thus lies between 1 and $`1.001^4`$, and we get

```math
0.999^4\ell^i\le i!R_{i,j}\le 1.001^8\ell^i .
\tag{6}
```

### Large $`v`$

For $`v>2^{21}a`$ the retained coarse window satisfies $`v/8<z=j+1\le9v`$. We use the earlier bounds on $`e_m/e_{m-1}`$ for a list taken from $`[N]`$ with at most four omitted labels, where $`100\le m\le N/128`$:

```math
\frac{1}{R_+^2}\le\frac{e_m}{e_{m-1}}\le\frac{1}{R_-^2},\qquad
 R_-=\frac{2(m-1)}\pi,\qquad R_+=\frac{2(m+7+2m^2/N)}{\pi}.
\tag{7}
```

For completeness, $`(R^{2k}e_k)_k`$ after normalization is the probability mass of a sum of independent Bernoulli variables with success probabilities $`R^2/(R^2+h^2)`$. Its mean is between $`R\arctan(N/R)-5`$ and $`R\arctan(N/R)`$, by summing the decreasing function and allowing four deletions. At $`R=R_-`$ the upper bound is at most $`m-1`$. Here $`R_+\le m`$ follows from $`m\ge100`$, $`m/N\le1/128`$ and $`\pi>3`$. At $`R=R_+`$, the lower bound is at least $`m+2`$ by $`\arctan(N/R)\ge\pi/2-R/N`$. Darroch's mode bound and log concavity of the Bernoulli sum then compare the masses at $`m`$ and $`m-1`$ as asserted. [Darroch's theorem](https://doi.org/10.1214/aoms/1177703287)

Put $`V=2^{21}\cdot89000`$, $`n_0=89000^3/6`$, $`\epsilon=1/n_0`$, $`\nu=56/V`$ and $`c=1/724`$. The two directions use different ranges of (5).

For the lower comparison take $`v/8<z\le1.565v`$, $`N=n+z-2`$, and $`t=z/n`$. Here $`z\ge100`$ and $`z\le N/128`$, since $`N\ge n`$ and $`z/n\le1.565c`$. Retaining the multiplicative coefficient $`(n+z)(n+z-1)`$ in (5), the lower bound in (7) gives

```math
\frac{b_{j+1}y}{b_j}
 \ \ge\ \frac{\pi^2}{4}(v/z)^2
       \left(\frac{1+t-\epsilon}{1+2t+\nu}\right)^2 .
```

Indeed $`2z/N\le2t`$, $`7/z\le\nu`$, and $`(1+t)(1+t-1/n)\ge(1+t-\epsilon)^2`$. The last rational quotient decreases in $`t`$, since its derivative has numerator $`\nu-1+2\epsilon<0`$. Together with $`v/z\ge1/1.565`$, the endpoint check $`t\le1.565c`$ gives a ratio greater than $`401/400`$.

For the upper comparison take $`z\ge1.58v`$. If $`z\le N/128`$, the upper bound in (7) gives

```math
\frac{b_{j+1}y}{b_j}
 \ \le\ \frac{\pi^2}{4}\left(\frac{z}{z-1}\right)^2
                    (v/z+v/n)^2 +(1+\epsilon)(v/n)^2 .
```

In fact the second term of (5) equals $`(1+1/(n+z-1))y`$, and we bounded the first term using $`(n+z)(n+z-1)\le(n+z)^2`$. Both $`z/(z-1)`$ and $`v/z+v/n`$ decrease in $`z`$, so substituting $`z\ge1.58v`$ and $`v\ge V`$ gives a bound less than $`199/200`$. If $`z>N/128`$, then $`z>n/128`$, and the elementary ratio bound gives $`6(v/z+\sqrt y)^2<6(129c)^2<199/200`$. This covers the part of the coarse window outside (7).

Retain $`1.56v<j+1<1.59v`$. For omitted terms on the left, compare to $`\lfloor1.565v\rfloor`$, with distance at least $`v/200-2`$ and intervening adjacent ratios at least $`401/400`$. On the right, compare to $`\lceil1.58v\rceil`$, with distance at least $`v/100-2`$ and intervening ratios at most $`199/200`$. Both comparison indices are inside the coarse window since $`v>V`$ and $`M_0\ge8v`$. Summing the geometric tails, including both lost steps, gives prefactors below 404 and 203. The decay exponents as multiples of $`a`$ exceed 26 and 100 respectively, using $`v>2^{21}a`$, $`\log(401/400)\ge1/401`$ and $`-\log(199/200)\ge1/200`$. Since $`n^6>404`$, each unweighted tail is below $`n^{-20}`$. The fourth-power weight is below two on the coarse window. In either branch the total discarded weighted probability is then less than $`20n^{-10}`$.

Use (7) again at each retained $`j`$, now with $`m=j`$ and $`N=n+j`$. Here $`j\ge100`$ and $`j/n<1.59c<1/128`$, so the same lemma applies. The interval and rank bounds give $`0.9928v\le R_-\le R_+\le1.018v`$. For a specified set of up to four marks, expose them in order as occupied labels. Given the earlier occupations, for a new label $`h`$ this probability is $`h^2r/(1+h^2r)`$, where $`r=e_j/e_{j-1}`$ on the remaining list after also removing $`h`$. At most four labels have been removed from $`[N]`$, so (7) bounds every conditional probability. Multiplying by $`h^{-1}`$ and summing over the prescribed marks bounds the expected $`e_i`$ between $`e_i`$ of the weights $`h/(h^2+R_+^2)`$ and $`e_i`$ of the weights $`h/(h^2+R_-^2)`$.

For $`R`$ in this range put $`g_R(x)=x/(x^2+R^2)`$. The error between $`\sum_{h=1}^{n+j}g_R(h)`$ and its integral on $`[0,n+j]`$ is bounded by the total variation of $`g_R`$ there, at most $`1/R`$. In the distinct-mark lower bound one loses at most a further $`3/(2R)`$ since every weight is at most $`1/(2R)`$. The integral is

```math
\ell+\log(1+j/n)+\log(1+1/v)+\log(v/R)
          +\tfrac12\log(1+R^2/(n+j)^2).
```

The lower loss is at most $`0.018+5/(2R)<0.019`$. The upper loss is at most $`72/9928+j/n+1/v+(1.018c)^2/2+1/R<0.010`$, using $`j/n<1.59c`$ and $`v>V`$. As the prefactor lies between 1 and $`1.0022^4`$,

```math
(\ell-0.019)^i\le i!R_{i,j}\le 1.0022^4(\ell+0.010)^i .
\tag{8}
```

### Secant and assembly

The discarded probability is below $`20n^{-10}<10^{-4}`$, and the discarded contribution to $`i!\mathbb E_y R_{i,J}`$ is below $`20n^{-8}<10^{-4}`$, by the global bound and $`(1+a)^4\le n^2`$. Combining (6) and (8) with $`\ell>6.58`$ and the rational comparisons in the certificate yields

```math
0.988\,\ell^i\le i!\mathbb E_y R_{i,J}\le 1.016\,\ell^i,\qquad i=3,4 .
```

If $`u'=2u/3`$, then $`v(u')\ge\sqrt{2/3}\,v(u)`$, directly from $`y=u/(1+u)`$. This increases $`\ell`$ by at most $`\tfrac12\log(3/2)<0.203`$. Using positive coefficients in (4) at both arguments gives

```math
G_n(1+u')/G_n(1+u)
   \le 1.001(1.016/0.988)(1+0.203/6.58)^4 <7/6.
```

The positive finite measure makes $`G_n`$ convex on $`(1,\infty)`$. Thus $`-uG_n'(1+u)/G_n(1+u)\le 3[G_n(1+u')/G_n(1+u)-1]<1/2`$. It follows that $`\mu_n(\phi)>0`$, proving the strict score bound in the last exterior band.

The near-zero estimate applies at $`n\ge2^{130{,}000}`$. The compact and exterior ranges meet at $`t=1/8`$ and $`u=1/128,2^{-11},2^{-19}`$. The resulting sign pattern proves the theorem. Replay the interval and rational comparisons with <code>python3 -IB verify.py</code>. The moment, score and reflection inputs are earlier mathematical proofs. The calculation here certifies the enclosures and the numerical inequalities in their transfer and the wider reflected estimate.
