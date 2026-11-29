# An explicit propagation threshold for four Jacobi–Stirling deletions

For a rank $`r`$ and an integer $`0\le i\le r`$, let $`A_{r,i}`$ count internal descents in Jacobi–Stirling words with $`i`$ barred labels removed, summing with equal weight over the $`\binom ri`$ deletion sets. The multiset before deletion is $`\{\bar1,1,1,\ldots,\bar r,r,r\}`$, ordered $`\bar1<1<\cdots<\bar r<r`$. Between the two copies of $`h`$, every letter must exceed $`h`$. The original Gessel–Lin–Zeng polynomial has one extra factor $`x`$ from the terminal descent. Write $`D_L=(1+Lx)+x(1-x)\partial_x`$, $`P_n=A_{n,0}`$, and $`B_n=D_{3n-1}A_{n+1,4}`$. Strict interlacing $`B_n\prec P_n`$ means one zero in each consecutive gap of the simple negative zeros of $`P_n`$, with $`\deg B_n=\deg P_n-1`$. Ma–Wang's Remark 1 proposes this comparison at every $`n=k-2\ge3`$. [Ma–Wang, Section 4 and Remark 1](https://arxiv.org/html/2610.03111v1#S4) · [Gessel–Lin–Zeng, Conjecture 15](https://arxiv.org/pdf/1201.0622v2)

**Theorem.** For every integer $`n\ge 2^{2^{23}}`$, if $`B_{n-1}\prec P_{n-1}`$, then $`B_n\prec P_n`$.

The antecedent concerns the actual equal-weight Jacobi–Stirling polynomials. A comparison at rank $`2^{2^{23}}-1`$ would suffice to start propagation at this threshold. The growing endpoint ranges were proved previously without an antecedent at the preceding rank. They provide roots in specified gaps from the two ends. [Growing endpoint theorem](https://github.com/Toolbloxindex/solved-problems/tree/v1.20.0/results/gessel-lin-zeng-four-deletions-endpoints)

## Reduction to a positive measure

Put $`M=3n-3`$, $`q=D_M P_{n-1}`$, $`p_3=D_M A_{n,3}`$, $`p_4=D_M B_{n-1}`$, and $`p=p_3+p_4`$. Ma–Wang's insertion recurrence gives $`P_n=D_{M+1}q`$ and $`B_n=D_{M+2}p`$. The degrees of $`q,p_i`$ are $`2n-2,2n-3`$, respectively. Ma–Wang's Lemmas 2–3 and comparison (16) show that $`q\prec P_n`$ and $`p_3\prec q`$. Under the antecedent they also give $`p_4\prec q`$. For each zero $`\alpha`$ of $`q`$, set $`s=-\alpha/(1-\alpha)`$ and $`a_s=p(\alpha)/[(1-\alpha)q'(\alpha)]>0`$. By partial fractions the sum of the residues $`a_s`$ is $`a=p(1)/q(1)`$. Let $`\mu_n=\sum_s(a_s/a)\delta_s`$. The same definitions with $`p_i`$ give component measures, including signed measures if an interlacing hypothesis is absent.

Write $`t=-x/(1-x)`$, and let

```math
S_n(t)=\int \frac{(1-s)^2}{(t-s)^2}\,d\mu_n(s).
```

For $`G[p]=(1-x)(p q'-p'q)-pq`$, differentiating $`p/[(1-x)q]`$ gives $`G[p]/q^2=a(S_n(t)-1)`$. The product rule gives $`qB_n-pP_n=-xG[p]`$. At each pivot $`P_n(x)=0`$, $`q(x)\ne0`$ and $`x<0`$. Thus $`S_n(t)>1`$ at all pivots makes the sign of $`B_n`$ equal the alternating sign of $`q`$ there. The gaps then account for the degree of $`B_n`$.

## Effective limiting moments

The argument will use a signed measure $`\mu_4`$ on $`[0,1]`$ of mass 1 and variation at most 2. Its moment series and the required error bound are

```math
C(w)=\frac{-\log(1-w)}w,\qquad
 Y(w)=\int_0^1\frac{(3/2)\sqrt{1-s}}{1-ws}\,ds,\qquad
 F_4(w)=C(w)^4/Y(w)^3,\qquad
 |\mu_n(s^j)-\mu_4(s^j)|\le 2^{13}(2^{18})^j/n\quad(j\ge1).
\tag{1}
```

We prove these facts unconditionally for the signed source arrays.

Compactify each polynomial $`W`$ of degree $`d`$ as $`\widehat W(t)=(1-t)^d W(-t/(1-t))`$. The undeleted pivot chain in degree order begins at $`Q_0=1`$, with $`Q_{2n-2}=\widehat q`$ and $`Q_{2n-1}=\widehat P_n`$. Its update is $`Q_{d+1}=T_\kappa Q_d`$, where $`T_\kappa=(1-\kappa t)+t(1-t)\partial_t`$, $`\kappa=\lfloor(d+1)/2\rfloor+2`$, and $`C_d=d+\kappa`$. For a degree-one-lower compact input $`U`$ the residue vector of $`-U/Q_d`$ has total mass given by the ratio of the original values at $`1`$. The vector normalized to mass 1 has moment series $`F(w)`$, so the normalized Cauchy transform at $`z=1/w`$ is $`wF(w)`$. This follows by substituting the compact variable at each pole and comparing leading coefficients.

Let $`v_{d,j}`$ be the $`j`$-th empirical moment of the $`d`$ roots of $`Q_d`$, with $`v_{d,0}=1`$ for $`d\ge1`$. The successor has one simple root in each gap cut by $`0`$, the roots of $`Q_d`$, and $`1`$, by the strictly decreasing equation $`1/t-(\kappa-1)/(1-t)+\sum_s(t-s)^{-1}=0`$. For $`H_d(w)=Q_{d+1}(1/w)/[-C_d Q_d(1/w)/w]`$, expansion of the logarithmic derivative and of the products of monic linear factors gives

```math
[w^j]H_d=\frac{d(v_{d,j}-v_{d,j-1})-\mathbf1_{j=1}}{C_d},\qquad
 (d+1)v_{d+1,j}-d v_{d,j}=-j[w^j]\log H_d.
```

Their order-$`j`$ recursion has diagonal $`1-(1+jd/C_d)/(d+1)`$, with remaining forcing at order $`1/(d+1)`$ converging by induction on $`j`$. Indeed $`d/C_d\to2/3`$, the weight on the forcing divided by $`1+jd/C_d`$ is comparable to $`1/d`$, and the product of the complementary weights tends to zero. Thus there are limiting moments $`v_j`$. For $`V=\sum_{j\ge0}v_j w^j`$ and $`H=\lim H_d`$, the identities imply $`H=(1+2(1-w)V)/3`$ and $`V-1=-wH'/H`$, the latter by Cesàro averaging the convergent increment. Therefore $`H^{-1}`$ satisfies $`w(1-w)Y'+(3/2-w)Y=3/2`$, $`Y(0)=1`$. The displayed beta integral solves this equation coefficient by coefficient.

For quantitative control, the nonconstant coefficients of $`H_d,H`$ are nonpositive and their absolute sum is at most one, by telescoping. Thus the coefficients of the inverse of any convex combination of $`H_d,H`$ are in $`[0,1]`$, by the reciprocal series recursion. Put $`A_j=16^j`$ for $`j\ge1`$. Using
$`\log H_d-\log H=(H_d-H)\int_0^1[H+\lambda(H_d-H)]^{-1}d\lambda`$
and $`|d/C_d-2/3|\le2/d`$, the $`j`$-th coefficient equals $`(d/C_d)(v_{d,j}-v_j)`$ plus an error at most $`(2\sum_{k=1}^{j-1}A_k+3j)/d\le A_j/(3d)`$ if the lower-order errors satisfy $`|v_{d,k}-v_k|\le A_k/d`$. Since $`jd/C_d\ge j/3`$ at $`d\ge2`$, the scalar recursion propagates the bound $`A_j/d`$ at $`d\ge\max(2,j)`$. Earlier degrees satisfy it from the unit moment bound. The inverse-difference identity then gives

```math
|[w^j](H_d^{-1}-Y)|\le 3\cdot16^j/d,
```

using $`|[w^j](H_d-H)|\le 2\cdot16^j/d`$ and $`\sum_{r\ge0}(r+1)16^{-r}=(16/15)^2`$.

For a stage with numerator $`T_{\kappa+\delta}U`$ and denominator $`T_\kappa Q_d`$, differentiation of $`-U/Q_d`$ shows that the normalized series changes by

```math
F^+-F=\frac{H_d^{-1}U_\delta F+(1-\delta)F}{C_d+\delta-1},
 \qquad U_\delta=-w(1-w)\partial_w+(\delta-1+w).
\tag{2}
```

For example, before normalization the change of the Cauchy transform $`R`$ is $`((z-1)R'(z)+\delta R(z))/(C_d H_d(1/z))`$. Its mass is multiplied by $`(C_d+\delta-1)/C_d`$. For a root $`t`$ of $`T_\kappa Q_d`$, put $`D_t=-(T_\kappa Q_d)'(t)/Q_d(t)=C_d+\sum_s s(1-s)/(t-s)^2`$, by the pivot equation. On the incoming unit atom at $`s`$, the outgoing unnormalized residue is $`t[(1-t)+\delta(t-s)]/[(t-s)^2D_t]`$, by substituting $`U=-Q_d/(\,\cdot-s)`$. Shifts zero and one are positive. At shift two the negative part has $`s>(1+t)/2`$. With $`v=1-t`$, $`b=1-s`$, the negative factor $`(v-2b)/(v-b)^2`$ is at most $`1/v`$. The residues $`C_d/D_t`$ of $`-C_d Q_d/(T_\kappa Q_d)`$ sum to one, and their integral of $`1/(1-t)`$ is $`C_d/(\kappa-1)`$ by evaluating the quotient at 1. Hence each normalized shift-two column has negative mass at most $`(d+1)/[(C_d+1)(\kappa-1)]`$.

Use the four numerator–denominator pairs $`(A_{n,1},P_n),(A_{n,2},q),(p_3,q),(p_4,q)`$, with normalized series $`F_{i,n}`$. The rank recurrences have the following two stages and fresh input.

| $`i`$ | Initial denominator degree | Shifts | Stage denominators in (2) | Fresh input |
|---|---:|---|---|---|
| 1 | $`2n-3`$ | $`0,0`$ | $`3n-3,3n-2`$ | $`H_{2n-3}^{-1}`$ between the stages |
| 2 | $`2n-4`$ | $`1,0`$ | $`3n-4,3n-3`$ | $`F_{1,n-1}`$ between the stages |
| 3 | $`2n-4`$ | $`1,1`$ | $`3n-4,3n-2`$ | $`F_{2,n-1}`$ before both stages |
| 4 | $`2n-4`$ | $`2,1`$ | $`3n-3,3n-2`$ | $`F_{3,n-1}`$ before both stages |

To see the shifts, on the fourth row the original denominator uses $`D_{M-2},D_M`$, whereas $`p_4=D_MD_{M-1}(p_{3,n-1}+p_{4,n-1})`$. The third row uses the denominator operators on both numerator summands. The second row follows from $`A_{n,2}=D_{M-1}(D_{M-2}A_{n-1,2}+A_{n-1,1})`$, and the first from $`A_{n,1}=D_M(D_{M-1}A_{n-1,1}+P_{n-1})`$. For row one the fresh mass has Cauchy transform $`-C_d Q_d/(T_\kappa Q_d)`$, giving the stated series. In each row the fresh fraction is $`2i/(3n-i)`$. For this computation, $`A_{r,i}(1)=(3r-i)!/[3^{r-i}2^i(r-i)!i!]`$. In the GLZ diagonal generating function this follows by taking the leading coefficient of $`[\xi^i]h_r(j(j+\xi):1\le j\le m)`$ in $`m`$, where $`h_r`$ is the complete homogeneous symmetric polynomial. The forward difference in $`m`$ is the sum of the two preceding-rank terms multiplied by $`m^2`$ and $`m`$, yielding $`(3r-i)f_{r,i}=f_{r-1,i}+f_{r-1,i-1}`$ for the leading coefficients. The insertion multiplies a value at 1 by $`L+1`$. These values also give the aggregate weight $`8/(3n-1)`$ on $`p_3`$.

The first three profile arrays are positive by Ma–Wang and the stage kernels. In row four the negative column bound is $`b_n=(2n-3)/(3(n-1)^2)`$. Mixing variation at most 2 with a positive fresh array of weight $`\beta=8/(3n-4)`$ and applying shift two gives variation at most $`(1+2b_n)(2-\beta)\le2`$, since $`6(n-1)^2-(2n-3)(3n-8)=13n-18`$. Shift one preserves the bound. At $`n=4`$ the old fourth summand vanishes and the fresh fraction is one. This proves the variation bound, including for the intermediate arrays.

Here are explicit error estimates for the profile recurrence. For a fixed $`j\ge1`$, use the norm $`\max_{0\le k\le j}|[w^k]F|/16^k`$, and put $`K=j+1`$. The exact profiles and fresh mixtures have norm at most 2. Multiplication by either $`H_d^{-1}`$ or $`Y`$ has norm less than 2, multiplication by their difference has norm at most $`3j/n`$ for $`d\ge n`$, and $`\|U_\delta\|\le2K`$. For $`n\ge5`$ the denominators in the table are at least $`2n`$ and within 5 of $`3n`$. An exact stage moves the profile by at most $`5K/n`$. Replacing its increment by $`(YU_\delta+(1-\delta)I)F/(3n)`$ costs at most $`20K^2/n^2`$, by the inverse bound and the denominator difference. The linearized update operator after extracting $`1/n`$ has norm at most $`2K`$. A fresh fraction is at most $`4/n`$ and differs from $`2i/(3n)`$ by at most $`6/n^2`$. Mixing changes a profile by at most $`12/n`$, so the inputs to the stages are within $`22K/n`$ of the previous-rank profile after at most two stages and one mix. In row one the fresh seed differs from $`Y`$ by at most $`3/n`$ in the norm. Thus the two linearized stage replacements, changes of input to those linear terms, evaluating the mix on the previous profile, the fraction replacement, and the seed approximation give total remainder at most $`(40K^2+88K^2+40K+18+12)/n^2\le256K^2/n^2`$.

With $`c=3/2`$ and $`B_i=(1-(i-1)/2)(1-Y)+wY`$, the first-order increment is

```math
\frac{-Yw(1-w)F_{i,n-1}'+B_iF_{i,n-1}+i(F^{\rm fresh}-F_{i,n-1})}{cn},
```

where the fresh series is $`Y`$ for $`i=1`$ and $`F_{i-1,n-1}`$ otherwise. The fixed series is $`F_i=C^i/Y^{i-1}`$, as direct differentiation gives using the equation for $`Y`$ and $`(wC)'=(1-w)^{-1}`$. The diagonal drift at order $`j`$ is $`-A/n`$ for $`A=2(j+i)/3`$. The fixed series are the limiting moment series. Indeed the diagonal recursion with forcing from lower orders and the preceding family gives convergence by successive scalar averaging as for the pivot moments. The uniform variation bounds and polynomial approximation give measures of variation at most 2 for these limiting moments.

For a quantitative bound put $`E_{i,j}=16^{i-1}(2^{18})^j`$. Subtract the fixed equation. In the induction for $`E_{i,j}/n`$, multiply errors by $`n(n-1)`$. The diagonal coefficient leaves a margin $`(A-1)E_{i,j}`$. Lower orders cost at most $`(j+2)E_{i,j}/(2^{18}-1)`$, since the coefficients of $`Y`$ decrease and those of $`B_i`$ have absolute value at most 2. The preceding family costs at most $`(2i/3)E_{i-1,j}\le (A-1)E_{i,j}/12`$ for $`i\ge2`$. The explicit remainder costs at most $`256(j+1)^2 16^j\le E_{i,j}/16`$. Together these fit the margin since $`A-1\ge j/3`$. The diagonal is nonnegative for $`n\ge2(j+i)`$, and ranks through $`\max(5,2(j+i))`$ satisfy the bound since the error is at most 4. This proves the bound by induction on $`i,j,n`$. Finally mixing the third and fourth families with the weight above gives (1).

## Density and the near-zero and compact ranges

The Cauchy transform $`G_4(z)=z^{-1}F_4(1/z)`$ is the fourth power of the uniform law's transform divided by the cube of the beta law's transform. The latter has no zeros off $`[0,1]`$, as its imaginary part for nonreal $`z`$ is strictly of opposite sign to $`\mathop{\mathrm{Im}}\nolimits z`$, and its sign is constant on each real exterior interval. In the upper boundary value at $`s\in(0,1)`$, put $`v=\sqrt{1-s}`$, $`L=\log((1-v^2)/v^2)`$, and $`A=1-v\mathop{\mathrm{atanh}}\nolimits v`$. Integrating the uniform transform and substituting $`s=1-v^2`$ in the beta transform gives

```math
G_4(s+\mathrm i0)=\frac{(L-\mathrm i\pi)^4}{27(A-\mathrm i\pi v/2)^3}.
```

In the beta integral, the principal value of $`\int_0^1 r^2/(r^2-v^2)\,dr`$ is $`1-v\,\mathop{\mathrm{atanh}}\nolimits v`$ by partial fractions. The boundary values are locally uniform, by subtracting the smooth densities at the integration pole on compact subintervals. Cauchy inversion therefore gives the density $`\sigma_4(s)=-\mathop{\mathrm{Im}}\nolimits G_4(s+\mathrm i0)/\pi`$ on the interior. Any endpoint masses are covered by the variation bound. Rational interval arithmetic in $`\texttt{verify.py}`$ gives

```math
\sigma_4(s)\ge\tfrac14\quad(1/256\le v\le31/32),\qquad
 (1-s)^2\sigma_4(s)\ge11/10^6\quad(11/512\le v\le31/32).
\tag{3}
```

The checker divides these two closed ranges into contiguous rational cells. Both $`L`$ and $`A`$ decrease, so endpoint log brackets suffice. The log bounds use dyadic scaling and the series for $`2\mathop{\mathrm{atanh}}\nolimits`$ with an upper geometric remainder. The $`\pi`$ bounds use Machin's identity and the alternating arctangent series. The checker multiplies the fourth power by the conjugate beta denominator cubed using rational interval operations and bounds its modulus separately. The first range contains $`1/16\le s\le 1-2^{-15}`$.

For $`0<t\le1/8`$, the elementary bound $`8(1-s)^7|t-s|\le1`$ follows from $`|t-s|\le\max(s,1/8)`$ and $`8s(1-s)^7\le1`$ by the binomial theorem. The score is therefore at least $`64\mu_n((1-s)^{16})`$. Replacing $`s`$ by $`1-s`$ in the uniform and beta integral gives complementary moment series $`C^4/\widetilde Y^3`$, with $`[w^j]\widetilde Y=3/(2j+3)`$. The exact order-16 computation gives $`64\mu_4((1-s)^{16})>1.002`$. Equation (1) bounds the finite error by $`2^{19}(1+2^{18})^{16}/n<2^{323}/n`$, sufficient at $`n\ge2^{334}`$.

For $`1/8\le t\le1-2^{-11}`$ let $`m=100000`$. The normalized Fejér polynomial $`F_m(z)=m^{-2}|\sum_{k=0}^{m-1}e^{\mathrm i k\theta}|^2`$, where $`z=(1+\cos\theta)/2`$, has degree $`m-1`$. Its cosine expansion and geometric sum give $`0\le F_m\le1`$, $`F_m(z)^2\le 1/[m^4(1-z)^2]`$, and $`1-F_m(z)\le(m^2-1)(1-z)/3`$. The last follows by summing $`1-\cos(k\theta)\le2k^2(1-z)`$ in the cosine expansion. Consequently

```math
Q_t(s)=m^2(1-s)^2F_m(1-(s-t)^2)^2
 \le \frac{(1-s)^2}{(t-s)^2}.
```

On $`|s-t|\le1/(2m)`$, the second inequality in (3) applies and the squared Fejér factor is at least $`1-2m^2(s-t)^2/3`$. Integration there gives a contribution at least $`(17/18)m(11/10^6)`$. Elsewhere on $`1/16\le s\le1-2^{-15}`$ the integral is nonnegative by (3). Outside this interval the distance to $`t`$ is at least $`1/16`$ on the left and $`2^{-12}`$ on the right. On the right $`1-s\le2^{-15}`$. The variation bound limits the total possible negative contribution by $`2(2^{16}+2^{18})/m^2`$.

The ordinary coefficient sum norm satisfies $`\|1-2(s-t)^2\|_1\le7`$. By the Chebyshev recurrence $`\|T_k(1-2(s-t)^2)\|_1\le15^k`$. The convex combination of cosines defining $`F_m`$ gives $`\deg Q_t\le4m-2`$, $`\|Q_t\|_1\le4m^2 15^{2m-2}`$. Equation (1) shows that the error in its integral is at most $`2^{13}(2^{18})^{4m-2}\|Q_t\|_1/n<1/128`$ at the theorem's cutoff. Subtracting both losses from the central contribution gives strictly more than one.

## The exterior range down to $`u=2^{-26}`$

Set $`u=1-t`$ and $`R=u/(1-s+u)`$. Elementary algebra gives

```math
\frac{(1-s)^2}{(1-u-s)^2}-1-(2R-4R^2)
   =\left(\frac{R(3-4R)}{1-2R}\right)^2 .
\tag{4}
```

Thus it suffices for the integral of $`2R-4R^2`$ against the positive $`\mu_n`$ to be positive. The limiting transform at $`1+u`$ is

```math
G_4(1+u)=\frac{\log^4(1+1/u)}{27D(u)^3},\qquad D(u)=1-\sqrt u\arctan(1/\sqrt u).
```

Writing $`L_u=\log(1+1/u)`$, its negative logarithmic slope is
$`\eta_4=-uG_4'(1+u)/G_4(1+u)=4/((1+u)L_u)+3uD'(u)/D(u)`$.
For $`u\le2^{-12}`$ it is less than $`99/200`$ from $`D'<0`$ and $`\log2>69/100`$. For $`2^{-12}\le u\le2^{-11}`$, the bound $`-uD'(u)\ge\sqrt u(\pi/2-2\sqrt u)/2`$, with $`D\le1`$, supplies a correction of at least $`69/2048`$ to $`4/(11\log2)`$, giving the same upper bound. Since $`G_4(1+u)>1`$ on this band, the limiting test integral $`2uG_4(1+u)(1-2\eta_4)`$ is greater than $`u/50`$.

For $`2^{-26}\le u\le2^{-11}`$ put $`a=1+2u`$, $`\rho=a-\sqrt{a^2-1}`$, and $`\lambda=\sqrt{u/(1+u)}`$. Summing the geometric Fourier series yields $`R=\lambda(1+2\sum_{k\ge1}\rho^kT_k(2s-1))`$. The sum of its absolute Chebyshev weights is at most 3. Since $`\sqrt u\le1/32`$, $`1-\rho=2\sqrt u(\sqrt{1+u}-\sqrt u)\ge(31/16)\sqrt u`$. Truncation at $`m=20\cdot2^{13}`$ gives a polynomial $`J_m`$ of uniform error at most $`3e^{-(31/16)m\sqrt u}<2^{-53}`$. Here $`\log2<7/10`$ and $`m\sqrt u\ge20`$. The polynomial $`2J_m-4J_m^2`$ has uniform error at most $`14\cdot2^{-53}`$ from $`2R-4R^2`$, since $`0\le R\le 1`$, $`|2-8R|\le6`$ and the remaining error is $`4|J_m-R|^2`$. Its coefficient sum norm is at most $`42\,7^{2m}`$, from $`\|T_k(2s-1)\|_1\le7^k`$. The error in passing from $`\mu_4`$ to $`\mu_n`$ on the rational test is then at most $`42\cdot2^{-53}+2^{19+42m}/n<u/100`$. This retains strict positivity at both endpoints of the band.

## The last exterior range

Write $`W^*(y)=y^{\deg W}W(1/y)`$, $`y=u/(1+u)`$, $`v=n\sqrt y`$, $`a=\log n`$, and $`\ell=\log(n/(1+v))`$. The common denominator for the reflected coefficient series is $`(1-y)^{3n-1}`$. To obtain the coefficients, for $`r\ge0`$ use the polynomial in $`m`$ given by $`h_r(h(h+\xi):1\le h\le m)`$ at positive integers $`m`$. Its forward difference is $`m(m+\xi)`$ times the preceding-rank polynomial at $`m`$. Reversing the difference and substituting $`-\xi`$ shows that its value at $`-N`$ is $`(-1)^r e_r(h(h-\xi):1\le h<N)`$. The initial value at $`-1`$ is zero for positive $`r`$ by the difference at 0. In the source generating function each $`D_L`$ with denominator exponent $`L+1`$ multiplies a coefficient at index $`m`$ by $`m`$ and increases the exponent by one. If $`xW(x)/(1-x)^D`$ has coefficient polynomial $`f(m)`$, then

```math
[y^j]W^*(y)/(1-y)^D=(-1)^{D-1}f(-(D+j-\deg W-1)),
```

by the negative-binomial identity applied to each monomial. Here the negative evaluation indices are $`n+j`$ for $`q`$ and $`n+1+j`$ for $`p_i`$. The parities of the backward identity, index multipliers and binomial reflection cancel.

For $`J\subseteq[H]=\{1,\ldots,H\}`$, use holes of weights $`h^{-2}`$, and marks among the remaining labels of weights $`h^{-1}`$. The resulting denominator coefficient is

```math
b_j=(n+j)((n-1+j)!)^2\,e_j(h^{-2}:h\le n-1+j).
```

For $`i=3,4`$ the numerator coefficient is

```math
a_{i,j}=(n+1+j)^{i-2}((n+j)!)^2
 \sum_{\substack{J\subseteq[n+j]\\|J|=j}}\prod_{h\in J}h^{-2}\,
                 e_i(h^{-1}:h\in[n+j]\setminus J).
```

Define $`R_{i,j}=a_{i,j}/[b_j n(n+1)^{i-2}]`$. With $`N=n-1+j`$, this is the mark expectation in the hole law proportional to $`\prod_{h\in J}h^{-2}`$ on $`[N+1]`$, times the prefactor

```math
(1+j/n)(1+j/(n+1))^{i-2}\frac{e_j([N+1])}{e_j([N])}.
\tag{5}
```

The shorthand $`e_j([N])`$ here uses the hole weights. This prefactor lies between 1 and $`(1+j/n)^i`$. In fact $`e_j([N])/e_{j-1}([N])\ge n/(jN^2)`$ for $`j>0`$, by counting the available labels after a choice of $`j-1`$, and this gives the bound on the last factor in (5). If $`\mathbb E_y`$ uses weights proportional to $`b_j y^j`$, then for a scalar $`c_n>0`$ independent of $`u`$

```math
G_n(1+u)=\int\frac{d\mu_n(s)}{1+u-s}
   =\frac{c_n}{1+u}\left(\mathbb E_y R_{3,J}+(n+1)\mathbb E_y R_{4,J}\right).
\tag{6}
```

Indeed the compact variable $`1+u`$ corresponds to the original argument $`1+1/u`$. The degree difference yields the quotient $`p(1+1/u)/(u q(1+1/u))=(p_3^*(y)+p_4^*(y))/[(1+u)q^*(y)]`$. The denominators cancel after reflection.

For a list of distinct positive integer labels with weights $`h^{-2}`$, $`e_j/e_{j-1}\le5/j^2`$. At least $`j-\lfloor j/2\rfloor`$ labels of a $`j`$-set exceed $`\lfloor j/2\rfloor`$, and summing their weights first proves this for $`j\ge2`$; at $`j=1`$ their total is at most 2. For a full interval with at least $`2j`$ labels the ratio is at least $`1/(4j^2)`$, by summing the weights in $`[j,2j]`$ after removing the $`j-1`$ largest weights. The exact adjacent series ratio for $`z=j+1`$ is

```math
\frac{b_{j+1}y}{b_j}
 =(n+j+1)(n+j)y
 \left(\frac{e_{j+1}([n-1+j])}{e_j([n-1+j])}+\frac1{(n+j)^2}\right).
\tag{7}
```

It is at most $`6(v/z+\sqrt y)^2`$ and, if $`z\le n-2`$, at least $`v^2/(4z^2)`$.

For $`0<u\le2^{-26}`$ and the theorem's ranks, $`v/n\le2^{-13}`$, $`a\ge5\cdot10^6`$, and $`\ell\ge12\log2>8.28`$. With $`M_0=\lceil8v\rceil+\lceil10a\rceil`$, $`M_0/n\le1/1000`$, using $`e^a\ge a^3/6`$. The upper ratio is at most $`1/4`$ after the index $`\lceil8v\rceil`$. The discarded indices $`j\ge M_0`$ have weighted probability at most $`4n^{-10}`$ for the polynomial weight $`(1+j/n)^4`$. Compare to the normalizer term at $`\lceil8v\rceil`$ and sum the geometric series, since each step in the polynomial weight contributes a factor less than two. For $`v>64a`$, comparing to the term at $`\lfloor v/4\rfloor`$ with ratios at least 4 discards $`j\le\lfloor v/8\rfloor`$ with weighted probability at most $`12n^{-10}`$. These estimates follow from $`2(1+M_0/n)^4 4^{-\lceil10a\rceil}`$ and $`(1+M_0/n)^4(4/3)4^{1-v/8}`$. Globally $`R_{i,j}\le(1+j/n)^i(1+a)^i/i!`$, since at most the first $`n`$ harmonic weights can be occupied. Also $`(1+a)^4\le n^2`$.

When $`v\le2^{21}a`$, keep the full coarse upper range $`j<M_0`$, so $`j+1\le17{,}000{,}000a`$. For $`L_j=\sum_{j<h\le n+j}h^{-1}`$, integral comparison gives $`|L_j-\ell|\le\sqrt a`$ and $`\ell\ge a-\sqrt a`$. Use $`\log(17{,}000{,}000a)+2\le\sqrt a`$, which holds at $`5\cdot10^6`$ and propagates by differentiation. The occupied harmonic sum $`H`$ lies between $`L_j`$ and $`L_j+X`$, where $`X`$ is the sum of occupied $`h^{-1}`$ for $`h\le j`$. The odds that a label $`h`$ is absent from the hole set given previous absences are $`h^2e_j/e_{j-1}`$ in the list with those labels and $`h`$ omitted. Thus the conditional probability is at most $`5h^2/j^2`$ when $`j>0`$. Grouping the terms of $`X^4`$ by their distinct labels gives $`\mathbb E X^4\le5+7\cdot5^2+6\cdot5^3+5^4<7^4`$ since $`\sum_{h\le j}5h/j^2\le5`$; $`X=0`$ when $`j=0`$. Ordering the marks gives $`(H-3)^i\le i! e_i\le H^i`$ when $`H\ge3`$. Since $`(\sqrt a+7)/(a-\sqrt a)<1/1000`$, the retained $`i! R_{i,j}`$ is between $`0.999^4\ell^i`$ and $`1.001^8\ell^i`$, including (5).

When $`v>2^{21}a`$, use the following sharper elementary-symmetric bounds. For $`[N]`$ with at most four labels omitted and $`100\le m\le N/128`$, let $`e_j`$ use that list. Then

```math
\frac{\pi^2}{4(m+7+2m^2/N)^2}\le e_m/e_{m-1}
 \le\frac{\pi^2}{4(m-1)^2}.
\tag{8}
```

For a proof, tilt the coefficients by $`R^{2j}`$. After normalization this gives the law of independent Bernoulli variables with probabilities $`R^2/(R^2+h^2)`$. Its mean is between $`R\arctan(N/R)-5`$ and $`R\arctan(N/R)`$ by the sum-integral comparison and the omitted labels. At $`R_-=(2/\pi)(m-1)`$ the mean is at most $`m-1`$. At $`R_+=(2/\pi)(m+7+2m^2/N)\le m`$ it is at least $`m+2`$, using $`\arctan(N/R_+)\ge\pi/2-R_+/N`$. Darroch's theorem locates the mode within distance one of the mean. Log concavity of the Bernoulli sum therefore gives $`R_-^2e_m/e_{m-1}\le1\le R_+^2e_m/e_{m-1}`$. [Darroch, 1964](https://doi.org/10.1214/aoms/1177703287) · [Gnedin, Section 5.1](https://arxiv.org/html/2408.06477v1#S5.SS1)

On the retained coarse range $`v/8<z=j+1\le9v`$, equation (8) applies with $`m=z,N=n-1+j`$. Here $`7/z+2z/N<3/1000`$, $`z/(z-1)<1.001`$, $`1+z/n<1.002`$, and $`z^2/(n+j)^2<2/10^6`$. Inserting (8) into (7), with $`3.14<\pi<22/7`$, gives

```math
(49/20)(v/z)^2\le b_{j+1}y/b_j\le (5/2)(v/z)^2 .
```

Keep only $`31v/20<j+1<13v/8`$. On the discarded lower part compare to index $`\lfloor25v/16\rfloor`$, using adjacent ratios at least $`1003/1000`$; the first omitted index is at least $`v/80-2`$ steps away. On the upper part compare to $`\lceil8v/5\rceil`$, using ratios at most $`125/128`$ for distance at least $`v/40-2`$. The two resulting geometric bounds are below $`n^{-20}`$ each: use $`\log(1003/1000)\ge3/1003`$, $`-\log(125/128)\ge3/128`$, and $`v>2^{21}a`$. The polynomial weight is less than two on the coarse retained range, so all discarded weighted probability is below $`20n^{-10}`$.

For each central index, use (8) with $`m=j,N=n+j`$. Its two parameters $`R_-,R_+`$ satisfy $`0.98v\le R_-\le R_+\le1.04v`$. Indeed $`j+1>31v/20`$, $`j<13v/8`$, $`v/n\le2^{-13}`$, and constants divided by $`v`$ are below $`1/1000`$ in this regime. Conditioning on the absence of at most three previous marks and testing a new label calls (8) with at most four omissions. Its conditional probability of absence from the holes is $`h^2r/(1+h^2r)`$, where $`r=e_j/e_{j-1}`$ on the remaining list. Multiplying these conditional bounds along each prescribed mark set squeezes the expected $`e_i`$ of the occupied weights between $`e_i(h/(h^2+R_+^2))`$ and $`e_i(h/(h^2+R_-^2))`$ for $`1\le h\le n+j`$.

For such an $`R`$, the sum of its weights differs from $`\tfrac12\log(1+(n+j)^2/R^2)`$ by at most $`1/R`$, by the total variation bound of the integrand $`x/(x^2+R^2)`$. Each weight is at most $`1/(2R)`$. The integral equals $`\ell+\log((n+j)/n)+\log((1+v)/v)+\log(v/R)+\tfrac12\log(1+R^2/(n+j)^2)`$. Use $`1/R,1/v,R^2/(2(n+j)^2)<1/1000`$, $`j/n\le1/1000`$, $`\log(1.04)<1/25`$, and $`-\log(0.98)\le1/49`$. These bounds, with the loss of at most three maximally weighted choices when choosing distinct marks, give $`(\ell-1/20)^i\le i!R_{i,j}\le1.001^4(\ell+1/20)^i`$, including (5).

Together the two regimes give

```math
\frac{9759}{10000}\frac{\ell^i}{i!}\le\mathbb E_y R_{i,J}
 \le\frac{10287}{10000}\frac{\ell^i}{i!}.
```

Indeed the discarded probability is at most $`20n^{-10}<10^{-4}`$, and the discarded expected contribution at most $`20n^{-8}/i!<10^{-4}\ell^i/i!`$. The remaining rational comparisons follow using $`\ell\ge8.28`$ in the central estimate or $`0.999^4,1.001^8`$ in the small regime. Replacing $`u`$ by $`u/2`$ increases $`\ell`$ by at most $`\log\sqrt 2<7/20`$. Positivity of both terms in (6) therefore gives

```math
G_n(1+u/2)/G_n(1+u)
 \le(1001/1000)(10287/9759)(1+(7/20)/8.28)^4<5/4.
```

Under the preceding comparison, the positive Cauchy transform $`G_n`$ is convex on $`(1,\infty)`$. Its secant bounds $`-uG_n'(1+u)/G_n(1+u)`$ above by $`2(G_n(1+u/2)/G_n(1+u)-1)<1/2`$. Thus $`\mu_n(2R-4R^2)=2uG_n(1+u)+4u^2G_n'(1+u)>0`$. Equation (4) proves $`S_n(t)>1`$ in the last band.

The four ranges meet at $`t=1/8`$, $`u=2^{-11}`$, and $`u=2^{-26}`$ and cover all pivots. The reduction to alternating signs completes the proof. The rational checker can be replayed with $`\texttt{python3 -IB verify.py}`$. It checks the density and scalar comparisons and independently specializes the two reflected identities at ranks $`4,6,9,12,24`$ through order eight. The all-rank implication follows from the analytic estimates above.
