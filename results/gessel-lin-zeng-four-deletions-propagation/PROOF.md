# A cubic moment estimate for four-deletion propagation

For a positive integer $`r`$ and $`0\le i\le r`$, let $`A_{r,i}(x)`$ count internal descents of Jacobi–Stirling words after deleting $`i`$ barred labels from $`\{\bar1,1,1,\ldots,\bar r,r,r\}`$, weighting every deletion set equally. The order is $`\bar1<1<\cdots<\bar r<r`$, and each letter between the copies of an unbarred label $`h`$ must exceed $`h`$. The original Gessel–Lin–Zeng polynomial is $`xA_{r,i}(x)`$ because it counts the terminal descent. Put $`D_L f=(1+Lx)f+x(1-x)f'`$, $`P_n=A_{n,0}`$ and $`B_n=D_{3n-1}A_{n+1,4}`$. Write $`B\prec P`$ when $`P`$ has simple negative zeros, $`\deg B=\deg P-1`$ and $`B`$ has a zero in each consecutive gap. Ma–Wang's Remark 1 proposes $`B_n\prec P_n`$ for every integer $`n=k-2\ge3`$. It is sufficient for four-deletion real-rootedness at rank $`k`$. [Ma–Wang §4](https://arxiv.org/html/2610.03111v1#S4) · [Gessel–Lin–Zeng Conjecture 15](https://arxiv.org/html/1201.0622v2#S5)

**Theorem.** For every integer $`n\ge 2^{4600}`$, $`B_{n-1}\prec P_{n-1}`$ implies $`B_n\prec P_n`$.

The initial conditional theorem starts at $`n\ge2^{2^{23}}`$, and the reviewed directional refinement at $`n\ge2^{130{,}000}`$. The comparison at the new threshold's predecessor remains open. [Earlier propagation proof](https://github.com/Toolbloxindex/solved-problems/blob/v1.22.0/results/gessel-lin-zeng-four-deletions-propagation/PROOF.md)

## Established inputs

Use the source reduction and effective limiting moments of the earlier proof. Let $`M=3n-3`$, $`q=D_M P_{n-1}`$ and $`p=D_M(A_{n,3}+B_{n-1})`$. The insertion recurrence gives $`P_n=D_{M+1}q`$ and $`B_n=D_{M+2}p`$. The proof uses Ma–Wang's three-deletion comparison and the preceding interlacing $`B_{n-1}\prec P_{n-1}`$ to obtain a positive measure $`\mu_n`$ of mass 1. It assigns to $`s=-\alpha/(1-\alpha)`$, at a root $`\alpha`$ of $`q`$, mass proportional to $`p(\alpha)/[(1-\alpha)q'(\alpha)]`$. At a zero $`x`$ of $`P_n`$ put $`t=-x/(1-x)`$. The $`q`$-roots strictly interlace the $`P_n`$-roots, so $`s\ne t`$ at these pivots. The score

```math
S_n(t)=\int \frac{(1-s)^2}{(t-s)^2}\,d\mu_n(s)
```

satisfies $`qB_n=-xq^2[p(1)/q(1)](S_n(t)-1)`$ there. A score strictly above one at every pivot gives $`B_n`$ the alternating signs of $`q`$, which proves strict interlacing by the degree of $`B_n`$.

The limiting fourth residue measure $`\mu_4`$ has mass one, variation at most two, and Cauchy transform

```math
G_4(z)=z^{-1}C(1/z)^4/Y(1/z)^3,\qquad
 C(w)=-\log(1-w)/w,\qquad
 Y(w)=\int_0^1\frac{(3/2)\sqrt{1-s}}{1-ws}\,ds.
```

The first three profile measures are positive. The signed fourth profile and each intermediate normalized array have variation at most two. These limit and variation statements, the pivot moments and the transport recurrences below are inputs from the initial proof. We also use its near-zero score $`S_n(t)>1`$ for $`0<t\le1/8`$ at $`n\ge2^{334}`$, and the directional reflected comparison, with its rank constants rechecked below. [Initial proof and source recurrences](https://github.com/Toolbloxindex/solved-problems/blob/v1.22.0/results/gessel-lin-zeng-four-deletions-propagation/PROOF.md)

## Cubic moment comparison

Let $`V_d=\sum_{j\ge0}v_{d,j}w^j`$ be the empirical moment series of the undeleted compact pivot of degree $`d`$, and $`V`$ its limit. The constant terms are one. Put $`\kappa=\lfloor(d+1)/2\rfloor+2`$, $`C_d=d+\kappa`$, and $`\alpha=d/C_d`$. The earlier root recurrence and convergence give

```math
H_d=1+\alpha((1-w)V_d-1)-w/C_d,\quad
 H=1+\tfrac23((1-w)V-1)=Y^{-1},
 \quad (d+1)v_{d+1,j}-d v_{d,j}=-j[w^j]\log H_d .
```

Also $`-j[w^j]\log H=v_j`$ for $`j\ge1`$, by averaging the increments. We use $`d\ge2`$, so $`\alpha\ge1/3`$ and $`|\alpha-2/3|\le2/d`$.

Every convex combination $`K`$ of $`H_d,H`$ is $`1-w\int(1-ws)^{-1}d\rho(s)`$ with $`\rho\ge0`$ on $`[0,1)`$ and $`\int(1-s)^{-1}d\rho\le1`$. For $`H_d`$ the measure is $`\alpha(1-s)\nu_d+C_d^{-1}\delta_0`$, with $`\nu_d`$ the empirical pivot law, and the integral is $`(d+1)/C_d\le1`$. For $`H`$ use $`(2/3)(1-s)\nu`$ with $`\nu`$ the limiting law.

The coefficients of $`K^{-1}`$ decrease from one. To see this first take a finite atomic $`\rho`$. The rational function $`f(z)=K(1/z)=1-\sum_i r_i/(z-s_i)`$ is strictly increasing between the distinct poles and has one zero in each gap and one in $`(s_{\max},1]`$, because $`f(1)\ge0`$. These account for its numerator degree. The partial fractions of $`f^{-1}`$ have positive residues $`1/f'(\zeta)`$ at these zeros and constant part one. The residues sum to the mass of $`\rho`$ by comparison at infinity, so the positive-order coefficients of $`K^{-1}`$ are moments of mass at most one on $`[0,1]`$. The zero measure gives the same conclusion. For general $`\rho`$, quantize each location down to a multiple of $`1/M`$. This preserves the weighted integral bound. Every moment converges, and each inverse coefficient depends only on finitely many moments. The decreasing property persists.

Interpret $`I=\int_0^1(H+x(H_d-H))^{-1}dx`$ coefficientwise. Its coefficients also decrease from one. With $`E=V_d-V`$ and $`B=(\alpha-2/3)((1-w)V-1)-w/C_d`$, the log difference is $`\alpha(1-w)EI+BI`$. The series $`B`$ has zero constant term and absolute coefficient sum at most $`3/d`$ by telescoping the decreasing moments of $`V`$. In the coefficient of order $`j`$, the first term has diagonal $`\alpha`$ and lower-order coefficients of opposite sign with total absolute weight at most $`\alpha`$. Thus the update for $`v_{d+1,j}-v_j`$ has diagonal $`d-j\alpha`$ before division by $`d+1`$, lower weight at most $`j\alpha`$, and forcing at most $`3j/d`$. Inducting in $`d`$, take $`9j/d`$ at order $`j`$ and $`9(j-1)/d`$ at all lower orders. For $`d\ge\max(2,j)`$ the diagonal is nonnegative and the bound on the numerator is $`9j-9j\alpha/d+3j/d\le9j`$. Earlier degrees use the unit error bound. This proves $`|v_{d,j}-v_j|\le9j/d`$ for $`d\ge2`$.

Write $`W=H_d^{-1}`$ and $`\Delta=W-Y=-WY(\alpha(1-w)E+B)`$. For a series $`A`$ let $`\|A\|_{1,\le j}`$ be the sum of absolute coefficients through $`j`$. Each coefficient of $`(1-w)WY`$ has absolute value at most one, since it is $`Y_r-\sum_{k=1}^r(W_{k-1}-W_k)Y_{r-k}`$, a difference of two terms in $`[0,1]`$. Also $`\|(1-w)^2 WY\|_1\le4`$ by multiplying the differences of the two decreasing series. Because $`E_0=B_0=0`$, $`\|E\|_{1,\le j}\le9j(j+1)/(2d)`$, and the coefficients of $`WY`$ at orders $`0,\ldots,j-1`$ are at most $`j`$, we obtain

```math
|\Delta_j|\le (9j(j+1)/2+3j)/d\le5(j+1)^2/d,\qquad
 \|(1-w)\Delta\|_{1,\le j}\le(18j(j+1)+3(j+1))/d .
\tag{9}
```

For clarity the earlier normalized stage on a moment series $`F`$ has increment

```math
\frac{W[-w(1-w)F'+(\delta-1+w)F]+(1-\delta)F}{C_d+\delta-1}.
```

The incoming profile at rank $`n-1`$ is $`F_{i,n-1}`$ for $`i=1,2,3,4`$, respectively from the pairs $`(A_{n-1,1},P_{n-1})`$, $`(A_{n-1,2},q_{n-1})`$, and $`(p_{3,n-1},q_{n-1})`$, $`(p_{4,n-1},q_{n-1})`$. Here $`q_n=q`$, $`p_{3,n}=D_M A_{n,3}`$, and $`p_{4,n}=D_M B_{n-1}`$. The earlier insertion identities give the following steps at rank $`n`$.

| $`i`$ | Initial $`d`$ | Shifts $`\delta`$ | Stage denominators | Fresh input |
|---|---:|---|---|---|
| 1 | $`2n-3`$ | $`0,0`$ | $`3n-3,3n-2`$ | $`H_{2n-3}^{-1}`$ between steps |
| 2 | $`2n-4`$ | $`1,0`$ | $`3n-4,3n-3`$ | $`F_{1,n-1}`$ between steps |
| 3 | $`2n-4`$ | $`1,1`$ | $`3n-4,3n-2`$ | $`F_{2,n-1}`$ before steps |
| 4 | $`2n-4`$ | $`2,1`$ | $`3n-3,3n-2`$ | $`F_{3,n-1}`$ before steps |

The fresh fraction is $`2i/(3n-i)`$, at most $`4/n`$ and within $`6/n^2`$ of $`2i/(3n)`$ for $`n\ge5`$. In that range the stage denominators are at least $`2n`$, within five of $`3n`$, and $`d\ge n`$. The fourth family initializes at rank four when its old fourth summand vanishes.

Use maximum absolute coefficient norm through order $`j`$ and let $`K=j+1`$. Multiplication of $`-w(1-w)F'`$ by $`W`$ has diagonal $`-r`$ and lower row entries $`k(W_{r-k-1}-W_{r-k})\ge0`$ at row $`r`$. Their sum is at most $`r`$ by telescoping, so the row norm is at most $`2r`$. The remaining multiplier has row norm at most $`2K+1`$. Thus the whole numerator operator has norm at most $`5K`$, also when using $`Y`$ in place of $`W`$. The actual stage moves a profile by at most $`5K/n`$, using norm at most two for inputs. A mix moves it by at most $`12/n`$, since a fresh positive input has norm one. Hence every input is within $`22K/n`$ of the old profile.

When replacing $`W`$ by $`Y`$, keep $`(1-w)\Delta`$ together in the derivative term. The operator there has row norm at most $`j\|(1-w)\Delta\|_{1,\le j}\le21K^3/d`$ by (9). The multiplier $`\Delta(\delta-1+w)`$ adds at most $`10K^3/d`$. This gives stage replacement loss at most $`31K^3/n^2`$. Replacing the stage denominator by $`3n`$ costs at most $`9K/n^2`$ since the reciprocal change is at most $`5/(6n^2)`$. After extracting $`1/n`$, the linearized operator has norm at most $`2K`$. Changing both stage inputs to the old profile costs at most $`88K^2/n^2`$. Changing the mixture input to the old profile costs at most $`88K/n^2`$, and changing the fraction to $`2i/(3n)`$ costs at most $`24/n^2`$. Replacing the first-family seed by $`Y`$ costs at most $`20K^2/n^2`$ by (9). Therefore the total remainder is at most $`(62K^3+108K^2+106K+24)/n^2\le300K^3/n^2`$.

With $`c=3/2`$ and $`B_i=(3-i)(1-Y)/2+wY`$, the resulting first-order increment is

```math
\frac{-Yw(1-w)F_{i,n-1}'+B_i F_{i,n-1}
          +i(F^{\rm fresh}-F_{i,n-1})}{cn},
```

where the fresh term is $`Y`$ at $`i=1`$ and $`F_{i-1,n-1}`$ otherwise. The fixed family is $`F_i=C^i/Y^{i-1}`$ from the earlier proof. At order $`j\ge1`$ the diagonal error factor is $`1-(j+i)/(cn)`$. The lower derivative row is nonnegative and has sum at most $`j-1`$ by telescoping. The other lower row from $`B_i`$ is nonnegative with sum at most $`i`$, since $`Y`$ decreases, has constant term one and $`Y(1)=3`$. The order zero error vanishes.

Induct on rank with $`E_{i,j}/n`$, $`E_{i,j}=8192\cdot64^{i-1}(j+1)^3`$. Initialize $`n\le5`$ and $`n<2(j+i)`$ by the raw moment error bound four. In the other steps the diagonal factor is nonnegative, and multiplying the new error estimate by $`cn(n-1)/E_{i,j}`$ reduces the required inequality to the remaining allowance

```math
j+i-c-(j+i-1)(j/(j+1))^3\ \ge1/4 .
```

Indeed the left side is at least $`j(1-(j/(j+1))^2)-1/2`$, which is at least $`1/4`$ because $`4j(2j+1)-3(j+1)^2=(j-1)(5j+3)`$. The preceding family costs at most $`i/64`$, or zero when $`i=1`$, and the remainder costs at most $`300c/8192`$. Their sum is below $`1/4`$, proving the induction. Finally the aggregate differs from the fourth profile by at most $`12/n`$, from third weight $`8/(3n-1)`$ and variation bounds one and two. As $`8192\cdot64^3+12<2^{32}`$, the aggregate obeys

```math
\big|\mu_n(s^j)-\mu_4(s^j)\big|\le \frac{2^{32}(j+1)^3}{n}\qquad(j\ge1).
\tag{1}
```

The mass at order zero agrees exactly.

## Positivity of the limiting measure

For $`0<s<1`$ write $`v=\sqrt{1-s}`$, $`L=\log((1-v^2)/v^2)`$, $`A=1-v\mathop{\mathrm{atanh}}\nolimits v`$, $`b=\pi v/2`$. The earlier boundary formula is

```math
G_4(s+\mathrm i0)=\frac{(L-\mathrm i\pi)^4}{27(A-\mathrm i b)^3}.
```

The convergence to these boundary values is locally uniform, so Cauchy inversion identifies the entire interior measure with the continuous density $`\sigma_4=-\mathop{\mathrm{Im}}\nolimits G_4/\pi`$. We prove this density positive, including the ranges outside the earlier compact collar.

For $`0<v\le1/256`$ one has $`A>0`$, $`L>\pi`$ and $`vL\le12/256<2A`$, using $`\log 256<6`$, monotonicity of $`v\log(1/v)`$ there and $`\mathop{\mathrm{atanh}}\nolimits v\le v/(1-v^2)`$. Set $`\alpha=\arctan(\pi/L)`$ and $`\beta=\arctan(b/A)`$. Then $`0<\beta\le\alpha<\pi/4`$, so the phase $`-4\alpha+3\beta`$ is strictly between $`-\pi`$ and zero.

For $`255/256\le v<1`$ put $`l=-L`$ and $`a=-A`$. Here $`l>6\log2>4>\pi`$ and

```math
a=\tfrac12v l+v\log(1+1/v)-1>\tfrac38v l ,
```

because $`v(l/8+\log(1+1/v))>(255/256)(1/2+\log2)>1`$. Set $`\alpha=\arctan(\pi/l)`$, $`\beta=\arctan(b/a)`$. Since $`b/a<(4/3)\pi/l`$, concavity of arctangent gives $`\beta<(4/3)\alpha`$, and $`0<4\alpha-3\beta<\pi`$. The phase now is $`-\pi+4\alpha-3\beta`$ modulo $`2\pi`$, again with negative imaginary part. On the middle interval $`1/256\le v\le255/256`$ the rational interval certificate gives $`\sigma_4\ge1/4`$.

At $`z\downarrow1`$, $`Y(1/z)\ge1`$ and $`C(1/z)=z\log(z/(z-1))`$, so $`(z-1)G_4(z)\to0`$. At $`z=-\epsilon\uparrow0`$, $`C(-1/\epsilon)=\epsilon\log(1+1/\epsilon)`$ and, by restricting the beta integral to $`[0,1/2]`$,

```math
Y(-1/\epsilon)\ge \frac{3\epsilon}{2\sqrt2}\log(1+1/(2\epsilon)).
```

Thus $`zG_4(z)\to0`$ there as well. By bounded convergence for the finite signed measure these two limits are its endpoint atoms. The density and absence of atoms show $`\mu_4`$ is a probability measure.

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

## Exterior transfer by moments

For $`2^{-19}\le u\le2^{-11}`$ use $`\phi=2R-4R^2`$. As in the earlier proof,

```math
\eta=-ug'/g=\frac4{(1+u)L_u}+\frac{3uD'}{D},\qquad
 \mu_4(\phi)=2ug(1-2\eta).
```

For $`u\le2^{-12}`$ one has $`D'<0`$ and $`L_u>12\log2`$, so $`\eta<99/200`$. For $`2^{-12}\le u\le2^{-11}`$ use
$`-uD'\ge\sqrt u(\pi/2-2\sqrt u)/2`$, from $`\arctan\sqrt u\le\sqrt u`$ and $`2uD'=D-1/(1+u)`$. Then $`\eta\le4/(11\log2)-69/2048<99/200`$, using $`D\le1`$ and $`1/64\le\sqrt u\le1/32`$. Thus $`\mu_4(\phi)>u/50`$, since $`g>1`$.

For $`1\le r\le4`$ expand $`R^r=(u/(1+u))^r\sum_{j\ge0}\binom{j+r-1}{j}(s/(1+u))^j`$. From $`(j+1)^3\le(j+r)(j+r+1)(j+r+2)`$, (1) gives

```math
|\mu_n(R^r)-\mu_4(R^r)|\le\frac{2^{32}(r)_3(1+1/u)^3}{n},
 \qquad (r)_3=r(r+1)(r+2).
```

Indeed the product with the binomial coefficient is $`(r)_3\binom{j+r+2}{j}`$. Both tests $`\phi=2R-4R^2`$ and $`J(R)=2R+5R^2-24R^3+16R^4`$ have coefficient absolute sum at most 47, and $`47(4)_3<2^{13}`$. Thus for $`u\ge2^{-19}`$ their transfer error is bounded by $`2^{45}(2^{19}+1)^3/n`$. At $`n\ge2^{4600}`$ it is strictly less than both $`2^{-19}/50`$ and $`(2/25)2^{-11}`$. This proves $`S_n(1-u)>1`$ in the quadratic and quartic bands, including their common endpoint.

## Compact transfer without signed leakage

Let $`F_m`$ be the normalized Fejér polynomial

```math
F_m((1+\cos\theta)/2)=m^{-2}\left|\sum_{k=0}^{m-1}e^{\mathrm i k\theta}\right|^2.
```

For $`m\ge6`$, $`0\le x\le\pi/2`$, we claim $`\sin^2(mx)\le(3/4)m\sin x`$. For $`y=mx\le7/5`$, the decreasing alternating terms give $`\sin^2 y\le y^2-y^4/3+2y^6/45`$. For $`y>0`$ divide by $`y`$. The derivative of $`y-y^3/3+2y^5/45`$ is $`(1-y^2/3)(1-2y^2/3)`$, and its maximum on $`[0,7/5]`$ is $`(3/5)\sqrt{3/2}<(3/4)(99/100)`$. Since $`\sin x\ge x(1-x^2/6)`$ and $`x\le(7/5)/6`$ in this range, $`m\sin x\ge(99/100)y`$. If $`y\ge7/5`$, monotonicity on $`[0,\pi/2]`$ gives $`m\sin x\ge m\sin((7/5)/m)\ge(99/100)(7/5)>4/3`$, proving the claim there too.

For $`r=|s-t|>0`$, take $`x=\arcsin r`$; then $`F_m(1-r^2)=\sin^2(mx)/(m^2r^2)`$. Hence

```math
Q_t(s)=\tfrac{16}{9}m^2(1-s)^2F_m(1-(s-t)^2)^2
 \ \le\ \frac{(1-s)^2}{(s-t)^2}.
```

Use $`m=570`$. For $`1/8\le t\le1-1/128`$ the left window $`[t-1/m,t]`$ lies where $`181/2048\le\sqrt{1-s}\le31/32`$, with weighted density $`v^4\sigma_4\ge3/4000`$. The right window $`[t,t+1/640]`$ lies where $`5/64\le\sqrt{1-s}\le31/32`$, with $`v^4\sigma_4\ge53/100000`$. Both floors are checked by outward rational interval evaluation of the earlier density expression. Specifically, multiplying numerator and denominator of $`G_4(s+\mathrm i0)`$ by $`(A+\mathrm i b)^3`$ gives a density denominator $`27(A^2+b^2)^3`$ and numerator

```math
4L(L^2-\pi^2)A(A^2-3b^2)
   -(L^4-6\pi^2L^2+\pi^4)(v/2)(3A^2-b^2).
```

The checker encloses $`L,A`$ by monotonicity and covers the two positive windows by 29 and 28 cells, respectively. It uses the same formula for the 320 cells in the qualitative positivity band.

On either window $`r\le1/m`$. With $`y=mr`$, one has $`y\le m\arcsin r\le(3/2)y\le3/2<\pi/2`$, by integrating the derivative of arcsine bounded by $`3/2`$. Thus $`\sin(m\arcsin r)/(mr)\ge\sin y/y\ge1-y^2/6`$, including the value at zero by continuity. The rest of the probability measure $`\mu_4`$ contributes nonnegatively. Writing $`I(x)=\int_0^x(1-y^2/6)^4\,dy`$, we obtain

```math
\mu_4(Q_t)\ \ge\ \frac{16m}{9}
   \left(\frac3{4000}I(1)+\frac{53}{100000}I(m/640)\right).
```

The cosine expansion of $`F_m`$ is a convex combination of $`T_k(1-2(s-t)^2)`$ after substitution, with $`k\le m-1`$. The coefficient sum of $`1-2(s-t)^2`$ in absolute value is at most 7, so the Chebyshev recurrence bounds those norms by $`15^k`$. Therefore $`Q_t`$ has degree at most $`4m-2=2278`$ and coefficient sum norm at most $`(16/9)4m^2\,15^{2m-2}`$. By (1) its total transfer loss is below $`1/1024`$ at $`n\ge2^{4600}`$. Exact integration gives $`\mu_n(Q_t)>1.0169`$ after that allowance, and the positive finite measure ensures $`S_n(t)\ge\mu_n(Q_t)`$.

## Wider inner exterior

For $`0<u\le2^{-19}`$, set $`y=u/(1+u)`$, $`v=n\sqrt y`$, $`a=\log n`$, and $`\ell=\log(n/(1+v))`$. At the claimed ranks, $`a>3100`$ and $`v/n<1/724`$. We use the reflected coefficient identities of the earlier proof, whose relevant features are as follows. Write $`e_j([H])`$ for the elementary symmetric function of order $`j`$ on $`h^{-2}`$ for $`1\le h\le H`$. The probability of index $`j\ge0`$ is proportional to $`b_j y^j`$, where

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

For $`v\le2^{21}a`$, retain all $`j<M_0`$. Both $`j+1`$ and $`v+1`$ are at most $`17{,}000{,}000a`$. Put $`L_j=\sum_{h=j+1}^{n+j}h^{-1}`$. Integral comparison gives $`a-\log(j+1)\le L_j\le a+1`$. Hence both $`|L_j-\ell|`$ and $`a-\ell`$ are at most $`b(a)=\log(17{,}000{,}000a)+2`$. At $`a=3100`$, $`b(a)<28`$ and the ratio $`(b(a)+7)/(a-b(a))<0.0114`$. Its denominator is increasing and positive, and the ratio decreases because its derivative has the sign of $`(a+7)/a-b(a)-7`$.

The occupied harmonic sum $`H`$ lies between $`L_j`$ and $`L_j+X`$, where $`X`$ is the sum of occupied $`h^{-1}`$ for $`h\le j`$. For $`j>0`$, after conditioning on earlier distinct marks, the probability of occupying $`h`$ is at most $`5h^2/j^2`$, by the elementary upper bound in (5) applied after deleting those marks and the tested label. Expanding $`X^4`$ according to the multiplicities of its distinct labels thus gives $`\mathbb E X^4\le5+7\cdot5^2+6\cdot5^3+5^4<7^4`$, because $`\sum_{h=1}^j 5h/j^2\le5`$ and $`h^{-k}\le h^{-1}`$ for each positive integer $`k`$. For $`j=0`$ take $`X=0`$. Ordering the choices of marks gives $`(H-3)^i\le i!e_i\le H^i`$, since one loses at most three unit weights and $`H\ge L_j>3`$ on this window. The triangle inequality in $`L^i`$ bounds the upper $`i`$-th root of the expected numerator by $`L_j+7`$. On this branch, $`j/n\le17{,}000{,}000a/e^a\le120(17{,}000{,}000)/a^4<10^{-4}`$ by $`e^a\ge a^5/120`$. The prefactor thus lies between 1 and $`(1+10^{-4})^4`$, and we get

```math
(1-0.0114)^4\ell^i\le i!R_{i,j}\le (1+0.0114)^4(1+10^{-4})^4\ell^i .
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

Put $`V=2^{21}\cdot3100`$, $`n_0=3100^3/6`$, $`\epsilon=1/n_0`$, $`\nu=56/V`$ and $`c=1/724`$. The two directions use different ranges of (5).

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

The discarded probability is below $`20n^{-10}<10^{-4}`$, and the discarded contribution to $`i!\mathbb E_y R_{i,J}`$ is below $`20n^{-8}<10^{-4}`$, by the global bound and $`(1+a)^4\le n^2`$. Combining (6) and (8) with $`\ell>6.58`$ and the rational comparisons in the certificate, the expectations $`i!\mathbb E_y R_{i,J}/\ell^i`$, $`i=3,4`$, lie in $`[0.954,1.048]`$ in the small branch and in $`[0.988,1.016]`$ in the large branch. The larger small-branch interval contains the large-branch interval as well.

If $`u'=2u/3`$, then $`v(u')\ge\sqrt{2/3}\,v(u)`$, directly from $`y=u/(1+u)`$, so $`\ell(u')-\ell(u)\le\tfrac12\log(3/2)<0.203`$. If both arguments use the large branch, the positive coefficients in (4) give a transform ratio bounded by $`1.001(1.016/0.988)(1+0.203/6.58)^4<7/6`$. If either argument uses the small branch, $`v(u)\le\sqrt{3/2}\,2^{21}a`$; since $`\sqrt{3/2}<5/4`$, this gives $`\ell(u)\ge a-b(a)>3000`$. Both expectations then fit the larger envelope and the transform ratio is bounded by $`1.001(1.048/0.954)(1+0.203/3000)^4<7/6`$.
The positive finite measure makes $`G_n`$ convex on $`(1,\infty)`$. Thus $`-uG_n'(1+u)/G_n(1+u)\le 3[G_n(1+u')/G_n(1+u)-1]<1/2`$. It follows that $`\mu_n(\phi)>0`$, proving the strict score bound in the last exterior band.

The near-zero estimate applies at $`n\ge2^{4600}`$. The compact and exterior ranges meet at $`t=1/8`$ and $`u=1/128,2^{-11},2^{-19}`$. The resulting sign pattern proves the theorem. Replay the interval and rational comparisons with <code>python3 -IB verify.py</code>. The moment, score and reflection inputs are earlier mathematical proofs. The calculation here certifies the enclosures and the numerical inequalities in their transfer and the wider reflected estimate.
