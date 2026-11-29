# An explicit starting rank for four Jacobi–Stirling deletions

## Source statement

Let $`A_{k,i}`$ be the descent polynomial counting internal descents of Jacobi–Stirling permutations of the multiset $`\{\bar 1,1,1,\ldots,\bar k,k,k\}`$ with $`i`$ distinct barred labels deleted, summed with equal weights over the deletion sets. Use $`\bar 1<1<\bar 2<2<\cdots`$ and require every entry between the two unbarred copies of $`j`$ to exceed $`j`$. Set $`D_L=(1+Lx)+x(1-x)\partial_x`$.

**Theorem under review.** For every integer $`n\ge8\cdot2^{2^{1007}}`$, with $`k=n+2`$, the zeros of $`D_{3k-7}A_{k-1,4}`$ strictly interlace the zeros of $`A_{k-2,0}`$. In particular the reduced $`A_{k,4}`$ has only simple negative zeros throughout this range. The Gessel–Lin–Zeng numerator includes one additional zero at the origin.

The comparison is the sufficient condition in Remark 1 of Ma–Wang. Their recurrence writes $`A_{k,4}=D_{3k-6}(D_{3k-7}A_{k-1,4}+A_{k-1,3})`$, and both summands inside the outer operator have the same strict sign pattern at the zeros of $`A_{k-2,0}`$ by the comparison and Ma–Wang's three-deletion theorem. The outer insertion preserves simple negative zeros. [Ma–Wang, Remark 1](https://arxiv.org/html/2610.03111v1#S4) · [Gessel–Lin–Zeng, Conjecture 15](https://arxiv.org/html/1201.0622v2#S5)

## Proof organization and dependencies

Use the source reduction, the exact shifted residue arrays, the comparator inversion and the density formulas in the [earlier eventual proof](https://github.com/Toolbloxindex/solved-problems/blob/5d04edae9038e7cac580dfcfd1cde32b66e4e7a0/results/gessel-lin-zeng-eventual-four-deletion-comparison/PROOF.md), published in v1.40.0. The companion [fixed collar](FIXED-COLLAR.md) and [moving near-zero](MOVING-NEAR-ZERO.md) give the exact analytic representations and normalization. The estimates below supply fixed constants in those arguments and cover the literal pivot ranges. Take $`m=2^{1003}`$, $`N=2^{16m}`$ and $`n\ge8N`$. The central strip uses the two-parity deficit iteration, the exterior strip uses the same-rank residue support and signed score transfer, and the near-zero strip uses both the adjacent-coefficient comparison and the Fourier estimate. The [assembly](#assembled-starting-rank) gives the inclusive joins and degree transfer.

The previous threshold-free result and the public fourth density and cubic moment theorem are mathematical dependencies. The finite replays in the private handoff test source identities and scalar bounds. The infinite-rank conclusion uses the analytic proof below. [Published moment and density proof](https://github.com/Toolbloxindex/solved-problems/tree/v1.26.0/results/gessel-lin-zeng-four-deletions-propagation)

## Quantifying the compact deficit

Fix compact collars $`I\Subset J\Subset(0,1)`$. Keep the strict cutoff $`f`$ of the alternate compact proof, supported in the interior of $`J`$, with $`h-f\rho\ge\eta>0`$ on $`J`$. Suppose $`D_t\le Bd^2`$ and the row numerators of both positive kernels are at least $`b>0`$ on nearby pairs in $`J`$. Absorb the carry factor into $`b`$, since it is at least $`1/2`$ at large degrees. Let $`R/d`$ bound the full row error when applying the scaled carry to $`f-M`$, for $`0\le M\le\|f\|_\infty`$. This uses the first two centered moments and is independent of the shell width.

For $`t`$ in the support of $`f`$, take a piecewise linear cutoff $`\chi_t`$ supported on $`[t+\delta,t+2\delta]`$, equal to one on its middle third, and of Lipschitz constant $`3/\delta`$. Let $`\xi_d`$ and $`\zeta_d`$ denote the shifted and empirical measures. If

```math
\left|\int\chi_t\,d(\xi_d-h\,ds)\right|
 +\left|\int\chi_t f\,d(\zeta_d-\rho\,ds)\right|\le\eta\delta/6,
```

then the shell test of $`d\alpha-f+M_d\ge0`$ has mass at least $`d\eta\delta/6`$, because its extra $`M_d`$ term is nonnegative. Each kernel entry on the shell is at least $`b/(4B\delta^2d^2)`$. The resulting gain is at least $`b\eta/(24B\delta d)`$. Taking $`\delta\le b\eta/[24B(R+1)]`$, and small enough to keep the shell within $`J`$, gives $`M_{d+1}\le(M_d-1/d)_+`$ at every degree where the inputs hold.

## Polynomial approximation on the shell

For Lipschitz $`g:[0,1]\to\mathbb R`$, set $`F(\theta)=g((1+\cos\theta)/2)`$. On the circle with arc distance, $`F`$ is even and has Lipschitz constant at most $`\mathop{\mathrm{Lip}}\nolimits(g)/2`$. Convolve it with the normalized positive even trigonometric polynomial

```math
K_m(\theta)=\left|\sum_{j=0}^{m-1} e^{ij\theta}\right|^4
 =\left(\frac{\sin(m\theta/2)}{\sin(\theta/2)}\right)^4.
```

The mean of $`K_m`$ equals $`m^2+2\sum_{j=1}^{m-1}j^2=(2m^3+m)/3`$. On $`0<\theta\le\pi`$, $`K_m(\theta)\le\min(m^4,(\pi/\theta)^4)`$. Separate the first absolute moment at $`\pi/m`$. The two integrals, with measure $`d\theta/\pi`$, are each at most $`\pi m^2/2`$. After normalization the first absolute moment is at most $`3\pi/(2m)`$. The convoluted polynomial therefore differs from $`F`$ by at most $`3\mathop{\mathrm{Lip}}\nolimits(g)/m`$.

The convolution is even and has trigonometric degree at most $`2m-2`$. Substituting $`\cos(k\theta)=T_k(2s-1)`$ gives a polynomial $`Q_m(s)`$ approximating $`g`$ to the same accuracy. Positivity and unit mass of the normalized kernel bound the convolution's supremum by $`\|g\|_\infty`$. Its constant cosine coefficient is bounded by $`\|g\|_\infty`$ and each higher one by $`2\|g\|_\infty`$. The recurrence $`T_{k+1}(2s-1)=2(2s-1)T_k(2s-1)-T_{k-1}(2s-1)`$ gives monomial coefficient norm at most $`7^k`$. Hence

```math
\|g-Q_m\|_\infty\le3\mathop{\mathrm{Lip}}\nolimits(g)/m,
 \qquad \|Q_m\|_1< 3\,7^{2m}\|g\|_\infty.
```

## Substitution at both parities

Apply this to the two literal shell functions $`\chi_t`$ and $`\chi_t f`$ from the pinned proof. Each has supremum at most one, their Lipschitz constants sum to less than $`2^{463}`$, and each signed difference measure has variation at most eight. With $`m=2^{1003}`$ the combined uniform approximation charge is less than $`24\cdot2^{463}/m=3\cdot2^{-537}`$.

The moment tests now require orders through $`2m-2`$. Set $`N=2^{16m}=2^{2^{1007}}`$. At $`d\ge N`$, the two moment charges sum to less than

```math
6\cdot7^{2m}\,2^{37}(2m)^3/\sqrt N
 \ <\ 2^{3052-2m}\ <\ 2^{-537}.
```

The total is below $`2^{-535}<2^{-532}/6=\eta\delta/6`$. This preserves the same decrement of $`1/d`$ at both parities and the same three doubled blocks from $`N`$ to $`8N`$.

## Explicit inputs on a fixed central band

Use $`J_0=[2^{-15},1-2^{-15}]`$ for comparator transfer, $`J_1=[2^{-14},1-2^{-14}]`$ for the old-root collar, and $`J_2=[2^{-13},1-2^{-13}]`$ for output poles. With the saved comparator bound at $`d\ge2^{90}`$, the phase gaps on $`J_1`$ lie between $`1/(2d)`$ and $`2/d`$. On $`J_0`$, $`2^{-18}<\Phi'<2^{38}`$ and $`|\Phi''|<2^{80}`$ follow by differentiating $`\Phi'=1/(t(1-t)^{3/2}(y^2+\pi^2))`$ and using $`|y|<400`$. Thus old coordinate gaps on $`J_1`$ are at least $`2^{-39}/d`$.

For a new pole in $`J_2`$, use the nearest old pole in phase and a symmetric phase interval of radius $`2^{-34}`$ within $`J_1`$. The nearest phase distance is at most $`2/d`$; the other phase distances are at least $`1/(4d)`$. For the paired labels at index distance $`m`$, the two scaled distances differ from $`m,-m`$ by at most five, by the grid representation. For $`m\ge10`$ this gives paired reciprocals bounded by $`40/m^2`$. There are at most 12 unpaired labels at the phase ends. Converting a scaled phase reciprocal to a scaled coordinate reciprocal incurs a per-term error at most $`2^{98}/d`$, by the bound $`\sup|\Phi''|/(2d\inf\Phi')`$. Roots outside the phase interval are at coordinate distance at least $`2^{-72}`$. These bounds and the normalized pivot equation bound the remaining nearest reciprocal by $`2^{102}`$ in normalized units. In particular the nearest coordinate distance is at least $`2^{-102}/d`$, since the other local distances have the phase-gap bound. The upper bound on the nearest phase distance gives a coordinate distance at most $`2^{19}/d`$. Summing the squared reciprocals of the local poles on both sides using the spacing $`2^{-39}/d`$, and bounding the distant terms directly, gives the coarse estimates $`2^{-70}d^2\le D_t\le2^{210}d^2`$. The comparator and pivot bounds apply to both parities.

For moments through order $`m`$, the published aggregate error is $`2^{32}(m+1)^3/n`$. Replacing the aggregate by the fourth array costs at most $`3\cdot8/(3n-1)`$ per moment by variation. The full-rank shifted moments use differences of adjacent fourth moments and $`2/3`$ times an empirical moment one order higher. At a half rank, use the $`K^1`$ column displacement bound $`1/\sqrt{C_1}`$, shifted input mass at most $`8/3`$, and the Lipschitz constant $`m`$ of $`s^m`$. The two positive injections and renormalization change each moment by at most $`100/d`$. Thus $`2^{37}(m+2)^3/\sqrt d`$ is a common error allowance for the shifted and empirical arrays in both parities at these degrees. This supplies fixed-band inputs for the shell estimate. It still leaves the cutoff profile constants and its fit to the endpoint ranges to quantify. [Published moment rate](https://github.com/Toolbloxindex/solved-problems/tree/v1.26.0/results/gessel-lin-zeng-four-deletions-propagation)


An independent normalization of both parities follows by expanding $`1-s=(1-t)+(t-s)`$ in $`K^1`$. With $`S_1=(\kappa t-1)/(t(1-t))`$ and $`D_t=t(1-t)S_2+B_t`$, its zeroth moment is $`1+(tS_1-B_t)/D_t=1-1/(tD_t)`$; its first centered moment is $`-[t(1-t)S_1+td]/D_t=(1-Ct)/D_t`$. In $`K^0`$ the constant numerator gives the other displayed triple directly. Both carry factors differ from one by at most $`100/d`$, using $`d_{
m new}=d+1`$, $`C_i\ge d`$, and $`\beta_0\le8/d`$. Positivity of the shifted profile bounds its mass by $`2+2/3`$. Strict interlacing of the old and new pole lists gives empirical moment change at most $`1/(d+1)`$, by summing the bounds of each new gap for the increasing test $`s^j`$. The shifted test instead uses the column displacement of $`K^1`$, at cost at most $`(8/3)j/\sqrt{C_1}`$ before the explicit injection and normalization errors. This verifies the separate parity transfers.

## One explicit profile and degree on a smaller band

Use the shell collar $`J=[1/128,1-2^{-13}]`$, cutoff support $`[1/64,1-2^{-12}]`$, and plateau $`I=[1/32,1-2^{-11}]`$. All lie within the saved central geometry. The full $`v=\sqrt{1-s}`$ range on $`J`$ lies in the published enclosure $`[1/256,255/256]`$, so $`\sigma_4\ge1/4`$. The simpler profile

```math
f(s)=\zeta(s)\bigl((2/3)s+2^{-54}\bigr)
```

has $`h-f\rho\ge2^{-72}`$ throughout $`J`$, using $`\rho=\Phi'\in(2^{-18},2^{38})`$ and $`1-s\ge2^{-13}`$. On each ramp of $`\zeta`$, use $`10x^3-15x^4+6x^5`$ in the affine ramp coordinate, with reversal on the right. The ramps have length at least $`2^{-12}`$, and $`\|f\|_\infty\le1`$, $`\|f'\|_\infty\le2^{14}`$, $`\|f''\|_\infty\le2^{31}`$ follow from the polynomial's derivative bounds $`2,60`$. This uses a constant slack instead of differentiating $`\sigma_4/\rho`$.

For $`d\ge2^{90}`$, the saved central-band constants permit $`B=2^{210}`$ and $`b=2^{-28}`$ in the shell argument. Each row numerator before carry is at least $`t(1-s)`$ for shift one or $`t(1-t)`$ for shift zero, both at least $`2^{-26}`$ on $`J`$. The two exact row triples and $`D_t\ge 2^{-70}d^2`$ bound mass error by $`2^{102}/d`$, first centered moment by $`2^{73}/d`$ and second by $`2^{72}/d`$. The carry factors differ from one by at most $`100/d`$ and are at most two. Taylor's formula with the displayed derivatives gives $`R=2^{140}`$ with room. Take $`\delta=2^{-460}`$, $`m=2^{1003}`$, and $`N=2^{16m}`$ as above. The test errors give the decrement at all degrees $`d\ge N`$, and three doubled blocks give a zero deficit from $`8N`$.

At the plateau poles this yields $`(2n-2)(1-s)\nu_{4,n}(s)\ge2^{-54}`$. At every final pivot in $`[1/16,1-2^{-10}]`$, the nearest pole lies in the plateau at distance at most $`2^{19}/d`$. Its contribution is at least $`d\,2^{-104}`$; all other plateau contributions are nonnegative. The exterior of the plateau costs at most $`2^{23}`$ by the separation $`2^{-11}`$ and aggregate variation at most two. Thus the coarse candidate central sign holds for old degree $`d\ge8N`$. The endpoint sections complete the threshold.

## Endpoint overlap audit

The central rank budget has room: the polynomial test errors fit the required budget, and the last score dominates its exterior charge once $`d>2^{127}`$, far below $`8N`$. The nearest-pole distance bound puts the selected pole inside the plateau, and the complement is separated by at least $`2^{-11}`$. This audit applies only to the fixed band.

The first far-support constant is a proved saddle width $`\epsilon\ge1/\sqrt{2047}`$. With this width the collar covers $`1-s\le2^{-11}`$, meeting the positive plateau. The aggregate negative support would then lie at $`s<1/32`$ and thus be separated from the far end by $`31/32`$. This overlap concerns support of the residue measure, before proving the exterior score at final pivots.

The leading saddle sign itself reaches that width. At its real critical point set $`x=w/n`$, $`\ell=\log(1/x)`$. Then $`2c_R=(1+x^2)^{-1/2}`$, $`L_R=2\mathop{\mathrm{arsinh}}\nolimits x`$, and the transfer phase is $`3\vartheta`$, where

```math
\vartheta=\arctan\frac{\pi x}{2\sqrt{1+x^2}-2x\mathop{\mathrm{arsinh}}\nolimits x}.
```

For $`0<x\le1/32`$ the denominator is at least $`2-2x^2`$, giving $`\vartheta\le2x`$. Also $`x\ell<1/8`$ and $`\ell>3`$. The negative phase magnitude of $`T_+(\ell-i\pi/2)^4`$ is therefore between $`\pi/(2\ell)`$ and $`2\pi/3`$, using $`\arctan z\ge z/2`$ for $`0\le z\le1`$. Its sine is bounded below by a constant times $`1/\ell`$, and $`|T_+|`$ is bounded below on this whole band by the explicit formula. This gives the required leading sign at a width larger than $`1/\sqrt{2047}`$. The first unassigned constant in the collar proof is the uniform connector and omitted-tail bound at a width at least $`1/\sqrt{2047}`$, followed by the fixed-width exterior-score control.

The last exterior argument cannot be made uniform up to $`u=2^{-10}`$ by directly treating its moving-regime error as small. As a scaling check, the model $`\ell(u)=\tfrac12\log((1+u)/u)`$ gives $`(\ell(u/2)/\ell(u))^4`$ about $`1.46>4/3`$ there, so the proof's $`8G_u-6G_{u/2}`$ test already loses its sign in that model. This is a failure of that extrapolation, not a literal counterexample. The near end likewise needs a uniform Fourier estimate beginning at the fixed value $`h=1/15`$ for the current band, or a quantitatively wider compact region joined at a smaller $`h`$.

## Exponential tail budget at the overlap width

For the beta saddle of the fixed-collar input, retain $`R\in[1/4,3/4]`$ and $`U/n\in[1,3]`$. Put $`x=w/n`$ with real centers $`1/(\sqrt n\log n)\le x_0\le1/\sqrt{2047}<1/45`$ and fixed $`w`$-disk radius. On the positive real $`U`$ axis, retain the real-part estimate for the cosine: $`c_R|L_R|\le1`$. With bounded marker, $`\Re a\le x_0c_R U+O(1+U/n)`$ and $`|\Im a|\le O(1+U/n)`$, since $`a`$ differs from $`xc_RU`$ by $`O(1)`$. The $`O(1)`$ error in the cosine bound contributes only fixed powers of $`R^{-1},(1-R)^{-1}`$; the disk perturbation contributes $`O(U/n)`$ using $`c_R|L_R|\le1`$. Reflection and the gamma ratio in a right sector therefore give a real-axis majorant with exponential factor $`e^{U/32}`$ at sufficiently large rank, times fixed powers of $`U,U^{-1},R^{-1},(1-R)^{-1}`$. For bounded $`a`$, the reciprocal-gamma product is bounded directly. The estimate uses the imaginary part of the sine argument on the positive axis.

For the gamma tails $`U/n<1`$ or $`U/n>3`$, the tilted normalized exponent is $`2+2\log(r/2)-31r/32`$ with $`r=U/n`$. It is increasing to $`64/31`$ and decreasing thereafter, and both endpoint values are below $`-1/20`$. For the beta tails at any $`U`$, the tilted gamma normalization costs $`(32/31)^{2n}`$ to exponential order, and $`4R(1-R)\le3/4`$ costs $`(3/4)^n`$. The combined rate is below $`-1/10`$. Fixed powers are absorbed as polynomial factors by shifting the gamma or beta shapes a bounded amount.

For the connectors take the straight segment $`U=rnq`$, $`r=1,3`$, where $`q=1-s+s/\lambda_\sigma`$, $`0\le s\le1`$. Uniformly on the retained beta interval, $`\Re\lambda_\sigma\ge31/32`$ at sufficiently large rank. Thus $`|q|\le32/31`$ and $`\Re(\lambda_\sigma q)\ge31/32`$. Relative to the real gamma endpoint rate the cost is at most $`2\log(32/31)+r/32`$ per $`n`$. The high-end rate is

```math
2+2\log(3/2)-3+2\log(32/31)+3/32<-1/40
```

and the low-end rate has larger negative margin. After rotating, extending the leading integral from $`u/n\in[1,3]`$ to the full ray costs the ordinary gamma endpoint rates times the common $`|\lambda_\sigma|^{-(2b-1)}`$. Here $`|\lambda_\sigma|^{-2}\le(32/31)^2`$, which has enough margin at either gamma endpoint. At the real beta saddle $`\Re F_\sigma\ge-(1+\pi^2/4)x_0^2>-1/256`$, because $`\log(1-4h_*^2)=-\log(1+x_0^2)`$ and $`|\lambda_\sigma|^2\le1+\pi^2x_0^2/4`$. The fixed $`w`$-disks cost a bounded factor in these exponents. Thus the omitted regions and connectors have an exponential gap relative to the retained saddle throughout the width needed for support overlap. This checks the exponential-rate step. Explicit finite rank constants for the local Cauchy remainder and the smaller-ordinal appendix are still needed.

## Local reflected ratio and beta remainder

For the marked comparison use radius $`1/(2\ell)`$ in the marker, which keeps $`|y|\le1/3`$ and costs $`16\ell^4`$ at fourth extraction. After reflection write $`z=a-y/2`$. A direct beta-integral check of the gamma ratio is

```math
\frac{\Gamma(z)}{\Gamma(z+1+y)}
 =\frac1{\Gamma(1+y)}\int_0^\infty e^{-zt}t^y
            \left(\frac{1-e^{-t}}t\right)^y\,dt .
```

On $`t>0`$, $`0\le\log(t/(1-e^{-t}))\le t`$. Replacing the last factor by one therefore gives absolute error at most $`|y|\Gamma(2+\Re y)/[|\Gamma(1+y)|(\Re z-1/3)^{2+\Re y}]`$. For $`\Re z\ge |z|/2,\ |z|\ge4`$, this is at most $`64|z^{-1-y}|/|z|`$, using $`|\Gamma(1+y)|>1/2`$ from the convergent log-gamma series on this disk, and $`\Gamma(2+\Re y)\le3`$. This proves the local ratio without an unspecified Stirling remainder. On the real $`U`$ axis the same bound gives only polynomial cost for large $`a`$; bounded $`a`$ is handled by the entire reciprocal-gamma product. The sine then costs $`e^{\pi|\Im a|+O(1)}`$, consistent with the tail majorant since $`|\Im a|=O(1+U/n)`$ on a fixed $`w`$-disk.

For the local beta integral on $`[-1/4,1/4]`$, expand at the real critical point $`h_0=h_*(x_0)`$. Write $`g(h)=f_\sigma(h,x_0)`$, and put the factor $`\exp(n(f_\sigma(h,x)-g(h)))`$ in its amplitude, where $`|w-w_0|\le1`$. On the complex $`1/16`$-neighborhood of this real interval one has $`|h|\le5/16,\ |L_R|<3,\ |c_R|<1,\ |\lambda_\sigma-1|<1/4,\ |f_\sigma|<2`$, and $`|\partial_x f_\sigma|<20`$ for $`|x|\le1/40`$. The unperturbed prefactor $`c_R^{-1}(1-4h^2)^{d-1}\lambda_\sigma^{1-2d}`$, $`d=0,1`$, has modulus at most eight there. Thus the perturbed amplitude is at most $`2^{32}`$, has first derivative at most $`2^{36}`$ on the real interval, and has modulus at least $`2^{-31}`$ at $`h_0`$. The direct phase derivative formula gives $`\Re(g(h)-g(h_0))\le-(h-h_0)^2`$; the same bound holds for its quadratic Taylor term. Cauchy's derivative bound gives a cubic remainder of magnitude at most $`2^{14}|h-h_0|^3`$. Interpolating between the two exponents bounds the exponential error integral by $`2^{46}n\int |h-h_0|^3e^{-n(h-h_0)^2}dh=2^{46}/n`$ in units of $`|e^{ng(h_0)}|`$. The amplitude error is at most $`2^{36}/n`$ in the same units. Extending the quadratic to the full real line costs exponentially less. Its leading modulus is at least $`2^{-32}|e^{ng(h_0)}|/\sqrt n`$, using $`|g''(h_0)|<12`$. This gives a coarse relative error $`2^{82}/\sqrt n`$ before the Euler factors, for the reflected leading beta integrals on the fixed disk. It does not yet bound the smaller-ordinal appendix or the full rank of the comparison.

## Euler and marker error propagation

Freeze the real saddle $`h_0=h_*(w_0/n)`$ on the unit $`w`$-disk. In each separated mode the leading term has the form

```math
A(w,y)=w^{-1}p(h_0,w/n)\exp(n f_\sigma(h_0,w/n))
                   (n/w)^y e^{-\sigma i\pi y/2}
```

times a factor constant on the disk. Here $`p=c_R^{-1}(1-4h_0^2)^{d-1}\lambda_\sigma^{1-2d}`$, $`d=0,1`$, and the quadratic determinant is evaluated at the real center. Write $`E_b=1+(w/2b)\partial_w`$. For $`q_b=1+(w/2b)(\log A)'`$, the exact formulas are

```math
E_b A=q_b A,\qquad E_b^2 A=(q_b^2+(w/2b)q_b')A.
```

On the saved disks $`|\partial_x^2 f_\sigma|\le 2\cdot 7^2/(3/4)^2<256`$. At the center, $`q_b=\lambda_\sigma^{-1}+O(1/n)`$, by $`1+x_0\partial_x f_\sigma/2=\lambda_\sigma^{-1}`$. The terms from $`w^{-1}(n/w)^y`$ contribute $`-(1+y)/(2b)`$ exactly, and $`q_b'=O(1/n)`$ follows by differentiating the other factors. Thus neither Euler operation introduces a factor growing with $`w_0`$ into the relative error. The two shape constants contribute the additional ratio $`1-1/(2n)`$, as in the reviewed collar proof.

For an analytic error $`r(w,y)`$ bounded on the unit disk by $`\varepsilon`$ times the center saddle scale, its center derivatives of order $`j\le3`$ cost at most $`j!\varepsilon`$ in those units. Since $`w_0/b\le1/40`$ at the retained centers, both Euler errors and the one additional derivative needed for the denominator cost at most $`8\varepsilon`$. The reflected gamma ratio on the retained ray supplies an $`O(1/w_0)`$ term. To convert the beta remainder to center units costs at most $`e^{20}`$ and bounded prefactor ratios by the disk estimates. A conservative local error allowance, after the Euler operations but before the fourth marker cost, is $`2^{128}(n^{-1/2}+1/w_0)`$. This allowance concerns the retained terms. The previously bounded exponential tails still carry unspecified polynomial prefactors.

Here is a sufficient final error budget. In a common positive normalization at a literal root, suppose the scaled denominator value and its derivative have errors at most $`e|Z|`$, and the scaled numerator has error at most $`e|Z|\ell^4/E`$. In these units their main terms are $`\Im Z`$, $`\partial_w\Im Z`$ and $`\Im(ZC)`$, respectively. At the root $`|\Im Z|\le e|Z|`$. From the phase estimate above, $`-\Im C\ge \ell^3/(96E)`$, using $`|T_+|\ge1/2`$, and $`|C|\le\ell^4/E`$ for $`\ell\ge\log45`$ on this band. The leading denominator phase derivative exceeds two for large $`n`$, as its exponent contributes $`2c_R\pi/|\lambda_+|^2`$. Its real logarithmic derivative has magnitude below 32 for large $`n`$. Thus $`e\ell\le2^{-12}`$ suffices to give the sign of the numerator opposite to the sign of the denominator's $`w`$-derivative. The conversion $`dz/dw=-2w`$ gives positive residue. Fourth-marker Cauchy extraction on $`1/(2\ell)`$ multiplies the retained allowance in this budget by at most 16.

For the local contribution alone, $`e\ell\le2^{133}(\log n)^2/\sqrt n<2^{-12}`$ at $`n\ge2^{512}`$, using $`w_0\ge\sqrt n/\log n`$; the upper bound decreases there. A finite rank for the whole saddle side still needs an explicit polynomial prefactor for the exponentially small omitted regions, and the smaller-ordinal appendix still needs its own bound.

## Polynomial tail factors

The reflected product on the unit $`w`$-disks and marker disk $`|y|\le1/3`$, before Euler or marker extraction, admits the coarse real-axis majorant

```math
2^{930}(1+U+U^{-1})[R(1-R)]^{-3}e^{U/32},\qquad n\ge2^{512}.
```

For $`|v|\ge8`$, the local gamma-ratio bound gives bounded polynomial cost since $`\Re z\ge |z|/2`$, $`|z|\ge4`$, and $`\Re(1+y)>0`$. The sine contributes $`e^{\pi|\Im a|+O(1)}`$. For $`|v|\le8`$, the reciprocal gamma factors $`1/\Gamma(1+z)`$ have $`|z|\le9`$. In their convergent product the first 18 factors cost at most $`(10e^9)^{18}`$ each, and the remaining logarithmic sum has absolute value at most $`81/18`$ for each product. Thus the two reciprocal factors together cost less than $`2^{700}`$. The branch can be chosen with $`\Re a\ge0`$ and $`|a-v|\le2`$. The cosine then costs at most $`e^{(x_0+1/n)U} e^{2|L_R|}`$, using $`c_R|L_R|\le1`$. The disk imaginary part in the sine adds at most $`\pi U/(2n)`$ to the exponent. For $`n\ge1024`$, $`1/45+(1+\pi/2)/n<1/32`$. The factor $`(XY)^{y/2}`$ is bounded by a constant times $`(1+U+U^{-1})[R(1-R)]^{-1/3}`$, giving the asserted powers.

Absorb $`[R(1-R)]^{-3}`$ by shifting both beta shapes from $`b`$ to $`b-3`$. Its normalization ratio is at most $`2^{12}`$ for $`b\ge6`$, using the six numerator factors $`2b-j`$ and the six denominator factors $`b-j`$. The $`U`$ powers shift the gamma shape by $`0,\pm1`$ with total normalization cost at most $`4n`$. For the high gamma tail use Markov tilt $`29/96`$ in addition to the existing $`1/32`$, leaving rate $`2/3`$. For the low tail use the negative tilt $`33/32`$, leaving rate 2. This independently gives the gamma exponents in the previous budget. For the beta tail, $`\int_0^1[4R(1-R)]^{b-4}\,dR\ge1/(4b)`$ by integrating about $`1/2`$ over width $`1/(2b)`$. Hence the shifted beta tail has mass at most $`4b(3/4)^{b-4}`$. These estimates bound the union of omitted real-axis portions by $`2^{960}n^3e^{-n/20}`$.

On the connectors the large-argument gamma bound applies throughout. After the two signs are separated, the exponential part is exactly $`e^{-\lambda_\sigma U}`$. The connector length is at most $`n`$; from $`1/\Gamma(2b)`$ and the factor $`U^{2b-1}`$ one gets at most $`2^8n^3`$ times the endpoint exponential bound, using $`k!\ge(k/e)^k`$ and $`|q|\le32/31`$. The remaining original integrand contributes at most $`2^{12}n^2`$, from the bounded marker powers and the ratio bound. The central beta integral has mass at most one. Extending the rotated leading ray uses the unshifted gamma tails with the factor $`|\lambda_\sigma|^{-(2b-1)}`$; its cost is also bounded by $`2^{30}n^6 e^{-n/40}`$ in the original normalized units by the same Chernoff calculation. The center saddle modulus is at least $`2^{-40}n^{-2}e^{-n/256}`$ using its leading beta prefactor and $`w_0\le n`$. Together these give the coarse relative omitted-region allowance $`2^{1100}n^{12}e^{-n/60}`$ on the unit disks. Including the Euler and marker factors in the residue budget and multiplying by $`\ell\le\log n`$ is negligible at $`n\ge2^{512}`$, since $`e^{-n/60}\le(1800/n)^{30}`$. This completes a candidate positive saddle-side sign on the retained $`w`$-range. The small-ordinal appendix and the final-pivot exterior score at fixed width remain separate.

### Normalization audit

For integer $`b\ge6`$, the beta shift ratio is

```math
\frac{B(b-3,b-3)}{B(b,b)}
   =8\prod_{j=1}^3\frac{2b-(2j-1)}{b-j}.
```

Each factor decreases with $`b`$, so the maximum is $`462/5<2^{12}`$. An independent moment derivation uses $`R(1-R)=W/4`$ with $`W`$ beta distributed with parameters $`(b,1/2)`$, obtained by pushing the two halves of the density through $`W=4R(1-R)`$. Its inverse third moment gives the same product. For gamma shape $`2b`$, weighting by $`U^j`$, $`j=-1,0,1`$, gives shape $`2b+j`$ and factors $`1/(2b-1),1,2b`$, respectively. Their sum is bounded by $`4n`$ for $`b=n,n+1`$ and $`n\ge2`$. The two tilts give the exponents $`33/32-2\log2`$ and $`2\log(3/2)-87/96`$, with bounded factors from the shape shifts.

For the connector with $`U=rnq`$, write $`k=2b-1=2n\pm1`$. Its length is below $`n`$ because $`|q-1|\le (32/31)(1/45+1/n)(1+\pi/2)`$. Applying $`\log t\le t-1`$ to $`2n/k`$ gives

```math
\frac{(rn|q|)^k}{k!}\le
 (r|q|/2)^{2n}(r|q|/2)^{k-2n}e^{2n}.
```

The same bound on $`|q-1|`$ gives $`|q|\ge9/10`$. At $`r=1,3`$ the factor with exponent $`k-2n`$ is below 3. Including $`e^{-rn\Re(\lambda_\sigma q)}`$ gives $`3n e^{n[2+2\log(r/2)+2\log(32/31)-31r/32]}`$ before the marker and gamma-ratio amplitudes. This verifies the saved $`2^8n^3`$ connector prefactor with slack. The candidate $`2^{512}`$ saddle-side budget is unchanged.

## Small-ordinal sign budget

An exact unsmeared comparison avoids the digamma and cotangent remainders. On $`|w-j|=1/4`$, use the unmarked finite product $`P=P_n(-w^2,0)`$ and its normalized fourth marker $`M=[u^4]P_n(-w^2,u)/E`$. The quotient is $`e_4(g_h)/E`$, with $`g_h=h/(h^2-w^2)`$. Since $`g_j`$ has $`w`$-residue $`-1/2`$, the $`z`$-residue at $`-j^2`$ is exactly

```math
\frac{j\,e_3(g_h(j):h\ne j)}{E}.
```

Partial fractions give $`p_1=\sum_{h\ne j}g_h(j)=(H_{n-j}+H_{n+j})/2-H_j+1/(4j)`$. For $`L=\log n\ge16`$ and $`1\le j\le \sqrt n/L+1`$, the integral bound $`p_1\ge\log((n-j+1)/(j+1))`$ gives $`p_1\ge L/3`$ and $`p_1\ge6`$ (use $`j+1\le\sqrt n/2`$ and $`n-j+1\ge n/2`$, giving $`p_1\ge L/2`$). Also $`|g_h(j)|\le1/|h-j|`$, so $`p_2\le4,\ |p_3|\le4`$. Newton's identity gives $`e_3\ge(p_1^3-12p_1-8)/6\ge p_1^3/12`$. With $`E\le(2L)^4/24`$ this proves the positive floor $`j/(216L)`$.

An explicit transfer criterion uses only these circles. The infinite sine factor has modulus at least $`1/2`$ there, by $`\sin^2(\pi a)+\sinh^2(\pi b)`$ on $`a^2+b^2=1/16`$ and $`|\sin(\pi a)|\ge2\sqrt2|a|`$. The removed product tail has modulus at most $`e^{|w|^2/n}\le e`$. Thus $`|P|\ge1/(32j)`$. The weights satisfy $`\sum_h |g_h|\le 4+(8/3)H_n\le5L`$: use $`g_h=\tfrac12[(h-w)^{-1}+(h+w)^{-1}]`$ and bound each non-nearest term by the corresponding inverse distance to the integer, enlarged by $`4/3`$. Also $`24E\ge H_n^4-12H_n^2\ge L^4/2`$ by the union bound on repeated pairs in the fourth power. Hence $`|M/P|<2^{11}`$. If each of the two literal raw functions differs from its finite-product counterpart by at most $`\varepsilon/j`$ on the circle, where $`\varepsilon\le2^{-26}/L`$, Rouché gives one simple local pole and the quotient differs by at most $`64(1+2^{11})\varepsilon`$. Multiplying by $`-2w`$ and integrating gives a residue error less than $`2^{17}j\varepsilon\le j/(512L)`$. This suffices for positivity. Nested counting circles still have to cover all literal poles through the saddle boundary. The check left for this route is a numerical constant in the gamma-smearing and moving-cutoff errors, in the same raw normalization as the reviewed appendix.

For the nested count on $`|w|=j+1/2`$, $`|\sin(\pi w)|\ge1/2`$ as well. If $`|\Im w|\ge1/4`$, use the hyperbolic sine. Otherwise $`\bigl||\Re w|-(j+1/2)\bigr|\le1/8`$ by the difference of squares. The same product estimate gives $`|P|\ge 1/[32(j+1)]`$ there, including $`j=0`$. Thus an unmarked raw error below $`1/[32(j+1)]`$ suffices for the count.

The signed moments in the gamma-smearing estimate are explicit. Log-convexity at $`b`$ and $`b+1/2`$ gives $`b-1/2\le\Gamma(b+1/2)^2/\Gamma(b)^2\le b`$. For $`S=\sqrt{X_bY_b}/n`$, $`b=n,n+1`$, this yields $`|\mathbb E_b(S-1)|\le1/n`$ and $`\mathbb E_b(S-1)^2\le 1/n+1/n^2`$. A uniform product-derivative bound on the fixed gamma box and its complement is the remaining smearing input.

### Effective gamma smearing

Write $`s=j+1`$, $`L=\log n`$, $`j\le\sqrt n/L+1`$. For either normalized finite product $`F=P,M`$ on the local circles, and for $`F=P`$ on the counting circles, the following estimate also holds with the scalar Euler operators included:

```math
\left|(1+(w/2b)\partial_w)^e\,\mathbb E_b F(wS)-F(w)\right|
 \le 2^{40}\frac{s}{n}e^{\pi|\Im w|},
 \qquad n\ge e^{64},\quad b=n,n+1,\ e=1,2.
```

Here the operator exponent denotes composition. To see this, on $`X,Y\in[n/2,2n]`$ take $`v=w(1+\theta(S-1))`$, $`0\le\theta\le1`$, and use disks of radius $`1/8`$ about $`v`$. On those disks $`|v|\le3s`$ and $`\max(1,|v|)\ge s/8`$; the inverse sine-product tail is bounded by $`e^2`$ from $`\sum_{h>n}h^{-2}\le1/n`$ and $`|v|^2/n\le36/L^2`$. Thus $`|P|\le 2^7 e^{\pi|\Im v|}/s`$, including the small circle $`j=0`$ by the removable sine quotient.

For the local marked estimate choose the nearest positive integer $`k`$ to $`\Re v`$, taking $`1`$ if necessary. Then $`\Re v\ge1/4`$, $`k\ge s/8`$, and $`k\le \Re v+1`$. The divided product $`P/(1-v^2/k^2)`$ is at most $`2^8 e^{\pi|\Im v|}`$, by integrating $`\pi\cos(\pi u)`$ from $`k`$ to $`v`$ and bounding $`k^2/(|v||v+k|)\le 5`$. For the other labels, $`\sum_{h\ne k}|h/(h^2-v^2)|\le 3H_n`$ by the partial fractions and distances to the nearest integer. The two marker terms are $`P e_4(g_{h\ne k})`$ and $`k^{-1}[P/(1-v^2/k^2)]e_3(g_{h\ne k})`$, both divided by $`E`$. Using $`24E\ge H_n^4/2`$ gives $`|M|\le2^{17}e^{\pi|\Im v|}/s`$. Cauchy gives $`|F^{(r)}(v)|\le 2^{26} e^{\pi|\Im v|}/s`$ for $`0\le r\le2`$.

Let $`Z=(|X-n|+|Y-n|)/n`$; the geometric mean lies between the two inputs, so $`|S-1|\le Z`$ globally. The centered gamma fourth moment is $`3b^2+6b`$, and $`b-n\in\{0,1\}`$ gives $`\mathbb E Z^4\le2^{10}/n^2`$. For $`a=\pi|\Im w|\le4s`$, $`\mathbb E e^{2aZ}\le 4e^{2(t+bt^2)}`$, $`t=2a/n`$, by applying the signed gamma moment formula to each absolute deviation and using $`-\log(1\pm t)\pm t\le t^2`$ for $`0\le t\le1/2`$. Since $`s\le 2\sqrt n/L`$, this bound is below $`2^8`$. Cauchy–Schwarz yields $`\mathbb E[Z^2e^{aZ}]\le2^9/n`$. Taylor's formula now bounds the quadratic term by $`2^{35}(s/n)e^{a}`$, and the signed first moment contributes at most $`2^{26}e^a/n`$.

For the box complement use the crude $`|F(wS)|\le e^{\pi |w|S}`$, even for $`M`$ by choosing its four marked labels first and majorizing the remaining product. Since $`S\le(X+Y)/(2n)`$, Cauchy–Schwarz with $`\pi|w|/(2n)\le1/128`$ gives complement expectation at most $`2^3e^{-n/32}`$. Indeed the one-variable Chernoff exponents on the two tails are at most $`n/2-b\log2`$ and $`-n+b\log2`$, so the box-complement probability is at most $`4e^{-n/8}`$; the squared product majorant costs at most $`(1-1/64)^{-2b}`$. The same exception bound with a polynomial prefactor suffices for the constant and linear Taylor terms, by the signed and quadratic moment bounds. To include Euler, bound the first two derivatives of the expectation by Cauchy on a $`w`$-disk of radius $`1/32`$ using the same box estimates for $`F`$ and the complement exponential bound. These cost at most $`2^{32}e^a/s`$ in total, so the coefficients $`w/(2b)`$ and its square fit the stated bound.

On a local circle the ratio to $`1/j`$ is at most $`2^{44}/L^2`$, using $`s\le2\sqrt n/L`$. This is below half the saved $`2^{-26}/L`$ budget once $`L\ge2^{72}`$. On a counting circle the finite-product lower bound strengthens to $`e^{\pi|\Im w|}/[2^8(j+1)]`$ by the same sine estimate, so the exponential in the smearing estimate cancels. This leaves the moving cutoff as a separate error in both comparisons.

### Effective moving-cutoff truncation

Use $`L\ge2^{72}`$, $`K=\lfloor n^{3/5}\rfloor`$, $`p=\lceil128\sqrt n/L\rceil`$, and $`\sqrt R=\sqrt n/L+4`$. Write $`a_m=\pi^{2m}/(2m+1)!`$. For the auxiliary extra-label product at coefficient index $`m`$, take $`|x|=\rho_m=1/[32(m+1)^{3/2}]`$ and $`|u|=1/H_n`$. For the base factors the coefficient of $`z^{m-a}`$ is bounded by $`e a_{m-a}`$, since marking multiplies the unmarked coefficient majorant by at most $`\prod_h(1+|u|/h)\le e`$. The extra reciprocals have modulus at most $`2\rho_m`$, and $`a_{m-a}/a_m\le9^a(m+1)^{2a}`$. Hence the auxiliary norm, after normalized fourth extraction or with $`u=0`$, is at most

```math
48e a_m(1+36(m+1)^2\rho_m^2+2\rho_m)^{m+1}\le 2^9 a_m.
```

The unmarked $`m=0,\delta=-1`$ term is constant, so the same bound applies there. Keep $`k<p`$ in the auxiliary Taylor series and evaluate at $`x=1/n`$.

For $`m\le K`$, $`(n\rho_m)^{-1}\le n^{-1/12}`$, and rising and Euler factors together are at most $`e^{2n^{1/5}}`$ for $`b=n,n+1`$, $`e\le2`$. Thus the sum of Taylor remainders on $`|z|\le R`$ is at most $`2^{10}\exp(2n^{1/5}+\pi\sqrt R-pL/12)`$, below $`e^{-5\sqrt n}`$. For $`K<m\le2n`$, the retained formal coefficients lose at most $`2^9p e^{pL}`$ relative to $`a_m`$ by Cauchy since $`(n\rho_m)^{-1}\le n`$. The literal coefficients on this range lose at most $`2^9`$ by the harmonic sum for at most $`3n`$ labels. Here $`(b)_m^2n^{-2m}(1+m/b)^e\le 4^{2m+2}`$ and $`a_mR^m\le(64R/m^2)^m`$. This gives a sum below $`e^{-KL/20}`$, using $`64R/m^2\le n^{-1/6}`$, $`p\le K/100`$, and absorbing the fixed exponential and the number of terms. The formal coefficients vanish past $`2n`$, since $`p<n`$ and the extra $`z`$-degree at order $`k`$ is at most $`k/2`$. For literal $`m>2n`$, combining the same factorial estimate with $`(1+(m+1)/n)^{2m+2}`$ and $`48(1+m/n)^4`$ for normalized markers gives the geometric bound $`(2^{20}R/n^2)^m`$. In particular the truncation error uses less than $`1/[2^{28}(j+1)L]`$ on both types of circles.

For the retained sum the relevant scales are $`ps/n`$ and $`\sqrt p\,s^{3/2}/n`$, with $`s=j+1`$ for either circle. They are at most $`258/L^2`$ and $`33/L^2`$, using $`p\le129\sqrt n/L`$, $`s\le2\sqrt n/L`$. The two scale checks use the factorial regrouping in the reviewed appendix. The remaining audit is to replace the implicit constants there by one explicit exponential-in-$`k`$ bound, including the shifted gamma shapes and the Euler factors, and then sum the retained corrections together with the already bounded smearing error.

For a candidate retained-order constant, the coefficient of $`z^a u^d x^k`$ in one logarithm block has binomial cost at most $`2^{2k}`$. In the power-sum formula on $`|t|=1/4`$, $`|e^t-1|\ge|t|/2`$, giving coefficient bound $`16^{v+1}v!/r!`$ for $`v=k-2a-d`$, including $`r=0`$ after cancellation of the constant numerator. The product over blocks costs at most $`2^{4k}\prod v_h!/r_h!`$. Count ordered compositions of $`k`$ by $`2^k`$, local triples and powers by $`\prod (k_h+1)^4\le2^{4k}`$, and use the reviewed factorial regrouping. For the shifted gamma law the bound $`\log[(b)_a^2/n^{2a}]\le(a^2+2a)/n`$ gives prefactor at most two. The fixed-box and product estimates above extend to all markers of degree $`q\le4`$ with normalization by $`H_n^q`$. The shifted exponential moment only adds $`2t(a+1)`$ in the exponent, with $`t\le16/(\sqrt n L)`$ and $`a<p/2`$. The Chernoff complement still has exponent at most $`-n/8`$. Cauchy's circle $`|\eta|=1/(64s)`$ in $`z\mapsto ze^\eta`$ gives $`r!(64s)^r`$, and the explicit shift costs $`(2s)^{2a}`$. Taking a further $`w`$-disk shrink of radius $`1/64`$ for the two Euler factors fits the common allowance $`2^{32}e^{\pi|\Im w|}/s`$. The final fourth normalization $`H_n^4/E\le48`$ also fits this common allowance. These estimates give the candidate bound

```math
\frac{2^{32} e^{\pi|\Im w|}}{s}\sum_{1\le k<p}
 \left[\left(\frac{2^{32}ks}{n}\right)^k+
 \left(\frac{2^{32}\sqrt k\,s^{3/2}}{n}\right)^k\right].
```

The successive ratios are at most $`e2^{32}ps/n`$ and $`\sqrt e\,2^{32}\sqrt p\,s^{3/2}/n`$, both below $`1/2`$. Hence the retained correction allowance is $`2^{66}s^{1/2}e^{\pi|\Im w|}/n`$. At $`L\ge2^{72}`$, this and the truncated tail fit the remaining half of the local residue budget, since $`L s^{3/2}/n\le3e^{-L/4}/\sqrt L`$. They also fit the counting-circle bound. This reduces the small-ordinal join to an audit of the retained-order constants and conversion to the required compact residue floor.

### Retained-order audit and compact conversion

The normalization of the marker in the retained sum can be bounded before counting blocks. If the extra terms use $`d`$ marks and the base uses $`q=4-d`$, bounding the base coefficient in units of $`H_n^q`$ leaves the factor $`H_n^q/E\le48`$ for $`0\le q\le4`$. There is no further factor growing with $`n`$. In the product estimate for $`q\ge1`$, the divided-factor term contributes at most $`k^{-1}2^8 e^{\pi|\Im v|}3^{q-1}/[(q-1)!H_n]`$, where here $`k`$ denotes the nearest label. The undivided term contributes at most $`2^7e^{\pi|\Im v|}3^q/(s\,q!)`$. Both fit the common $`2^{17}e^{\pi|\Im v|}/s`$ bound. The shape shift costs at most two in the rising-factor prefactor and the expected exponential is bounded by $`2^8`$, including the shift. The radius losses of $`1/64`$ in $`w`$ and $`1/(64s)`$ in the logarithmic variable keep the same product bounds with slack. For the Euler terms, Cauchy on the former disk costs $`64^r r!`$ for $`r\le2`$, and the exact coefficients of the first and second derivatives in the squared Euler operator are $`2u_b+u_b/(2b)`$ and $`u_b^2`$, where $`u_b=w/(2b)`$. Their total amplification, including the zeroth term, is below two. These factors fit $`2^{32}`$ in the common analytic units.

For the per-order constant, the four costs are bounded by $`2^{2k}`$ from the logarithm block binomials, $`2^{4k}`$ from the power-sum constants, $`2^{5k}`$ from the ordered compositions and coefficient choices, and $`2^{8k}`$ from $`64^r 2^{2a}`$ using $`r\le k-a`$. The factorial inequality follows by applying multinomial monotonicity to the vectors $`(r_h)`$ and $`(v_h+1)`$, since each $`r_h\le v_h+1`$. Thus the per-order $`2^{32k}`$ allowance has slack. After taking the larger of the two endpoint bounds for $`a\in[0,k/2]`$, the saved geometric sum applies. For a finite check of the normalization, the first unmarked extra-label block is $`(m+\delta)zx^2`$, giving $`z(D+1+\delta)`$ on the base product before applying the gamma operator. In particular the $`+1`$ is required because the literal index is the shifted coefficient index.

Take the counting cap $`j=\lceil\sqrt n/L\rceil`$; all literal poles with $`w\le\sqrt n/L`$ occur on the local circles indexed through that cap by the nested count. For each such pole the $`z`$-residue after both perturbations is at least $`j/(512L)`$, where $`j`$ now denotes its ordinal, since $`1/216-1/512>1/512`$. To change coordinates, write the quotient as $`cV(z)/(AtQ(z))`$ with $`t=n^2/(n^2-z)`$. The identity $`z-z_j=n^2(t-t_j)/(t t_j)`$ gives the compact residue $`c\,\mathop{\mathrm{Res}}\nolimits_{z_j}(V/Q)/[A(n^2+w_j^2)]`$ directly, agreeing with the derivative computation. Here $`c/A\ge14E`$, $`E\ge L^4/48`$, and $`n^2/(n^2+w_j^2)\ge1/2`$. Thus $`n^2\nu_{4,n}(t_j)\ge jL^3/4096>5/4`$ at $`L\ge2^{72}`$. This supplies the small-ordinal floor in the quantitative shell. The final-pivot exterior score is still required.

The same compact floor follows provisionally on the saddle side from its saved error budget. At a literal zero, the centered numerator modulus is at least $`|Z|\ell^3/(128E)`$: its pure imaginary marker term has coefficient at least $`1/96`$ in these units, while the residual real phase and numerator error cost at most $`2e\ell\le2^{-11}`$. The unmarked derivative in the common units has modulus at most $`64|Z|`$ by the saved logarithmic modulus bound and $`|\partial_x f_\sigma|<20`$, allowing the disk-scale prefactor derivatives. The sign and $`dz/dw=-2w`$ thus give $`V/Q'\ge w\ell^3/(4096E)`$. On $`w\le n/\sqrt{2047}`$, the compact multiplier in units of $`n^2`$ is at least $`7E`$. For $`w\ge\sqrt n/L`$ and $`L\ge2^{72}`$, the resulting floor exceeds $`5/4`$. In the retained-order product estimate above, the enlarged $`w`$-disks give $`\Re v\ge1/5`$ at the smallest marked label; this still gives $`k^2/(|v||v+k|)\le5`$.

## Signed exterior join

Use the literal aggregate signed residue measure $`\nu`$, of mass one and variation at most two, with its negative part supported on $`s<1/32`$ after the collar and plateau bounds. Use $`G(z)=\int(z-s)^{-1}d\nu(s)`$ and the limiting transform

```math
G_4(1+v)=\frac{L(v)^4}{27D(v)^3},\qquad
 L(v)=\log(1+1/v),\qquad D(v)=1-\sqrt v\arctan(1/\sqrt v).
```

The only moment input is the existing cubic estimate $`2^{32}(j+1)^3/n`$ for the signed aggregate. The innermost reflected-law argument for $`u\le 2^{-316}`$ remains in use. [Cubic moments and limiting law](https://github.com/Toolbloxindex/solved-problems/tree/v1.26.0/results/gessel-lin-zeng-four-deletions-propagation)

### Minorant at a shifted exterior point

Take $`a=(29/32)^2=841/1024`$, $`c=1+a`$, let $`x=(1-s)/u,\ y=x-1`$, and set

```math
\psi_u(s)=\frac{2}{x+a}-\frac{c^2}{(x+a)^2}.
```

The difference between the score kernel minus one and $`\psi_u`$ is exactly

```math
\frac{x^2}{(x-1)^2}-1-\psi_u(s)
 =\frac{((c+1)y+c)^2}{y^2(y+c)^2}.
```

This follows by clearing the two squared denominators and collecting the quadratic in $`y`$. All literal final pivots are disjoint from the intermediate poles. On the negative support and $`u\le 2^{-10}`$, $`x\ge 992`$, hence $`c+1+c/y<4`$ and $`x+a\ge x`$. The cost of the remainder against the negative part is at most $`32(32/31)^2u^2<40u^2`$.

### Uniform limiting margin

Write $`v=au`$, $`p=\sqrt v`$, $`\theta=\arctan(1/p)`$, and $`Q=\theta-p/(1+p^2)`$. Then the negative log slope is

```math
\eta(v)=-vG_4'(1+v)/G_4(1+v)
 =\frac{4}{(1+v)L(v)}-\frac{3pQ}{2D(v)}.
```

It is increasing on $`0<v\le 2^{-10}`$. The derivative of the first term is $`4(1-vL)/[v(1+v)^2L^2]>7/(2vL^2)`$. Here $`vL`$ is increasing since $`L>1/(1+v)`$, and $`vL\le \log(1025)/1024<1/100`$. With derivatives in $`p`$, $`D'=-Q`$, $`Q'=-2/(1+p^2)^2<0`$, $`0<Q<2`$, and $`D\ge 15/16`$. The $`v`$-derivative of the subtracted term is therefore bounded above by

```math
\frac{3}{4p}\left(\frac{2}{15/16}+\frac{4p}{(15/16)^2}\right)<\frac{2}{p}.
```

Finally $`pL^2`$ increases because its derivative in $`p`$ is $`L(L-4/(1+p^2))>0`$, and $`pL^2\le 49/32`$. This makes the first derivative larger than the second throughout the range.

At $`v_*=a/1024`$, $`p_*=29/1024`$. Use $`L(v_*)>10\log2+2\log(32/29)>6931/1000+12/61`$, $`\theta>157/100-p_*`$, and $`Q>157/100-2p_*`$. The log bound follows from the positive series for $`\log((1+t)/(1-t))`$, and the angle bound from $`\pi>3.14`$ and $`\arctan p<p`$. Since $`D<1-p_*(157/100-p_*)`$ there, substitution gives

```math
\eta(v_*) <
 \frac{4}{(1+v_*)(6931/1000+12/61)}
 -\frac{3p_*(157/100-2p_*)}{2(1-p_*(157/100-p_*))}
 < \frac{2a}{(1+a)^2}-\frac{1}{1000}.
```

Both comparisons after substituting $`p_*`$ are rational. The limiting test thus has integral

```math
2uG_4(1+v)+c^2u^2G_4'(1+v)
 =\frac{c^2}{a}uG_4(1+v)\left(\frac{2a}{c^2}-\eta(v)\right)
 >\frac{4\cdot 7^4}{27000}u>\frac{u}{3}
```

because $`L(v)\ge L(v_*)>7`$, $`D\le1`$, and $`c^2/a>4`$.

### Transfer at the stated rank

For $`2^{-316}\le u\le2^{-10}`$, write $`v=au`$, $`r'=v/(v+1-s)`$, and $`b=v/(1+v)>u/2`$. Then $`\psi_u=2r'/a-c^2(r')^2/a^2`$. For $`r=1,2`$,

```math
(r')^r=b^r\sum_{j\ge0}\binom{j+r-1}{j}(1-b)^js^j.
```

Multiply the binomial coefficient by $`(j+r)(j+r+1)(j+r+2)\ge(j+1)^3`$ and sum by the binomial theorem. The cubic moment estimate therefore bounds the integral difference by $`2^{32}(r)_3b^{-3}/n`$. The coefficients of $`\psi_u`$ satisfy $`2/a<3`$ and $`c^2/a^2<5`$, so its integral error is below $`2^{43}u^{-3}/n\le 2^{991}/n`$. This is below $`u/1000`$ already at $`n\ge2^{1317}`$. Therefore at each literal pivot in the entire middle exterior interval,

```math
S_n(1-u)-1 > u(1/3-1/1000-40/1024)>0.
```

The left endpoint meets the reflected-law estimate, and the right endpoint meets the central estimate at $`1-t=2^{-10}`$.

### Inner exterior band

For $`r=u/(u+1-s)`$, the score kernel minus one exceeds $`2r-4r^2`$ by $`r^2(3-4r)^2/(1-2r)^2`$. Its contribution against the negative part costs at most $`24u^2`$, by $`r\le32u/31`$, $`1-2r>99/100`$, and variation at most two.

For $`0<u\le2^{-316}`$, set $`a=1/16`$ and use the saved reflected-law secant bound $`G(1+au)/G(1+u)<47/32-1/100`$. The sharper slack follows directly from the saved rational product $`(1001/1000)(31/25)(200/181)(1+3/208)^4`$. The literal series also gives $`G(1+u)>1`$, using the fourth coefficient multiplier $`n(n+1)^2/[A(1+u)]>1`$ and the lower marked expectation with $`\ell>104`$. Pointwise, the difference between the divided secant and $`-uG'`$ has kernel $`(1-a)u^2/[(d+u)^2(d+au)]`$. Its negative charge is at most $`3u^2`$. Consequently $`-uG'(1+u)\le(1/2-1/100)G(1+u)+3u^2`$. Inserting this in the quadratic comparison gives $`S_n(1-u)-1\ge uG(1+u)/25-12u^3-24u^2>0`$. This calculation uses the literal positive series only for the secant and its magnitude. The sign transfer uses the location of the negative support. [Reflected-law envelopes](REFLECTED-ENVELOPES.md)

## Near-zero fixed-width Fourier join

The existing Fourier computation discarded a linear marker term because $`\Lambda\to\infty`$. Keep it for $`0<t\le1/16`$, where $`h=t/(1-t)\le1/15`$. With the notation of the reviewed near-zero proof, set

```math
b_h=1-\log2+\chi/2,\qquad U=2n+1/2,\qquad
 R_*(r)=\frac{n^4}{24\binom{n+1}{4}}\,\frac{H}{r}
                   (1+b_h r/n)^4 .
```

The extra $`1-\log2+\chi/2`$ comes, respectively, from the $`r`$ in the exponent of $`(1+y/r)^{n+r}`$, the gamma quotient, and the Euler integral at its real saddle. On the existing marker circle the product before extraction is $`Hr^3\exp((n/r+b_h)y)(1+O(r_0^{-1}))`$, since $`(n+|r|)|y/r|^2=O(1/n)`$ there. Thus the normalized multiplier error is now $`O(r_0^{-2})`$, with derivative $`O(r_0^{-3})`$ on nested fractional saddle disks, also for fixed $`\Lambda`$. This removes the centered $`O(1/(n\Lambda))`$ loss at the fixed-width join.

The first-mode sign has a uniform algebraic margin. Put $`x=\Lambda-i\pi`$, $`r_+=U/x`$, and $`c=b_h U/n`$. Because $`0\le\chi\le h`$, $`\Lambda\ge\log15-2+2\log2-1/15>2`$ and $`0<c<3/4`$ for $`n\ge4`$. Up to its positive factor $`Hn^4/[24U\binom{n+1}4]`$, the multiplier at $`r_+`$ is

```math
x(1+c/x)^4=x+4c+6c^2/x+4c^3/x^2+c^4/x^3.
```

The last three terms have total modulus at most $`6(3/4)^2/3+4(3/4)^3/9+(3/4)^4/27<3/2`$ by $`|x|\ge\pi>3`$. Therefore the imaginary part keeps the negative sign with magnitude exceeding $`\pi/2`$ in these units. Centering at the real saddle subtracts a real value. The derivative's main multiplier remains $`-Hr`$, with imaginary part $`-H\pi U/(\Lambda^2+\pi^2)`$. The same first-mode argument can now reach the central join without passing through a separate fixed compact interval. Its effective sector, error constants and theta overlap still need to be recorded.

An independent expression for the imaginary correction is obtained by writing $`1/x=(\Lambda+i\pi)/(\Lambda^2+\pi^2)`$. Dividing the imaginary part by $`\pi`$ gives $`-1+6c^2/D+8c^3\Lambda/D^2+c^4(3\Lambda^2-\pi^2)/D^3`$, $`D=\Lambda^2+\pi^2`$. It agrees with the expansion above and gives the original leading constant at $`c=0`$. [Reviewed marked transform](MOVING-NEAR-ZERO.md)

### Centered first-mode bounds

For $`\Lambda\ge2`$ all the rotation rays and the segment from $`r_0=U/\Lambda`$ to $`r_+=U/(\Lambda-i\pi)`$ admit fixed fractional disks in $`\Re r\ge |r|/4`$. Indeed the steepest ray used for higher modes has $`\tan\theta=2\pi/\Lambda\le\pi`$, and $`\cos\theta=(1+\tan^2\theta)^{-1/2}>3/10`$. Disks of radius $`|r|/64`$ stay in the claimed sector. On the segment $`|r|\ge r_0/4`$, by taking the real part at either endpoint. The saved improved marker error $`E=R-R_*`$ therefore contributes at most $`64C\pi/(\Lambda r_0^2)=64C\pi\Lambda/U^2`$ to the centered saddle value if the sector derivative bound is $`|E'|\le C/|r|^3`$. This bound does not require $`\Lambda`$ to grow.

One can remove the mean absolute displacement loss for the leading marked term. On the first rotated ray write $`r=r_+T`$ with $`T`$ distributed as $`\Gamma(U,\text{rate }U)`$; after the common gamma integral has been factored out this is an ordinary positive expectation. The exact moments are

```math
\mathbb E(T^{-1},1,T,T^2,T^3)
 =\left(\frac U{U-1},1,1,1+U^{-1},1+3U^{-1}+2U^{-2}\right).
```

The five terms in $`R_*(r_+T)`$ are multiples of those five monomials. Since $`|b_h r_+/n|\le3/8`$, the mean of $`R_*(r_+T)-R_*(r_+)`$ is bounded by $`32/(U|r_+|)`$. The linear derivative multiplier $`-Hr`$ has zero mean displacement exactly. On $`1/2\le T\le3/2`$, the extra contribution from the error in the common amplitude $`A(r)/H^{-1/2}-1`$ is at most a constant times $`C/(|r_+|^2\sqrt U)`$ for the marker and $`C/\sqrt U`$ for the derivative, by the mean-value bound on each monomial and $`\mathbb E|T-1|\le U^{-1/2}`$. The centered error $`E(r_+T)-E(r_+)`$ costs the same marker scale on this interval by the sector derivative bound. The derivative multiplier error $`S+Hr=O(1)`$ only needs a uniform absolute bound because $`\Im r_+`$ grows at least as a multiple of $`\log n`$ at the top Fourier boundary. Thus, given one effective sector constant and the gamma tails, the marker errors to compare with $`1/U`$ have scales $`\Lambda/U^2`$ and $`\Lambda^2/U^{5/2}`$. The exact moment calculation and the earlier displacement calculation are independent checks on the effect of gamma fluctuation.

The first omitted frequency has an explicit exponential gap. For $`a=\pi^2/\Lambda^2\le5/2`$, the squared decay-rate ratio is

```math
\frac{(1+6a)^2}{(1+4a)(1+a)}=1+\frac{7a+32a^2}{1+5a+4a^2}\ge1+a.
```

Using $`\log(1+a)\ge a/(1+a)`$ gives $`\log(D_{3\pi}/|\Lambda-i\pi|)>1/\Lambda^2`$. Hence fixed polynomial tail losses are absorbable with a fixed Fourier cutoff $`2 B^{-1}\sqrt{n/\log n}`$ once $`B`$ is chosen from their degree. The literal theta overlap at $`j=\lfloor2B\sqrt{n\log n}\rfloor`$ is still a factor of two inside this cutoff by the saved top-term ratio. The published theta theorem quantifies every fixed $`B`$ asymptotically. Its proof gives no explicit rank for this overlap or for its sign through that ordinal. A fully effective starting rank still needs the sector constant, global polynomial prefactors and a numerical theta estimate.

### Explicit Euler and higher-mode bounds

On $`0\le h\le1/15`$ take $`t=v-v_*`$, $`|t|\le1/4`$; then $`|v|\le1/2`$. Write $`\chi-f_h(v)=t^2q(t)`$, with $`q(t)=\int_0^1(1-a)(-f_h''(v_*+at))\,da`$. Differentiating the two logarithms gives $`2\le q\le5`$, $`|q'|\le11,\ |q''|\le32,\ |q'''|\le154`$. Thus the Gaussian coordinate $`z=t\sqrt q`$ has $`z'\ge 2/\sqrt5>4/5`$ by the formula $`z'=-f_h'(v)/(2z)`$, and $`|z''|\le128,\ |z'''|\le1024`$ by differentiation. Its inverse derivatives through order three cost at most $`2^{20}`$, using the exact inverse derivative formulas. The symmetric interval $`|z|\le1/4`$ fits inside this coordinate chart. For $`s=|r|\ge16`$, $`|y|\le1/4`$, the residual amplitude and its first two derivatives in $`v`$ are bounded by $`2^{10}`$ there, by Cauchy on radius $`1/8`$ in $`v`$ and $`|r(\sqrt{1+y/r}-1)|\le|y|`$. Composing with the inverse and its Jacobian bounds the second derivative in $`z`$ by $`2^{35}`$, including the additional amplitude $`v`$ for the insertion. The linear term integrates to zero on the symmetric interval. The quadratic term costs at most $`2^{39}s^{-3/2}`$ in the integrated amplitude after removing $`e^{\chi r}`$, since $`\Re r\ge s/4`$. Outside the chart the exponential penalty is at least $`e^{-s/64}`$ and the integral of the endpoint majorant $`e(1-v^2)^{-3/4}`$ is below $`2^5`$. The Gaussian extension tail has the same exponential bound up to a factor $`2^5`$. For both tails $`e^{-s/64}\le 2\cdot 64^2/s^2`$ suffices.

For the gamma prefactors, Euler summation gives the Stirling logarithmic remainder bounded by $`1/(12|z|)+(1/12)\int_0^\infty |z+t|^{-2}\,dt`$. For $`\Re z\ge|z|/4`$ this is $`<1/|z|`$. At $`s\ge16`$ the bounded shifts in the Euler gamma prefactor cost at most $`2^8/s`$ in the logarithm by the expansion of $`\log(1+\delta/r)`$. The saddle amplitude differs from its leading value by at most $`2^8/s`$ in relative units by rationalizing the square root. These estimates give a common loose additive error $`2^{50}/s`$ in the expansion of $`e^{-\chi r}K(r,y)`$ and the moment with amplitude $`v`$, on $`s\ge 2^{16}`$. In particular division by the unmarked amplitude is permitted for $`s\ge2^{60}`$. This also gives $`|h\partial_hK/K-r(H-1)|\le2^{54}`$ in that range.

For a global Fourier majorant, the unmarked prefactor before $`K`$ is $`2r^{2n+2r}e^{-Lr}/\Gamma(2r+1)`$. For $`s\ge1`$ apply the logarithmic remainder at $`2r`$ and the displayed Euler integral. The latter is at most a constant times $`e^{\chi\Re r}`$, by the global Gaussian upper bound $`f_h(v)-\chi\le-2(v-v_*)^2`$ and the split of the endpoint factor at $`|v|=1/2`$. Insertion costs at most a constant times $`1+s`$ by differentiating the integral. The two gamma ratios in the marked multiplier have bounded product, by Stirling at $`r+1,2r+1`$ with bounded shifts and cancellation of $`s^{\Re y}`$. For $`s\le1`$, use gamma recurrence and the reciprocal gamma product on $`|z|\le4`$ after shifting arguments to $`1+z`$; the elementary product bound $`2^{128}`$ per reciprocal factor also covers this disk. Any gamma factor in a numerator has real part in $`[1/2,5]`$ after recurrence and is bounded by the real Euler integral. In both ranges choose $`|y|=s/[64(n+s)]`$, for which $`|(1+y/r)^{n+r}|<2`$. Fourth extraction and binomial normalization cost at most $`2^{35}(s^{-1}+n^{-1})^4`$. These estimates yield the coarse common majorant for the three centered raw integrands

```math
2^{2048}(1+n)(s^{-2}+1+s^3)\,s^{U-1}e^{-\Lambda\Re r}.
```

For the small-radius powers, the unmarked prefactor gives $`s^{2n}`$ and the marked rank and insertion give three more powers of $`s`$ before the fourth extraction. The bound is only used with the centers $`r_0\ge2^{60}`$; multiplying by either centering value costs at most $`2^{60}(1+n)`$, included in the displayed constant and its single $`1+n`$ factor.

On the common higher-mode ray the three shifted gamma integrals have shapes $`U-2,U,U+3`$. After dividing by $`\Gamma(U)|\Lambda-i\pi|^{-U}`$ their extra factors at $`3\pi`$ and the arithmetic-sum factor together cost at most $`2^{16}n^6`$ for $`2\le\Lambda\le\sqrt n`$: use $`D_{3\pi}\le16\Lambda`$, the exact gamma recurrences, and $`D_{3\pi}/\sin\theta=(\Lambda^2+6\pi^2)/(2\pi)`$. Taking $`B=16`$ gives $`U/\Lambda^2\ge128\log n`$ at the upper boundary. The saved gap $`e^{-U/\Lambda^2}`$ then absorbs the polynomial prefactors with room. This fixes the Fourier cutoff from the omitted-mode side. The scalar margin still needs the normalized local fourth-marker constant and an effective theta proof through $`j=\lfloor32\sqrt{n\log n}\rfloor`$.

### Effective first-mode sign at $`B=16`$

Use $`L_n=\log n\ge2^{140}`$, $`2\le\Lambda\le\sqrt{n/L_n}/8`$, and the same sectors as above. The larger log threshold here fits within the central rank budget. On fractional disks about the saddle segment and about $`r_+T`$ for $`1/2\le T\le3/2`$, the radii $`s=|r|`$ lie between $`r_0/8`$ and $`2n`$. For the pointwise extraction use $`|y|=s/(64n)`$. This is below $`1/4`$, and $`|y/r|\le1/(64n)`$. The logarithm remainder in $`(1+y/r)^{n+r}`$, after extracting $`\exp((n/r+1)y)`$, is bounded by $`(n+s)/(64^2 n^2)\le1/s`$. The gamma ratios after extracting $`2^{-y}`$ cost relative error $`2^{12}/s`$ by the same shifted Stirling estimate. The marked Euler and insertion estimates give

```math
\frac{rK(r,y)+h\partial_hK(r,y)}{K(r,0)}
 = Hr\,e^{y\chi/2}+O(2^{56}),
```

with absolute error, including the error from $`\sqrt{r(r+y)}-r`$. Combining the terms gives an error below $`2^{62}s^2`$ in the pre-extraction multiplier $`Hr^3e^{(n/r+b_h)y}`$. Here the retained exponential has modulus at most two on the chosen circle. Cauchy's fourth extraction and $`\binom{n+1}4\ge n^4/64`$ cost at most $`2^{30}/s^4`$. Thus $`|R-R_*|\le2^{92}/s^2`$. After a fractional shrink, Cauchy in $`r`$ yields $`|(R-R_*)'|\le2^{100}/s^3`$.

For gamma mass outside $`1/2\le T\le3/2`$ the saved global majorant introduces the three shape shifts $`-2,0,3`$ and costs at most $`2^{2070}n^7`$ times the unshifted gamma baseline. Tilting by $`+1/4`$ in the unit-rate variable above $`3U/2`$ and by $`-1`$ below $`U/2`$ gives a bound $`2^{2070}n^7 e^{-U/40}`$, enlarging the constant for the shifts. The rational multipliers extended over this tail have only the same shifted moments. The higher-frequency bound with $`U/\Lambda^2\ge128L_n`$ makes the relative omitted sum below $`n^{-8}`$. Both bounds apply to the centered partner and derivative, as well as to the pivot.

In the units $`M_*=|\Gamma(U)(\Lambda-i\pi)^{-U}|H^{-1/2}`$, the centered first-mode marker error is bounded by

```math
2^{120}(\Lambda/U^2+\Lambda^2/U^{5/2})+n^{-8},
```

using the exact gamma moments for $`R_*`$, the derivative bound for the centered remainder, and $`|A/H^{-1/2}-1|\le 2^{52}/s`$. The latter amplitude error times the centered displacement is bounded using $`\mathbb E|T-1|\le U^{-1/2}`$; the constant multiplier is integrated against the actual pivot mode $`I`$. For the derivative the linear gamma expectation cancels the main displacement, and the bounded insertion error together with the amplitude covariance costs at most $`2^{120}`$ in the same units. At a literal root the higher modes imply $`|\Re I|\le M_* n^{-8}`$, while the gamma expectation of $`A/H^{-1/2}`$ gives $`|I|\ge M_*/2`$. The real parts of the centered multipliers are bounded by $`8n`$, so their terms against $`\Re I`$ are negligible. The marker error is less than $`1/(16U)`$, compared with imaginary margin $`>\pi/(2U)`$. The derivative error is below $`(\Im r_+)/16`$, since $`\Im r_+=\pi U/(\Lambda^2+\pi^2)> 64 L_n`$ at this rank on the whole band. Hence the real conjugate pair in each of the two centered sums has the sign of $`\Im I`$. This gives the candidate effective positivity for the literal pivot wherever the $`B=16`$ Fourier condition holds. The finite-rank theta bound and pole-location join remain.

### Theta product loss and literal overlap criterion

Use $`L_n=\log n`$, $`\sqrt n/16\le j\le\lfloor32\sqrt{nL_n}\rfloor`$, and $`\lambda=2n/j^2`$, so $`1/(512L_n)\le\lambda\le512`$. On the full closed counting annulus $`|\Re\zeta|\le\lambda/2`$, $`\zeta=\log u`$, each of the three product factors of $`L_\lambda(u)`$ is bounded below in modulus by the corresponding half-shifted factor $`1-e^{-\lambda(\ell-1/2)}`$. The following sum gives a lower bound without a power of $`\lambda`$:

```math
-\sum_{\ell\ge1}\log(1-e^{-\lambda(\ell-1/2)})
 =\sum_{k\ge1}\frac1{2k\sinh(k\lambda/2)}
 \le\frac{\pi^2}{6\lambda}.
```

Thus $`|L_\lambda(u)|\ge e^{-\pi^2/(2\lambda)}>n^{-2560}`$, including the disk about $`u=1`$ used for pole location. This estimate also checks the exponent in the earlier integral comparison by using the independent geometric sum.

In the wider strip $`|\Re\zeta|\le3\lambda/4`$, an integral comparison bounds $`|\partial_\zeta\log L_\lambda(e^\zeta)|`$ by

```math
\frac8\lambda+\frac2\lambda\log(1+4/\lambda).
```

Indeed the two geometric logarithmic derivatives are bounded by $`2\sum_{\ell\ge1}(e^{\lambda(\ell-3/4)}-1)^{-1}`$. Set $`\delta=\min(1,\lambda)/[128(1+\log(1+4/\lambda))]`$. Disks of radius $`\delta`$ about the counting circles or the annular center have product ratio less than two. On the counting circles $`|1-u|\ge1-e^{-\lambda/2}`$ and $`|u|/|1-u|\le1+2/\lambda`$, so the factor $`1-u`$ costs at most two on these disks. On $`|\zeta|\le\delta`$ use that factor directly. Cauchy therefore gives relative derivative bounds with factorial $`k!`$ and radius loss $`\delta^{-k}`$. The location circle $`|\zeta|=\delta`$ has $`|1-u|\ge\delta/2`$. The saved coefficient expansion can use $`M=3000`$: absolute error $`n^{-3000}`$ times an explicit fixed log power will be more than sufficient for the product loss, while its finite polynomial corrections must be bounded in these relative derivative norms.

The independent literal join needs only $`|u_*-1|\le1/4`$ at $`j=\lfloor32\sqrt{nL_n}\rfloor`$. For the source coefficients $`p_m=T_m\Pr(K\le n)`$, $`m=j,j+1`$, the tilt $`1/(4m)`$ gives $`\mathbb E e^{K/(4m)}\le e\sqrt m`$: the tilted means are at most twice the untilted means, whose sum is at most $`mH_{m-1}`$. Hence $`T_m/2\le p_m\le T_m`$ at the saved rank. Combining the exact top-ratio formula with $`h=(p_j/p_{j+1})u_*`$ gives $`\Lambda(h)\le2n/j+4`$. For $`j\ge31\sqrt{nL_n}`$ this is less than $`\sqrt{n/L_n}/8`$, the effective Fourier cutoff, once $`\sqrt{n/L_n}\ge 128`$. The ratio also gives $`h<1/15`$. Thus the overlap follows immediately from the stated location circle, with no need for a higher-order location expansion. The remaining work is to bound the actual theta coefficient errors against the explicit product loss and to verify the two-term sign for the lower ordinals.

### Literal pivot expansion from adjacent ratios

There is a direct route to the pivot part of the order-3000 expansion that avoids a high-order Stirling remainder. For $`T_m=2m^{2n+2m}/(2m)!`$, define its exact adjacent log ratio

```math
g(z)=(2n+2z+1)\log(1+1/z)-\log(1+1/(2z))-\log4 .
```

Then, with signed summation also for negative $`k`$,

```math
\log\bigl((T_{j+k}/T_j)(T_j/T_{j+1})^k\bigr)
 =\sum_{\ell=0}^{k-1}(g(j+\ell)-g(j)).
```

On $`|z-j|\le j/2`$, $`|g(z)|\le 32 n/j`$. Differentiation on the positive axis gives $`|g'(j)+2n/j^2|\le(2n+8j)/j^3`$. Taylor-expand $`g(j+\ell)`$ through degree $`D=6020`$, and sum its nonconstant terms as polynomials in $`k`$. Remove $`-\lambda k(k-1)/2`$. The resulting polynomial $`P(k)`$ has degree at most $`D+1`$ and coefficient $`\ell^1`$ norm at most $`2^{2^{20}} n^{-1/2}`$ for $`j\ge\sqrt n/16`$. For the power-sum norm, use $`(e^{kt}-1)/(e^t-1)`$ on $`|t|=1/4`$: the coefficient of $`k^r`$ in the degree-$`a`$ power sum is bounded by $`16^{a+1}a!/r!`$. For $`a\ge2`$ the Taylor coefficient of $`g`$ costs $`(32n/j)(2/j)^a`$; for $`a=1`$ use the displayed derivative correction. These prove the stated loose norm.

Put $`K=\lceil L_n^2\rceil`$. On $`|k|\le K`$, the summed Taylor remainder is at most $`64(n/j)(K+1)(2(K+1)/j)^{D+1}`$. The normalized top-label corrections in the exact $`p_m`$ add at most $`n^{-10000}`$ in this log, by the tilt bound and $`m\le64\sqrt{nL_n}+2`$. At $`L_n\ge2^{140}`$ both errors together are below $`n^{-3006}`$. Also $`|P(k)|\le n^{-1/2+1/20000}`$ there, by the norm and degree bounds. Let $`V=\sum_{a=0}^D P^a/a!`$. Its coefficient norm difference from one is at most $`n^{-1/3}`$, its degree is below $`2^{26}`$, and the literal pivot coefficient differs from the theta coefficient times $`V(k)`$ by a relative error below $`n^{-3005}`$ on this cutoff. In particular the adjacent terms at $`k=0,1`$ remain exact in the auxiliary polynomial.

For the central tail $`K<|k|`$, $`j/2\le j+k\le2j`$, the secant-subtracted $`2n\log m`$ is bounded above by $`-\lambda k(k-1)/12`$ using its second derivative on $`[j/2,2j+1]`$. The remaining exact adjacent log ratios are bounded in absolute value by four and cost at most $`8|k|`$. The tilt term $`p_j/p_{j+1}`$ adds at most $`|k|`$ in this bound, and the annulus contributes $`\lambda|k|/2`$. Outside the central interval the same adjacent power-ratio monotonicity gives outward geometric decay, with ratio at most $`e^{-n/(16j)}`$ starting from the boundary. This applies to the $`p_m`$ terms by using their top-label upper bound and the exact tilt only at $`j,j+1`$. These estimates give a total literal pivot tail below $`n^{-3005}`$ even with one factor $`|k|`$, since $`K^2/L_n\ge L_n^3`$. The theta-polynomial tail has the stronger Gaussian bound from $`\Theta`$, with extra factor at most $`2(1+|k|)^{2^{26}+1}`$.

The resulting pivot and negative derivative errors after summation are below $`n^{-3000}`$ on the counting annulus, in addition to the explicit differential correction $`(V-1)(\partial_\zeta)\Theta`$ and its derivative. The latter costs at most $`32n^{-1/3}(2^{26}+1)!\delta^{-2^{26}-1}`$ in the relative product units of the previous checkpoint. This is below $`n^{-1/4}`$ at $`L_n\ge2^{140}`$, since $`\delta^{-1}\le 2^{20}L_n^2`$ there. The absolute error divided by the product, including the location-circle loss $`\delta/2`$, is also below $`n^{-1/4}`$. Thus these pivot estimates give the counting and location condition for the literal overlap in the theta range. The partner sign still needs explicit bounds for $`W`$ and its literal tails.

### Effective marked theta expansion

For $`1\le p\le4`$ apply Euler–Maclaurin through order $`3020`$ to $`f_p(x)=(x/(1+x))^p`$ on the lattice $`r/m,\ 1\le r<m`$. It gives a Laurent polynomial $`S_p(m)`$ beginning with $`m\int_0^1f_p`$ and ending at power $`m^{-6039}`$. On the complex $`1/4`$-neighborhood of $`[0,1]`$, $`|f_p|\le16`$. Thus the derivative bound $`16a!4^a`$ and the periodic Bernoulli bound $`\|B_{6040}\|_\infty/6040!\le1`$ give error at most $`2^{2^{20}}m^{-6039}`$. They also give coefficient norm $`\le2^{2^{20}}`$ for each Laurent polynomial. The complete homogeneous functions of excess orders at most four are the coefficients of $`\exp(\sum_{p=1}^4 S_p(z)t^p/p)`$ truncated at degree four; denote them $`H_\ell(z)`$. This gives $`|H_\ell(z)|\le (2^{2^{22}}j)^\ell`$ on $`|z-j|\le j/2`$. Replacing the exact sums by these Laurent polynomials costs at most $`2^{2^{24}}j^{-6035}`$ in the scaled marked ratio on $`|m-j|\le K`$, allowing $`j^2`$ and three further power-sum factors.

The discarded geometric-label terms are bounded using $`K_{\rm geom}^\ell{\bf1}_{K_{\rm geom}>n}\le\ell!(8m)^\ell e^{-n/(8m)}e^{K_{\rm geom}/(4m)}`$, where $`K_{\rm geom}`$ is the total occupancy. The saved tilted mean estimate gives $`\mathbb E e^{K_{\rm geom}/(4m)}\le e\sqrt m`$. Combining with the lost weight per excess mark, at most $`m`$, and the pivot tail gives error below $`n^{-10000}`$ after scaling and centering throughout this window.

Set $`b_\ell=\binom{N-\ell}{4-\ell}/\binom N4`$ and $`\mathcal R(z)=z^{-1}\sum_{\ell=0}^4 b_\ell H_\ell(z)`$. Here $`b_\ell\le (8/n)^\ell`$ and $`H_0=1`$. Let $`W(k)`$ be the Taylor polynomial through degree $`D=6020`$ of $`j^2(\mathcal R(j+k)-\mathcal R(j))`$. The order-zero excess term $`j^2((j+k)^{-1}-j^{-1})`$ has linear coefficient $`-1`$ and higher coefficient norm at most $`2/j`$. For the positive excess terms the supremum of $`j^2(\mathcal R(z)-1/z)`$ on the half-radius disk is at most $`2^{2^{24}}j^2/n`$, since $`j/n`$ is small. Cauchy on this disk bounds the nonconstant coefficient norm by $`2^{2^{25}}j/n`$. These norms give $`\|W+k\|_1\le n^{-1/3}`$ at $`L_n\ge2^{140}`$. The Taylor error is bounded by $`2^{2^{26}}j(2K/j)^{6021}`$, below $`n^{-3006}`$, and the Laurent and occupancy errors fit the same bound. Hence the scaled literal centered multiplier has approximation $`W(k)`$ on $`|k|\le K`$ with error below $`n^{-3005}`$.

Globally the untruncated marked upper majorant divided by $`T_m`$ is at most $`m^{-1}(1+8m/n)^4`$. This follows from $`h_\ell(f)\le m^\ell`$ and $`b_\ell\le(8/n)^\ell`$. The centered term adds $`R_j\le2/j`$. After scaling by $`j^2`$ the resulting tails fit the earlier Gaussian and outward geometric bounds with an extra factor $`2^{16}j^2(1+m)^4`$. The central polynomial prefactor is bounded by $`n^8`$, and the factor $`(1+m)^4`$ increases by at most 16 per outward step. The tail sum stays below $`n^{-3004}`$. On the cutoff, $`W`$ is bounded by a polynomial in $`L_n`$ of fixed degree, so multiplication by the pivot coefficient error still gives total absolute error below $`n^{-3000}`$ on the counting annulus. The comparison $`VW`$ has degree below $`2^{26}`$ and $`\|VW+k\|_1\le4n^{-1/3}`$. The same relative derivative estimate as for the pivot makes the differential correction smaller than $`n^{-1/4}`$ in product units.

At the real literal root $`u_*`$ the pivot equation and these relative estimates give $`|1-u_*|\le2n^{-1/4}`$. All factors of $`L_\lambda(u_*)`$ are positive by the annular location. The reference derivative $`-\partial_\zeta\Theta=u_*L_\lambda-(1-u_*)\partial_\zeta L_\lambda`$ divided by $`L_\lambda`$ exceeds $`3/4`$, using the explicit logarithmic derivative bound. The actual scaled centered partner and negative derivative each differ from that reference by less than $`L_\lambda/4`$. Their quotient is therefore positive throughout $`\sqrt n/16\le j\le\lfloor32\sqrt{nL_n}\rfloor`$ in this quantitative assembly. The effective two-term sign below $`\sqrt n/16`$ remains to be checked.

### Effective two-term window

For $`1\le j<\sqrt n/16`$ work on $`1/2\le |u|\le2`$ in the adjacent normalization of the theta proof. The successive absolute top-label ratios toward either outer tail are at most $`\tau=e^{-110}`$. On the upper side, for the first step beyond $`j+1`$ the power factor is $`(1-1/(j+1)^2)^{2n}\le e^{-128}`$, using $`j+1\le2j`$; all later power ratios decrease. On the lower side the first backward power factor is $`(1-1/j^2)^{2n}`$, and subsequent ratios are smaller. The lower tail is empty for $`j=1`$. In both estimates the top-label $`Z`$ ratios cost at most $`e^8`$ after normalization, the probability correction in $`p_j/p_{j+1}`$ costs at most two, and the annulus factor costs at most two. On either side, at distance $`a\ge1`$ from the nearer adjacent index $`j`$ or $`j+1`$, the top-label majorant of the normalized term is therefore at most $`4\tau^a`$, allowing also the top-label normalization at the adjacent term itself.

For $`1\le m\le2j+2`$ the occupancy representation yields

```math
0\le R_m-1/m\le 4/n .
```

The lower bound uses the zero-excess term with $`\Pr(K_{\rm geom}\le n+1)\ge\Pr(K_{\rm geom}\le n)`$. For the upper bound use $`b_1=4/(n+1)`$, $`h_1\le m/2`$, $`b_\ell\le(8/n)^\ell`$, $`h_\ell\le(m/2)^\ell`$, and the denominator loss $`\Pr(K_{\rm geom}>n)<n^{-10000}`$. The upper bound includes $`m=1`$, where $`R_1=1`$ exactly. Thus the adjacent mark difference satisfies $`j^2(R_j-R_{j+1})\ge1/2-1/64`$. In the comparable range $`j/2\le m\le2j+2`$, the centered multiplier satisfies $`j^2|R_m-R_j|\le2|m-j|+1/64`$. In the lower outer range use $`R_m\le1/m+4/n`$ and $`j\le2a`$. In the upper outer range $`m>2j+2`$, use the global untruncated partner bound $`m^{-1}(1+8m/n)^4`$ in top-label units and $`j\le a,\ m\le2a+1`$. Together the scaled marked tails are bounded by $`2^{21}\sum_{a\ge1}(1+a)^6\tau^a<1/16`$, using $`1+a\le2^a`$. The unmarked and negative derivative tails are smaller by the same argument.

The equations on the two circles are the Laurent version of Rouché with $`1-u`$, whose modulus there is at least $`1/2`$. Restoring the removed monomial gives $`j-1,j`$ roots inside the two circles, respectively. Their unique intervening root is real and corresponds to $`1/2<u_*<2`$, since the original pivot has only negative real roots. There the scaled centered mark is $`u_* j^2(R_j-R_{j+1})`$ plus an error less than $`1/16`$, and the negative derivative is $`u_*`$ plus an error less than $`1/16`$. Both are positive. This supplies the missing lower-ordinal window, including the fixed ordinals.

## Assembled starting rank

Take $`m=2^{1003}`$, $`N=2^{16m}`$ from the central shell, and $`n\ge8N`$; this implies $`d=2n-2\ge8N`$ and $`L_n\ge2^{140}`$. The near-zero signs use the two-term and theta windows through $`\lfloor32\sqrt{nL_n}\rfloor`$ and the fixed-width Fourier range for the remaining $`t\le1/16`$. The compact and signed exterior signs meet at $`t=1-2^{-10}`$. Subject to audit of all quantitative constants and the source degree transfer, the assembly gives an explicit rank for the equal-weight strict Ma–Wang comparison without preceding-rank interlacing. This is a candidate written bound accompanying the already reviewed existential result.

### Assembly audit

At $`n\ge8N`$, $`d=2n-2\ge8N`$ and $`L_n\ge2^{140}`$. The plateau $`I=[1/32,1-2^{-11}]`$ and the $`w/n\le1/\sqrt{2047}`$ saddle collar meet exactly at $`s=1-2^{-11}`$ under $`s=(1+(w/n)^2)^{-1}`$. The small-ordinal count and saddle estimates apply to the same $`p_4,q`$ at rank $`n`$, including equality at $`w=\sqrt n/L_n`$. With the positive third array and $`1-\beta\ge1/2`$, this makes the aggregate nonnegative on $`[1/32,1)`$. The aggregate negative mass is at most two by its variation. For $`t\in[1/16,1-2^{-10}]`$, the separation from the plateau complement is at least $`2^{-11}`$; inside the plateau the nearest pole is within $`2^{19}/d`$, by the saved geometry. Its individual score is at least $`d\,2^{-55-11-38}=d\,2^{-104}`$. The negative score is bounded by $`2^{23}`$. Hence $`d>2^{127}`$ gives strict $`S_n(t)>1`$. The exterior argument uses the same separated negative support and ends at $`1-t=2^{-10}`$, whereas the direct near-zero argument ends at $`t=1/16`$. Both joins are inclusive.

The cubic moment estimate is in the local v1.26.0 packet. Its moment proof uses inverse-series monotonicity for the positive empirical pivot law and total variation at most two for the signed fourth arrays. The preceding-rank hypothesis in that packet is needed for the separate transfer using positivity of the finite aggregate, so the present signed score must keep its negative-support charges. The cubic estimate itself and the signed variation premise have the same rank and source normalization as the assembly. [Pinned packet](https://github.com/Toolbloxindex/solved-problems/tree/v1.26.0/results/gessel-lin-zeng-four-deletions-propagation)

The product rule gives $`qB-pP=-x[(1-x)(pq'-p'q)-pq]`$ because $`B=D_{M+2}p`$ and $`P=D_{M+1}q`$. At the ordered simple roots $`\alpha_1<\cdots<\alpha_{2n-1}`$ of $`P`$, the strict undeleted insertion chain puts one root of $`q`$ after $`\alpha_i`$ in each remaining gap. Hence $`\mathop{\mathrm{sgn}}\nolimits q(\alpha_i)=(-1)^{2n-1-i}=\mathop{\mathrm{sgn}}\nolimits P'(\alpha_i)`$. The positive pivot quotients give the same alternating signs for $`B`$. The $`2n-2`$ distinct negative roots thereby forced exhaust $`\deg B`$. Direct convolution from the source homogeneous polynomials gives $`(\deg P,\deg B,\deg p,\deg q)=(7,6,5,6),(9,8,7,8),(15,14,13,14)`$ at $`n=4,5,8`$, and exactly matches both insertion identities. This finite control checks the source indices independently of reversed coefficients. Since $`k=n+2`$, the candidate source threshold is $`k\ge8\cdot2^{2^{1007}}+2`$.

This audit checks the assembly and source transfer. The compact comparator and shell estimates still warrant an independent quantitative check at the exact intervals used above.

### Compact pole and two-parity shell audit

Use the transferred comparator windows with scaled half-width $`2^{-20}`$. The same-label upper and lower grids differ in the lower scale by $`\Phi/3`$, while the preceding lower-degree windows straddle the next lower window by $`\Phi`$ and $`1-\Phi`$ in that scale, up to the two window errors. The margin $`1/401`$ on $`J_0`$ absorbs those errors, including for phases above $`3/4`$. Exact comparator ordering then transfers consecutive local labels and offsets in $`[-2^{-20},1/3+2^{-20}]`$. Thus consecutive old phase gaps are between $`1/(2d)`$ and $`2/d`$. The phase margin between $`J_2`$ and the boundary of $`J_1`$ is at least $`2^{-32}`$, so the symmetric phase cut of radius $`2^{-34}`$ stays inside the old-root collar. The bounds $`\Phi'<2^{38}`$ and $`|\Phi''|<2^{80}`$ follow directly from $`\Phi'=Y'/R`$, $`R=Y^2+\pi^2`$, $`Y'=1/[t(1-t)^{3/2}]`$, and $`2|Y|/R^2\le2/\pi^3`$.

The nearest old root in phase has distance at most half a phase gap, giving coordinate distance at most $`2^{19}/d`$. In the phase cut, after omitting that root, paired reciprocal terms at label distance $`a\ge10`$ cost $`40/a^2`$ in scaled phase units, since their denominators differ from $`a,-a`$ by at most five. The finite head and at most twelve boundary labels use the other-root distance $`1/(4d)`$. Replacing each phase reciprocal by its coordinate version costs at most $`\sup|\Phi''|/(2d\inf\Phi')`$, by subtracting the first-order Taylor formula for $`\Phi`$. The entire cut cost is below $`2^{100}`$ in normalized coordinate units, allowing the main phase pair sum times $`2^{38}`$. Roots beyond the cut contribute at most $`2^{72}`$ in those units, and the normalized pivot equation contributes less than $`2^{16}`$. This gives $`|t-s_0|\ge2^{-102}/d`$ for the nearest phase pole. The other poles have the stated phase gap from $`t`$, so all denominators in $`D_t`$ obey the same lower bound. The one nearest term gives $`D_t\ge2^{-70}d^2`$; summing the remaining inverse squares by old-root spacing and adding $`C`$ gives $`D_t\le2^{210}d^2`$.

For the first parity write $`t(1-s)=t(1-t)-t(s-t)`$. The three row sums follow from $`S_1=(\kappa t-1)/[t(1-t)]`$ and $`D_t=t(1-t)S_2+B_t`$, with $`B_t-tS_1=1/t`$. The second parity uses the constant numerator $`C t(1-t)/(C-1)`$. Applying each row to $`f-M_d`$ and using the exact carry factor gives the saved error $`R/d`$ with $`R=2^{140}`$. The nonnegative old remainder $`d\alpha-f+M_d`$ contributes at least $`b\eta/(24B\delta d)>2^{145}/d`$ on the shell, since $`b=2^{-28}`$, $`\eta=2^{-72}`$, $`B=2^{210}`$, and $`\delta=2^{-460}`$. This proves the decrement $`(M_d-1/d)_+`$ at either parity after the weak-test estimates. Outside the support, $`f=0`$ and shifted positivity suffices. Three doubled blocks of the harmonic sum exceed the initial deficit $`M_N\le1`$, so $`8N`$ works. The slope and budget checks are independent of the asymptotic shell limit.

The exact beta-gamma identity also reaches the specified saddle collar by analytic continuation. For each real center $`w_0\in(0,n/\sqrt{2047}]`$ take a disk of radius $`\min(w_0/8,1)`$. On these disks $`v=wc_RU/n`$ stays in the same right sector used for the real-axis tail majorant. The bound $`2^{930}(1+U+U^{-1})[R(1-R)]^{-3}e^{U/32}`$ applies without a lower bound on $`w_0`$: its two cases are $`|v|\ge8`$ and $`|v|\le8`$. It is integrable against the fixed gamma and beta laws. The symmetric gamma product is analytic in $`w,y`$ across coinciding roots, and these disks form a connected neighborhood of the positive segment. The literal reversed functions are analytic there as well, since the only possible denominator zeros in $`w`$ are $`\pm in`$. On disks near zero the coefficient argument in the reviewed appendix gives the identity. Hence the identity theorem extends it along the segment, and Cauchy differentiation carries the Euler operators and the marker coefficient on smaller disks. In the retained saddle band the full radius-one disks remain available.

### Literal Poisson identity at the fixed-width edge

The hypergeometric reordering converges on an explicit bidisk containing the join. For integer $`r\ge1`$, $`|y|\le1/4`$, the marked gamma ratio $`\Gamma(r+1+y)/\Gamma(2r+1+y)`$ is the reciprocal of $`\prod_{\ell=1}^r(r+\ell+y)`$. The product modulus is at least $`3/4`$ of its value at zero, using $`\prod(1-a_\ell)\ge1-\sum a_\ell`$. After division by $`\Gamma(r)`$, the top summand prefactor is thus bounded by $`C_N r^{2N}(e^2/4)^r`$ at fixed source index $`N`$, using $`(2r)!\ge(2r/e)^{2r}`$ and $`|1+y/r|^{N+r-1}\le e^{(N+r)/(4r)}`$. For the absolute sum in the hypergeometric index, $`|2r+1+y+\ell|\ge2r`$ and $`|\lambda_r|\le r(r+1/4)`$ give majorant $`\exp(r|x|)`$. Applying the insertion in the sum multiplies each term by $`r+a`$, where $`a=m-r`$, at a cost at most $`r(1+|x|)`$ in this exponential majorant. On $`|x|\le1/12`$, the combined geometric ratio is at most $`(e^2/4)(1/12)e^{1/12}<1/3`$. This justifies the literal identity, its insertion, and fourth extraction at $`x=-1/15`$ directly. The exact identity $`\Lambda\ge\log60-2-1/15>2`$ follows from $`\log60=6\log2+\log(15/16)`$, $`\log2\ge 2(1/3+1/81)`$, and $`\log(15/16)\ge-1/15`$.

For all three raw functions, extend by zero to the negative real axis and periodize with period two. The large-radius sector majorant and the small-radius powers make the periodization and its first derivative converge uniformly on a period, with integrable second derivative. Consequently the Fourier coefficients are absolutely summable, by two integrations by parts. Subtracting the periodized values at zero and one yields exactly the odd-frequency sum of the half-line integrals $`\int_0^\infty f(r)e^{i\omega r}\,dr`$; changing the sign convention only swaps conjugate modes. In the derivative summand $`-h\partial_h`$, no derivative of the common exterior factor survives at a literal zero. On the joining arcs, the global sector majorant bounds each raw integrand by a fixed power of $`s`$ times $`e^{-\Lambda\Re r-\omega\Im r}`$, so the outer arcs vanish for $`\omega>0`$ in the upper sector. The inner arcs vanish by the small-radius powers even after centering.

The arithmetic tail estimate follows directly from integrating the decreasing function of $`D_\omega`$ for each shape $`U+j`$, $`j=-2,0,3`$. For $`2\le\Lambda\le\sqrt n`$, the negative shape shift costs $`D_{3\pi}^2/[(U-1)(U-2)]\le256/n`$, and the positive shift costs at most $`(3n)^3`$, using $`D_{3\pi}\ge2`$. The factor $`1+D_{3\pi}/[2\pi\sin\theta(U+j-1)]`$ is below two at the saved ranks by $`D_{3\pi}/\sin\theta=(\Lambda^2+6\pi^2)/(2\pi)`$. These checks reproduce the coarser $`2^{16}n^6`$ allowance, also at the fixed-width edge. This audit supplies an explicit domain for the literal identity in the quantitative assembly.
