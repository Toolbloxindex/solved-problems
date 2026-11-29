# A growing window for the pure-fourth intermediate residues

Use the equal-weight reduced word polynomials $`A_{r,i}`$ of Ma–Wang, with the terminal-descent factor removed. Set $`M=3n-3`$, $`D_L f=(1+Lx)f+x(1-x)f'`$, $`q=D_M A_{n-1,0}`$, $`p=D_MD_{M-1}A_{n,4}`$, and $`A=p(1)/q(1)`$. For the $`j`$-th greatest compact intermediate pole $`s_{n,j}`$, let $`\nu_{4,n}(s_{n,j})`$ be the residue there of $`p(t/(t-1))/[A(t-1)q(t/(t-1))]`$. Put $`H_r=\sum_{h=1}^r1/h`$.

**Theorem.** As $`n\to\infty`$, uniformly over integers $`1\le j\le J=\sqrt n(\log n)^{1/5}`$,

```math
n^2\nu_{4,n}(s_{n,j})=(1+o(1))\frac{64}{27}j(H_n-H_j)^3.
```

In particular the residues exceed $`5/(4n^2)`$ throughout this window for all sufficiently large $`n`$. The comparison in Ma–Wang's Remark 1 concerns the full final partner for every $`k=n+2\ge5`$. The theorem concerns one component at the intermediate poles. [Ma–Wang, Section 4](https://arxiv.org/html/2610.03111v1#S4)

## Exact reflected coefficients

Write $`f_{r,i}(m)=[u^i]h_r(h(h+u):1\le h\le m)`$, using the complete homogeneous symmetric polynomial $`h_r`$. The Ma–Wang generating function is $`\sum_m f_{r,i}(m)x^m=xA_{r,i}(x)/(1-x)^{3r-i+1}`$. Applying $`x\,d/dx`$ multiplies the sequence by $`m`$ and applies $`D_L`$ to the reduced numerator when the old denominator exponent is $`L+1`$. The two sequences for $`q,p`$ over the shared denominator exponent $`N=3n-1`$ are therefore $`m f_{n-1,0}(m)`$, $`m^2 f_{n,4}(m)`$.

The coefficients of $`\prod_{h=1}^m(1-t h(h+u))^{-1}`$ are polynomial in $`m`$, by the logarithmic expansion into power sums, and $`\deg f_{r,i}\le 3r-i`$. At $`m=-v<0`$ the product recurrence gives $`\prod_{h=0}^{v-1}(1-t h(h-u))`$. The sign of the marked coefficient including the power $`m^e`$ is $`(-1)^{r+i+e}=(-1)^{N-1}`$ in each case. The forward numerator coefficient at index $`d`$ multiplies $`\binom{m+N-2-d}{N-1}`$, which at $`m=-v`$ becomes $`(-1)^{N-1}\binom{v+d}{N-1}`$. The first nonzero negative indices in absolute value are $`n,n+1`$, giving degrees $`2n-2,2n-3`$. Reversing the numerator consequently gives raw coefficients at order $`m`$ by evaluating the signed reflected sequence at $`v=n+m,n+1+m`$, respectively.

Let $`Q,V`$ be the reversed polynomials divided by their leading coefficients in the original coordinate, evaluated at $`z/n^2`$. Write $`\widetilde Q,\widetilde V`$ for these functions divided by $`(1-z/n^2)^N`$, and put $`E=e_4(1,1/2,\ldots,1/n)\sim H_n^4/24`$. Define the base product

```math
P_n(z,u)=\prod_{h=1}^n(1+z/h^2+u/h).
```

The raw $`m`$-th coefficient is $`(1+m/b)^e(b)_m^2 n^{-2m}`$ times the coefficient $`[z^m u^i]`$ of the same product extended to $`n+m+\delta`$, divided by the base marker normalization. Here $`(b,e,i,\delta)=(n,1,0,-1)`$ for $`\widetilde Q`$, and $`(n+1,2,4,0)`$ for $`\widetilde V`$, with normalizations 1 and $`E`$. This follows by choosing $`m`$ holes in the reflected elementary product and then picking markers from its remaining factors. The $`m=0`$ unmarked coefficient is one even though its cutoff is $`n-1`$.

At $`m=0`$ the original leading coefficients have ratio $`c=n(n+1)^2 E`$. The leading coefficient of $`f_{r,i}`$ in $`m`$ is $`\binom r i/(r!\,3^{r-i}2^i)`$, since top degree in the logarithmic expansion uses only the first power sum. The common denominator converts the leading coefficient of each forward sequence to the value of its numerator at 1 by the same factor $`(N-1)!`$. Thus $`A=27\binom n4/(16n)=9(n-1)(n-2)(n-3)/128`$.

## Removing the moving cutoffs

Put $`L=\log n`$, $`R=(J+3)^2`$, $`K=\lfloor n^{3/5}\rfloor`$, $`p_0=\lceil64(J+\sqrt n)/L\rceil`$, and $`D=z\,d/dz`$. Define $`W=X_bY_b/n^2`$ with independent rate-one gamma variables of shape $`b`$, and write $`S=\sqrt W`$. The frozen raw functions replace $`n+m+\delta`$ by $`n`$ in the base product. Equivalently they apply $`(1+D/b)^e`$ to the gamma expectation of the normalized base coefficient evaluated at $`zW`$. We prove their differences from the literal raw functions are $`n^{-1/4+o(1)}`$ in units $`e^{\pi|\Im w|}/|w|`$, $`z=-w^2`$, on fixed local $`w`$-disks about integers $`1,\ldots,\lfloor J\rfloor`$ and, for the unmarked function, on $`|w|=j+1/2`$, $`0\le j\le J`$.

Expand only the extra-label product, using $`x/(1+hx)`$ for the reciprocal of label $`n+h`$, and evaluate the auxiliary variable at $`x=1/n`$. At $`m=0,\delta=-1`$ interpret the empty-range extension by formally dividing by the factor at $`h=0`$. Only its constant term is relevant. Put $`a_m=\pi^{2m}/(2m+1)!`$, the absolute infinite unmarked coefficient. On $`|x|=c_0(m+1)^{-3/2}`$, for small absolute $`c_0`$, each reciprocal is bounded by $`2|x|`$. A term choosing $`a`$ extra holes costs at most $`a_{m-a}/a_m\le[C(m+1)^2]^a`$; normalized base marker sums of any degree at most four are bounded by a constant. The auxiliary norm at fixed $`m`$ is thus bounded by

```math
C a_m(1+C(m+1)^2|x|^2+2|x|)^{m+1}=O(a_m).
```

Keep auxiliary orders $`k<p_0`$, leaving the gamma and Euler factors exact. For $`m\le K`$, Cauchy's remainder has relative bound $`C(C(m+1)^{3/2}/n)^{p_0}`$ against $`a_m`$. The exact rising and scalar factors cost $`\exp(O(K^2/n))`$. Summing on $`|z|\le R`$ with $`\sum a_mR^m\le e^{\pi\sqrt R}`$ gives a log bound $`\pi(J+3)-p_0 L/10+O(p_0+n^{1/5})<-3J`$ eventually. For $`K<m\le n+p_0`$, $`(CR/m^2)^m`$ has log at most $`-(1/5+o(1))mL`$ at the beginning and decreases thereafter. This absorbs exact rise $`\exp(O(m))`$ and formal loss $`\exp(O(p_0L))`$, the latter from the same auxiliary Cauchy bound. The formal terms have no support past $`n+p_0`$, since an order-$`k`$ term adds at most $`k/2`$ explicit holes to the base polynomial. For the exact terms with $`m>n`$, $`(1+m/n)^{2m+O(1)}`$ bounds the rising and scalar factors. The normalized marker factor grows at most as a fixed power of $`1+\log(1+m/n)`$, since the exact sum of available reciprocals is at most $`H_{n+m}`$. Combining with $`a_m`$ gives the geometric majorant $`(CR/n^2)^m`$. All omitted remainders are exponentially small on the global disk.

For the retained orders, a block $`z^a u^d x^k`$ of the logarithm of the extra product has coefficient bounded by $`C^k`$ times a power sum $`\sum_{h=1}^{m+\delta}h^{k-2a-d}`$, with $`a+d\ge1`$. This follows by expanding the logarithm and $`(1+hx)^{-2a-d}`$. If $`v=k-2a-d`$, the coefficient of $`m^r`$ in the power sum has modulus at most $`C^{v+1}v!/r!`$, and $`r\le v+1`$. Indeed $`\sum_{h=1}^{m+\delta}e^{ht}=e^t(e^{(m+\delta)t}-1)/(e^t-1)`$. For $`r>0`$ the coefficient of $`m^r`$ is $`e^{(1+\delta)t}t^r/[(e^t-1)r!]`$; the $`r=0`$ numerator vanishes at $`t=0`$ as well. Apply Cauchy's estimate at $`|t|=1/4`$. For a product of blocks, let $`a,k,r`$ denote the respective totals, and $`v_h,r_h`$ the individual power-sum degrees and selected $`m`$-degrees. Then $`\sum_h(v_h+1)\le k-a`$. The $`D^r`$ cost contains one factorial, with

```math
r!\prod_h v_h!/r_h!\ \le\ (\sum_h(v_h+1))!\ \le\ (k-a)!.
```

The first bound uses monotonicity of the multinomial coefficient in each coordinate. The choices of block orders, holes, marks and degrees cost at most $`C^k`$, by compositions of $`k`$ and $`\prod_h(v_h+2)\le2^{\sum_h(v_h+1)}`$.

Here $`D^r`$ acts on the entire $`z^a`$-shifted base function, since the literal coefficient index on a base monomial of degree $`l`$ is $`m=l+a`$. The exact gamma tilt of that function is

```math
\mathbb E_b[W^a F(zW)]=(b)_a^2 n^{-2a}\mathbb E_{b+a} F(zW).
```

Its prefactor is $`1+o(1)`$ uniformly for $`a\le p_0/2`$. To bound the base expectations on the relevant fixed-radius disks, the Euler sine product on the fixed box $`X,Y\in[n/2,2n]`$ gives

```math
|P_n(-w^2S^2,0)|\ \le\ C e^{\pi|\Im w|} |w|^{-1}
                  \exp(CJ^2/n+CJ|S-1|).
```

This follows by removing the infinite tail $`h>n`$, whose inverse costs $`\exp(O(J^2/n))`$. For the local marked product, omit the factor nearest $`\Re(wS)`$. The divided sine product has the same bound, up to a fixed constant after multiplication by $`1/h`$ from the omitted label. Indeed division in the sine removes a simple zero within bounded real distance, and $`h\asymp |w|`$ there. The other marker weights $`h/(h^2-w^2S^2)`$ have absolute sum $`O(H_n)`$ by summing inverse distances near $`\Re(wS)`$ and $`O(1/h)`$ far away. Thus the same bound holds for fixed normalized marker coefficients, or for $`|u|\le1/H_n`$.

On the fixed box $`|S-1|\le C(|X-n|+|Y-n|)/n`$. The gamma moment formula for either exponential sign gives $`\mathbb E_{b+a}\exp(CJ|S-1|)\le \exp(O(1+J^2/n+Ja/n))=n^{o(1)}`$. Outside the box the absolute product is bounded by $`\exp(\pi|w| S+|u|H_n)`$, whose exceptional expectation is exponentially small by $`S\le(X+Y)/(2n)`$ and gamma Chernoff bounds. Cauchy in the variable $`\eta`$ of $`z\mapsto ze^\eta`$, on $`|\eta|\le c/(|w|+1)`$, bounds $`D^r`$ by $`r![C(|w|+1)]^r`$ times the analytic bound on the shifted function. Its explicit power $`z^a`$ costs $`[C(|w|+1)^2]^a`$. These bounds hold on slightly enlarged disks, including at the counting circles for the unmarked product.

Put $`s=|w|+1`$. The order-$`k`$ cost apart from the common $`n^{o(1)}`$ and analytic units is $`C^k n^{-k}(k-a)!s^{k+a}`$. Since $`0\le a\le k/2`$, using $`(k-a)!\le k^{k-a}`$ bounds this by the sum of $`(Cks/n)^k`$ and $`(C\sqrt{k}s^{3/2}/n)^k`$, by maximizing a geometric expression in $`a`$ at the endpoints. The successive ratios for $`k<p_0`$ are bounded by $`eC(k+1)s/n=O(L^{-3/5})`$ and $`\sqrt e C\sqrt{k+1}s^{3/2}/n=O(L^{-1/10})`$. Thus the series of correction bounds costs its first-order scale $`O(s^{3/2}/n)`$. The remaining scalar operator $`(1+D/b)^e`$ acts after the sum and costs $`1+O(s/n)`$ by another fixed disk shrink. Together with the global remainder, this proves the literal-to-frozen estimate.

## Phase of the frozen products

Fix $`b=n`$ or $`n+1`$. On the narrow gamma box $`|X_b-n|,|Y_b-n|\le\sqrt n\log n`$, put $`T=(X_b+Y_b-2n)/(2n)`$. There $`S=1+T+O(\log^2 n/n)`$. Outside the narrow box but inside the fixed box, the preceding product bounds and Cauchy–Schwarz give superpolynomially small expectation in the analytic units, since a gamma Chernoff estimate gives probability $`\exp(-c\log^2 n)`$ and the doubled exponential tilt still costs $`n^{o(1)}`$. The fixed-box exception has already been controlled. These estimates also apply to the linear sine phase extended outside the narrow box.

For the unmarked count on $`|w|=j+1/2`$, the Euler sine product at $`wS`$ equals $`\sin(\pi wS)/(\pi wS)`$ times

```math
\exp\bigl(w^2 S^2/n+O(J^2/n^2+J^4/n^3)\bigr).
```

Replacing $`S`$ by 1 in the smooth factors and $`1+T`$ in the sine costs $`n^{-1/2+o(1)}`$ in the analytic units. This follows from the narrow-box deviations, $`J= n^{1/2+o(1)}`$, and the expectation of the exponential tilt above. For each sign,

```math
\log\mathbb E_b e^{\pm i\pi w T}
 =\mp i\pi w-2b\log(1\mp i\pi w/(2n))
 =-\pi^2w^2/(4n)+O(J/n+J^3/n^2).
```

The same comparison holds on fixed local disks. The scalar Euler factors introduce errors $`O((J/n)n^{o(1)})`$ by Cauchy. Consequently, with $`G(w)=\exp((1-\pi^2/4)w^2/n)/(\pi w)`$, the raw denominator equals $`G(w)\sin(\pi w)+n^{-1/4+o(1)} e^{\pi|\Im w|}/|w|`$. On $`|w|=j+1/2`$ and on $`|w-j|=\rho`$, $`0<\rho<1/4`$ fixed, the sine has modulus $`\gg_\rho e^{\pi|\Im w|}`$, while the exponential factor has modulus $`\ge n^{-o(1)}`$. Rouché in $`z=-w^2`$ on the counting disks applies because the comparison is even in $`w`$. It gives exactly $`j`$ zeros inside $`|z|<(j+1/2)^2`$, including the zero count at $`j=0`$. Local Rouché gives one simple root in each fixed disk about $`j`$, real by conjugation. Taking $`\rho`$ arbitrarily small yields $`w_j=j+o(1)`$ uniformly. The unmarked original polynomial $`q`$ has only negative roots by the no-deletion insertion recurrence. Each nontrivial $`D_L`$ in the recurrence has $`L>\deg f`$ and preserves simple negative roots by the alternating signs at the input zeros, the value at zero and the leading sign at negative infinity. The nested counts identify consecutive ordinals because $`t=1/(1-z/n^2)`$ increases along negative real $`z`$. The shared raw denominator factor is nonvanishing on the global disk.

For $`j\ge\sqrt n/\log n`$ on the local disks, write $`v=wS`$, and take $`\alpha,\beta=(-u\pm\sqrt{u^2+4v^2})/2`$ with $`\alpha`$ near $`v`$. The marked product factors exactly as

```math
P_n(-v^2,u)=
 \frac{\Gamma(n+1-\alpha)\Gamma(n+1-\beta)}{\Gamma(n+1)^2}
 \frac{\Gamma(\alpha)}{\Gamma(1-\beta)}\frac{\sin\pi\alpha}{\pi}.
```

Each source factor is $`(h-\alpha)(h-\beta)/h^2`$; the last two factors come from reflection at $`1-\alpha`$. On the narrow box $`\Re v\asymp j`$, $`|\Im v|=O(1)`$. For $`|u|\le1/H_n`$, the first ratio is $`n^u e^{v^2/n}(1+O((1+|v|)/n+|v|^3/n^2))`$ by Taylor expansion of $`\log\Gamma`$ at $`n+1`$. The linear and quadratic combinations use $`\alpha+\beta=-u,\ \alpha^2+\beta^2=2v^2+u^2`$, $`\psi(n+1)=\log n+O(1/n)`$ and $`\psi'(n+1)=1/n+O(1/n^2)`$. The third derivative is $`O(n^{-2})`$ on the Taylor segments by the polygamma series. Since $`1-\beta=\alpha+1+u`$, integrating $`\psi`$ over the bounded shift gives the second ratio $`v^{-1-u}(1+O(1/j))`$. The sine argument is $`\alpha=v-u/2+O(|u|^2/j)`$, with an additive sine error valid even at zeros.

As in the unmarked case, replace $`S`$ by 1 in the smooth factors and by $`1+T`$ in the phase. The same tilt and exceptional estimates apply to the marked product on the entire $`u`$-circle. With $`\ell(w)=\log(n/w)`$ on the local branch, this gives

```math
\mathbb E_b P_n(-w^2S^2,u)
   = G(w)e^{u\ell(w)}\sin\bigl(\pi(w-u/2)\bigr)
            +O(n^{-1/2+o(1)}/j).
```

Extracting $`u^4`$ and dividing by $`E`$ costs $`O(1)`$ by Cauchy, and the scalar Euler factor perturbation is $`n^{-1/2+o(1)}/j`$. The literal correction costs $`n^{-1/4+o(1)}/j`$. On the fixed local circle, the denominator is bounded below by $`n^{-o(1)}/j`$. Dividing and expanding the shifted sine gives

```math
\frac{V(-w^2)}{Q(-w^2)}-\frac{\ell(w)^4}{24E}
  =-\frac{\pi\ell(w)^3}{12E}\cot(\pi w)
       +O(H_n^{-2})+n^{-1/4+o(1)}.
```

The quadratic and higher shift terms have the same multiplier $`G(w)`$ before division, so the $`O(H_n^{-2})`$ has no inverse gamma loss.

## Small ordinals and the overlap

For $`1\le j\le\sqrt n/\log n`$, take $`F(w)=P_n(-w^2,0)`$ or $`F(w)=[u^4]P_n(-w^2,u)/E`$. The same product and divided-factor estimates give $`F,F',F''=O(1/j)`$ on the segment from $`w`$ to $`wS`$ in the fixed box, by Cauchy and $`j^2/n\le(\log n)^{-2}`$. The exact gamma moments give $`\mathbb E_b(S-1)=O(1/n)`$ and $`\mathbb E_b(S-1)^2=O(1/n)`$, since $`\mathbb E_b S=\Gamma(b+1/2)^2/(\Gamma(b)^2 n)`$ and $`\mathbb E_b S^2=b^2/n^2`$. Taylor expansion with the signed first moment gives $`\mathbb E_b F(wS)=F(w)+O((j+1)^2/(nj))`$. The fixed-box exception is exponentially small. The scalar and literal corrections leave a total error $`O(H_n^{-2}/j)`$ on the local circles.

There the finite unmarked product is bounded below by $`c_\rho/j`$. The quotient of the two finite products is $`e_4(g_h)/E`$, where $`g_h=h/(h^2-w^2)`$. The absolute square sum of these weights is bounded on each circle uniformly, including the near label $`j`$, and the absolute first sum is $`O(H_n)`$. Bounding repeated pairs gives $`e_4(g_h)=(\sum_h g_h)^4/24+O(H_n^2)`$. By partial fractions and digamma reflection,

```math
\sum_{h=1}^n g_h=B_n(w)-(\pi/2)\cot(\pi w),\qquad
 B_n(w)=\tfrac12[\psi(n+1-w)+\psi(n+1+w)]-\psi(w)-1/(2w).
```

Here $`B_n`$ is analytic inside the local circle and $`B_n(j)=H_n-H_j+O(1/j+j^2/n^2)`$. Thus the preceding quotient estimate holds in the low window with $`B_n`$ replacing $`\ell`$ and with error $`O(H_n^{-2})`$. This includes fixed $`j`$ and the overlap.

## Contour integral and compact residue

In either range multiply the quotient by $`-2w`$ and integrate around the positively oriented local circle, dividing by $`2\pi i`$. The analytic baseline integrates to zero. The cotangent residue at $`j`$ is $`1/\pi`$. The integrated errors are $`o(j/H_n)`$. Because $`H_n-H_j\asymp H_n`$ uniformly and $`\ell(j)=H_n-H_j+O(1/j)`$, the resulting $`z`$-residue is

```math
\frac{V(z_j)}{Q'(z_j)}=(1+o(1))\frac{j(H_n-H_j)^3}{6E},
 \qquad z_j=-w_j^2.
```

For the compact change $`t=1/(1-z/n^2)`$, the transform is $`cV(z)/(AtQ(z))`$ since the original numerator and denominator degrees differ by one. Multiplication of the $`z`$-residue by $`dt/dz=t^2/n^2`$ gives $`c/[A(n^2-z_j)]`$ times the displayed ratio. Since $`z_j=O(J^2)=o(n^2)`$, this is exactly the asserted equivalent with constant $`128/(9\cdot6)=64/27`$. The uniform lower floor follows because $`H_n-H_j\to\infty`$ uniformly.

The earlier growing-endpoint result concerns interlacing of the final partner on a logarithmic far-side window. This argument estimates individual residues for one component at the intermediate poles on a longer window. The fixed-rank coefficient replay is supporting arithmetic evidence. The bounds and contour integral supply the asymptotic proof. [Earlier endpoint proof](https://github.com/Toolbloxindex/solved-problems/tree/v1.20.0/results/gessel-lin-zeng-four-deletions-endpoints)
