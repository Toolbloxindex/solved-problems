# Strict interlacing and a fixed constant do not suffice for four-deletion propagation

## Theorem

For the reduced Jacobi–Stirling descent polynomials $`A_{n,i}`$, sum over all $`i`$-element barred deletion sets with equal weights. Define $`D_L f=(1+Lx)f+x(1-x)f'`$. Put $`M=3n-3`$, $`P=A_{n-1,0}`$, $`q=D_MP`$, $`p_3=D_M A_{n,3}`$, and $`P_n=D_{M+1}q=A_{n,0}`$. For every sufficiently large integer $`n`$, there is a rational polynomial $`F`$ of degree $`2n-5`$, with strictly positive coefficients, for which

```math
F(0)=A_{n,4}(0)=\binom n4,\qquad F(1)=A_{n,4}(1),\qquad D_{M-1}F\prec P,
```

and $`D_{M+2}(p_3+D_MD_{M-1}F)`$ fails to strictly interlace $`P_n`$. Here $`\prec`$ is strict degree-one-lower interlacing. The failure occurs at the second most negative zero of $`P_n`$, with normalized score of limit superior at most $`23/27`$.

Ma–Wang Remark 1 asks for the successor comparison with the literal input $`F=A_{n,4}`$, using $`k=n+2`$. The theorem concerns rational alternatives. The literal comparison and the variant requiring a real-rooted alternate input remain open. [Ma–Wang Remark 1](https://arxiv.org/html/2610.03111v1#S4) · [Gessel–Lin–Zeng Conjecture 15](https://arxiv.org/html/1201.0622v2#S5)

## Source normalization and old constraints

Put $`r=n-1`$, $`d=2n-3=\deg P`$, $`B=D_{M-1}A_{n,4}`$, $`p_4=D_MB`$, $`A_4=B(1)/P(1)`$, and $`A=(p_3(1)+p_4(1))/q(1)`$. For an old root $`\alpha=-a`$ define $`B_\alpha(x)=A_4(1+a)P(x)/(x+a)`$. These polynomials all take value $`B(1)`$ at one. Positive probability weights on the old roots give strict old interlacing by the signs of $`B_\alpha/P'`$ at those roots and the degree bound.

The functional $`L(g)=\sum_k w_k g_k`$, $`w_k=(-1)^kk!(M-1-k)!/M!`$, vanishes on the image of $`D_{M-1}`$ by the identity $`w_{k+1}(M-1-k)=-(k+1)w_k`$. On degree at most $`d-1`$ its kernel is exactly the image of degree at most $`d-2`$, because the operator is injective by the coefficient at the least nonzero index and the kernel has codimension one. Equivalently $`L(g)=\int_0^\infty g(-t)/(1+t)^{M+1}\,dt`$. Thus old atom traces, up to a common positive factor, are $`T_n(a)=L(B_\alpha)/A_4`$. Since $`P(0)=1`$, the constant constraint is $`\mathbb E(1/a)=\binom n4/A_4-1`$.

Write $`H_m=\sum_{j=1}^m1/j`$ with $`H_0=0`$, and use $`h_m,e_m`$ for complete homogeneous and elementary symmetric polynomials. The diagonal series is $`x A_{m,i}(x)/(1-x)^{3m-i+1}`$ with coefficients $`[u^i]h_m(j(j+u):1\le j\le l)`$ at index $`l`$. The leading coefficient in $`l`$ is $`3^{-(m-i)}2^{-i}/((m-i)!i!)`$ by the size-one power sums. Evaluation at one and $`D_Lg(1)=(L+1)g(1)`$ give

```math
A_4=\frac{9(n-1)(n-2)(n-3)}{128},\quad
 A=\frac{3(n-1)(n-2)(3n-1)}{128},\quad
 \beta=\frac{p_3(1)}{Aq(1)}=\frac{8}{3n-1}.
```

The constant constraint is therefore $`\mathbb E(1/a)=(16n-27)/27`$. The constants $`P(0)=1`$ and $`A_{n,4}(0)=\binom n4`$ follow by taking $`l=1`$ in the diagonal count. [Diagonal series](https://arxiv.org/html/1201.0622v2#S3)

## Mellin moments of the literal trace density

Put $`f(m)=\mathop{\mathrm{JS}}\nolimits(m+n-1,m;0)`$ as a polynomial in $`m`$, $`D=t\,d/dt`$, and $`F(t)=tP_{n-1}(-t)/(1+t)^{3n-2}`$. The diagonal generating function gives $`F=f(D)(t/(1+t))`$ by equality of their Taylor series at zero. As $`f(0)=0`$ and $`\deg P_{n-1}=2n-3`$, $`F(t)=O(t)`$ at zero and $`O(t^{-n})`$ at infinity. For $`-1<\Re s<0`$, integration by parts gives

```math
\int_0^\infty t^{s-1}F(t)\,dt
   =-\frac{\pi f(-s)}{\sin(\pi s)}.
```

All boundary terms vanish on this strip, including the undifferentiated $`t/(1+t)`$. Analytic continuation extends the equality to $`-1<\Re s<n`$ with removable poles at the integers. Taking a limit at $`s=h`$ gives the exact moments

```math
\int_0^\infty \frac{t^hP_{n-1}(-t)}{(1+t)^{3n-2}}\,dt
 =(-1)^h f'(-h),\qquad h=0,\ldots,n-1.
```

The integer zeros required for removability also follow directly from backward elementary symmetry, with the zero at $`h=0`$ following from $`f(0)=0`$. These moments are the coefficients for expanding the trace integral away from its pole.

The first two Mellin moments cancel exactly. Write $`r=n-1`$, and let $`S_{2k}(m)=\sum_{a=1}^m a^{2k}`$, interpreted as a polynomial. The finite-square product gives

```math
f(m)=[z^r]\exp\!\left(\sum_{k\ge1}S_{2k}(m)z^k/k\right).
```

Both $`S_{2k}(0)`$ and $`S_{2k}(-1)`$ are zero. Differentiation in $`m`$ and the Bernoulli polynomial identity $`S'_{2k}(m)=B_{2k}(m+1)`$ therefore give $`f'(0)=f'(-1)=B_{2r}/r`$, since $`B_{2r}(1)=B_{2r}(0)`$. Thus if $`I_h`$ denotes the displayed Mellin moment, then $`I_0+I_1=0`$. At an old pole $`\alpha=-a`$, the trace integral has the factor $`(1+a)/(a-t)`$; the exact identity

```math
\frac{1+a}{a-t}=1+\frac{1+t}{a}+\frac{t(1+t)}{a(a-t)}
```

eliminates its first correction after integration. The last term still has the moving denominator $`a-t`$. The old polynomial vanishes at $`t=a`$, so its apparent pole is removable.

## The far trace has the Bernoulli sign

For $`1\le h\le r=n-1`$, the moment has the exact refinement

```math
I_h=(-1)^h\sum_{j=0}^{h-1}(-1)^j e_j(1^2,\ldots,(h-1)^2)\frac{B_{2r-2j}}{r-j}.
```

To derive it, differentiate the finite-square exponential at $`m=-h`$. Its value as a formal series there is $`Q_h(z)=\prod_{a=1}^{h-1}(1-a^2z)`$. The differentiated logarithm is $`\sum_{k\ge1}B_{2k}(1-h)z^k/k`$. Replacing each Bernoulli polynomial value by $`B_{2k}+2k\sum_{a<h}a^{2k-1}`$ adds $`2Q_h(z)\sum_{a<h}az/(1-a^2z)`$ to the differentiated series. This is polynomial of degree at most $`h-1`$, so contributes zero to $`[z^r]`$. For example $`I_2=B_{2r}/r-B_{2r-2}/(r-1)`$.

For $`h<K=\lfloor r/2\rfloor`$, the Bernoulli factorial formula gives

```math
\frac{|I_h|}{|I_0|}\le 4\prod_{a<h}(1+(2\pi)^2a^2/r^2)\le4\cdot 11^h.
```

Indeed $`j<r/2`$ and the factorial ratio is at most $`r^{-2j}`$, while the zeta and $`r/(r-j)`$ ratios are each at most two. Also $`P(1)=(3r)!/(3^r r!)`$, by extracting the leading coefficient of the diagonal polynomial from the square power sums. Consequently $`P(1)/|I_0|\le r\,128^r`$, using $`\binom{3r}{r}\le 8^r`$.

At an old pole $`-a`$, define $`T_n(a)=\int_0^\infty (1+a)P(-t)/[(a-t)(1+t)^{3n-2}]\,dt`$, the trace with the common positive normalization removed. Expand $`(a-t)^{-1}`$ through $`K`$ terms. The remainder in $`T_n(a)`$ is bounded by $`4 P(1)a^{-K}`$ for $`a\ge1`$. In fact $`P(x)=(x+a)V(x)`$ where $`V`$ has positive coefficients. Thus $`|P(-t)/(a-t)|=|V(-t)|\le V(t)\le P(t)/a`$, including the removable point. The integral of $`t^K P(t)/(1+t)^{3n-2}`$ is at most $`2P(1)`$, by $`P(t)\le P(1)`$ on $`0<t\le1`$ and $`P(t)\le P(1)t^{2n-3}`$ above one. This directly controls the part of the expansion with a moving denominator.

For any fixed $`c>0`$, dividing by $`I_0`$ makes that remainder negligible uniformly over old poles $`a\ge c r^2`$. The sum from $`h=2`$ onward is $`O(a^{-2})`$ by the geometric majorant, and $`I_1=-I_0`$ cancels the $`a^{-1}`$ term. Hence

```math
T_n(a)/I_0=1+O_c(a^{-2})\qquad(a\ge c r^2).
```

The same bound gives a uniform fixed cutoff in $`a`$. Choose an absolute $`a_1>22`$ with $`\sqrt{a_1}>256`$. Then $`r128^ra^{-K}=O(a^{-2})`$ uniformly for $`a\ge a_1`$, since $`r128^r a_1^{-(K-2)}`$ is bounded for sufficiently large $`r`$. Increasing $`a_1`$ once more makes the $`O(a^{-2})`$ error less than $`1/2`$. Thus any old pole with trace opposite to the farthest trace must have $`a<a_1`$ for sufficiently large rank, or compact coordinate at most $`a_1/(1+a_1)<1`$.

## Uniform small-pole bound and preservation of the constant

Write $`J_\ell=\sum_{k\ge0}w_kP_{k+\ell+1}`$, with the old beta weights $`w_k=(-1)^kk!(M-1-k)!/M!`$. Synthetic division gives the exact polynomial identity $`T_n(a)/(1+a)=\sum_{\ell\ge0}(-a)^\ell J_\ell`$ at a root $`-a`$. For $`h=\ell+1`$ the Mellin finite part gives

```math
J_{h-1}=f'(h)+\sum_{k=0}^{h-1}P_k\binom{M+h-1-k}{h-1-k}
          (H_{h-1-k}-H_{M+h-1-k}).
```

Indeed subtract the Taylor polynomial of $`P(-t)`$ through degree $`h-1`$ inside the integral with weight $`t^{-h}/(1+t)^{M+1}`$, and multiply by $`(-1)^h`$. The original Mellin integral continued to $`s=-h`$ has finite part $`(-1)^h f'(h)`$. The $`k`$-th subtracted beta term has finite part $`(-1)^{h-1-k}\binom{M+h-1-k}{h-1-k}(H_{h-1-k}-H_{M+h-1-k})`$ before the coefficient $`(-1)^kP_k`$. This gives the finite-part formula.

## The trace sign at small poles

Differentiating the finite-square product at the positive integer $`h`$ gives

```math
f'(h)=[z^r]\prod_{a=1}^h(1-a^2z)^{-1}
   \left(\sum_{k\ge1}B_{2k}z^k/k+2\sum_{a=1}^h az/(1-a^2z)\right).
```

Here $`B_{2k}(h+1)-B_{2k}=2k\sum_{a=1}^h a^{2k-1}`$ by the Bernoulli difference identity. Take $`K=\lfloor r/128\rfloor`$. For $`1\le h\le K`$, the finite-part beta correction is bounded in absolute value by $`\mathop{\mathrm{poly}}\nolimits(r)32^r h^{2r}`$: use $`P_k\le 2^{r+h}h^{2r}`$, the binomial bound $`2^{M+h}`$, and at most $`h`$ harmonic differences of size at most $`M+h`$. The non-Bernoulli part of $`f'(h)`$ has coefficient at most $`2^{r+h+1}h^{2r}`$, by bounding the $`h+1`$ geometric factors in each summand using the largest square $`h^2`$ and then summing the prefactors $`2a`$. Both bounds divided by $`|I_0|`$ tend uniformly to zero, since $`32(9/128)^2<1`$ and $`|I_0|\ge 2(r/(\pi e))^{2r}/r`$.

For the Bernoulli part, use that the product of the largest $`2j`$ factors of $`(2r)!`$ is at least $`(2r/e)^{2j}`$, by the geometric mean of the full factorial, and put $`z_0=(\pi e/r)^2`$. The $`j\le r/2`$ contribution is at most $`4(1-z_0h^2)^{-h}`$. For $`j>r/2`$, inserting $`2^j`$ in the homogeneous sum and $`2^{-r/2}`$ outside gives at most $`2r\,2^{-r/2}(1-2z_0h^2)^{-h}`$. Thus $`|J_{h-1}/I_0|\le 8\cdot2^h`$ for sufficiently large $`r`$ throughout this range. For each fixed $`h`$, the same estimates with the $`j=0`$ term removed give $`J_{h-1}/I_0\to1`$. In the small-$`j`$ part this follows from $`(1-z_0h^2)^{-h}-1\to0`$, and the large-$`j`$ part vanishes.

Set $`a_0=2^{-1024}`$. The unretained polynomial tail has uniform relative bound $`O(r128^r a_0^K)=o(1)`$. In the retained range $`8\cdot2^{\ell+1}a_0^\ell`$ is summable, and each fixed coefficient ratio tends to one. Truncating first at any fixed index and then increasing it gives uniform convergence of $`T_n(a)/(I_0(1+a))`$ to $`\sum_{\ell\ge0}(-a)^\ell=1/(1+a)`$ for $`0\le a\le a_0`$.

## The trace average supplies a bulk opposite atom

Let $`d=2n-3`$ and let $`-a_i`$ range over the simple negative roots of the literal $`P=P_{n-1}`$. With the normalization $`T_n(a_i)`$ above, the following exact identity supplies the missing bound:

```math
\frac1d\sum_i T_n(a_i)=\frac{P(0)-(M-d)I_0}{d}
                     =\frac{1-nI_0}{2n-3}.
```

Indeed the polynomial identity

```math
\sum_i (1+a_i)\frac{P(x)}{x+a_i}=(1-x)P'(x)+dP(x)
```

follows by summing the logarithmic derivative and using the cancellation of its constant at infinity. Apply the trace integral to both sides. Integration by parts in $`\int_0^\infty P'(-t)/(1+t)^M\,dt`$ gives $`P(0)-M I_0`$. The boundary term at infinity vanishes since $`d<M`$. Adding $`dI_0`$ gives the average. The literal $`P(0)=1`$ follows also from the single-variable diagonal value $`f(1)=1`$.

## The alternate preimage has positive coefficients

There is a positivity constraint that follows automatically from the old interlacing and image hypotheses. Let $`g=D_L f`$ have degree $`m\le L`$, where $`\deg f=m-1`$, and suppose $`g`$ has positive leading coefficient and simple negative roots. Then every coefficient of $`f`$ is strictly positive if $`m<L`$.

Put $`w_j=(-1)^jj!(L-j)!/(L+1)!`$. The coefficient identity for $`D_L`$ telescopes to

```math
(k+1)w_kf_k=\sum_{j=0}^k w_j g_j,\qquad
 \sum_{j=0}^m w_jg_j=0.
```

Indeed $`g_j=(j+1)f_j+(L+1-j)f_{j-1}`$ and $`w_j(L+1-j)=-j w_{j-1}`$. By Newton's inequalities, $`g_j/\binom mj`$ is positive and log-concave. Since $`\binom mj/\binom Lj`$ is strictly log-concave when $`m<L`$, the sequence $`a_j=|w_j|g_j`$ has strictly decreasing adjacent ratios. Choose its first mode. Up to that index the alternating prefix has strict sign $`(-1)^k`$, by grouping adjacent terms from the right in the strictly increasing part. Beyond that index the complementary alternating tail has strict sign $`(-1)^{k+1}`$, by grouping from the left in the decreasing part. The zero full sum changes this to sign $`(-1)^k`$ for the prefix. These statements include the possible two-term plateau, with the split at its first index. Dividing the prefix by $`(k+1)w_k`$ proves the claim for every $`k\le m-1`$.

## The three-atom choice

Divide traces by $`I_0=B_{2r}/r`$. Their average tends to $`-1/2`$ since $`|I_0|\to\infty`$. Choose an atom with normalized trace at most the average. The two fixed cutoffs place its magnitude $`a_o`$ in a fixed compact interval inside $`(0,\infty)`$ for sufficiently large $`n`$. The farthest and nearest magnitudes $`a_f,a_*`$ have normalized traces tending to one. For the farthest this uses $`a_f\sim n^2`$, proved below. For the nearest, $`\sum_i1/a_i=P'(0)`$ gives $`a_*\le d/P'(0)=O(n4^{-n})`$ by the two-variable diagonal count $`P'(0)=(4^n-1)/3-(3n-2)`$.

Write $`R,S,V`$ for the normalized farthest, opposite and nearest traces, and $`u_i=1/a_i`$. With nearest mass $`\epsilon`$, the opposite mass required for trace zero is $`[R+\epsilon(V-R)]/(R-S)`$ and the farthest mass is the balance. At $`\epsilon=0`$ the inverse-magnitude moment stays bounded. Its derivative in $`\epsilon`$ is

```math
u_*-u_f+(u_o-u_f)(V-R)/(R-S)=u_*+o(1).
```

The desired moment is $`(16n-27)/27`$, so $`\epsilon>0`$ exists and is $`O(n a_*)=o(1)`$. The opposite mass is positive because its numerator tends to one. The farthest mass has limit inferior at least $`1/3`$ since $`R\to1`$ and $`\limsup S\le-1/2`$. The moment slope is nonzero, so mass, trace and moment are independent on these three columns. Assign arbitrarily small positive masses to the other poles and solve the same equations for the three original masses. For each rank a sufficiently small choice preserves positivity of those masses, and changes any finite linear score by as little as desired. The resulting old partner belongs to the insertion image and strictly interlaces $`P`$. The positivity lemma above applies with $`m=2n-4<L=3n-4`$.

## Endpoint inputs

For a polynomial $`W`$ use $`W^*(y)=y^{\deg W}W(1/y)`$ and normalize $`W^*(z/n^2)`$ by its constant coefficient. For $`P,q`$, the normalized reciprocals converge locally uniformly to $`\Phi(z)=\prod_{j\ge1}(1+z/j^2)`$. The normalized reciprocal of $`p_3`$ stays locally uniformly bounded. We give the coefficient details to specify the estimates.

The diagonal generating function and the binomial reflection and backward elementary identity give the coefficient of $`y^m`$ in $`P^*(y)/(1-y)^{3n-2}`$ as

```math
((n+m-1)!)^2 e_m(h^{-2}:h\le n+m-1).
```

For $`q^*(y)/(1-y)^{3n-1}`$ multiply that expression by $`n+m`$. For $`p_3^*(y)/(1-y)^{3n-1}`$ the coefficient is

```math
(n+1+m)((n+m)!)^2
   \sum_{\substack{J\subseteq[1,n+m]\\ |J|=m}}
   \prod_{h\in J}h^{-2}\ e_3(h^{-1}:h\le n+m,\ h\notin J).
```

These are the backward square-product formulas with the first nonzero negative index $`n`$ for $`P,q`$ and $`n+1`$ for $`p_3`$. The extra linear factors come from multiplying the diagonal sequence index by one power before reflecting. [Backward identity and binomial reflection](https://github.com/Toolbloxindex/solved-problems/tree/v1.20.0/results/gessel-lin-zeng-four-deletions-endpoints)

After normalizing and rescaling by $`n^{2m}`$, the factorial factors are bounded by $`C^m`$ up to each polynomial degree, and tend to one at fixed $`m`$. The sum of $`m`$-set weights is at most $`\zeta(2)^m/m!`$. The normalized third marker factor is bounded because its numerator is at most $`H_{3n}^3/6`$ and its denominator $`e_3(h^{-1}:h\le n)`$ has order $`H_n^3`$. Multiply the raw series by the corresponding power of $`1-z/n^2`$ and truncate at the degree. Its factor has bounded absolute coefficient norm on a fixed disk and tends in that norm to one. The factorial majorant then proves the two convergences and the bounded third reciprocal. Comparing constant coefficients also gives $`\mathop{\mathrm{lc}}\nolimits(p_3)/\mathop{\mathrm{lc}}\nolimits(q)=n(n+1)e_3(h^{-1}:h\le n)=O(n^2H_n^3)`$.

If $`W`$ has degree $`e<L`$ and normalized reciprocal $`U`$, then $`D_LW`$ has normalized reciprocal

```math
\left(1+\frac{(e+1)z}{(L-e)n^2}\right)U(z)
    +\frac{z}{L-e}(1-z/n^2)U'(z).
```

This follows by differentiating the reciprocal substitution. The numerator $`P_n=D_{M+1}q`$ therefore also has reciprocal limit $`\Phi`$. By Rouché's theorem on fixed circles between consecutive zeros of $`\Phi`$ and around its simple zeros, the most negative old root satisfies $`a_f\sim n^2`$, and the second most negative final pivot $`x_n`$ satisfies $`z_n=n^2/x_n\to-4`$. There are no missing earlier roots, by the count on the larger circles and the negative real roots of the literal denominators established by the insertion interlacing in Ma–Wang's Lemmas 2–3. If $`Q_n`$ is the normalized reciprocal of $`q`$, the exact pivot equation gives $`n Q_n(z_n)\to4\Phi'(-4)\ne0`$. Since the normalized reciprocal of $`P`$ at $`z_n`$ tends to zero and $`\mathop{\mathrm{lc}}\nolimits(q)/\mathop{\mathrm{lc}}\nolimits(P)=n`$, it follows that $`P(x_n)/q(x_n)=o(n^{-2})`$. Finally $`D_{M+2}p_3`$ has bounded normalized reciprocal and leading ratio to $`q`$ of order $`O(n^3H_n^3)`$. Since $`A\asymp n^3`$ and $`-x_n\asymp n^2`$, its contribution divided by $`A(-x_n)q(x_n)`$ is $`O(H_n^3/n)=o(1)`$.

## The failed successor sign

For one old atom $`\alpha`$, write $`B_\alpha=P F_\alpha`$ with $`F_\alpha=A_4(1-\alpha)/(x-\alpha)`$. At $`x=x_n`$ put $`K=x(1-x)`$. The product rule gives

```math
\frac{D_{M+2}D_M(PF_\alpha)}q
 =xF_\alpha+2KF_\alpha'+\frac Pq K(F_\alpha'+KF_\alpha'').
```

The first insertion is $`qF_\alpha+KPF_\alpha'`$. At the pivot $`D_{M+2}q=xq`$, and $`2x+K'=1`$ in the second insertion. Dividing by $`-xA_4`$ gives the normalized old score excess

```math
-\frac{1-\alpha}{x-\alpha}
 +\frac{2(1-x)(1-\alpha)}{(x-\alpha)^2}
 +\frac Pq(1-x)(1-\alpha)
       \left(\frac1{(x-\alpha)^2}-\frac{2K}{(x-\alpha)^3}\right).
```

For the farthest atom its first two terms tend to $`-4/3`$ and $`8/9`$; the third is $`o(1)`$ since $`P/q=o(n^{-2})`$. The excess therefore tends to $`-4/9`$. For bounded $`\alpha`$ the excess tends uniformly to zero. The old mass share in the full score is $`A_4/A=1-\beta`$, and the fresh excess tends to zero by the preceding estimate. Thus the constructed sequence has full score with limit superior at most $`1-(4/9)(1/3)=23/27`$. The score is defined as one plus the successor numerator divided by $`A(-x)q(x)`$. At the literal pivot $`q(x)/P_n'(x)>0`$ by the common insertion interlacing. A negative excess forces the wrong sign for strict interlacing with $`P_n`$.

Choose the strict perturbations so they change the normalized score by $`o(1)`$. The preimage has the literal constant and value at one by the constraints and $`D_{M-1}F(1)=MF(1)`$. These two equations define a rational affine space. Rational points are dense in it. The required positive coefficients, old pole signs and failed final pivot sign are open conditions at each rank. Taking a sufficiently close rational point at each rank preserves them as well as the score limit superior. This completes the proof.

## Prior work

Corollary 2 of Ma–Wang covers three-deletion mixtures. The earlier alternate-partner argument in this research series preserved old interlacing and mass. The present theorem retains the exact one-insertion image, positivity of the preimage coefficients and the literal constant. The independent Davis and Jadav lines concern different mixture and stability conditions. Their scopes and the source comparison should be kept distinct. [Ma–Wang](https://arxiv.org/html/2610.03111v1#S4) · [Davis research branch](https://github.com/1337isnot1337/solved-conjectures/tree/8e0b588b62a014c591e43b35b138730c0c1645f5/research/gessel-lin-zeng-descent-roots) · [Jadav archive](https://github.com/Atharvsinh-codez/conjectures/blob/7d853af2fb4e7baca967092ac19322805e051d64/gessel-lin-zeng/SOURCES_AND_STATE.md)
