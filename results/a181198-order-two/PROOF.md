# The order-two recurrence and Pochhammer formula for OEIS A181198

Let $`a_n`$ count $`4\times n`$ matrices filled bijectively with $`1,\ldots,4n`$, with strict increases to the right, down, down-right and down-left. We prove the order-two recurrence in OEIS A181198 for $`n\ge1`$ and Conjecture 18 of Kauers and Koutschan, the Pochhammer formula for $`n\ge2`$. The finite rational-function calculations below can be replayed by running `python3 -I -S verify.py` beside `certificate.json`. [OEIS source](https://oeis.org/A181198) · [Kauers and Koutschan, §6.4](https://cs.uwaterloo.ca/journals/JIS/VOL26/Koutschan/kout4.pdf)

## Reduction of the source conjectures

The source recurrence is $`C_na_{n+2}+B_na_{n+1}+A_na_n=0`$ with

```math
\begin{aligned}
C_n&=3(n+1)(2n+3)(3n+4)(3n+5)(7n^2-1)(n+2)^3,\\
B_n&=-8(n+1)(2n+1)(4n+3)(4n+5)
      (364n^5+84n^4-1025n^3-534n^2+157n+54),\\
A_n&=-64(2n-1)^2(2n+1)(4n-1)(4n+1)(4n+3)(4n+5)(7n^2+14n+6).
\end{aligned}
```

Using $`(x)_j=x(x+1)\cdots(x+j-1)`$, the source closed form is

```math
\frac{(-64)^n(n-1)(-1/2)_{2n}(1/2)_n}{4(3n)!}
\left[-1+3\sum_{k=2}^{n-1}
\frac{(-4)^k(7k^2-1)\binom{3k}{2k}\binom{k+1/2}{k}}
{(k-1)k(k+1)^2(2k-1)^2(2k+1)^3}\right].
```

For $`n\ge2`$, put

```math
h_n=(-1)^{n+1}\frac{(n-1)(4n-2)!}{(n-1)!(3n)!},\quad
t_n=\frac{(-1)^n(7n^2-1)(3n)!}{(n-1)n(n+1)^2(2n-1)^2(2n+1)^2(n!)^3},
```


```math
q_n=\frac{(4n-1)(4n)(4n+1)(4n+2)}{(n-1)(3n+1)(3n+2)(3n+3)},\qquad f_n=3h_{n+1}t_n.
```

The identities $`(-1/2)_{2n}=-(4n-2)!/[2^{4n-1}(2n-1)!]`$, $`(1/2)_n=(2n)!/[4^n n!]`$, and $`\binom{k+1/2}{k}=(2k+1)!/[4^k(k!)^2]`$ turn the proposed formula into $`h_n(-1+3\sum_{k=2}^{n-1}t_k)`$. Since $`h_{n+1}/h_n=-q_n`$ and $`h_2=-1`$, this formula follows from $`a_2=1`$ and $`a_{n+1}+q_na_n=f_n`$ by dividing through by $`h_{n+1}`$ and summing. For $`n\ge2`$, writing $`E`$ for forward shift, the source polynomial operator factors as $`C_n(E-f_{n+1}/f_n)(E+q_n)`$. The checker verifies $`A_n=-C_nq_nf_{n+1}/f_n`$ and $`B_n=C_n(q_{n+1}-f_{n+1}/f_n)`$ after expressing $`f_{n+1}/f_n`$ as a rational function. At $`n=1`$ the coefficients in increasing shift order are $`(-4898880,2721600,272160)`$, which annihilate $`(1,1,8)`$.

## Group the published sum

For $`n=m+2`$, set $`S_m=(m+2)!(m+1)!(2m+3)(m!)^2`$ and $`U_m=S_ma_{m+2}`$. Let $`p_{m,s},q_{m,s}`$ be the coefficients of

```math
P_m(z)=(1+z)^m\int_0^1 t^m(1+zt)^m\,dt,\qquad
Q_m(z)=(1+z)^m\int_0^1 t^{m+1}(1+zt)^m\,dt .
```

Both are polynomials of degree $`2m`$. Write $`w_m(s)=(2m+2+s)!(2m+3-s)!/s`$. Then the second-row saturation count of Vera López et al. gives

```math
U_m=S_m\mathop{\mathrm{Cat}}\nolimits_{m+1}^2+\sum_{s=1}^{2m}
 w_m(s)\big((s+2m+2)p_{m,s}-(s+2m+4)q_{m,s}\big). \tag{1}
```

At width $`n\ge2`$, horizontal and down-left edges imply all the vertical comparisons, using the upper right neighbor internally and the lower left neighbor at the right edge. Horizontal and vertical edges imply down-right comparisons. Shifting successive rows right by one gives the parallelogramic digraph of Vera López et al. Their Corollary 3.6 and Theorem 3.8(3) give the Catalan square plus $`\sum_{0\le d<c\le m} F(n,n-1,c,d)F(n-d,n-c)`$, with $`F`$ the strict shifted hook product and zero parts omitted.

To see the cut directly, look just before cell $`(2,n)`$ is added in increasing label order. The first row is full and the second has length $`n-1`$. In the remaining rows the down-left comparisons force lengths $`c\le n-2`$ and $`d<c`$ if $`c>0`$, with $`d=0`$ if $`c=0`$. Each such row prefix is an order ideal with all predecessors of $`(2,n)`$. Shifted row coordinates identify its extensions with the tableaux counted by $`F(n,n-1,c,d)`$. After adding the cell, rotate the complement by $`180^\circ`$ and reverse its labels. This yields the two rows of lengths $`n-d,n-c`$, whose orders can be chosen independently of the prefix. At $`c=d=0`$ those rows are full. The lower right cell is then forced last, so removing it gives another copy of the strict shape $`(n,n-1)`$. Its hook product is $`\mathop{\mathrm{Cat}}\nolimits_{n-1}`$. For strict positive parts the product is

```math
F(\lambda)=\frac{(\sum_i\lambda_i)!}{\prod_i\lambda_i!}
 \prod_{i<j}\frac{\lambda_i-\lambda_j}{\lambda_i+\lambda_j}.
```

[Shifted hook-length formula](https://arxiv.org/abs/1506.07256)

Put $`s=c+d,\ x=n+c-1,\ y=n+d-1,\ u=x+y`$. After multiplying the two hook products for $`c>d`$, the factor $`2n-s`$ reduces $`(2n-s)!`$ to $`(2n-1-s)!`$. The factors $`n-c,n-1-c,n-d,n-1-d`$ cancel against $`(n-c)!(n-d)!`$. Thus the summand times $`S_m`$ is

```math
\frac{(2n-1+s)!(2n-1-s)!}{s}
 \binom mc\binom md\,\frac{(c-d)^2}{xy(x+1)(y+1)}.
```

The partial fraction identity

```math
\frac{(c-d)^2}{xy(x+1)(y+1)}
=\frac{u}{u+1}\Big(\frac1x+\frac1y\Big)
-\frac{u+2}{u+1}\Big(\frac1{x+1}+\frac1{y+1}\Big)
```

cancels the factor $`u+1`$ from $`(2n-1+s)!`$. Symmetrize the sum over the square, assign zero to its origin, and group by $`c+d=s`$. Symmetry cancels the factor two from $`1/x+1/y`$ and from $`1/(x+1)+1/(y+1)`$, giving (1). [Vera López et al., §3, 2017](https://doi.org/10.1016/j.laa.2017.05.027)

## Two finite differences

Use $`p_s=p_{m,s}`$. Substituting $`u=zt`$ in $`P_m`$ and differentiating gives

```math
(s+m+1)p_s+s p_{s-1}=\binom{2m+1}{s}.
```

Integrating the derivatives of $`[t(1+zt)]^{m+1}`$ and $`(1+2zt)[t(1+zt)]^{m+1}`$, respectively, gives

```math
P_m+2zQ_m=\frac{(1+z)^{2m+1}}{m+1},\qquad
2z(2m+3)P_{m+1}=(1+2z)(1+z)^{2m+2}-(m+1)(1+z)P_m.
```

For $`j=0,1,2`$, the second relation expresses $`p_{m+j,s}`$ as

```math
D_j(s)+\alpha_j\sum_{t=0}^{j}\binom jt p_{s+t},
 \quad \alpha_j=\prod_{h=1}^j\frac{-(m+h)}{2(2m+2h+1)},
```

where $`D_0=0`$ and

```math
D_j(s)=\frac{\binom{2m+2j}{s+1}+2\binom{2m+2j}{s}
 -(m+j)(D_{j-1}(s)+D_{j-1}(s+1))}{2(2m+2j+1)} .
```

Consequently the binomial-only part of the summand of (1) at width shift $`j`$ and original index $`s`$ is $`w_{m+j}(s)G_j(s)`$, with

```math
G_j(s)=(s+2m+2j+2)D_j(s)
 +\frac{s+2m+2j+4}{2}
  \left(D_j(s+1)-\frac{\binom{2m+2j+1}{s+1}}{m+j+1}\right). \tag{2}
```

Fix $`m\ge2`$ and use coefficients $`x_0,x_1,x_2`$ with $`x_2=1`$. For the $`p_s`$ terms in $`\sum_j x_jU_{m+j}`$, reindex by the index $`s`$ of $`p_s`$. For $`4\le s\le 2m`$, the coefficient divided by $`w_m(s)`$ is $`\sum_jx_jL_j(s)`$, where

```math
L_j(s)=\alpha_j\sum_{t=0}^{j}\binom jt\left[
 (s-t+2m+2j+2)\frac{w_{m+j}(s-t)}{w_m(s)}
 +\frac{s-t+2m+2j+3}{2}\frac{w_{m+j}(s-t-1)}{w_m(s)}
 \right].
```

The weight ratios here use the corresponding rational products of consecutive factors. Define

```math
\mathcal T r(s)=(s+m+1)(2m+4-s)r(s)+s(s+2m+3)r(s+1).
```

The calculation below supplies $`x_j`$ and $`r`$ with $`\mathcal T r=\sum_j x_jL_j`$. Using the coefficient recurrence for $`p_s`$ and the ratio of successive $`w_m`$, the corresponding weighted $`p_s`$ term equals

```math
w_m(s)(2m+4-s)r(s)\binom{2m+1}s + \Phi(s+1)-\Phi(s),
 \quad \Phi(s)=s\,w_m(s)(2m+4-s)r(s)p_{s-1}. \tag{3}
```

Set $`A=2m+2,\ M=(2m+1)!(2m+2)!,\ B(s)=\binom{A+s}s`$. The sum of the binomial term in (3) and the three terms (2) on $`4\le s\le2m`$ is $`MB(s)I(s)`$, where

```math
I(s)=\frac{(A+1-s)(A-s)}s\left[(2m+4-s)r(s)
   +\sum_j x_j\frac{w_{m+j}(s)}{w_m(s)}
                     \frac{G_j(s)}{\binom{2m+1}{s}}\right].
```

This follows by canceling factorials in $`w_m(s)\binom{2m+1}s`$. The second rational-function calculation supplies $`z`$ such that

```math
\frac{s+A+1}{s+1}z(s+1)-z(s)=I(s).
```

Thus the binomial sum contributes $`M[B(2m+1)z(2m+1)-B(4)z(4)]`$.

## Certificate and endpoint evaluations

The four entries in `certificate.json` encode $`x_0,x_1,r,z`$. Each is a pair of sparse integer polynomials, with entries $`[i,j,c]`$ giving the term $`cm^is^j`$. The checker verifies both interior identities by multiplying across denominators and comparing all polynomial coefficients. Each certificate denominator has nonnegative coefficients and a positive constant term after $`m\mapsto m+2,\ s\mapsto s+4`$. This proves that all four functions can be evaluated at the required indices, including $`s=2m+1`$ when $`m=2`$. The weights in the interior have $`s-t-1\ge1`$. For shifted binomials use

```math
\frac{\binom{2m+1+\delta}{s+e}}{\binom{2m+1}{s}}
=\frac{(A)_\delta}{(s+1)_e}
\begin{cases}
 1/(A-s)_{\delta-e},&\delta\ge e,\\
 (A-s+\delta-e)_{e-\delta},&\delta< e.
\end{cases}
```

Here $`4\le s\le2m`$, so $`A-s\ge2`$, and the second case includes any zero caused by the upper support.

The lower boundary comprises the three $`p`$ indices $`1,2,3`$ with the original index positive, the three original binomial indices $`1,2,3`$ at each shift, the three shifted Catalan squares, and the two lower fluxes $`-\Phi(4)-MB(4)z(4)`$. Their sum divided by $`M`$ is zero by the lower identity in the checker. The upper boundary consists of $`\Phi(2m+1)+MB(2m+1)z(2m+1)`$ and the remaining terms at original indices $`k=2m+1,\ldots,2m+2j`$ for each shift $`j`$. The base $`p_m`$ terms vanish there since $`P_m`$ has degree $`2m`$. For these terms the checker evaluates (2) using the complementary lower entries of the unshifted binomial coefficients, including zeros beyond the support. It independently checks the result from the top coefficients of $`P_{m+j}`$ and $`Q_{m+j}`$. Writing $`b=m+j`$ and $`d=2b-k`$, the value of $`G_j(k)`$ is

```math
\sum_{i=0}^d\frac{(2i-d)\binom bi\binom b{d-i}}{(2b-i+1)(2b-i+2)}.
```

The binomial factors come from taking $`i`$ and $`d-i`$ degrees below the top of the two factors of $`P_b,Q_b`$. The two coefficient denominators come from integrating the powers $`t^{2b-i}`$ and $`t^{2b-i+1}`$. Their weighted difference gives the numerator $`2i-d`$, which also shows that the last term $`k=2b`$ vanishes.

Write $`\lambda_m=q_{m+2}S_{m+1}/S_m`$ and $`V_m=S_{m+1}f_{m+2}`$. The checker verifies $`x_0=(x_1-\lambda_{m+1})\lambda_m`$ and evaluates the upper boundary as $`V_{m+1}+(x_1-\lambda_{m+1})V_m`$. For this evaluation divide the upper boundary and its proposed value by $`MB(2m+1)=(4m+3)!`$. The replay performs this calculation separately from the lower boundary. For $`V_{m+j}`$ it uses

```math
\frac{V_{m+j}}{(4m+3)!}=
 \frac{3(7n^2-1)(4n+2)!/(4m+3)!}
 {(n-1)n^2(n+1)(2n-1)^2(2n+1)(3n+1)(3n+2)(3n+3)},
 \qquad n=m+2+j .
```

This follows directly from the factorial definition of $`f_n`$.

Adding the boundaries gives the monic recurrence

```math
\sum_{j=0}^2 x_jU_{m+j}=V_{m+1}+(x_1-\lambda_{m+1})V_m,\qquad m\ge2. \tag{4}
```

A sequence satisfying $`U_{m+1}+\lambda_mU_m=V_m`$ also satisfies (4) by substitution. The source counts at widths $`1,2,3,4,5`$ are $`1,1,8,169,6392`$, obtained from (1) and the width-one chain. The checker also enumerates these fillings by adding one cell at a time whenever its predecessors in the four directions have already been filled. The first-order equation holds by direct substitution at widths $`2,3,4`$, so its solution agrees with the source counts at both starting widths $`4,5`$ for (4). Induction gives agreement at every width. The reduction in the first section proves both conjectured source formulas.
