# Eventual strict interlacing for four Jacobi–Stirling deletions

## Statement and reduction

Use the reduced polynomials $`A_{k,i}`$ of Ma–Wang. For every set of $`i`$ distinct barred labels deleted from the order-$`k`$ alphabet, enumerate the admissible Jacobi–Stirling words by descents between successive letters, and sum the polynomials with coefficient one on every deletion set. Here admissible means that all letters between the two unbarred occurrences of $`j`$ exceed $`j`$ in the order $`\bar1<1<\bar2<2<\cdots<\bar k<k`$. Define $`D_L f=(1+Lx)f+x(1-x)f'`$.

**Theorem.** There is an integer $`K\ge5`$ such that, for every $`k\ge K`$, $`D_{3k-7}A_{k-1,4}`$ has one simple negative zero in each consecutive gap of $`A_{k-2,0}`$. Consequently the reduced $`A_{k,4}`$ has only simple negative zeros for $`k\ge K`$. This is the eventual four-deletion case of Conjecture 15. The original numerator adds a simple zero at the origin. [Ma–Wang, Corollary 2 and Remark 1](https://arxiv.org/html/2610.03111v1#S4) · [Gessel–Lin–Zeng, Conjecture 15](https://arxiv.org/html/1201.0622v2#S5)

Put $`n=k-2`$, $`M=3n-3`$, and write

```math
\begin{aligned}
 q&=D_M A_{n-1,0},& P&=D_{M+1}q=A_{n,0},\\
 p_3&=D_M A_{n,3},&p_4&=D_MD_{M-1}A_{n,4},\\
 p&=p_3+p_4=A_{n+1,4},&B&=D_{M+2}p.
 \end{aligned}
```

The identities hold for $`n\ge4`$ by the undeleted insertion recurrence and Remark 1. The degrees are $`2n-1`$ for $`P`$, $`2n-2`$ for $`q,B`$, and $`2n-3`$ for $`p,p_3,p_4`$. The leading coefficients are positive. The undeleted interlacing $`q\prec P`$ follows from successive insertions. For a degree-$`d`$ polynomial $`W`$, its compact form is $`Q(t)=(1-t)^dW(t/(t-1))`$. The chain rule sends insertion $`D_L`$ to $`T_\kappa Q=(1-\kappa t)Q+t(1-t)Q'`$, with $`\kappa=L+1-d`$. In the undeleted chain the first step at order $`r`$ inserts the unbarred pair using $`L=3r-3`$, and the second inserts the barred letter using $`L=3r-2`$. Starting from $`Q_0=1`$ (with the identity at $`L=0`$ skipped) gives $`\kappa=\lfloor(d+1)/2\rfloor+2`$. The ratio $`T_\kappa Q/Q`$ decreases strictly between successive poles, with one zero in each gap including the two outer gaps bounded by $`0,1`$. Indeed the partial fractions have positive residues $`s(1-s)`$, its derivative is $`-d-\kappa-\sum_s s(1-s)/(t-s)^2`$, and the endpoint values are $`1,1-\kappa`$. This proves strict insertion interlacing and simplicity from $`Q_0=1`$.

For each original root $`a`$ of $`q`$, put $`s=-a/(1-a)`$ and

```math
A=\frac{p(1)}{q(1)},\qquad
 \nu(s)=\frac{p(a)}{A(1-a)q'(a)},\qquad
 S_n(t)=\sum_s\nu(s)\frac{(1-s)^2}{(t-s)^2}.
```

The coefficient of $`x^{-1}`$ in $`p/[(1-x)q]`$ vanishes, so $`\sum_s\nu(s)=1`$. Differentiating its partial fractions gives $`S_n(t)-1=G[p](x)/(Aq(x)^2)`$ for $`G[p]=(1-x)(pq'-p'q)-pq`$. The product rule gives $`qB-pP=-xG[p]`$. Hence at a zero $`x=\alpha`$ of $`P`$,

```math
\frac{B(\alpha)}{(-\alpha)P'(\alpha)}
 = A\frac{q(\alpha)}{P'(\alpha)}(S_n(t)-1).
```

Strict undeleted interlacing and the positive leading coefficients make $`q(\alpha)/P'(\alpha)>0`$. This calculation permits signed $`\nu`$.

## Far endpoint

Write $`\nu_i`$ for the same construction using $`p_i`$ and its own normalization. To compute the source values at $`1`$, put $`f_{r,i}(m)=[a^i]h_r(j(j+a):1\le j\le m)`$. In the power-sum expression for $`h_r`$, a product with $`b`$ power-sum factors has $`m`$-degree at most $`2r+b-i`$ after extraction. Only the term with $`b=r`$ attains $`3r-i`$. Its leading coefficient is $`3^{-(r-i)}2^{-i}/[(r-i)!\,i!]`$, from the degree-three unmarked and degree-two marked power sums. Thus $`A_{r,i}(1)=(3r-i)!/[3^{r-i}2^i(r-i)!\,i!]`$ by the diagonal generating function. Since $`D_L W(1)=(L+1)W(1)`$, this gives

```math
A=\frac{3(n-1)(n-2)(3n-1)}{128},\qquad
 \nu=(1-\beta)\nu_4+\beta\nu_3,\quad\beta=\frac8{3n-1}.
```

The third profile is positive by Corollary 2 and a common insertion, whose kernel is the positive relative-shift-one array derived in the compact argument below. The fixed-collar theorem gives $`\nu_4(s)>5/(4n^2)`$ for every pole in $`1-s\le\delta`$ at all sufficiently large ranks, with a fixed $`\delta>0`$. The unconditional signed transport gives $`\|\nu_4\|_{\rm TV}\le2`$, so the negative part of the aggregate has bounded mass and is supported in $`1-s\ge\delta`$. These two inputs concern the same rank as $`P`$. [Reviewed fixed-collar theorem](FIXED-COLLAR.md)

Let $`G(z)=\sum_s\nu(s)/(z-s)`$. Substituting $`x=z/(z-1)`$ into the partial fractions used above gives $`-p(x)/(Aq(x))=\sum_s (1-s)\nu(s)/(z-s)-1=(1-z)G(z)`$. The reflected positive series, detailed below, give for every sequence $`n\to\infty,\ u\to0`$

```math
G(1+u)\sim\frac{16}{27}\left(\log\frac{n}{1+n\sqrt{u/(1+u)}}\right)^4,
 \qquad G(1+u/2)\sim G(1+u).
```

The score estimate uses only these two widths. With $`x=(1-s)/u`$ the exact identity is

```math
\frac{2x-1}{(x-1)^2}-\left(\frac8{x+1}-\frac6{x+1/2}\right)
 =\frac{16x^2-13x+3}{2(x-1)^2(x+1)(x+1/2)} .
```

The numerator is positive, with discriminant $`-23`$. On the negative support the right side is $`O_\delta(u^2)`$. Integrating against the signed measure and using its mass one therefore yields

```math
S_n(1-u)-1\ge u\bigl(8G(1+u)-6G(1+u/2)\bigr)-O_\delta(u^2)
 =(2-o(1))uG(1+u)>0.
```

It applies at every moving far sequence of final pivots, since the intermediate and final poles are disjoint.

### Reflected series and concentration

Put $`y=u/(1+u)`$, $`N=n-1+m`$, and write $`W^*(y)=y^{\deg W}W(1/y)`$. For the reflection, the complete homogeneous recurrence is

```math
h_r(m)-h_r(m-1)=m(m+a)h_{r-1}(m)
```

for the labels $`j(j+a)`$ and polynomial continuation in $`m`$. The initial values are $`h_0=1`$ and $`h_r(0)=0`$ for $`r>0`$. Backward summation gives $`h_r(-J)=(-1)^re_r(j(j-a):1\le j<J)`$, by assigning the largest entry in each elementary symmetric term. Consequently $`f_{r,i}(-J)=(-1)^{r+i}[a^i]e_r(j(j+a):1\le j<J)`$.

If $`xW(x)/(1-x)^D=\sum_{m\ge0}f(m)x^m`$, with $`\deg W\le D-2`$, expanding each monomial and reflecting its binomial coefficient gives

```math
\sum_{J\ge1}(-1)^{D-1} f(-J)y^J
 = \frac{y^{D-1-\deg W}W^*(y)}{(1-y)^D}.
```

Indeed the coefficient of $`W`$ at degree $`l`$ contributes $`\binom{m+D-2-l}{D-1}`$, whose signed value at $`-J`$ is $`\binom{J+l}{D-1}`$. Insertion by $`D_{D-1}`$ multiplies the source coefficient by $`m`$ and raises the denominator exponent by one, from applying $`x\partial_x`$ to the series. For $`q,p_3,p_4`$, respectively, the corresponding polynomials $`f(m)`$ are $`m f_{n-1,0}(m),m f_{n,3}(m),m^2 f_{n,4}(m)`$. Their reflection signs cancel and their first reflected indices are $`n,n+1,n+1`$. All three reflected source series have the common denominator $`(1-y)^{3n-1}`$. Set $`E_m(N)=e_m(h^{-2}:1\le h\le N)`$. By the backward source identity, the coefficients of $`q^*/(1-y)^{3n-1}`$ are $`b_m=(n+m)(N!)^2E_m(N)`$. In $`p_i^*/(1-y)^{3n-1}`$ the corresponding coefficient is $`(n+1+m)^{i-2}((N+1)!)^2E_m(N+1)\mathbb E e_i(h^{-1}:h\notin J)`$, where $`J`$ is a size-$`m`$ subset of $`[N+1]`$ with weight proportional to $`\prod_{h\in J}h^{-2}`$. To see the weights, factor the product of all squared labels from each subset of $`n`$ occupied labels. Each hole contributes $`h^{-2}`$ and each marked occupied label contributes $`h^{-1}`$. The insertion operators multiply their series coefficients by the reflected indices. [Earlier reflection result](https://github.com/Toolbloxindex/solved-problems/tree/v1.20.0/results/gessel-lin-zeng-four-deletions-endpoints)

Let $`m`$ have probability proportional to $`b_my^m`$. Dividing the numerator coefficients by $`b_m n(n+1)^{i-2}`$ gives $`R_{i,m}`$, the marked expectation times

```math
(1+m/n)(1+m/(n+1))^{i-2} E_m(N+1)/E_m(N).
```

The degree difference gives $`G(1+u)=n(n+1)\mathbb E[R_{3,m}+(n+1)R_{4,m}]/[A(1+u)]`$. This uses the exterior ratio $`p(1+1/u)/(uAq(1+1/u))`$, and thus does not require residue positivity.

For distinct labels, $`e_j/e_{j-1}\le5/j^2`$, by summing over a distinguished entry above $`\lfloor j/2\rfloor`$ and using the tail of $`\sum h^{-2}`$. On a full label interval of length at least $`2j`$ the ratio is at least $`1/(4j^2)`$, by excluding the $`j-1`$ smallest labels in the extension sum. At $`j=m,N=n-1+m`$ the same extension sum gives at least $`n/(mN^2)`$. In particular $`E_m(N+1)/E_m(N)\le1+m/n`$ always and is $`1+O(m^2/n^2)`$ for $`m=o(n)`$.

If $`H_J=\sum_{h\notin J}1/h`$, then $`0\le H_J-\sum_{m<h\le n+m}1/h\le\sum_{h\le m,h\notin J}1/h`$. For $`m>0`$, condition on any specified distinct labels being absent from $`J`$. For a new label $`h`$, its absence-to-presence odds in the remaining product law are $`h^2 e_m/e_{m-1}\le5h^2/m^2`$, with the symmetric functions taken over the other available labels. An impossible conditioning event contributes zero to a joint absence probability. For $`m=0`$ there is no excess. Grouping distinct labels in each fixed moment of this excess and using $`\sum_{h\le m}5h/m^2\le5`$ bounds every fixed moment uniformly. The repeated-index terms in $`H_J^i`$ cost at most $`\binom i2(\sum_h h^{-2})H_J^{i-2}`$. Thus with $`\ell_m=\log((n+m)/(m+1))`$,
$`\mathbb E e_i=(\ell_m^i+O_i((1+\ell_m)^{i-1}))/i!`$. The complement always has $`n`$ labels, so globally $`R_{i,m}\le (1+m/n)^i(1+\log n)^i/i!`$.

Put $`v=n\sqrt y`$. The ratio of successive weights $`b_my^m`$ is

```math
(n+m+1)(n+m)y
 \left(E_{m+1}(N)/E_m(N)+(n+m)^{-2}\right).
```

The upper bound $`6(v/(m+1)+\sqrt y)^2`$ is below $`1/4`$ for $`m+1\ge8v`$ when $`y`$ is small. The lower bound $`v^2/[4(m+1)^2]`$ is at least four for $`m+1\le v/4=o(n)`$. Comparison to an individual retained term makes the upper tail beyond $`\lceil8v\rceil+\lceil10\log n\rceil`$ and, when $`v>64\log n`$, the lower tail below $`v/8`$, both $`O(n^{-10})`$ even with the factor $`(1+m/n)^4`$. The upper cutoff is $`o(n)`$ along every sequence $`u\to0`$. On the retained set, $`\ell_m=\ell+O(1)`$ if $`v>64\log n`$, with $`\ell=\log(n/(1+v))`$; otherwise both equal $`\log n+O(\log\log n)`$. Since $`\ell\to\infty`$, it follows that $`\mathbb E R_{i,m}\sim\ell^i/i!`$. The exact value of $`A`$ gives the stated $`16/27`$, and halving $`u`$ changes $`\ell`$ by at most $`\frac12\log2`$.

## Compact interior

### Exact shift and normalization

Let $`Q`$ be the degree-$`d`$ compact undeleted polynomial and let $`s,t`$ denote old and new poles. Put $`C=d+\kappa`$ and $`D_t=C+\sum_s s(1-s)/(t-s)^2`$. At a new pole $`(T_\kappa Q)'(t)/Q(t)=-D_t`$. Acting on the residue basis $`-Q(z)/(z-s)`$, a companion insertion with relative shift $`j`$ has kernel $`t[(1-t)+j(t-s)]/[(t-s)^2D_t]`$. The ratio of leading coefficients gives unnormalized column sum $`(C+j-1)/C`$. In particular normalized positive kernels for shifts one and zero are

```math
K^1_{t,s}=\frac{t(1-s)}{(t-s)^2D_t},\qquad
 K^0_{t,s}=\frac{C}{C-1}\frac{t(1-t)}{(t-s)^2D_t}.
```

Write $`\lambda(s)=(1-s)\nu(s)`$ for the complementary-weighted residue and $`\alpha(s)=\lambda(s)+s/a`$ for the shifted array with offset denominator $`a`$.

The fourth residue family advances one rank by relative unshifted shifts two and one. Indeed the literal denominator is $`D_M D_{M-2}q_{n-1}`$, and its fourth companion is $`D_M D_{M-1}(p_{3,n-1}+p_{4,n-1})`$. The first normalized input is therefore the old fourth profile with share $`1-\beta_0`$ plus the old third profile with share $`\beta_0=8/(3n-4)`$. The successive dimensions are $`d_0=2n-4,d_1=2n-3,d_2=2n-2`$, and $`C_1=3n-4,C_2=3n-2,\kappa_2=n+1`$.

For the first stage, multiply the shift-two kernel by $`(1-t)/(1-s)`$. The elementary identity

```math
\frac{(1-t)(2(1-s)-(1-t))}{1-s}
  =(1-s)-\frac{(t-s)^2}{1-s}
```

gives $`\lambda_1=C_1(K^1\lambda_{\rm in}-t/D_t)/(C_1+1)`$ because the unshifted input has mass one. The row identity $`K^1s=t-C_1t/D_t`$ absorbs the subtraction when the input and output offsets have denominators $`C_1,C_1+1`$. For the second stage, multiplication by the same complementary ratio gives $`\lambda_2=(C_2-1)K^0\lambda_1/C_2`$, and $`(C_2-1)K^0s/C_2=t-(\kappa_2-1)t/[(1-t)D_t]`$. Thus at $`n\ge5`$ the shifted profiles satisfy the exact identities

```math
\begin{aligned}
 \alpha_1&=\frac{C_1}{C_1+1}K^1
 \left((1-\beta_0)\alpha_0+\beta_0(1-s)\nu_{3,n-1}
                 +\frac{6s}{(3n-4)(3n-6)}\right),\\
 \alpha_2&=\frac{C_2-1}{C_2}K^0\alpha_1+
             \frac{(\kappa_2-1)t}{(3n-3)(1-t)D_t}.
 \end{aligned}
```

Here the old full-rank denominator is $`3n-6`$ and the two subsequent denominators are $`3n-3`$. The surplus uses $`1/C_1-(1-\beta_0)/(3n-6)=6/[(3n-4)(3n-6)]`$. At rank four the whole input is the positive third profile, so the first shifted step initializes positivity. Both stages preserve it. For the degree-scaled values the lower carry factors are $`(d_1/d_0)(1-\beta_0)C_1/(C_1+1)`$ and $`(d_2/d_1)(C_2-1)/C_2`$, both $`1+O(n^{-1})`$. As a separate check in the original polynomial variable, both normalized offset transitions match exact source vectors at ranks 5, 6, 10, and 18.

### Compact pole spacing

For $`b=2,5/2`$ let $`P_d^b`$ be the comparison chain with insertion parameter $`d/2+b`$, starting at 1. The pivot equation decreases in the output coordinate. At fixed output coordinate its derivatives in each input pole are positive and its derivative in the insertion parameter is negative. Ordered input-root lists can be joined by linear interpolation, along which all gaps remain strict. Implicit differentiation thus brackets the actual roots, in order, between the lower chain $`b=5/2`$ and the upper chain $`b=2`$.

The same-degree chains alternate lower, upper, next lower. Indeed the inductive ratio of upper to lower is $`R(t)=c-\sum_s \gamma_s/(t-s)`$ with $`\gamma_s>0`$, using the empty sum at degree zero. If $`Q`$ is the lower polynomial, then at a new lower root

```math
\frac{T_{\kappa-\Delta}(RQ)(t)}{tQ(t)}
 =(1-t)R'(t)+\Delta R(t)
 =\Delta R(1)+\sum_s\frac{\gamma_s(1-t)}{(t-s)^2}
                \left(1-\Delta\frac{t-s}{1-s}\right)>0,
 \qquad \Delta=1/2.
```

The lower derivative divided by $`Q(t)`$ is negative, so the next ratio again has negative residues. It tends to a positive leading ratio and is positive at $`1`$, giving the same alternating order.

Put $`v=\sqrt{1-t}`$, $`u=1/v`$, $`y=2u+\log((u-1)/(u+1))`$, and $`\Phi(t)=\frac12+\pi^{-1}\arctan(y/\pi)`$. Multiplying each insertion by the next power of $`v`$ cancels its degree term and gives $`\partial_y+v(1-bt)`$. Since $`d\log(tv^{2b-2})/dy=v(1-bt)`$, the chain is conjugate to ordinary derivatives:

```math
tv^{2b-2}v^d P_d^b(t)=\partial_y^d h_b(y),
 \qquad h_b(y)=(u^2-1)u^{-2b}.
```

The inverse $`u(y)`$ of the real branch $`u>1`$ is analytic in the plane slit along the two vertical rays outward from $`\pm i\pi`$. To see this, take the ratio $`(u-1)/(u+1)`$ with argument in $`(0,\pi)`$ on the upper-right $`u`$-quadrant. There $`\Im y'(u)=\Im(2+2/(u^2-1))<0`$, so integration along a segment proves injectivity. The positive real boundary above $`u=1`$ maps onto the real line, the rest of the positive real boundary onto the ray left from $`i\pi`$, and the imaginary boundary onto the ray up from $`i\pi`$. The latter has height $`\pi+2(b'-\arctan b')`$ at $`u=ib'`$. No further finite boundary values occur, since near $`1`$ the real part tends to $`-\infty`$, and at infinity $`y=2u+O(1/u)`$. The local inverse extends through each smooth boundary point apart from the corner, so injectivity excludes these boundary images from the open image. The corner is excluded by openness. The image is relatively closed and open in the component above the real line adjacent to it, giving the inverse there. Conjugation gives the lower component. Along the left boundary $`\Im y=\pi,\ \Re y<0`$ the inverse is real and lies in $`(0,1)`$. Schwarz reflection gives the $`2\pi i`$ translate of the inverse on the central left strip, and repeating these translates gives the asserted slit domain. There is no inverse zero inside it.

At $`y_+=i\pi`$ the upper inverse satisfies $`y-y_+=-2u^3/3+O(u^5)`$. From below, $`u`$ has argument tending to $`\pi/6`$ on the downward imaginary approach. With $`p_b=2b/3`$, the local power term is $`-(3/2)^{-p_b}e^{-i\pi p_b}(y-y_+)^{-p_b}`$, with remainder $`O(|y-y_+|^{-p_b+2/3})`$. The lower term is its conjugate. For centers on any fixed real compact interval put $`R=|y-i\pi|`$. Along either outgoing cut a distance $`r`$ from its tip the radius is $`\sqrt{R^2+2\pi r+r^2}`$. This exceeds $`R+cr`$ locally, uniformly in the centers. Subtract the two power terms and use a Cauchy contour of radius $`R+\eta`$ with the cuts indented at radius $`1/d`$, where $`\eta>0`$ is fixed small enough that the cut portions are within the local expansions. The two small circles and the two pairs of slit sides contribute $`O(R^{-d}d^{p_b-5/3})`$, by integrating $`r^{-p_b+2/3}e^{-c'dr}`$ along the sides. Outer arcs are exponentially smaller. Adding the exact binomial coefficients of the two terms yields

```math
\frac{\partial_y^d h_b(y)}{d!}
 =-\frac{2(3/2)^{-p_b}(p_b)_d}{d!R^{d+p_b}}
  \left(\cos(\pi(d+p_b)\Phi(t))+O(d^{-2/3})\right).
```

The phase follows from $`\arg(-y+i\pi)=\pi\Phi(t)`$.

On a fixed compact collar, each grid point $`(j+1/2)/(d+p_b)`$ in phase has a comparator zero within $`O(d^{-5/3})`$ by a sign change, and every comparator zero there is that close to a grid point. Two zeros in the same window would force an intervening degree-$`(d-1)`$ zero, impossible since the two nearest previous grid points are at distances $`q_*/(d-1+p_b),(1-q_*)/(d-1+p_b)`$ for the present grid point $`q_*`$. With $`p_b=5/3,4/3`$ the same-label lower and upper grids alternate, since their difference in grid units is $`\Phi/3+o(1)`$. The exact chain alternation pairs their ordinals. Thus the actual ordered roots $`s_j`$, indexed locally by consecutive grid labels, have $`(d+5/3)\Phi(s_j)=j+1/2+\epsilon_j`$ with $`-o(1)\le\epsilon_j\le1/3+o(1)`$. The old gaps are bounded above and below by constants times $`d^{-1}`$ on the collar. This comparison remains valid above phase $`3/4`$. Exact rational grid checks near phase 0.9 at degrees 100, 1,000, and 10,000 confirm both same-degree and previous-degree margins.

For a new pole $`t`$ in a smaller compact interval its closest old pole $`s_0`$ has distance $`O(d^{-1})`$. Every other old pole is at least $`c/(2d)`$ away. In a symmetric fixed phase interval about $`t`$, pair old labels at equal index distance $`m`$ from $`s_0`$. Their two scaled phase distances are $`\pm m+O(1)`$, so their scaled reciprocals sum to $`O(m^{-2})`$ for all sufficiently large $`m`$. Only boundedly many labels near the two ends of the phase interval remain unmatched, with scaled reciprocals $`O(d^{-1})`$. Replacing a phase reciprocal by the coordinate reciprocal multiplies by $`\Phi'(t)`$ and incurs $`O(d^{-1})`$ per summand by Taylor expansion of the inverse phase. There are at most $`d`$ errors. Outside the phase interval the coordinate separation is fixed, and the nearby unpaired terms other than $`s_0`$ are bounded by old-root spacing. Hence $`d^{-1}\sum_{s\ne s_0}(t-s)^{-1}=O(1)`$. The entire normalized sum is $`d^{-1}((\kappa-1)/(1-t)-1/t)=O(1)`$ by the pivot equation. Its remaining term gives $`|t-s_0|\gg d^{-1}`$. The closest term in $`D_t`$ gives $`D_t\gg d^2`$, while the local sum is $`O(d^2\sum_{m\ge1}m^{-2})`$ by spacing and the exterior is $`O(d)`$. Therefore $`D_t\asymp d^2`$ uniformly on all fixed compact intervals.

### Weak densities from the literal moment recurrences

First, the shift-two column may be signed. In its negative range put $`a=1-s`$, $`v=1-t`$, so $`a<v/2`$. Its negative magnitude before normalization is at most $`t/[(1-t)D_t]`$ since $`(v-2a)/(v-a)^2\le1/v`$. From the positive partial fractions of $`-Q/T_\kappa Q`$ at $`1`$ and infinity, $`\sum_t((1-t)D_t)^{-1}=1/(\kappa-1)`$ and $`\sum_t D_t^{-1}=1/C`$. Thus the normalized negative column mass is at most $`(d+1)/[(C+1)(\kappa-1)]`$. At the first fourth stage this is $`b_n=(2n-3)/(3(n-1)^2)`$. The absolute column norm is at most $`1+2b_n`$, and the second unshifted stage preserves mass and positivity of its kernel. By induction the fourth variation is at most two, because $`(1+2b_n)(2-\beta_0)\le2`$, and the base input at $`n=4`$ is the positive third array.

For $`w=1/z`$ let $`H_d(w)=Q_{d+1}(z)/[-C_dzQ_d(z)]`$, $`C_d=d+\kappa_d=cd+O(1)`$, $`c=3/2`$. If $`s_{d,j}`$ are the old power sums with $`s_{d,0}=d`$, logarithmic differentiation and the reversed monic product give

```math
[w^j]H_d=(s_{d,j}-s_{d,j-1}-{\bf1}_{j=1})/C_d,\quad
 s_{d+1,j}-s_{d,j}=-j[w^j]\log H_d \qquad(j\ge1).
```

For $`s_{d,j}/d`$ the diagonal contraction is $`1-(1+jd/C_d)/(d+1)`$ with forcing depending only on smaller $`j`$. Thus induction gives a limit moment $`\mu_j`$ with error $`O_j(d^{-1})`$. In detail, lower-order errors and $`C_d-cd=O(1)`$ give a forcing error $`O_j(d^{-2})`$ in one update after subtracting the limit. The contraction constant strictly exceeds $`1`$ for $`j\ge1`$, so a sufficiently large multiple of $`1/d`$ bounds the error by induction.

With $`V(w)=\sum_{j\ge0}\mu_j w^j`$, $`\mu_0=1`$, the two identities give $`cH=c-1+(1-w)V`$ and $`V-1=-wH'/H`$. The latter also follows by averaging the logarithmic increments over $`d`$. Set $`Y=1/H`$; it satisfies $`w(1-w)Y'+(c-w)Y=c,\ Y(0)=1`$. Its coefficients $`y_j=j y_{j-1}/(c+j)`$ are precisely those of $`Y(w)=\int_0^1 c(1-s)^{c-1}/(1-ws)\,ds`$. The limiting pole Cauchy transform is $`z^{-1}V(1/z)=[c/Y(1/z)-(c-1)]/(z-1)`$.

For a normalized companion moment series $`F`$ the kernel formula, or product differentiation of the ratio $`-U/Q`$, gives the exact one-stage update for relative shift $`j`$

```math
F_{\rm new}=\frac{C_d}{C_d+j-1}
 \left(F+\frac{-w(1-w)F'+(j-1+w)F}{C_d H_d(w)}\right).
```

The first three families have shifts $`(0,0),(1,0),(1,1)`$ and fresh fractions $`2/(3n-1),4/(3n-2),2/(n-1)`$, respectively, by source insertion and the diagonal values at one. The fourth has shifts $`(2,1)`$ and fraction $`8/(3n-4)`$. For family one the fresh series is $`H_d^{-1}`$, as its input is the previous pivot over the next one. For families two through four the fresh series belongs to the preceding deletion family at rank $`n-1`$. The exact placement of the first two mixtures between stages affects only $`O_j(n^{-2})`$ in a fixed coefficient, since the mixtures and each stage change it by $`O_j(n^{-1})`$. The preceding pole estimate gives $`H_d^{-1}=Y+O_j(d^{-1})`$ coefficientwise. Expanding the update gives the following first-order numerator at rank $`n`$, divided by $`cn`$, with an $`O_j(n^{-2})`$ remainder through order $`j`$:

```math
-Yw(1-w)F_{i,n-1}'+B_iF_{i,n-1}
       +i(F^{\rm fresh}_{i,n}-F_{i,n-1}),\quad
 B_i=\left(1-\tfrac{i-1}{2}\right)(1-Y)+wY .
```

The bounded signed variation just proved makes this expansion valid also for family four. The order-$`j`$ diagonal is $`1-(j+i)/(cn)`$; the other terms use lower orders and the preceding family. Induction first on $`i`$ then on $`j`$, using $`(j+i)/c>1`$ for $`j\ge1`$, gives convergence with $`O_j(n^{-1})`$ errors. The constant coefficient is one. For the limits the equation is $`Yw(1-w)F_i'+(i-B_i)F_i=iF_{i-1}`$, $`F_0=Y`$. Multiplying by the integrating factor gives $`(w^iY^{i-1}F_i)'=i w^{i-1}Y^{i-2}F_{i-1}/(1-w)`$. Integration yields $`F_i=[-\log(1-w)/w]^i/Y^{i-1}`$. Polynomial approximation on the compact support, using uniformly bounded variation for the signed family, gives weak convergence.

The beta integral has no zero for $`z\notin[0,1]`$: $`Y(1/z)`$ has an imaginary part strictly opposite in sign to $`\Im z`$ for nonreal $`z`$, and is positive on the exterior real intervals. For $`0<s<1`$, put $`v=\sqrt{1-s}`$, $`L=\log(s/(1-s))`$, $`A_*=1-v\mathop{\mathrm{atanh}}\nolimits v`$. The upper boundary has $`Y(1/z)=3s(A_*-i\pi v/2)`$ at $`z=s+i0`$, from the substitution $`\sqrt{1-t}`$ in the beta integral and its principal value. The logarithm factor is $`s(L-i\pi)`$. The pole density is $`\rho(s)=[s v^3(y^2+\pi^2)]^{-1}=\Phi'(s)`$, using $`A_*=v y/2`$ and $`dy/ds=1/(sv^3)`$. The fourth density is

```math
\sigma_4(s)=-\frac1\pi\Im\frac{(L-i\pi)^4}{27(A_*-i\pi v/2)^3}.
```

The boundary limits are locally uniform, so inversion leaves no singular interior part. At $`z\downarrow1`$, $`Y(1)=3`$; at $`z=-\tau\to0^-`$ one has $`Y(1/z)\gg\tau\log(1/\tau)`$, by restricting the integral to $`0<t<1/2`$. Multiplication by the distance to the endpoint shows that neither law has an atom there. Strict positivity of the displayed $`\sigma_4`$ on $`(0,1)`$ is the earlier reviewed boundary-density theorem, using phase estimates at the ends and the rational enclosure of its middle band. [Reviewed positivity and finite enclosure](https://github.com/Toolbloxindex/solved-problems/tree/v1.26.0/results/gessel-lin-zeng-four-deletions-propagation)

### Carrying the weak limit through the two parities

Let $`\rho`$ and $`\sigma_4`$ be the undeleted empirical and signed fourth limiting densities, respectively. The full-rank shifted arrays converge weakly to $`h(s)\,ds`$, where $`h=(1-s)\sigma_4+(2/3)s\rho`$, using $`d_2/(3n-3)=2/3`$. Their masses are bounded. In the first stage the injections have total mass $`O(n^{-1})`$. A column of $`K^1`$ has second displacement moment $`(1-s)\sum_t t/D_t\le 1/C_1`$, since $`\sum_t1/D_t=1/C_1`$ by partial fractions of $`-Q/T_\kappa Q`$ at infinity. Column mass one and Cauchy–Schwarz bound the change of a fixed Lipschitz test by $`O(n^{-1/2})`$ for bounded positive input mass. This gives the identical intermediate weak limit. The empirical law at the intermediate degree has the same limit by strict interlacing.

Write $`B_t=(\kappa t^2+1-2t)/[t(1-t)]`$. At a new pole the pivot equation gives $`S_1=\sum_s(t-s)^{-1}=(\kappa t-1)/[t(1-t)]`$. Expanding $`s(1-s)`$ about $`t`$ gives $`D_t=t(1-t)S_2+B_t`$, where $`S_2=\sum_s(t-s)^{-2}`$. Therefore, for the row moments with weights $`1,s-t,(s-t)^2`$, the two triples are

```math
\left(1-\frac1{tD_t},\,\frac{1-Ct}{D_t},\,\frac{t\sum_s(1-s)}{D_t}\right),
 \qquad
 \frac{C}{C-1}\left(1-\frac{B_t}{D_t},\,\frac{1-\kappa t}{D_t},\,
                          \frac{d\,t(1-t)}{D_t}\right).
```

Compact spacing thus gives row mass $`1+O(d^{-1})`$ and first and second centered moments $`O(d^{-1})`$ locally uniformly. Choose a smooth nonnegative compactly supported function $`f\le h/\rho`$. Define $`M_d=\max_s(f(s)-d\alpha(s))_+`$. For any $`\epsilon>0`$ put $`m=\max(M_d,\epsilon)`$. The old vector $`d\alpha-f+m`$ is nonnegative. Its image restricted by a smooth cutoff equal to one on the middle third of $`\delta<s-t<2\delta`$ contributes at least $`c\epsilon/(\delta d)`$ at every $`t\in\mathop{\mathrm{supp}}\nolimits f`$, for sufficiently large $`d`$ at fixed $`\delta`$. Indeed after factoring out $`d/D_t`$ the shell kernel tests the weak difference with limiting density $`h-f\rho+m\rho\ge m\rho`$. Convergence is uniform over these translates and bounded $`m`$ by a finite net in the uniform norm. The local row error on $`f-m`$, including the carry factor, is $`O(d^{-1})`$ independently of $`\delta`$. Thus for suitably small fixed $`\delta`$ the deficit at the next degree decreases to at most $`\max(0,\max(M_d,\epsilon)-d^{-1})`$. Outside the support the deficit is zero. Divergence of the harmonic sum implies eventual $`M_d\le\epsilon`$. This works at both parities. Taking a cutoff equal to $`h/\rho`$ on the desired fixed compact interval and canceling the Euler offset gives

```math
(2n-2)\nu_{4,n}(s)\ge \sigma_4(s)/\rho(s)-o(1)
```

there. Strict interior positivity of $`\sigma_4`$ makes this a positive lower bound. For final pivots in a smaller compact interval, one nearest pole now contributes $`\gg n`$ to the aggregate score. The remaining collar terms are nonnegative, while the complement costs $`O(1)`$ by fixed separation and bounded variation.

## Zero endpoint

Use the reviewed moving near-zero theorem for the same reduced polynomials $`P_n=A_{n,0}`$ and $`B_n=D_{3n-1}A_{n+1,4}`$. Its hypothesis is a sequence of negative roots $`\alpha_n`$ of $`P_n`$, along ranks tending to infinity, with $`\alpha_n\to0`$. Its conclusion is eventual positivity of $`B_n(\alpha_n)/[(-\alpha_n)P_n'(\alpha_n)\binom{n+1}4]`$. The theorem uses the theta window at the smallest ordinals and the centered marked Poisson estimate at the remaining moving roots. Since $`\binom{n+1}4>0`$ at the ranks under consideration, it gives precisely the required pivot sign for any sequence with $`t\to0`$. [Reviewed near-zero theorem](MOVING-NEAR-ZERO.md)

## Conclusion

Suppose the pivot sign fails at arbitrarily large ranks. Pick strictly increasing ranks and one root with nonpositive quotient at each. The compact root coordinates have a convergent subsequence in $`[0,1]`$. If the limit is zero, apply the reviewed near-zero theorem. If it is one, use the signed exterior score. For an interior limit, choose a fixed compact interval about it and a larger compact collar for the intermediate poles, and apply the compact score bound. Each case gives eventual strict positivity in that subsequence, a contradiction. Hence a single rank threshold works at all roots.

In increasing order, the $`2n-1`$ simple roots of $`P_n`$ have alternating derivative signs, and $`B_n`$ has the same signs there. It has one zero in each intervening gap. These $`2n-2`$ distinct negative zeros exhaust its degree and are simple. This proves the claimed comparison for $`k=n+2`$ sufficiently large. In Remark 1, $`A_{k-1,3}`$ has the same degree and positive leading coefficient as the comparison partner and strictly interlaces the same undeleted polynomial by Corollary 2. Their sum therefore again strictly interlaces it. Insertion $`D_{3k-6}`$ then yields simple negative roots of $`A_{k,4}`$, and the original numerator has in addition its simple zero at zero. The proof gives an existential rank threshold.

The earlier conditional propagation theorem requires interlacing at a preceding rank. The argument here uses only the source third interlacing and the established endpoint and density results. In particular the same-rank far sign charges only the separated negative support, and the compact lower bound comes from a positive shifted array before payment of its offset. Neither argument imports the preceding fourth comparison. [Earlier conditional propagation](https://github.com/Toolbloxindex/solved-problems/tree/v1.26.0/results/gessel-lin-zeng-four-deletions-propagation)
