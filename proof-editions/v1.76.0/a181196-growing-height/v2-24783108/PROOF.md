# Logarithmic counts and half-rank row profiles for Hardin’s tableaux with limiting aspect ratio at most $1/8$

## Source and exact scope

Hardin’s 2010 array counts tableaux increasing in four directions. The result gives a count limit and a row-length profile when the limiting aspect ratio is positive and at most $1/8$. [OEIS A181196](https://oeis.org/A181196)

**Theorem.** Let $T(r,n)$ count the bijections from the cells of an $r$-row, $n$-column rectangle to $\{1,\ldots,rn\}$ that increase to the right, down, down-left and down-right. Let $H(r,n)$ count the ordinary standard tableaux of that rectangle and put $R(r,n)=4^{\binom r2}T(r,n)/H(r,n)$. All logarithms are natural. [Hardin’s array](https://oeis.org/A181196/internal)

For any sequence of positive integers with $n\to\infty$ and $r/n\to\rho\in(0,1/8]$, we prove

$$
\frac{\log R(r,n)}{n^2}\longrightarrow
D(\rho):=B(\rho)+\max_{f\in\mathcal A_\rho}\mathcal F(f),
$$

where $\mathcal A_\rho=\{f\in L^\infty([0,1]):0\le f\le1,\ \int_0^1 f=\rho\}$ and

$$
\begin{aligned}
h(u)&=-u\log u-(1-u)\log(1-u),\\
L(u,v)&=\log\frac{(u-v)^2}{(u+v)(2-u-v)},\\
B(\rho)&=(\rho^2-\rho)\log 2
+\int_0^\rho[(1+s)\log(1+s)-s\log s]\,ds,\\
\mathcal F(f)&=\int_0^1 h(u)f(u)\,du
+\frac12\int_{[0,1]^2}L(u,v)f(u)f(v)\,du\,dv .
\end{aligned}
$$

Here $0\log0=0$ and the diagonal values of $L$ can be ignored in the integrals. The maximizing density is unique up to equality almost everywhere and is symmetric about $1/2$. In a uniform random restricted tableau, let $x_i$ be the number of entries in row $i$ at most an independent $J\sim\mathrm{Bin}(rn,1/2)$. The measure $n^{-1}\sum_{i=1}^{r}\delta_{x_i/n}$ converges weakly in probability to the maximizing measure. The same convergence holds at $J=\lfloor rn/2\rfloor$. After the fixed positive-aspect limit, we have

$$
D(\rho)=\frac{\rho^3}{4}-\frac{\rho^4}{32}+o(\rho^4)
\qquad(\rho\downarrow0).
$$

## Proof

### The strict-cut weights

At an order ideal in the cell poset, the row lengths are nonincreasing by vertical precedence. Two adjacent lengths can agree only at $0$ or $n$. Indeed, a lower cell short of the last column requires the cell one column to its right in the preceding row. Conversely, these two conditions guarantee the ideal property. They supply that upper predecessor whenever it exists, as well as every predecessor farther to its left. A lower cell in the last column has a full preceding row by the nonincreasing lengths.

Fix a cut whose lengths are all distinct. Arrange its lengths in descending order and shift row $i$ to start in column $i$. The positive lengths then form a strict partition. In the shifted diagram consecutive vertical predecessors correspond to the original down-left predecessors. Every occupied cell of a lower row has this predecessor whenever the preceding row exists. In particular a lower row in the cut cannot have an occupied cell in the original last column. The original vertical and down-right relations within the cut follow by moving to this upper predecessor along its row. Thus the prefix count is the shifted straight-tableau count. Rotating the complementary cells and reversing their order gives the same description for the descending lengths obtained from $n-x$ for $x\in X$, where $X$ is the set of cut lengths. The finite reflected rank decomposition also appears in the 2017 study of parallelogramic dispositions. [Vera López et al., Theorem 3.9](https://doi.org/10.1016/j.laa.2017.05.027)

The shifted hook formula for distinct descending parts $x$ gives the prefix count

$$
\frac{k!}{\prod_{x\in X}x!}\prod_{x<y,\ x,y\in X}\frac{y-x}{x+y},
\qquad k=\sum_{x\in X}x .
$$

An optional part zero contributes pair factors equal to one. The suffix has the same expression with the reflected parts and size $rn-k$. Concatenation gives a bijection from pairs of extensions to tableaux with this cut at rank $k$. Multiplying by $\binom{rn}{k}2^{-rn}$ and dividing by the ordinary hook count gives the normalized strict-cut weight

$$
W_{r,n}(X)
=4^{\binom r2}2^{-rn}
\prod_{j=0}^{r-1}\binom{n+j}{j}
\prod_{x\in X}\binom nx
\prod_{x<y,\ x,y\in X}\frac{(x-y)^2}{(x+y)(2n-x-y)} .
$$

In this calculation the ordinary count is $H(r,n)=(rn)!\prod_{j=0}^{r-1} j!/(n+j)!$. Write $S_s$ for the sum of the strict-cut weights at height $s$, and $R_s=R(s,n)$ at the same width $n$. Their difference is the normalized count weighted by the probabilities of nonstrict cuts.

### The relative error from tied cuts

On $0,\ldots,n$ give site $x$ the weight $w(x)=2^{-n}\binom nx$. On $s$ distinct sites give a set probability proportional to its product of site weights times the squared Vandermonde. Write $\mathbb E_s$ for expectation in this ensemble. Factoring the strict weight yields $S_s=P_s\mathbb E_s F$, where

$$
F(X)=\prod_{x<y,\ x,y\in X}\frac{1}{1-(x+y-n)^2/n^2},
\qquad
\frac{P_{k+1}}{P_k}=\left(1+\frac{k}{n}\right)
\prod_{j=1}^{k-1}\left(1-\frac{j^2}{n^2}\right)
\quad(1\le k\le n).
$$

To see the prefactor, let $q_j(x)$ be the monic polynomial obtained by rescaling the coefficient of $z^j$ in $(1+z)^x(1-z)^{n-x}$. That coefficient has leading coefficient $2^j/j!$. The binomial average of the generating functions in $z$ and $w$ multiplied together is $(1+zw)^n$. Hence their monic squared norms are $j!n!/(4^j(n-j)!)$. By Cauchy–Binet, multiplying those norms for $0\le j<s$ gives the normalization of the weighted squared Vandermonde on unordered sets. The remaining factors in $W_{s,n}$ give $P_s=\prod_{j=0}^{s-1}(n+j)!/((n-j)!\,n^{2j})$, with the ratio above.

The inclusion probabilities of this ensemble are the principal minors of the orthogonal projection onto the first $s$ weighted polynomial vectors, whose coordinates are the orthonormal polynomials evaluated at each site times the square root of its weight. Indeed, the squared determinant of these vectors at a set of $s$ sites is its probability. Inserting one variable per occupied site in Cauchy–Binet and comparing the resulting coefficients gives the inclusion minors. As $s$ grows, the projections are nested, so their compressions to any specified set of sites increase in positive semidefinite order. Their determinants increase by the ordered eigenvalue inequalities. Each factor of $F$ is at least one for distinct sites. Writing that factor as one plus a nonnegative number and expanding the product expresses $F$ as a nonnegative linear combination of inclusion indicators. Thus $\mathbb E_{s-1}F\le\mathbb E_sF$. [General determinantal inclusion and domination](https://arxiv.org/abs/math/0204325)

Every nonstrict cut has either an empty bottom row or a full top row. In the first event, delete the bottom row. Each tableau on the remaining rows has at most the shuffles that insert an ordered row of length $n$. For a uniform shuffle and an independent binomial cut, the number of the $n$ inserted positions falling at or before the cut has distribution $\mathrm{Bin}(n,1/2)$. To see this, condition on the cut size, use exchangeability to obtain a hypergeometric distribution, and mix with the size of a subset formed by independent fair choices. The probability of missing all the inserted sites is $2^{-n}$. For a full top row use the event that all inserted sites are included. The cross-row constraints on each restored tableau can only reduce the weighted shuffle count. The union bound and the ratio of ordinary hook counts give

$$
0\le R_s-S_s\le \beta_s R_{s-1},
\qquad
\beta_s=2^{1-n}4^{s-1}\binom{n+s-1}{s-1}.
$$

In fact, the ordinary-count ratio after deletion and shuffling is $\binom{sn}{n}H(s-1,n)/H(s,n)=\binom{n+s-1}{s-1}$. By the monotone expectation, $S_{s-1}/S_s\le P_{s-1}/P_s$. Set $t=(s-1)/n$. The binomial entropy bound and the product formula yield $\beta_s P_{s-1}/P_s\le 2e^{nG(t)}$, where

$$
G(t)=-\log 2+t\log 4+(1+t)\log(1+t)-t\log t-t\log(1-t^2).
$$

Here we used $P_{s-1}/P_s\le (1-t^2)^{-(s-1)}$. The terms after $-\log2$ are increasing on $[0,1)$. At $t=1/8$ the exact evaluation is

$$
e^{8G(1/8)}=\frac{4\cdot 9^9\cdot64}{2^8\cdot8^8\cdot63}
=\frac{43046721}{117440512}<1.
$$

The margin therefore persists on an interval beyond $1/8$. In any sequence of the theorem, for all sufficiently large $n$ there is an absolute $b>0$ with $\beta_s P_{s-1}/P_s\le e^{-bn}$ for all $2\le s\le r$. Starting with $R_1=S_1=1$ and iterating $R_s/S_s\le1+e^{-bn}R_{s-1}/S_{s-1}$ gives

$$
1\le R_r/S_r\le (1-e^{-bn})^{-1}.
$$

The probability of a strict cut in the original uniform tableau model is $S_r/R_r$, so the tied probability is at most $e^{-bn}$.

### The continuum maximum and the half-rank profile

For each distinct cut let $\mu_X=n^{-1}\sum_{x\in X}\delta_{x/n}$. Every subsequential weak limit has mass $\rho$ and is dominated by Lebesgue measure. Indeed each lattice site contributes at most $1/n$. Testing against nonnegative continuous functions and comparing with the whole grid proves the domination.

For a sequence of cuts with this weak limit $f(u)\,du$, apply the uniform factorial estimate with error $O(\log(n+1))$ to each binomial coefficient in the weight. The common prefactor contributes $B(\rho)$ after taking logs and dividing by $n^2$. The one-site product gives $\int hf$. The kernel $L$ is continuous off the diagonal, and

$$
2\log|u-v|\le L(u,v)\le0
$$

since $(u-v)^2\le(u+v)(2-u-v)\le1$. There are at most $r$ unordered pairs at a fixed positive lattice distance. In the strip $0<|u-v|\le\delta$ their normalized absolute contribution is bounded by

$$
\frac{2r}{n^2}\sum_{j=1}^{\lfloor n\delta\rfloor}\log(n/j)
\le C\delta(1+|\log\delta|) .
$$

The integral bound follows by integrating the decreasing function $\log(1/x)$ from zero. The continuum energy has the same bound in the strip by $f\le1$. Cutting off continuously near the diagonal proves convergence of the pair term to $\frac12\iint Lff$. The same strip argument shows continuity on the weakly compact set of feasible continuum measures.

For recovery of any feasible $f$, put a site at $j/n$ if $\lfloor n\int_0^u f\rfloor$ increases from $u=j/n$ to $u=(j+1)/n$. Each increment is zero or one. The resulting measure has mass $\lfloor n\rho\rfloor/n$, and its cumulative mass differs from $\int_0^u f$ by at most $1/n$ at all $u$. Add or remove $|r-\lfloor n\rho\rfloor|=o(n)$ sites to obtain cardinality $r$. This changes the cumulative mass uniformly by $o(1)$ and preserves distinctness. Convergence of the pair term already proved applies to these recovery cuts.

There are at most $2^{n+1}$ cuts. The recovery bound and compactness therefore turn the normalized log of the sum of their weights into the maximum of $B(\rho)+\mathcal F$. The relative error estimate gives the same limit for $R_r$.

For uniqueness use the logarithmic energy $E(v,w)=\iint\log|u-z|\,dv(u)\,dw(z)$ of signed measures and write $E(v)=E(v,v)$. For a compactly supported signed measure $w$ of mass zero and finite absolute log integral against its total variation, one has

$$
E(w)=-\int_0^\infty|\widehat w(t)|^2\,\frac{dt}{t}\le0,
\qquad \widehat w(t)=\int e^{itx}\,dw(x).
$$

To prove the identity use

$$
\int_0^\infty e^{-\epsilon t}(1-\cos(tx))\,\frac{dt}{t}
=\tfrac12\log(1+x^2/\epsilon^2).
$$

Integrate against the two copies of $w$. The constant terms disappear by zero mass. The absolute log integrability gives the regularized log limit by dominated convergence. The Fourier side converges by monotone convergence. Equality forces $w=0$ by continuity and uniqueness of the Fourier transform.

For a bounded signed density on $[0,1]$ write $D_0v,D_1v$ for its reflections about $0$ and $1$. The quadratic form of $L$ is

$$
2E(v)-E(v,D_0v)-E(v,D_1v)
=\tfrac12 E(v-D_0v)+\tfrac12 E(v-D_1v).
$$

Both differences have mass zero. Equality forces $v=D_0v$, which implies $v=0$ because the two supports have disjoint interiors. Thus $\mathcal F$ is strictly concave, and its unique maximizer is reflection symmetric by invariance of $\mathcal F$ and the constraints.

For each weak neighborhood of the maximizer, compactness and uniqueness give an energy gap outside it. The same uniform logarithmic estimates and the bound on the number of cuts give exponentially small probability there at speed $n^2$, conditional on a strict cut. The tied probability tends to zero. Finally, on the same tableau changing the rank by one changes one atom position by $1/n$ at weight $1/n$. On test functions of Lipschitz constant at most one, the absolute difference between the integrals at ranks $J$ and $\lfloor rn/2\rfloor$ is bounded by $|J-\lfloor rn/2\rfloor|/n^2$. Its expectation is $O(1/n)$ by the binomial variance. The weak convergence in probability follows at the deterministic rank as well.

### Confinement for small aspect

Let $f_\rho$ be the unique optimizer and let $\nu_\rho$ be the probability law of $x=(u-1/2)/\sqrt\rho$ when $u$ has density $f_\rho/\rho$. These laws are symmetric and have density at most $1/\sqrt\rho$. We show that all their supports for sufficiently small $\rho$ lie in one compact interval.

The first variation of the unscaled problem has potential

$$
\Phi(u)=h(u)+\int L(u,v)f_\rho(v)\,dv .
$$

The essential infimum of $\Phi$ over occupied points $f_\rho>0$ is at least its essential supremum over points with $f_\rho<1$. Otherwise one can choose positive-measure subsets, with $f_\rho$ and $1-f_\rho$ bounded below on the source and destination respectively, and transfer equal infinitesimal mass to increase the energy. This reasoning compares essential values and is valid even where the density reaches the cap.

By $L(u,v)\ge2\log|u-v|$, the integral in $\Phi$ is bounded below by $2\rho(\log(\rho/2)-1)$. Indeed the logarithm increases with distance, and among densities at most one of mass $\rho$ on the line the centered interval of length $\rho$ gives the smallest integral. Restricting the allowed densities to $[0,1]$ preserves this lower bound. On the interval $|u-1/2|\le\rho$ there is a positive-measure vacant subset since its length is $2\rho$. There $h(u)\ge\log2-O(\rho^2)$. At occupied points $\Phi(u)\le h(u)\le\log2-2(u-1/2)^2$. Comparison gives the preliminary support bound $|x|\le C\sqrt{1+|\log\rho|}$.

After subtracting $\rho\log2+\tfrac12\rho^2\log\rho$ and dividing by $\rho^2$, the same functional, in coordinates $x,y$, is

$$
\mathcal E_\rho(\nu)=
\int\frac{h(1/2+\sqrt\rho\,x)-\log2}{\rho}\,d\nu(x)
+\iint\log|x-y|\,d\nu(x)d\nu(y)
-\tfrac12\iint\log(1-\rho(x+y)^2)\,d\nu(x)d\nu(y).
$$

On the preliminary support the last summand is uniformly $o(1)$. The first two are bounded above by $-2\int x^2\,d\nu+2\int\log(1+|x|)\,d\nu$. The uniform law on $[-1,1]$ respects the cap for small $\rho$ and gives a bounded lower comparison. Since $2\log(1+|x|)\le x^2+C$, the optimizers have uniformly bounded second moments.

In $[-1,1]$ the saturated subset of the scaled law has length at most $\sqrt\rho$. Also

$$
\int_{-1}^1\int \log^-|x-y|\,d\nu_\rho(y)\,dx\le 2,
$$

using the integral of $-\log|z|$ on $[-1,1]$. The set in $[-1,1]$ where the inner integral is at most two has length at least one, and hence contains a positive-measure unsaturated subset. At these points the scaled first-variation potential, obtained from $\Phi$ by subtracting $\log2+\rho\log\rho$ and dividing by $\rho$, is bounded below by a constant. The entropy contributes a bounded term, the singular logarithm has the bound just proved, and the image term $-\log(1-\rho(x+y)^2)$ is nonnegative. At an occupied point the same potential is at most $-2x^2+2\log(1+|x|)+C$ by the moment bound and preliminary support. The first variation now gives a fixed compact essential support for all sufficiently small $\rho$.

### The quartic coefficient from transport

For symmetric compactly supported probability laws put $m_j=\int x^j\,d\nu(x)$. Uniform Taylor expansion on a fixed compact interval gives

$$
\begin{aligned}
\mathcal E_\rho(\nu)&=E_0(\nu)+\rho E_1(\nu)+\rho^2 E_2(\nu)+O(\rho^3),\\
E_0(\nu)&=\iint\log|x-y|\,d\nu(x)d\nu(y)-2m_2,\\
E_1(\nu)&=\int g(x)\,d\nu(x),\qquad g(x)=x^2-\tfrac43 x^4,\\
E_2(\nu)&=\tfrac14(2m_4+6m_2^2)-\tfrac{32}{15}m_6 .
\end{aligned}
$$

The entropy terms in degrees two, four and six are $-2$, $-4/3$ and $-32/15$. The remaining contributions come from expanding the image term in powers of $\rho$. Symmetry removes the odd moments.

The unique maximizer of $E_0$ is the semicircle $\sigma(dx)=\tfrac2\pi\sqrt{(1-x^2)_+}\,dx$. Its Cauchy transform is $2(z-\sqrt{z^2-1})$, with the square root asymptotic to $z$ at infinity. This follows by writing $(1-y^2)/(z-y)=(1-z^2)/(z-y)+z+y$ in the integral against the arcsine density and integrating $y=\cos\theta$. The boundary values show that $2\int\log|x-y|\,d\sigma(y)-2x^2$ is constant on $[-1,1]$ and decreases outwards from the endpoints. For any compactly supported law of finite log energy, its energy difference from $\sigma$ is the integral of this variation against the signed difference plus the logarithmic energy of that difference. The first piece is nonpositive, and the zero-mass identity shows that the second piece is strictly negative for a nonzero difference. The identity applies because the absolute log integrals of the two laws and their cross integral are finite, the latter by boundedness of the semicircle density. Laws with energy $-\infty$ cannot maximize.

To evaluate the variation constant at zero, differentiate

$$
\int |y|^s\,d\sigma(y)=\frac2\pi\,\mathrm B\!\left(\frac{s+1}{2},\frac32\right)
$$

at $s=0$. The derivative is $-\log2-1/2$, by the beta integral's gamma formula. Thus the variation constant is $-1-2\log 2$. With $\int x^2\,d\sigma=1/4$ this gives $E_0(\sigma)=-3/4-\log 2$.

Choose the polynomial displacement and its divided difference

$$
p(x)=\frac{x}{12}-\frac{x^3}{3},
\qquad q(x,y)=\frac1{12}-\frac{x^2+xy+y^2}{3},
\qquad U_\rho(x)=x+\rho p(x).
$$

On any fixed compact interval $U_\rho$ is increasing for sufficiently small $\rho$. For $x\ne y$ the transported logarithm differs from the original logarithm by $\log(1+\rho q(x,y))$. The function $q$ is bounded there including on the diagonal. Let $U_{\rho\#}\eta$ denote the pushforward of a symmetric law $\eta$ by $U_\rho$. Taylor expansion gives

$$
\mathcal E_\rho(U_{\rho\#}\eta)=E_0(\eta)+\frac{\rho}{12}
+\rho^2\big(E_2(\eta)+C(\eta)\big)+O(\rho^3),
$$

where

$$
C(\eta)=-\tfrac12\iint q(x,y)^2\,d\eta(x)d\eta(y)
-2\int p(x)^2\,d\eta(x)
+\int g'(x)p(x)\,d\eta(x).
$$

In fact the coefficient of $\rho$ before simplification is $\iint q\,d\eta\,d\eta-4\int xp\,d\eta+\int g\,d\eta$. For symmetric laws the coefficients of the second and fourth moments cancel identically, leaving $1/12$. The remainder is uniform on a fixed compact set by boundedness of $q$ and the polynomial Taylor remainders.

By confinement we can choose a fixed symmetric interval whose image under $U_\rho$ contains the actual support. Pull back the maximizing law to it and call the resulting law $\eta_\rho$. As a lower trial use $U_{\rho\#}\sigma$, which obeys the scaled cap because $U_\rho'$ is bounded below by $1/2$ on the semicircle support and $\sigma$ has bounded density. The upper formula at $\eta_\rho$ and lower formula at $\sigma$ give $E_0(\eta_\rho)\ge E_0(\sigma)-O(\rho^2)$. On this compact interval $E_0$ is upper semicontinuous by continuous truncation of the log kernel from below followed by decreasing the truncation level. Each weak limit of $\eta_\rho$ must be $\sigma$ by uniqueness. The terms $E_2$ and $C$ are continuous for weak convergence on the interval as they are polynomial moments. Since $E_0(\eta_\rho)\le E_0(\sigma)$, the matching upper and lower bounds now give

$$
\max \mathcal E_\rho=E_0(\sigma)+\frac{\rho}{12}
+\rho^2\big(E_2(\sigma)+C(\sigma)\big)+o(\rho^2).
$$

Direct beta integrals give the moments $1/4$, $1/8$ and $5/64$ in degrees two, four and six. Thus $E_2(\sigma)=5/32-1/6$. The three terms of $C(\sigma)$ are $-1/72$, $-1/144$ and $1/24$, giving $C(\sigma)=1/48$.

Restoring the subtracted constants gives

$$
B(\rho)+\rho\log2+\tfrac12\rho^2\log\rho
=(\log2+3/4)\rho^2+\rho^3/6-\rho^4/24+O(\rho^5).
$$

The quadratic term cancels $\rho^2 E_0(\sigma)$. The cubic coefficient is $1/6+1/12=1/4$. The quartic coefficient is $-1/24+5/32-1/6+1/48=-1/32$.

## Verification

The verification record binds the written proof and its independent finite checks at tag v1.76.0. [Verification record](https://github.com/Toolbloxindex/solved-problems/blob/v1.76.0/results/a181196-growing-height/WrittenVerification.json) · [Independently reviewed proof](https://github.com/Toolbloxindex/solved-problems/blob/v1.76.0/results/a181196-growing-height/PROOF.md) · [Earlier square-root-height proof](https://github.com/Toolbloxindex/solved-problems/blob/73294deceb79ead94da106b88ac571fda0b2f9ee/results/a181196-growing-height/PROOF.md)
