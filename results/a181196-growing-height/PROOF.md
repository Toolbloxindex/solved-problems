# The multiplicative correction for Hardin’s tableaux

Let $T(r,n)$ count fillings of an $r$ by $n$ rectangle by $1,\ldots,rn$, each used once, that increase to the right, down, down-left and down-right whenever both cells exist. Let $H(r,n)$ be the count with only rightward and downward comparisons. Put $R(r,n)=4^{\binom r2}T(r,n)/H(r,n)$. All logarithms are natural. [Hardin’s array, OEIS A181196](https://oeis.org/A181196/internal)

For every sequence of positive integers $r=r(n)$ with $n\to\infty$ and $r/\sqrt n\to c\in[0,\infty)$,

$$
R(r,n)\exp\left(-\frac{r^3-r}{4n}\right)\longrightarrow e^{-c^4/32}.
$$

There are also absolute constants $C,\eta>0$ such that for all sufficiently large $n$ and $1\le r\le\eta n$,

$$
\left|\log R(r,n)-\frac{r^3-r}{4n}\right|\le C\frac{r^4}{n^2}.
$$

The preceding work gives the leading logarithmic equivalent on the growing sublinear range. The absolute error and the multiplicative constant require finer estimates. [Earlier published proof](https://github.com/Toolbloxindex/solved-problems/blob/ba0e18361457fc26ec034db64c70dc8655a96577/results/a181196-growing-height/PROOF.md)

## A strict cut and the boundary rows

Cut each restricted tableau at an independent rank with law $\mathrm{Bin}(rn,1/2)$ and give it total weight one. The cut row lengths decrease weakly, and any adjacent tie consists of two zeros or two lengths equal to $n$. Adding a cell in a lower row requires the cells immediately above it and above it to its right, wherever present. Conversely, enforcing these conditions and the row order at every addition suffices for all four directions. Before a cut with distinct lengths $`x_1>\cdots>x_r`$, the prefixes have strictly decreasing positive lengths. They form chains of straight shifted diagrams. Rotating the unfilled cells gives the same rule for the decreasing complement lengths $`n-x_r,\ldots,n-x_1`$. The shifted hook formula for the two pieces gives the following weighted count after cancellation of the rank factorials, where $\Delta(x)$ is the Vandermonde product.

$$
\frac{(rn)!}{2^{rn}(n!)^r}
\frac{\Delta(x)^2\prod_i\binom n{x_i}}
     {\prod_{i<j}(x_i+x_j)(2n-x_i-x_j)}.
$$

For an ordinary rectangle of width $m=n-r+1\ge0$, a cut with law $\mathrm{Bin}(rm,1/2)$ has lengths $`x_i-r+i`$. This bijects its cut shapes with the distinct site subsets of $0,\ldots,n$. The ordinary dimension formula gives the same Vandermonde and binomial factors with scalar $(rm)!/(2^{rm}(n!)^r)$ and no pair denominator. Write $\mathbb E$ for the resulting probability law on subsets and $`y_i=x_i-n/2`$. The ordinary cut rank minus $rm/2$ equals $`p_1=\sum_i y_i`$. Let $S(r,n)$ be the strict contribution to $R(r,n)$. The ordinary hook formula then gives

$$
\begin{aligned}
S(r,n)&=P_r\,\mathbb E F,\\
P_r&=\prod_{i=0}^{r-1}\prod_{j=0}^{r-2}(1+(i-j)/n),\\
F&=\prod_{i<j}\left(1-(y_i+y_j)^2/n^2\right)^{-1}.
\end{aligned}
$$

Here $`4^{\binom r2}2^{rm-rn}=1`$, and $`(x_i+x_j)(2n-x_i-x_j)=n^2-(y_i+y_j)^2`$ accounts for the powers of $n$ in the prefactor. [Shifted strip and hook formulas](https://arxiv.org/abs/1506.07256) · [2017 cut decomposition](https://doi.org/10.1016/j.laa.2017.05.027) · [Ordinary binomialized rectangle](https://arxiv.org/abs/2111.12426)

A tied cut forces the top row to be full or the bottom row to be empty. For each fixed restricted tableau on the remaining rectangle, there are at most $\binom jn$ ways to insert the removed row’s labels when they all lie in the first $j$ labels. Averaging over the cut gives $2^{-n}\binom{rn}n$, since $\binom{rn}j\binom jn=\binom{rn}n\binom{rn-n}{j-n}$. For an empty row use the suffix. The ordinary hook formula gives

$$
0\le R(r,n)-S(r,n)\le\beta_r R(r-1,n),\qquad
\beta_r=2^{1-n}4^{r-1}\binom{n+r-1}{r-1}.
$$

The coefficients increase in $r$. For small fixed $\eta>0$ there is a fixed $b>0$ with $`\beta_r\le e^{-bn}`$ uniformly for $2\le r\le\eta n$. This follows from $\binom Nk\le(eN/k)^k$ and $u\log(e(1+u)/u)\to0$ as $u\downarrow0$.

## Quadratic moments and the uniform logarithmic bound

Let $J$ be multiplication by $y=x-n/2$ in the orthonormal polynomial basis for $2^{-n}\binom nx$. It has diagonal zero and edge $`a_j=\sqrt{j(n+1-j)}/2`$ between degrees $j-1$ and $j$. To obtain the recurrence, take the sum of all products of $j$ distinct independent symmetric signs, normalized by $\sqrt{\binom nj}$. Multiplication by half their sum changes the degree by one. Each product of degree $j+1$ has $j+1$ preimages and each of degree $j-1$ has $n-j+1$. Products of different subsets are orthogonal, and the sums are functions of the number of positive signs.

Write $`p_k=\sum_i y_i^k`$. On the exterior power of degree $r$, the statistic $`p_2`$ is represented by the sum of the one-coordinate operators $`J^2`$. Its moments are matrix elements at the unit wedge of degrees $0,\ldots,r-1$. The squared position coordinates of that wedge give the Vandermonde-weighted law. Order wedge degrees by parity and then by degree within each parity. The off-diagonal moves for $`J^2`$ jump by two, so they have positive exterior sign. Replacing each $`a_j`$ by the Gaussian Hermite edge $\sqrt{nj}/2$ weakly increases all nonnegative matrix entries and allows extra paths. Each moment uses only finitely many paths. In the Gaussian ensemble the radial integral with density proportional to $`\Delta(y)^2\exp(-2p_2/n)`$ gives $`p_2\stackrel{d}{=}(n/4)\chi^2_{r^2}`$. The $r^2$ degrees of freedom come from the dimension $r$ and the degree $r(r-1)$ of the squared Vandermonde. Hence for all integers $k\ge0$,

$$
\mathbb E p_2^k\le (n/4)^k\prod_{h=0}^{k-1}(r^2+2h).
$$

Summing the nonnegative terms gives $`\mathbb E e^{t p_2}\le (1-nt/2)^{-r^2/2}`$ for $0\le t<2/n$. The trace for $`p_2`$ and the rank law for $`p_1`$ give

$$
\mathbb E p_2=\sum_{i=0}^{r-1}(a_i^2+a_{i+1}^2)
=\frac{nr^2}{4}-\frac{r(r-1)(2r-1)}{12},
\qquad \mathbb E p_1^2=\frac{rm}{4}.
$$

For $r\ge2$ put $`U=(r-2)p_2/n^2`$ and $`V=p_1^2/n^2`$. Expanding squares gives $`U+V=\sum_{i<j}(y_i+y_j)^2/n^2`$. Fix $A\ge8$ and put $`L=A\sqrt{nr}`$. Shrink $\eta$ so that $L<n/4$. For a pair with both absolute coordinates at most $L$, its log factor is at most $1+C_0r/n$ times its quadratic term, for a fixed $`C_0`$. If the larger absolute coordinate is between $L$ and $n/4$, use $`-\log(1-z)-z=O(z^2)`$ on $0\le z\le1/4$ to charge the excess to a site attaining the larger value. If the pair touches an extreme site with $|y|>n/4$, charge the entire log factor to the extreme sites. At distinct sites $x,z$ the reciprocal is at most $n/|x-z|$, since $x+z$ and $2n-x-z$ are both at least $|x-z|$ and one is at least $n$. Each positive distance occurs at most twice, so the product of factors touching one site is at most $(2n)^{r-1}/(r-1)!$. Thus

$$
U+V\le\log F\le (1+C_0 r/n)(U+V)+\sum_i g(y_i),
$$

where $g$ is zero on $|y|\le L$, $`C_1 r y^4/n^4`$ on $L<|y|\le n/4$ for a fixed $`C_1`$, and $`D_r=\log((2n)^{r-1}/(r-1)!)`$ outside.

Let $\rho(x)$ denote the occupation probability, $v=y^2/n$, and $P$ the projection onto the first $r$ polynomial degrees. By the one-point formula for the squared-determinant law, the expected sum of $`y_i^{2k}`$ is $`\mathrm{tr}(P J^{2k}P)`$. A path starting below $r$ uses edges indexed at most $r+2k$, so the trace is at most $`r[n(r+2k)]^k`$, by bounding the edges and counting at most $2^{2k}$ paths per starting point. For $u\ge\max(32,16r)$ set $`k=\lfloor u/16\rfloor`$. Then $r+2k\le3u/16$ and $k\ge u/32$. Markov’s inequality gives

$$
\sum_{v\ge u}\rho(x)\le r e^{-au},\qquad a=\log(16/3)/32.
$$

For $q=1,2$ and a sufficiently small common $\eta$, the middle sites obey $`3qg(y)\le av/2`$. Thus $`e^{3qg(y)}-1\le 3q C_1(r/n^2)v^2 e^{av/2}`$ there. The tail bound above $`u_0=A^2r`$ gives an $O(r)$ bound on the occupation sum weighted by $`v^2e^{av/2}`$. Its boundary term is bounded by $`r u_0^2e^{-au_0/2}`$ and the derivative term by the integral of $`r(2u+au^2/2)e^{-au/2}`$. On extreme sites the occupation sum is at most $`r e^{-an/16}`$ and $`3qD_r\le an/32`$ after decreasing $\eta$, since $`D_r\le(r-1)\log(2en/(r-1))`$. By Cauchy–Binet the expectation of a product of one-site weights equals the determinant of multiplication by the weight compressed to $P$. The weight $`e^{3qg}`$ gives the identity plus a positive semidefinite compression. Applying $\log(1+z)\le z$ to its eigenvalues gives

$$
\log\mathbb E\exp\left(3q\sum_i g(y_i)\right)
\le\sum_x\rho(x)(e^{3qg(y)}-1)=O(r^2/n^2).
$$

The cut rank gives $`\mathbb E e^{h p_1}=\cosh(h/2)^{rm}\le e^{rmh^2/8}`$. Substitute $`h=\sqrt{2t}Z/n`$ for an independent standard normal $Z$ and integrate to obtain $`\mathbb E e^{tV}\le(1-trm/(2n^2))^{-1/2}`$ when $0\le trm/(2n^2)<1$. Apply Hölder with three equal exponents to the upper bound on $`F^q`$. With $t=3q(1+C_0r/n)$ the quadratic and rank-square estimates give

$$
\begin{aligned}
\tfrac13\log\mathbb E e^{tU}
&\le -\tfrac{r^2}{6}\log(1-t(r-2)/(2n))
= q\frac{(r-2)r^2}{4n}+O(r^4/n^2),\\
\tfrac13\log\mathbb E e^{tV}
&\le -\tfrac16\log(1-trm/(2n^2))
= q\frac{r}{4n}+O(r^2/n^2).
\end{aligned}
$$

These expansions are uniform on $2\le r\le\eta n$. Jensen and $`\log F\ge U+V`$ give the matching first-order lower bound for $q=1$ from the exact means. The prefactor satisfies

$$
\log P_r=\frac{\binom r2}{n}-\frac{r(r-1)(r^2-r+1)}{12n^2}+O(r^5/n^3).
$$

The sum of the offsets $i-j$ is $\binom r2$. Their sum of squares equals $r(r-1)(r^2-r+1)/6$, and the sum of absolute cubes is $O(r^5)$. It follows that $`\log S(r,n)=(r^3-r)/(4n)+O(r^4/n^2)`$. By iteration $`R(r,n)\le\max_{1\le s\le r}S(s,n)/(1-\beta_r)`$. The upper estimate $(s^3-s)/(4n)+Cs^4/n^2$ increases in $s$. Together with $`R(r,n)\ge S(r,n)`$, $S(1,n)=R(1,n)=1$ and exponential smallness of $\beta_r$, this proves the uniform claim. In particular the limit at $c=0$ follows even for bounded or nonmonotone heights.

## The centered quadratic statistic

Suppose $r\to\infty$ and $r/n\to0$. We show that $`X=(p_2-\mathbb E p_2)/(nr)`$ converges in distribution to a centered normal with variance $1/8$. The proof uses the two parity classes in the exterior matrix. [General recurrence-matrix fluctuation theorem](https://arxiv.org/abs/1309.6224) · [Young lattice commutation relation](https://math.mit.edu/~rstan/pubs/pubfiles/77.pdf)

Within one parity write its ordered occupied degrees as $`\epsilon+2j_1,\ldots,\epsilon+2j_s`$, where $`0\le j_1<\cdots<j_s`$. The numbers $`j_i-(i-1)`$ are nonnegative and weakly increasing. Read them backwards to form a partition. The initial wedge corresponds to a pair of empty partitions. Each double jump adds or removes one box from one of the partitions. For a fixed moment order $k$, walks starting at this pair use only partitions with at most $k$ boxes in total. Both finite parity classes contain all those states for large $r$ and $n/r$, since their initial occupations and the room beyond their last occupied degrees both diverge.

The matrix of the centered statistic has off-diagonal entries $`a_{j+1}a_{j+2}/(nr)`$ for a jump from degree $j$ to $j+2$. Every participating jump starts within a bounded distance of $r$, with a bound depending on $k$, since only the last $k+1$ particles in each parity can contribute to a change. Each such entry tends to $1/4$. The diagonal equals the change from the initial wedge in the sum of $`a_j^2+a_{j+1}^2`$, divided by $nr$. Each box changes one degree by two, and hence this sum by $O(n)$, so the centered diagonal is $O(k/r)$. Every fixed moment therefore tends to the empty-state moment of $(A+B)/4$, where $A$ adds one box to either partition and $B$ removes one box.

On one Young lattice, removing after adding minus adding after removing is the identity. The off-diagonal terms cancel via union and intersection of the two diagrams. The diagonal difference is the number of addable corners minus removable corners, which is one. Across the two partitions the operators commute, so $BA-AB=2I$. For the empty pair $e$ one has $Be=0$. In formal power series,

$$
e^{t(A+B)/4}e=e^{t^2/16}e^{tA/4}e.
$$

Indeed, differentiating the right-hand side and using $`Be^{tA/4}e=(t/2)e^{tA/4}e`$ gives $(A+B)/4$ times that series, with initial value $e$. Its empty-state coefficient is $`e^{t^2/16}`$. This is the moment generating series of $N(0,1/8)$. Since the normal law is determined by its moments, the moment convergence proves the distributional limit.

## The four constant terms

Assume $r/\sqrt n\to c>0$. For any fixed positive integer $j$, Cauchy–Binet with the site weight $`e^{t y^j}`$ gives the mean trace and the variance,

$$
\mathbb E p_j=\mathrm{tr}(P J^jP),\qquad
\mathrm{Var}(p_j)=\|(I-P)J^jP\|_{\mathrm{HS}}^2=O_j((nr)^j).
$$

For the bound, only the last $j$ degrees below $r$ can cross the projection in $j$ steps. Each corresponding path has length $j$, stays within $O(j)$ of $r$, and uses edges $`O_j(\sqrt{nr})`$. The fourth-power trace sums the following terms for $i=0,\ldots,r-1$, with absent edges zero.

$$
(a_i^2+a_{i+1}^2)^2+a_{i-1}^2a_i^2+a_{i+1}^2a_{i+2}^2.
$$

Substituting the edge values gives leading sum $`(6/16)n^2\sum_{i<r}i^2`$ and error $`O(n^2r^2+nr^4)`$. The mean and variance estimates give convergence in probability of $`p_2/(nr^2)`$ to $1/4$ and $`p_4/(n^2r^3)`$ to $1/8$.

With probability tending to one all absolute coordinates are at most $`A\sqrt{nr}`$ by the one-point tail bound. On that event the terms beyond the quartic ones in $\log F$ have total size $`O(r^5/n^3)=o(1)`$ by summing the cubic remainder in the squared pair sums divided by $n^2$. The quartic sum is

$$
\sum_{i<j}(y_i+y_j)^4=(r-8)p_4+4p_1p_3+3p_2^2.
$$

The rank variance gives $`p_1=O_{\mathbb P}(\sqrt{nr})`$ and on the same event $`|p_3|\le r A^3(nr)^{3/2}`$. Thus the mixed term divided by $n^4$ tends to zero in probability. Also $V\to0$ in probability. The fourth moment and the square of the quadratic statistic give

$$
\log F-U-V\longrightarrow\tfrac12(1/8+3/16)c^4=5c^4/32
$$

in probability. The preceding normal limit gives $`U-\mathbb E U=(r(r-2)/n)X\Rightarrow N(0,c^4/8)`$. The bound for $q=2$ gives a uniform upper bound on $`\log\mathbb E F^2-2\mathbb E U`$. Thus $`F\exp(-\mathbb E U)`$ is bounded in $L^2$ and is uniformly integrable. Taking the expectation of the limiting exponential and using the normal moment generating function gives

$$
\log\mathbb E F=\mathbb E U+\frac{5c^4}{32}+\frac{c^4}{16}+o(1).
$$

The exact quadratic mean contributes $`\mathbb E U=(r-2)r^2/(4n)-c^4/6+o(1)`$. The prefactor contributes $`\log P_r=\binom r2/n-c^4/12+o(1)`$. Their leading terms differ from $(r^3-r)/(4n)$ by $-r/(4n)=o(1)$. The constant contributions sum to

$$
\left(-\frac16-\frac1{12}+\frac5{32}+\frac1{16}\right)c^4=-\frac{c^4}{32}.
$$

Finally $`\log R(r-1,n)=O(\sqrt n)`$ by the proved uniform bound. Thus $`\beta_r R(r-1,n)`$ tends to zero exponentially. The strict contribution is bounded below by $`P_r`$, whose logarithm is bounded at this scale. Hence $`\log R-\log S\to0`$. This proves the limit for $c>0$ and completes the proof.

## Exact finite controls

For an even-sized subset of sites, Schur’s Pfaffian identity converts the two factors with entries $(y-x)/(x+y)$ and $(y-x)/(2n-x-y)$ into the respective products over the unordered pairs of distinct sites. Multiplying multiplies the two Vandermondes, and putting $\sqrt{\binom nx}$ on the row and column of each site in both matrices puts one factor of $\binom nx$ in the product of the two Pfaffians. If $A,B$ are the resulting skew matrices, the polynomial of paired minors, with the size-$2k$ minors weighted by $t^k$, is the square root of $\det(I-tAB)$ with constant term one. Indeed it is the block Pfaffian with diagonal blocks $sA,-sB$ and off-diagonal blocks $I,-I$, divided by its sign at $s=0$, with $t=s^2$. Expanding the paired minors or squaring that block Pfaffian gives the two descriptions. The program uses integer scales and a simultaneous diagonal similarity to implement the trace calculation. [Okada, Schur’s identity and Lemma 3.1](https://arxiv.org/pdf/1706.01029)

For an odd-sized site subset adjoin a last site whose entry against each original site is one in both matrices before weight and scale. Schur’s product then applies by sending the extra variable to infinity. For the reflected matrix, reflecting $x$ to $n-x$ reverses the numerator. Negating that skew matrix and changing the sign at the auxiliary row and column gives the stated border. If the physical subset has size $2k-1$, the two sign changes multiply the Pfaffian by $(-1)^{k+1}$, which equals the sign from reversing all physical pair numerators. The difference between the two minor-sum coefficients with and without the border selects exactly the subsets containing the added site. The companion checks both parities against a direct subset sum and a dynamic program on the original four-direction poset. The scale checks use rounded logarithms of exact strict contributions. The proof above supplies the asymptotic control of tied cuts and the limiting law. [Finite checks](critical_checks.py)
