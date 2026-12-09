# Signed hard-edge kernels for Ginibre congruence and a disproof of Kieburg's Conjecture 5.1

Tomás Correia · Independent researcher · www.tomdco.com

9 December 2026 · Version 2.0

## Abstract

We derive the limiting eigenvalue correlation kernel near zero for congruence of a Hermitian population by a fixed product of square complex Ginibre matrices under convergence of the signed sum, sum of squares, and ordered extremes of the reciprocal population eigenvalues. We construct an infinite family of full-rank polynomial populations with the same nonzero limiting Green value, the same limiting signed reciprocal sum, and vanishing largest absolute reciprocal. Their limiting density under congruence by one Ginibre matrix is strictly positive on a negative interval where the proposed kernel is zero. This disproves Kieburg’s Conjecture 5.1 under its stated hypotheses. We also give a positive-definite counterexample and prove the proposed formula for every fixed interior shift of a weight-one Jacobi population when the square Pólya weights satisfy the stated Mellin conditions and converge in square-integral norm. The proofs use interpolation, contour integration, and bounds on the Jacobi projection kernel. They have independent AI mathematical review.

## 1. Introduction

A square complex Gaussian matrix can create a hard edge at zero when it acts by congruence on a Hermitian population. Mario Kieburg computed the limiting kernel for a shifted Gaussian unitary population and proposed a formula depending on the limiting population Green function for general polynomial ensembles. He also asked whether one could obtain a determinantal limit for fixed Hermitian populations. The finite-dimensional kernel for a fixed invertible Hermitian population is due to Kieburg. Grigori Olshanski and Anatoly Vershik identified the reciprocal product that occurs in our answer, in characteristic-function form, in their classification of limits of finite corners of Haar orbits. We use this product to compute the limiting eigenvalue kernel of the congruence. [Kieburg, Theorem 3.2 and §5](https://arxiv.org/abs/1909.04593v4) · [Kieburg, Theorem IV.5 and Corollary IV.6](https://arxiv.org/abs/1908.09408v2) · [Olshanski and Vershik, Theorem 4.1 and Eqs. (4.8)–(4.9)](https://arxiv.org/abs/math/9601215)

Walid Hachem, Adrien Hardy and Jamal Najim obtain a Bessel limit for positive correlated complex Wishart matrices when the normalized covariance eigenvalues stay bounded above and away from zero. Dang-Zheng Liu obtains different signed kernels for a Gaussian population with a two-group external source, including a quadratic phase in the supercritical regime. The results below allow general deterministic signed inverse spectra with finite reciprocal parameters and give a polynomial population with a nonzero, real macroscopic Green value in which the residual quadratic term affects the sign of the limiting spectrum. [Hachem, Hardy and Najim, Assumptions 1–2 and Proposition 6.1](https://arxiv.org/abs/1409.7548v2) · [Liu, Theorem 3 and Eq. (1.16)](https://arxiv.org/abs/1706.06189)

Fix a positive integer $m$. Let $G_n=X_{m,n}\cdots X_{1,n}$, where the factors are independent $n\times n$ matrices with independent standard complex Gaussian entries of variance one. Let $H_n$ be an independent Hermitian population with distinct nonzero eigenvalues $h_{1,n},\ldots,h_{n,n}$, and write $b_{j,n}=1/h_{j,n}$. Use $b_{j,n}^+$ for the positive reciprocals in decreasing order, padded with zeros, and $b_{j,n}^-$ for the negative reciprocals in increasing order, padded with zeros. Suppose
$$
\sum_{j=1}^n b_{j,n}\longrightarrow \tau,\qquad
\sum_{j=1}^n b_{j,n}^2\longrightarrow v,\qquad
b_{j,n}^\pm\longrightarrow b_j^\pm\quad\text{for each }j\ge1.
\tag{1}
$$
In the random case the limits in (1) are deterministic and the convergence is in probability. Let
$$
\delta=v-\sum_{j\ge1}\big((b_j^+)^2+(b_j^-)^2\big),\qquad
F(u)=e^{-\tau u-\delta u^2/2}
 \prod_{j\ge1}\prod_{\epsilon\in\{+,-\}}(1-b_j^\epsilon u)e^{b_j^\epsilon u}.
\tag{2}
$$
The sum is at most $v$, and the product converges locally uniformly to an entire function.

Let $U$ be the product of $m-1$ independent rate-one exponentials, with $U=1$ for $m=1$. For $\operatorname{Re}z>0$ define
$$
\omega_m(z)=\mathbb E[U^{-1}e^{-z/U}].
$$
On the positive real axis this is the density of a product of $m$ independent rate-one exponentials. Its Mellin transform is $\Gamma(s)^m$ for $\operatorname{Re}s>0$. Use $[u^k]$ for the Taylor coefficient of degree $k$ at zero.

**Theorem 1.** Suppose $H_n$ is deterministic and satisfies (1). For real $x,y$ with $y\ne0$, let $\sigma=\operatorname{sign}(y)$. For any sufficiently small $\eta>0$, set
$$
K_{F,m}(x,y)=
 \frac{1}{2\pi i}
 \int_{\sigma\eta-i\infty}^{\sigma\eta+i\infty}
 \frac{\omega_m(y/w)}{w^2F(w)}
 \sum_{k=0}^\infty \frac{x^k}{(k!)^m}
 [u^k]\frac{F(u)}{1-u/w}\,dw.
\tag{3}
$$
The integral converges absolutely and is independent of the sufficiently small choice of $\eta$. The finite correlation kernel of $G_nH_nG_n^*$ given by polynomial interpolation in the population eigenvalues converges to (3) locally uniformly on $\mathbb R\times(\mathbb R\setminus\{0\})$. The eigenvalue processes in the original coordinates converge vaguely in law on $\mathbb R$ to a simple determinantal point process with kernel (3) and no atom at zero.

The conclusions about the process also hold for random $H_n$ satisfying (1) if $|\sum_j b_{j,n}|+\sum_j b_{j,n}^2$ is bounded by a deterministic constant, uniformly in $n$ almost surely. Under this bound, if the population is a polynomial ensemble with absolutely integrable moments of its defining weights through degree $n-1$, then its finite product kernel in Kieburg’s Eq. (61) converges locally uniformly to (3). Here Eq. (61) is represented by the finite transform of the canonical polynomial kernel, with continuous second coordinate off zero for the product. [Kieburg, Eq. (61)](https://arxiv.org/abs/1909.04593v4)

**Theorem 2.** For every $\delta>0$ there is a sequence of full-rank Hermitian polynomial ensembles such that the empirical spectral laws of $H_n/n$ converge almost surely to the uniform probability measure on $[1,5/4]$, and
$$
\max_j |h_{j,n}^{-1}|\longrightarrow0,\qquad
\sum_j h_{j,n}^{-1}\longrightarrow r=4\log(5/4),\qquad
\sum_j h_{j,n}^{-2}\longrightarrow \delta
\tag{4}
$$
almost surely. For congruence by one square complex Ginibre factor, the limiting one-point density has the strictly positive negative-side boundary value
$$
\lim_{y\uparrow0}K_{F,1}(y,y)
 =\mathbb E(-Z)_+,\qquad Z\sim N(r,\delta),
\tag{5}
$$
where $t_+=\max(t,0)$. When $\delta=1$, the limiting expected number of eigenvalues in $(-1/5000,-1/10000)$ is at least $1/2{,}000{,}000$. For a positive-definite polynomial population with the same macroscopic law and the same limiting signed reciprocal sum, the density is identically zero at negative arguments. The negative diagonal predicted by Kieburg’s Eq. (130) is zero for this macroscopic law, so (5) also contradicts that diagonal on an interval of negative arguments. [Kieburg, Conjecture 5.1 and Eq. (130)](https://arxiv.org/abs/1909.04593v4)

**Theorem 3.** Fix $c\in(-1,1)$. Let $A_n$ be a unitarily invariant Hermitian matrix whose joint eigenvalue density on $[-1,1]^n$ is proportional to $\prod_{i<j}(u_i-u_j)^2$, and set $H_n=n(A_n-cI_n)$. Let $G_n$ be an independent square complex multiplicative Pólya matrix whose weight $\omega_n$ satisfies Kieburg’s Assumptions 2.2, including the Mellin convergence in Eq. (14) and the bounds (15)–(16). Suppose $\omega_n$ converges in $L^2(0,\infty)$ to a function $\omega$. Put $b=(1-c^2)^{-1/2}$. The finite correlation kernel $\widetilde K_n$ of $G_nH_nG_n^*$ given by Kieburg’s Eq. (61) with the orthogonal-polynomial input kernel converges locally uniformly on $\mathbb R\times(\mathbb R\setminus\{0\})$ to

$$
K(x,y)=\frac1{2\pi}\int_{-b}^{b} J_\omega^{(\infty)}(-ixt)K_\omega^{(\infty)}(yt)\,dt,
\tag{J1}
$$

where $J_\omega^{(\infty)}$ and $K_\omega^{(\infty)}$ are the functions in Eqs. (19) and (26) of Kieburg’s paper, the latter evaluated by continuation to the real axis away from zero. The limiting Green value is $ib$ in the convention of Conjecture 5.1. Thus (J1) is Eq. (130) for the stated inputs.

For example, the theorem applies when $G_n$ is standard square complex Ginibre, and when it is a product of any fixed positive number of independent standard square complex Ginibre matrices. The Jacobi shift $c$ is fixed independently of the size and can be any point in the interior of the limiting spectrum.

**Theorem 4.** There exist two sequences of positive-definite Hermitian polynomial ensembles $H_n$ and $H_n^0$ such that both empirical spectral measures of $H_n/n$ and $H_n^0/n$ converge almost surely to the uniform probability measure on $[1,5/4]$. Let $X_n$ be independent of both and have independent standard complex Gaussian entries with $\mathbb E|X_{ij}|^2=1$. Write $N_n$ and $N_n^0$ for the numbers of eigenvalues in $(1/128,1/16)$ of $X_nH_nX_n^*$ and $X_nH_n^0X_n^*$, respectively. Then

$$
\limsup_{n\to\infty}\mathbb E N_n\le \frac1{32},
\qquad
\inf_{n\ge3}\Pr(N_n^0\ge 1)\ge\frac{131}{3200}>\frac1{32}.
$$

For $X_nH_nX_n^*$, the pointwise limiting kernel asserted in Conjecture 5.1 is impossible. In fact its diagonal integrates to at least $315/8192$ on the same interval.

Theorem 3 was published on 9 December 2026. Its proof uses a direct Legendre projection bound to pass the bulk sine limit through the finite product kernel. Theorem 4 gives a different counterexample using positive-definite populations whose smallest population eigenvalues tend to zero. [Correia, Theorem 1](https://doi.org/10.5281/zenodo.24999304)

We first turn the finite interpolation formula into an integral along a vertical line. An elementary bound on the reciprocal spectral product gives a common integrable majorant on that line. This allows passage to the limit and identifies the limiting point process. We then construct populations with matched opposite-sign eigenvalues and evaluate their negative-side density by Fourier inversion. We prove Theorem 3 by a complex-argument Legendre bound and Plancherel, and Theorem 4 by a rectangular Gaussian comparison and an inverse Gram identity.

## 2. Interpolation and the contour

Suppress the size index and put $F_n(u)=\prod_{j=1}^n(1-b_j u)$. Let $\ell_j$ be the Lagrange polynomial for $h_j$ among the population eigenvalues. The finite conditional kernel is
$$
K_n(x,y)=\sum_{j=1}^n
 \left(\sum_{k=0}^{n-1}\frac{x^k}{(k!)^m}[u^k]\ell_j(u)\right)
 |b_j|\omega_m(y b_j)\mathbf1_{y b_j>0},
\tag{6}
$$
where a term is defined as zero when the indicator vanishes. To see the normalization, the two determinant factors of the finite eigenvalue density can be taken to be the Vandermonde and the functions $q_j(y)=|b_j|\omega_m(y b_j)\mathbf1_{y b_j>0}$. These are the square, full-rank specialization of Kieburg’s fixed-population formula. The product of Ginibre factors has weight $\omega_m$ by multiplicative convolution. Since $\int y^kq_j(y)\,dy=(k!)^m h_j^k$, the transformed Lagrange polynomials are dual to these functions. This proves (6) in the claimed kernel convention. [Kieburg, Theorem IV.5 and Corollary IV.6](https://arxiv.org/abs/1908.09408v2) · [Förster, Kieburg and Kösters, Example 2.4(c) with zero exponent, Eq. (2.12) and Corollary 2.6(2)](https://arxiv.org/abs/1710.08794v4)

Define the entire function of $x,z$ given by
$$
A_n(x,z)=\sum_{k\ge0}\frac{x^k}{(k!)^m}[u^k]\frac{F_n(u)}{1-u z}.
$$
For $z$ on a compact set, Cauchy’s bound on a sufficiently small circle about $u=0$ proves local uniform convergence of the series. Write $D_n(z)=\prod_j(z-b_j)$. The function
$$
 \frac{\omega_m(y z) A_n(x,z)}{F_n(1/z)}
 =\omega_m(y z) A_n(x,z)\frac{z^n}{D_n(z)}
$$
is meromorphic in $\operatorname{Re}(y z)>0$. Its residue at $z=b_j$ in that half-plane is
$$
 b_j\omega_m(y b_j)\sum_{k=0}^{n-1}\frac{x^k}{(k!)^m}[u^k]\ell_j(u).
$$
Indeed, the function $F_n(u)/(1-u b_j)$ is the numerator of $\ell_j(u)$ in reciprocal coordinates, and $b_j^n/D_n'(b_j)=b_j/\prod_{l\ne j}(1-b_l/b_j)$.

Choose $\eta>0$ so that $\eta\max_j |b_j|<1/2$. Integrate the displayed meromorphic function counterclockwise on the circle with diameter from $0$ to $\sigma/\eta$, and multiply by $\sigma$ to replace $b_j$ by $|b_j|$ in its residues. To apply the residue theorem use the portion of the disk in $\sigma\operatorname{Re}z\ge\varepsilon$ and let $\varepsilon\downarrow0$. This gives the entire circle integral as an improper integral. In fact, for any $s>0$,
$$
 |\omega_m(z)|\le C_{m,s}(\operatorname{Re}z)^{-s},
 \qquad \operatorname{Re}z>0,
\tag{7}
$$
since $e^{-t}\le C_s t^{-s}$ and $\mathbb E U^{s-1}=\Gamma(s)^{m-1}$. The same representation gives holomorphy on the right half-plane by locally dominated integration. The clipping segment has length $O(\sqrt\varepsilon)$, its real part has magnitude $\varepsilon$, and $z^n/D_n(z)$ is bounded near zero at fixed $n$. Thus the segment contributes $O(\varepsilon^{1/2-s})$ for $0<s<1/2$. Under $w=1/z$ the positively oriented right circle maps to the downward line $\operatorname{Re} w=\eta$ and the left circle to the upward line $\operatorname{Re} w=-\eta$. The Jacobian $-1/w^2$ and the factor $\sigma$ give the upward integral in both cases. This proves (3) with $F_n$ in place of $F$.

## 3. Passage to the limit

Let $B$ be an upper bound for $|\sum b_{j,n}|+\sum b_{j,n}^2$. The positive and negative ordered tails after $L$ terms have maximal magnitude at most $\sqrt{B/(L+1)}$. On a fixed compact set of $u$ and for sufficiently large $L$, expand the logarithms of the remaining factors as
$$
\log(1-bu)+bu=-b^2 u^2/2+O(|bu|^3),
$$
using the Taylor branch at zero. The sum of the errors is bounded by a constant for the compact set times $B\sqrt{B/(L+1)}$. For each $L$, (1) gives convergence of the first $L$ factors of each sign and of the remaining sum of squares. Taking $L\to\infty$ proves local uniform convergence $F_n\to F$ and gives (2). The same proof applies along any deterministic spectra with the prescribed limits.

Choose $\eta\sqrt B<1/2$. For $w=\sigma\eta+it$ and real $b=b_{j,n}$,
$$
 |1-bw|\ge 1-\sigma\eta b>0.
$$
Since $-\log(1-a)\le a+2a^2$ on $|a|\le1/2$, multiplication gives
$$
 |F_n(w)|^{-1}\le\exp\!\left(\sigma\eta\sum_j b_{j,n}+2\eta^2\sum_j b_{j,n}^2\right).
\tag{8}
$$
This bound also holds for the limit with the sums replaced by $\tau$ and $v$, respectively, and precludes a zero on the integration lines. On $|u|=\eta/2$, the functions $F_n(u)$ are uniformly bounded. One can use the same Taylor estimate for $\log(1-bu)+bu$ on that disk. Since $|1-u/w|\ge1/2$, Cauchy’s estimate bounds $|[u^k]F_n(u)/(1-u/w)|$ by a constant times $(2/\eta)^k$. Therefore $A_n(x,1/w)$ is uniformly bounded for $x$ in any compact interval and converges there uniformly in $w$ on either line.

At $w=\sigma\eta+it$, we have $\operatorname{Re}(y/w)=|y|\eta/|w|^2$. By (7) and (8) the integrand in absolute value is at most a constant times $|y|^{-s}(\eta^2+t^2)^{-1+s}$ on compact sets of $x$, for $0<s<1/2$. This gives local uniform convergence to (3) for nonzero $y$. Finite kernels are independent of every admissible $\eta$, hence so is their limit. In addition, for each compact interval $J$ there is a uniform bound
$$
 |K_n(x,y)|,\ |K_{F,m}(x,y)|\le C_J |y|^{-s}
 \qquad (x,y\in J,\ y\ne0).
\tag{9}
$$

For the random case, convergence in probability of the countable parameters in (1) implies that every subsequence has a further subsequence on which they all converge almost surely. This follows by choosing a diagonal subsequence with summable failure probabilities for successively larger finite lists. The deterministic argument applies along these spectra with the common bound $B$. Thus the conditional kernels converge in probability locally uniformly, and (9) holds deterministically for them.

To pass to point processes, the mean mass on each compact interval is uniformly bounded by (9). This gives tightness for the vague topology on locally finite counting measures, by applying Markov’s inequality on a countable compact exhaustion. For each nonnegative continuous $f$ supported in a compact interval $J$, expand the finite Laplace functional using $\varphi=1-e^{-f}$. Its $k$th term is the integral of $(-1)^k\prod_i\varphi(y_i)\det[K_n(y_i,y_j)]_{i,j=1}^k/k!$. A column bound and Hadamard’s inequality bound that term in absolute value by
$$
 \frac{k^{k/2}}{k!}\left(C_J\int_J |y|^{-s}\,dy\right)^k.
$$
This bound is summable. We may therefore take limits in the expansion, including averaging the conditional kernel determinants for random populations. The resulting Laplace functionals determine all subsequential laws. The same expansion with $\prod_i(1+z g(y_i))$ in place of $\prod_i(1-\varphi(y_i))$, for compactly supported continuous $g$, converges locally uniformly for complex $z$. The bound gives uniform exponential moments of counts on compact sets by applying the expansion to indicators. Finite factorial moment integrals consequently converge to those of the limiting counting measure and are the determinants of (3), by polarization in $g$. Their densities imply both simplicity and zero expected mass at zero.

It remains to identify Eq. (61) for a random polynomial population. Write $V(u)=(1,u,\ldots,u^{n-1})^{\mathsf T}$ and let $f(h)$ be the column of its defining weights, with invertible moment matrix $M=\int f(h)V(h)^{\mathsf T}dh$. For a bounded test function $\varphi$, replace the Vandermonde column $V(h)$ by $V(h)+t\varphi(h)V(u)$. The derivative at $t=0$ of the integral of the product of the two determinants, divided by its normalization, is $\mathbb E\sum_j\varphi(h_j)\ell_j(u)$. Andréief’s identity expresses the same derivative as the derivative of
$$
 \frac{\det\big(M+t\int f(h)\varphi(h)V(u)^{\mathsf T}dh\big)}{\det M}.
$$
The latter derivative is $\int\varphi(h)V(u)^{\mathsf T}M^{-1}f(h)\,dh$. For fixed $y\ne0$, take $\varphi(h)=|h|^{-1}\omega_m(y/h)\mathbf1_{yh>0}$. This is bounded by (7), with $0<s<1$ for large $|h|$ and $s>1$ near zero. Dividing the coefficient of $u^k$ by $(k!)^m$ gives exactly Eq. (61) on the averaged polynomial kernel, because these factorials are the Mellin moments of $\omega_m$. The bound (9) and local uniform conditional convergence show that this averaged kernel converges locally uniformly. This completes the proof of Theorem 1.

## 4. An opposite-sign density with the same macroscopic Green value

Fix $\delta>0$. For large $n$, put $p_n=\lfloor\sqrt n\rfloor$, $N=n-2p_n$, and $L_n=\sqrt{2p_n/\delta}$. Use $2p_n$ intervals centered at $\pm(L_n+j/p_n)$, $1\le j\le p_n$, and $N$ intervals centered at $n(1+(j-1)/(4N))$, $1\le j\le N$. Take each interval of width $n^{-2}$. These intervals are disjoint and avoid zero for all sufficiently large $n$. For the finitely many remaining sizes use any disjoint positive intervals. With the intervals in increasing order, take their indicators as the defining weights of a polynomial ensemble. The Vandermonde times the indicator determinant is nonnegative, vanishes unless there is one eigenvalue per interval, and is strictly positive on the ordered product of intervals. It has finite positive integral. Independent Haar conjugation gives a unitarily invariant Hermitian population. [Kieburg, Definition IV.1(3), Eq. (50)](https://arxiv.org/abs/1908.09408v2)

The bulk intervals yield the uniform law on $[1,5/4]$ after division by $n$, with a signed reciprocal sum tending to $r$. Their squared reciprocals sum to $O(1/n)$. The near intervals have total empirical mass $2p_n/n\to0$. The paired signed reciprocals cancel at the interval centers, and the sum of all deviations from those values is $O(p_n n^{-2}/L_n^2)=o(1)$. Their squares sum to $2p_n L_n^{-2}(1+O(L_n^{-1}))\to\delta$, and the maximum magnitude of the reciprocals tends to zero. All bounds hold uniformly in the chosen points. This proves (4), and the parameters in (2) give $F(w)=e^{-rw-\delta w^2/2}$. Taking only the bulk intervals with $N=n$ gives the positive-definite comparison.

For $m=1$, the integral defining the kernel on the negative side extends continuously as $(x,y)$ approaches $(0,0)$ from $y<0$, because $|\omega_1(y/w)|\le1$ there and the majorant can be taken to be a constant times $|w|^{-2}$. At $x=0$ the Taylor sum equals one. Hence
$$
 \lim_{y\uparrow0}K_{F,1}(y,y)
 =\frac{1}{2\pi i}\int_{-\eta-i\infty}^{-\eta+i\infty}
     \frac{\mathbb E e^{wZ}}{w^2}\,dw .
$$
For real $z$, Fourier inversion of the integrable continuous function $t\mapsto e^{-\eta t}t\mathbf1_{t\ge0}$ with Fourier transform in the positive-exponent convention gives
$$
 \frac{1}{2\pi i}\int_{-\eta-i\infty}^{-\eta+i\infty}\frac{e^{wz}}{w^2}\,dw=(-z)_+ .
$$
Absolute interchange with expectation follows from $\mathbb E e^{-\eta Z}<\infty$ and integrability of $|w|^{-2}$. Since $\delta>0$, the normal law gives strictly positive expected negative part. Continuity implies positive density on some interval of negative arguments, and thus positive probability of an eigenvalue there for the limiting process. For the positive-definite comparison the finite processes are supported on the positive half-line. Both population Green functions have value $-r$ at zero in the convention of Conjecture 5.1, by taking the boundary value of the limiting macroscopic law. On the negative half-line the indicator in Eq. (130) vanishes and the imaginary Green part is zero. Ginibre’s Mellin transform $\Gamma(s)$ satisfies Kieburg’s ray conditions by sectorial Stirling asymptotics. Consequently the theorem contradicts the asserted diagonal for every $\delta>0$. [Kieburg, Assumptions 2.2, Eq. (80) and Conjecture 5.1](https://arxiv.org/abs/1909.04593v4) · [NIST DLMF, §5.11(i)](https://dlmf.nist.gov/5.11.i)

For the explicit bound when $\delta=1$, write $Z=r+Z_0$ with $Z_0$ standard normal. Since $0<r<1$, on $-2\le Z_0\le-3/2$ we have $(-Z)_+\ge1/2$. The normal density there exceeds $1/24$, since $e^2<8$ and $\sqrt{2\pi}<3$. Thus $\mathbb E(-Z)_+>1/96>1/100$. Shift the integration line for the limiting kernel to $\operatorname{Re}w=-1$. The strip between the two lines contains no pole and the Gaussian factor $e^{w^2/2}$ bounds the closing horizontal segments by a constant times $e^{-(\operatorname{Im}w)^2/2}$. The Taylor sum is bounded on these segments by Cauchy’s estimate on $|u|=\min(1,\eta)/2$, and the exponential $\omega_1(y/w)$ has modulus at most one.

On the new line choose $|u|=1/2$. We have $|F(u)|\le e^{5/8}<3$ and $|1-u/w|\ge1/2$. For $|x|\le1/4$, the Taylor sum in (3) therefore differs from one by at most $24|x|$, by dropping the positive factorial denominators and summing the geometric series starting at degree one. For negative $y$, $|e^{-y/w}-1|\le |y/w|\le |y|$ by integrating the exponential along the straight segment from zero to $-y/w$. The product of the Taylor sum and the exponential at $x=y$ therefore differs from one by at most $25|y|$. Also $|1/F(w)|\le e^{1/2}<2$ on the new line, and $\int_{\mathbb R}|-1+it|^{-2}dt=\pi$. Hence the density differs from $\mathbb E(-Z)_+$ by at most $25|y|$ there. It is at least $1/200$ for $-1/5000\le y<0$. Integrating over the stated interval proves the expected count bound. Local uniform convergence on its closure gives this bound for the limit of finite expected counts.

## 5. The bulk-shifted Jacobi kernel

The finite kernel transform is due to Kieburg, and the Jacobi sine limit is due to Kuijlaars and Vanlessen. Lubinsky’s bulk reproducing-kernel estimates give related control at complex arguments. We give a direct Legendre bound and use it to control the nonlocal part of Kieburg’s product transform. The Fourier representation of the sine kernel then evaluates the limit. [Kieburg, Eq. (61)](https://arxiv.org/abs/1909.04593v4) · [Kuijlaars and Vanlessen, Theorem 1.1](https://arxiv.org/abs/math-ph/0204006) · [Lubinsky, §2](https://doi.org/10.1007/s11854-008-0053-1)

### Jacobi kernel bounds

Write $I_n=[-n(1+c),n(1-c)]$ and $P_k$ for the Legendre polynomial with $P_k(1)=1$. The orthonormal polynomials for Lebesgue measure on $I_n$ are

$$
p_{n,k}(u)=\sqrt{\frac{2k+1}{2n}}P_k(c+u/n),\qquad
L_n(u,v)=\mathbf1_{I_n}(v)\sum_{k=0}^{n-1}p_{n,k}(u)p_{n,k}(v).
\tag{J2}
$$

Theorem 1.1(b) of Kuijlaars and Vanlessen, with the Jacobi parameters both zero and the modifying weight equal to one, gives local uniform convergence for real $u,v$ to

$$
S_b(u,v)=\frac{\sin(b(u-v))}{\pi(u-v)}
       =\frac1{2\pi}\int_{-b}^b e^{it(u-v)}\,dt.
\tag{J3}
$$

The diagonal has value $b/\pi$. The scale in their theorem is $n$ times the equilibrium density at $c$, which is $b/\pi$, giving (J3) in the coordinates of (J2). [Kuijlaars and Vanlessen, Theorem 1.1(a)–(b)](https://arxiv.org/abs/math-ph/0204006)

For any $M<\infty$ there is $C_M<\infty$, allowed to depend on $c$, such that

$$
\sup_{|u|\le M,\ u\in\mathbb C}\sum_{k<n}|p_{n,k}(u)|^2\le C_M.
\tag{J4}
$$

To prove this, use the integral of $(z+i\sqrt{1-z^2}\cos\theta)^k$ over $0\le\theta\le\pi$ divided by $\pi$ for $P_k(z)$, choosing the square root positive at $z=c$. The identity follows by summing the generating series inside the integral for small series parameter $q$, integrating the resulting geometric fraction to obtain $(1-2qz+q^2)^{-1/2}$, then comparing coefficients. For $z=c+u/n$, the base in the integrand differs from $c+i\sqrt{1-c^2}\cos\theta$ by at most $D_M/n$ on the whole interval for sufficiently large $n$. The modulus of the latter is $\sqrt{1-(1-c^2)\sin^2\theta}$. Hence the perturbed modulus is at most $1+D_M/n-\tfrac12(1-c^2)\sin^2\theta$. Its $k$th power is bounded by $e^{D_M}\exp[-\kappa k\sin^2\theta]$ with a constant $\kappa>0$ depending on $c,M$, since $k<n$. Using $\sin\theta\ge 2\min(\theta,\pi-\theta)/\pi$ gives $|P_k(c+u/n)|\le C'_M/\sqrt{k+1}$. The normalization in (J2) now gives (J4), after enlarging the constant for the finitely many remaining sizes.

By orthonormality the left side in (J4), before the supremum, is $\|L_n(u,\cdot)\|_{L^2(\mathbb R)}^2$. The convergence in (J3) also holds locally uniformly for complex $u$ and real $v$. Indeed, (J4) and Cauchy–Schwarz give boundedness on compact sets in these two arguments. For any convergent sequence $v_n\to v$ in a real compact set, the functions $L_n(\cdot,v_n)$ are entire and locally bounded, so any subsequence has a locally uniformly convergent subsequence. Its limit on the real axis is $S_b(\cdot,v)$ by (J3). The identity theorem fixes its values on the complex plane. This gives the asserted uniformity by compactness. Finally, $\|S_b(u,\cdot)\|_2$ is bounded on compact complex $u$ by the Fourier representation (J3) and Plancherel’s theorem.

### Passing to the product kernel

Use the Mellin transform $m_n(s)=\int_0^\infty t^{s-1}\omega_n(t)\,dt$. Write $m_\infty$ for its pointwise limit from Assumptions 2.2 and $\chi_n(z)=\sum_{j=0}^{n-1}z^j/m_n(j+1)$. We use the circle $|z|=1/2$ and write $\chi(z)=\sum_{j\ge0}z^j/m_\infty(j+1)$ there. The bound (15) gives a summable geometric majorant on this circle, so the coefficientwise convergence gives uniform convergence there. The choice of radius leaves the finite coefficient extraction unchanged.

In Eq. (61), change variables from the positive integration variable $a$ to $v=y/a$. This gives

$$
\widetilde K_n(x,y)=\frac1{2\pi i}\oint_{|z|=1/2}
 \frac{\chi_n(z)}z\int_{\mathbb R} L_n(x/z,v) F_{n,y}(v)\,dv\,dz,
\quad
F_{n,y}(v)=\mathbf1_{yv>0}\frac{\omega_n(y/v)}{|v|}.
\tag{J5}
$$

The circle is counterclockwise. Let $F_y$ denote the same expression with $\omega$ in place of $\omega_n$. The change of variables gives $\|F_{n,y}-F_y\|_2=|y|^{-1/2}\|\omega_n-\omega\|_2$. Therefore, on compact sets of $x,y$ with $y\ne0$, one can replace $F_{n,y}$ by $F_y$ in the limit, using (J4). For $0<\delta\le |y|\le B$,

$$
\|F_y\mathbf1_{|v|>R}\|_2^2
=\frac1{|y|}\int_0^{|y|/R}|\omega(a)|^2\,da
\le\delta^{-1}\int_0^{B/R}|\omega(a)|^2\,da\ \longrightarrow\ 0.
\tag{J6}
$$

By Cauchy–Schwarz and (J4), the integral over this tail is uniformly small. The corresponding limiting tail is controlled by the bound on $\|S_b(u,\cdot)\|_2$. On $[-R,R]$, local uniform convergence of $L_n$ to $S_b$ and Cauchy–Schwarz give convergence of the integrals, uniformly on the same compact sets. Thus (J5) tends to the expression with $S_b,F_y,\chi$ in place of $L_n,F_{n,y},\chi_n$.

For the Fourier convention $\widehat f(t)=\int_{\mathbb R} e^{-itv}f(v)\,dv$, the inner integral tends to $(2\pi)^{-1}\int_{-b}^b e^{itx/z}\widehat F_y(t)\,dt$ by (J3) and Plancherel. To calculate $\widehat F_y$, first multiply $F_y(v)$ by $e^{-\epsilon |v|}$. Changing variables back to $a$ gives its Fourier transform as

$$
\int_0^\infty \omega(a)e^{-i(yt-i\epsilon|y|)/a}\frac{da}a .
$$

For any fixed $\zeta$ in the lower half-plane, the function $a\mapsto e^{-i\zeta/a}/a$ is square-integrable. Thus the same expression with $\omega_n$ tends to the integral with $\omega$ by Cauchy–Schwarz. This identifies the integral with $K_\omega^{(\infty)}(\zeta)$ in (25)–(26) of Kieburg. As $\epsilon\downarrow0$, the Fourier transforms converge in $L^2(\mathbb R)$ by Plancherel, and at each $t\ne0$ the expression tends to the continued value $K_\omega^{(\infty)}(yt)$ by Lemma 2.5. The latter is therefore a representative of $\widehat F_y$. The value at $t=0$ has no effect on the integral. The remaining integrals over the circle and $[-b,b]$ can be exchanged because $\widehat F_y$ is square-integrable and $e^{itx/z}\chi(z)$ is bounded there. The circle integral of $\chi(z)e^{itx/z}/z$ divided by $2\pi i$ is $\sum_{j\ge0}(itx)^j/(j!m_\infty(j+1))=J_\omega^{(\infty)}(-ixt)$, as in Eq. (19). This proves (J1). [Kieburg, Assumptions 2.2, Lemma 2.5 and Eqs. (17)–(19), (25)–(26), (61)](https://arxiv.org/abs/1909.04593v4)

### The Green value and Gaussian examples

Part (a) of Kuijlaars and Vanlessen’s Theorem 1.1 gives convergence of the mean empirical measure of $A_n$ to the arcsine probability measure $du/(\pi\sqrt{1-u^2})$. Local uniform convergence in the interior identifies the limit there, and its mass is already one. The empirical measures themselves converge almost surely. For a Lipschitz function $f$ on $[-1,1]$, the projection determinantal variance identity bounds the variance of $\sum f(u_i)$ by

$$
\frac{\operatorname{Lip}(f)^2}{2}\iint_{[-1,1]^2}
 |(u-v)Q_n(u,v)|^2\,du\,dv,
$$

where $Q_n$ is the Legendre projection kernel on $[-1,1]$. The Christoffel–Darboux identity evaluates the integral as twice the square of the recurrence coefficient linking degrees $n-1,n$. This coefficient is at most one because it is a matrix entry of multiplication by $u$ on $L^2[-1,1]$. The variances of the empirical averages are therefore summable. Chebyshev’s inequality, Borel–Cantelli and a countable dense family of Lipschitz functions prove weak convergence almost surely.

The limiting law of $H_n/n$ is the arcsine measure translated by $-c$. Its resolvent with denominator $z-u$ is $((z+c)^2-1)^{-1/2}$, with the branch asymptotic to $1/z$ at infinity. This follows by putting $u+c=\cos\theta$ in the arcsine integral and evaluating the resulting integral, first for $z+c>1$. The boundary with nonnegative imaginary part at zero is $ib$. Therefore the sine term in Eq. (130) has frequency interval $[-b,b]$ and its first term vanishes. For the latter, Eq. (52) and Remark 2.9 show that the factor $|\operatorname{Re}G|$ times the rescaled squared-singular-value kernel tends to zero as $|\operatorname{Re}G|\downarrow0$ for fixed nonzero second argument. Indeed, after rescaling the integral in (52), the continuous $J_\omega^{(\infty)}$ factor is bounded and the integral of $|J_{\widetilde\omega}^{(\infty)}|$ over a shrinking interval tends to zero. This also applies if the first argument is negative, using the entire continuation in the first variable supplied by the series in Eq. (19). [Kuijlaars and Vanlessen, Eqs. (1.6)–(1.7)](https://arxiv.org/abs/math-ph/0204006) · [Kieburg, Eqs. (7), (52), (77), (130) and Remark 2.9](https://arxiv.org/abs/1909.04593v4)

For one Ginibre matrix the weight is $e^{-t}$ for $t>0$. For a product of $r$ independent square Ginibre matrices with $r$ fixed, Corollary 2.6(2) of Förster, Kieburg and Kösters gives the $r$-fold Mellin convolution of this weight. Its transform is $\Gamma(s)^r$. This is independent of size and holomorphic on the slit domain in Assumptions 2.2. The reciprocal is bounded on $[1,\infty)$ by continuity, positivity and Stirling growth, and the transform is bounded on each ray in (16) by continuity and sectorial Stirling decay. The weights are smooth on the positive half-line. The Mellin convolution of a square-integrable function $f$ with a weight $g$ has $L^2$ norm at most $\|f\|_2\int_0^\infty |g(t)|t^{-1/2}\,dt$, by Minkowski’s inequality and dilation. Iterating with $g(t)=e^{-t}$ proves the required square integrability. This verifies the Gaussian examples for every fixed $r$. [Kieburg, Eq. (80)](https://arxiv.org/abs/1909.04593v4) · [Förster, Kieburg and Kösters, Corollary 2.6(2)](https://arxiv.org/abs/1710.08794v4)

## 6. Positive-definite populations with vanishing directions

### The two polynomial ensembles

For ordered disjoint intervals $I_1<\cdots<I_n$ of positive length, put $f_j=\mathbf{1}_{I_j}$ and give the eigenvalues $(h_1,\ldots,h_n)$ the density proportional to

$$
\Delta(h)\det[f_j(h_k)]_{j,k=1}^n,
\qquad \Delta(h)=\prod_{j<k}(h_k-h_j).
$$

On the ordered configuration with one entry in each interval, the determinant is one and the Vandermonde is positive. Permutations preserve the product of the two alternating factors, and all other configurations have zero density. The integral is finite and positive for bounded intervals. Conjugate the diagonal eigenvalue matrix by an independent Haar unitary to obtain a Hermitian polynomial ensemble. The same argument permits positive bounded weights on the interiors of the intervals.

Take $n\ge 3$, $s_n=1/(4n^3)$, and $w_n=1/(16n)$. For $H_n$, use $(s_n,2s_n)$ and $(3s_n,4s_n)$, then the $n-2$ bulk intervals

$$
\left(n\left(1+\frac{j}{4(n-2)}\right),\ n\left(1+\frac{j}{4(n-2)}\right)+w_n\right),
\qquad 0\le j<n-2.
$$

For $H_n^0$, use $n$ bulk intervals from the same prescription with $n$ in place of $n-2$ in the denominator and index range. These intervals are disjoint, and the bulk eigenvalues lie in $[n,5n/4]$. All eigenvalues in both models are strictly positive. After division by $n$, the bulk intervals form Riemann sums for the uniform law $\mu$ on $[1,5/4]$. The two near-zero eigenvalues have total empirical mass $2/n$. This proves both asserted convergences for every sequence of sample points in the indicated intervals. For fixed $\operatorname{Im}z>0$, the integrand $(z-u)^{-1}$ is bounded and continuous, so the limiting Green function is the same in both cases. Its upper boundary value at zero is

$$
\mathcal G(0)=-\int u^{-1}\,d\mu(u)=-4\log(5/4)=-r,\qquad 4/5\le r\le1.
$$

Here the boundary value is taken after the limit in $n$, as in Conjecture 5.1.

### An upper bound for the count

Conditional on $H_n$, diagonalize it and absorb the eigenvector matrix on the right of $X_n$. The resulting matrix is still standard complex Ginibre by unitary invariance. Write $Z$ for its last $n-2$ columns and $z_1,z_2$ for the first two, corresponding to the two near-zero eigenvalues. The product then has the same conditional law as $A+B$, where

$$
A=Z\operatorname{diag}(h_3,\ldots,h_n)Z^*\succeq nZZ^*,
\qquad B=h_1z_1z_1^*+h_2z_2z_2^*\succeq 0.
$$

The symbol $\succeq$ denotes positive-semidefinite ordering. The rank of $Z$ is $n-2$ almost surely. By the min–max principle, the smallest two eigenvalues of $A+B$ are at most $\|B\|$, since $A$ vanishes on a two-dimensional subspace. The other eigenvalues of $A+B$, in increasing order, are bounded below by the increasingly ordered eigenvalues of $nZ^*Z$. For $0<a<b$, the number of these other eigenvalues below $b$ is at most $b\operatorname{tr}((nZ^*Z)^{-1})$. Also, $\mathbb E\|B\|\le 2n^{-2}$ since each $h_i\le n^{-3}$ and $\mathbb E\|z_i\|^2=n$. Thus

$$
\mathbb E N_n((a,b))
\le \frac{4}{a n^2}+\frac bn\,\mathbb E\operatorname{tr}((Z^*Z)^{-1}).
$$

For any column $z$ of $Z$, let $P$ project onto the span of the other $n-3$ columns. The Schur complement gives the corresponding diagonal entry of $(Z^*Z)^{-1}$ as $1/\|(I-P)z\|^2$. Conditional on the other columns, the denominator is a sum of three independent mean-one exponentials, with density $t^2e^{-t}/2$ for $t>0$. Its reciprocal has expectation $1/2$. Consequently $\mathbb E\operatorname{tr}((Z^*Z)^{-1})=(n-2)/2$. For the claimed interval the upper bound tends to $b/2=1/32$.

### A lower bound with the same Green function

Since $nI\preceq H_n^0\preceq (5n/4)I$, the smallest product eigenvalue lies between $T_n=n\lambda_{\min}(X_nX_n^*)$ and $(5/4)T_n$. The square Ginibre squared singular values have joint density proportional to $\Delta(\lambda)^2\exp(-\sum_j\lambda_j)$ on the positive orthant. This also follows from Kieburg’s Eqs. (10)–(11) with the weight following Eq. (80), since the derivative polynomials have successive degrees. Translating every coordinate by $t/n$ in the survival integral proves $\Pr(T_n>t)=e^{-t}$ for $t\ge0$. [Kieburg, arXiv:1909.04593v4](https://arxiv.org/pdf/1909.04593v4)

When $a<T_n<4b/5$, the smallest eigenvalue of $X_n H_n^0 X_n^*$ belongs to $(a,b)$. Therefore

$$
\Pr(N_n^0((a,b))\ge1)\ge e^{-a}-e^{-4b/5}
\ge \frac{4b}{5}-a-\frac12\left(\frac{4b}{5}\right)^2.
$$

At $a=1/128$ and $b=1/16$ the right-hand side is $131/3200$.

### The proposed diagonal

The Ginibre weight is $e^{-t}$ on $t>0$, with Mellin transform $\Gamma(s)$ as in Eq. (80) and the text immediately following it. This transform is independent of $n$, holomorphic away from the allowed cut, positive for real $s\ge1$, and tends to infinity on that positive ray. Its reciprocal is bounded there. On each ray $1+ue^{i\theta}$ for $u\ge0$ and $\pi/2\le\theta<\pi$, the transform is continuous and tends to zero by sectorial Stirling asymptotics. This verifies the Mellin hypotheses, including Eqs. (14)–(16). For the ray asymptotics see [NIST DLMF §5.11(i)](https://dlmf.nist.gov/5.11.i).

The imaginary part of $\mathcal G(0)$ is zero, and $\mathcal G(0)=-r<0$. Substituting into Eq. (130) and using Kieburg’s Eqs. (52) and (81), the proposed diagonal for $y>0$ is

$$
\rho_*(y)=r\int_0^1 J_0(2\sqrt{ryt})^2\,dt.
$$

The alternating series $J_0(2\sqrt u)=\sum_{k=0}^\infty (-u)^k/(k!)^2$ gives $J_0(2\sqrt u)\ge 1-u$ for $0\le u\le b=1/16$. Since $ryt\le b$ on the integrated interval, we have

$$
\int_a^b\rho_*(y)\,dy\ge (b-a)\frac45(1-b)^2=\frac{315}{8192}>\frac1{32}.
$$

Kieburg’s Sec. 2.3 gives the finite-dimensional kernel of $X_nH_nX_n^*$ and its diagonal is the nonnegative one-point intensity. The expected number in $(a,b)$ is the integral of the diagonal over this interval. If the asserted pointwise convergence held for nonzero arguments, Fatou’s lemma would bound the integral of $\rho_*$ by the lower limit of these expectations, contradicting the upper bound. This proves Theorem 4.

### A criterion for other population laws

The count argument also applies if a fixed number $m\ge1$ of population eigenvalues are bounded by $\epsilon_n>0$ with $n\epsilon_n\to0$, and the remaining eigenvalues lie in $[cn,Cn]$ for constants $0<c\le C$. The projection in the inverse Gram calculation then has complementary dimension $m+1$, so the mean reciprocal is $1/m$. The perturbation contributes at most $m^2 n\epsilon_n/a$ to the expected count and

$$
\limsup_{n\to\infty}\mathbb E N_n((a,b))\le \frac{b}{cm}.
$$

Suppose the rescaled empirical measures converge to a probability law $\mu$ on $[c,C]$ and $r=\int u^{-1}\,d\mu(u)>1/(cm)$. For sufficiently small fixed $b>0$, the proposed density is uniformly close to $r$ on $(0,b)$ by continuity of the Bessel expression at zero. Choosing $a>0$ sufficiently small relative to $b$ gives another contradiction by Fatou’s lemma. In particular, $C<cm$ suffices for every such $\mu$.

## Appendix: Verification

The theorem establishes a limit under finite reciprocal parameters and for fixed products of square complex Ginibre matrices. The random-population statement uses deterministic limits and a uniform bound on the reciprocal sums. The proofs of Theorems 1 and 2 are analytic and were checked by their drafting system. The proofs received independent AI mathematical review. Human specialist validation and Lean verification are pending.

The standard-library replay verifies exact moment and residue identities and compares the vertical-line integral in the Gaussian case with an independently evaluated normal negative-part mean. These checks cover the finite normalization and the contour orientation. They do not certify every analytic estimate. Run `nice -n 10 python3 -IB code/reciprocal_kernel_checks.py` from this directory. The replay scripts and their output accompany the source. The replay archive has SHA-256 `cbe51dae1fe2d8703e8815a26da179c6283c08ac06231c2c42d11c71a5331961`. The text and PDF are licensed under CC BY 4.0, and the replay code under Apache-2.0. The calculations in the proofs and the interval separation are independent of floating-point inputs. The five replays used Python 3.14.4, with NumPy 2.3.5 for the Jacobi scripts. The independent review also checked the averaging identity and two-factor contour against separate quadrature implementations and simulated one- and two-factor matrix products. The numerical comparisons are diagnostics. The analytic proofs establish the asymptotic statements.

### Carried forward
| Source | Theorem | Location |
| --------------------------- | ------------------- | ----------------------------------------------------- |
| [Correia, version 1.0, 9 December 2026](https://doi.org/10.5281/zenodo.24999304) | Theorem 1 | Theorem 3 and Section 5. Replay: `nice -n 10 python3 -IB code/shifted_jacobi_check.py` |
| Earlier unpublished positive-definite counterexample | Theorem 1 | Theorem 4 and Section 6. Replay: `nice -n 10 python3 -IB code/certify.py` |

The carried proofs received independent AI mathematical review. For the Jacobi kernel, a second program checks seven one- and two-factor cases using discrete contour averaging and a real-space sine integral. Run `OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 nice -n 10 python3 -IB redteam-2/check.py`. For the positive-definite witnesses, `nice -n 10 python3 -IB code/redteam_check.py` independently checks the inverse trace bound with exact rectangular-Wishart Hankel determinants. Human specialist review and Lean verification are pending for both proofs.

The positive-definite count separation can also be deduced from the correlated Wishart theorem of Hachem, Hardy and Najim. Conditional on the bulk spectrum, the matrix $A$ in Section 6 is formed from $n-2$ Gaussian columns and the covariance eigenvalues $h_3/n,\ldots,h_n/n$ lie in $[1,5/4]$. Their Proposition 6.1 applies with row-to-column difference two and identifies the limit of its nonzero diagonal density as $r\int_0^1 J_2(2\sqrt{ryt})^2\,dt$. The same bounds and weak limit hold along all deterministic choices of the bulk points, so conditional count convergence is uniform. On $0<y\le 1/16$, the alternating Bessel series bounds this density by $y^2/12$. The two remaining directions contribute a vanishing count in the interval of Theorem 4 by the bound on $\|B\|$. The resulting upper bound $1/147456$ contradicts the conjectured lower bound $315/8192$. [Hachem, Hardy and Najim, Proposition 6.1 and Eqs. (21)–(23), (160)–(162)](https://arxiv.org/abs/1409.7548v2)

## AI-use statement

OpenAI Codex (GPT-6, session variant undisclosed, 9 December 2026) developed and drafted the proofs and replay and prepared the publication. Gemini 4 Neon independently reviewed the signed-kernel results and ran separate computations. Separate OpenAI Codex sessions independently reviewed the Jacobi and positive-definite results. The author takes responsibility for the content as published.

## References

- Mario Kieburg, *Hard Edge Statistics of Products of Pólya Ensembles and Shifted GUE’s*, Journal of Approximation Theory **276** (2022), 105704. [DOI](https://doi.org/10.1016/j.jat.2022.105704) · [arXiv:1909.04593v4](https://arxiv.org/abs/1909.04593v4)
- Mario Kieburg, *Products of Complex Rectangular and Hermitian Random Matrices*, Advances in Pure and Applied Mathematics **11** (2020), 33–65. [DOI](https://doi.org/10.21494/ISTE.OP.2020.0553) · [arXiv:1908.09408v2](https://arxiv.org/abs/1908.09408v2)
- Yanik-Pascal Förster, Mario Kieburg and Holger Kösters, *Polynomial Ensembles and Pólya Frequency Functions*, Journal of Theoretical Probability **34** (2021), 1917–1950. [arXiv:1710.08794v4](https://arxiv.org/abs/1710.08794v4)
- Grigori Olshanski and Anatoly Vershik, *Ergodic Unitarily Invariant Measures on the Space of Infinite Hermitian Matrices*, American Mathematical Society Translations, Series 2, **175** (1996), 137–175. [arXiv:math/9601215](https://arxiv.org/abs/math/9601215)
- Frank W. J. Olver et al. (eds.), *NIST Digital Library of Mathematical Functions*, §5.11(i), Asymptotic Expansions. [DLMF](https://dlmf.nist.gov/5.11.i)
- Arno B. J. Kuijlaars and Maarten Vanlessen, *Universality for Eigenvalue Correlations from the Modified Jacobi Unitary Ensemble*, International Mathematics Research Notices **2002** (2002), 1575–1600. [DOI](https://doi.org/10.1155/S1073792802203116) · [arXiv:math-ph/0204006](https://arxiv.org/abs/math-ph/0204006)
- Doron S. Lubinsky, *Universality Limits in the Bulk for Arbitrary Measures on Compact Sets*, Journal d’Analyse Mathématique **106** (2008), 373–394. [DOI](https://doi.org/10.1007/s11854-008-0053-1)
- Tomás Correia, *The Hard-Edge Kernel Limit for Bulk-Shifted Weight-One Jacobi Populations under Pólya Congruence*, version 1.0, 9 December 2026. [DOI](https://doi.org/10.5281/zenodo.24999304)
- Walid Hachem, Adrien Hardy and Jamal Najim, *Large Complex Correlated Wishart Matrices: Fluctuations and Asymptotic Independence at the Edges*, Annals of Probability **44** (2016), 2264–2348. [arXiv:1409.7548v2](https://arxiv.org/abs/1409.7548v2)
- Dang-Zheng Liu, *Spectral Statistics for Product Matrix Ensembles of Hermite Type with External Source* (2017). [arXiv:1706.06189](https://arxiv.org/abs/1706.06189)
