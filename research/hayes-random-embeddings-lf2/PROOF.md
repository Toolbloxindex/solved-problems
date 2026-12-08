# The free-tree spectral interval and single-outlier threshold for signed permutations of Haar generators

Tomás Correia · Independent researcher · www.tomdco.com

8 December 2026 · Version 1.0

## Abstract

We determine the limiting spectrum of the sum of left and right multiplication operators obtained by pairing independent Haar unitary generators with a signed permutation of the same tuple. The limit consists of the free-tree interval and, above a threshold determined by the number of fixed generators, a single simple outlier. The proof uses the order-one term of the unnormalized expected spectral trace. Nonzero cyclic rotations contribute only on the free-tree interval. The zero rotation contributes the outlier of a rooted Schreier graph. This gives the random Akemann–Ostrand estimate for every polynomial in these sums and verifies a corresponding family of existential trace tests. The analytic proof has undergone independent machine review.

## 1. Introduction

Hayes, Jekel and Kunnawalkam Elayavalli ask whether left and right multiplication by the same tuple of Haar matrices satisfies a random analogue of the Akemann–Ostrand estimate after matrix word vectors are removed. Their Conjecture 1.2 asks for convergence of optimized trace polynomials, and their Theorem 1.3 relates the two conjectures. Independent tuples on the two tensor factors are covered by earlier strong-convergence theorems. In the diagonal conjugation model the scalar vector is known to be the exceptional direction, and the traceless model converges strongly. We consider the correlated model between these two settings in which a signed permutation pairs the generators. [Hayes, Jekel and Kunnawalkam Elayavalli, Conjectures 1.1 and 1.2 and Theorem 1.3](https://arxiv.org/pdf/2606.02985v1), [Bordenave and Collins, §9.3](https://arxiv.org/pdf/2304.05714v2), [Bordenave and Collins, Corollary 3](https://arxiv.org/pdf/2012.08759v2)

Write $G=\mathbb F_r$ with $r\ge2$, and write $S$ for the $d=2r$ generator letters, including inverses. Put $q=d-1$ and $I=[-2\sqrt q,2\sqrt q]$. A signed permutation $\sigma$ is an automorphism that permutes $S$. We assume $\sigma\ne\mathrm{id}$, and write $f$ for the number of letters it fixes, including inverses. Let $U^{(N)}$ be an $r$-tuple of independent Haar unitaries in $U(N)$ for each $N$, with any coupling between dimensions. Denote word evaluation by $U(w)$ and the canonical group unitary in $M=L(G)$ by $u(w)$. Define the unitary representation and its self-adjoint sum by

$$
\rho_N(w)X=U(w)XU(\sigma(w))^*,\qquad A_N=\sum_{s\in S}\rho_N(s).
$$

Use the normalized Hilbert–Schmidt inner product on $M_N(\mathbb C)$. The same formulas with $u$ on $L^2(M)$ define $\rho_{\mathrm{st}}$ and $A_{\mathrm{st}}$. Operator norms of these sums and their polynomials refer to the indicated Hilbert spaces. Write $\lambda$ for the left regular representation of $G$. Set $A_{\mathrm{reg}}=\sum_{s\in S}\lambda(s)$, whose spectrum is $I$.

**Theorem 1.** If $f-1\le\sqrt q$, the spectra of $A_N$ converge almost surely in Hausdorff distance to $I$. If $f-1>\sqrt q$, put

$$
L=f-1+\frac{q}{f-1}.
$$

The largest eigenvalue of $A_N$ converges almost surely to $L$, and the spectrum with one copy of that eigenvalue deleted converges almost surely in Hausdorff distance to $I$. In both cases the full limiting set is exactly $\operatorname{spec}(A_{\mathrm{st}})$.

**Theorem 2.** On an event of probability one, for every $P\in\mathbb C[t]$ and $\varepsilon>0$ there is a finite set $F$ of group-algebra polynomials such that

$$
\limsup_N\ \sup_{\substack{\|X\|_{2,N}\le1\\ X\perp F(U^{(N)})}}
\|P(A_N)X\|_{2,N}\le \max_{t\in I}|P(t)|+\varepsilon.
$$

Here orthogonality is to each evaluated polynomial in $F$. One may use $F=\varnothing$ in the first case of Theorem 1. The estimate gives Conjecture 1.1 for $\alpha=P(\sum_{s\in S}s\otimes\sigma(s)^{-1})$ in the source’s tensor convention. In the equivalent product-group action, $(g,h)$ acts by $X\mapsto U(g)XU(h)^*$.

For $c\ge\|P(A_{\mathrm{st}})\|$ and auxiliary unitaries $v,w$, put $x=(v+w)/2$. The self-adjoint polynomial with evaluations

$$
(P(A)x)^*P(A)x-c^2x^*x
$$

satisfies Conjecture 1.2, with free trace supremum zero. For $r=2$ and $\sigma$ exchanging the two generators, $A_N/2$ has asymptotic norm $\sqrt3$. The single-trace polynomial obtained from $\langle(A_N/2-\sqrt3)x,x\rangle_{2,N}$ also satisfies Conjecture 1.2 with free supremum zero.

For example, with $r=3$ and $\sigma$ inverting one generator and fixing the other two, $I=[-2\sqrt5,2\sqrt5]$ and $L=14/3$. In this case the word-vector removal in Theorem 2 accounts for an eigenvalue above the coarse norm.

We first extract a smooth trace expansion from unitary integration. We then split its second coefficient into zero and nonzero cyclic rotations. Nonzero rotations can be counted from at most half the letters of a word. We identify the zero rotation using the graph of cosets of the fixed free factor. Spectral testing gives the eigenvalue count, and word vectors give the required compression estimate. The rational interpolation and smooth testing follow the method of Chen, Garza-Vargas, Tropp and van Handel. The two-word trace limit is due to Magee and Puder. The application here uses a rotation count and a trace identity for the coset graph to handle the two contributions in the correlated model. [Chen, Garza-Vargas, Tropp and van Handel, §§2 and 4](https://arxiv.org/pdf/2405.16026v3), [Magee and Puder, Corollary 1.13](https://arxiv.org/pdf/1802.04862)

## 2. The trace expansion

Let $\operatorname{Tr}_{N^2}$ be the unnormalized trace on the $N^2$-dimensional Hilbert space, and $\operatorname{Tr}_N$ the unnormalized matrix trace. Vectorization, or direct evaluation on matrix units, gives

$$
\operatorname{Tr}_{N^2}\rho_N(w)=\operatorname{Tr}_N U(w)\,\overline{\operatorname{Tr}_N U(\sigma(w))}.
$$

For $w\ne e$, let $C(w)$ be its cyclically reduced core, considered as a string with a chosen start. Define $c(w)$ as the number of cyclic shifts, counted by position, that take this string to $\sigma(C(w))$. Put $c(e)=0$. This count is unchanged by cyclically shifting the chosen core. The two-word case of Magee and Puder's Corollary 1.13 gives $\mathbb E\operatorname{Tr}_{N^2}\rho_N(w)\to c(w)$. Indeed the two boundary words are $w$ and $\sigma(w)^{-1}$. The limit is zero unless $w$ and $\sigma(w)$ are conjugate. In the latter case it is the power of the primitive cyclic root of $w$, which equals the number of shifts producing any specified rotation. [Magee and Puder, Corollary 1.13](https://arxiv.org/pdf/1802.04862)

Let $a=\sum_{s\in S}s\in\mathbb C[G]$. For a polynomial $p$, define $\nu(p)$ by applying the functional $w\mapsto c(w)$ to $p(a)$. Let $\mu$ be the spectral measure of $A_{\mathrm{reg}}$ at $\delta_e$. The coefficient of $e$ in $p(a)$ is $\mu(p)$. Since $\rho_N(e)$ has trace $N^2$, the first three Taylor coefficients of the rational function representing $N^{-2}\mathbb E\operatorname{Tr}_{N^2}p(A_N)$ at $1/N=0$ are $\mu(p),0,\nu(p)$, where the coefficients are ordered by degree. We justify rationality and the required uniformity next.

For $p$ of degree $k$, the two boundary traces in each term contain at most $2k$ generator letters in total. Terms unbalanced in a Haar generator vanish by scalar invariance. Write $\ell_i$ for the number of occurrences of either sign of generator $i$ in a balanced term, counting just one of the two signs, so $\sum_i\ell_i\le k$. The unitary Weingarten formula expresses the term using powers of $N$ from free indices and one Weingarten function of order $\ell_i$ per generator. Its character formula gives denominators of the form $\prod_{(u,v)\in\gamma}(N+v-u)$ for partitions $\gamma$ of $\ell_i$. There are at most $2k$ free indices in any nonempty pair of boundary words. At $z=1/N$, a common denominator for the normalized expected trace is therefore

$$
D_k(z)=\prod_{j=1}^k(1-j^2z^2)^{rk}.
$$

The expression $D_k(z)F_p(z)$, where $F_p(1/N)=N^{-2}\mathbb E\operatorname{Tr}_{N^2}p(A_N)$ for $N\ge k+1$, is initially a Laurent polynomial of largest exponent at most $2rk^2+k+2$. Its negative powers vanish because $F_p(1/N)$ is bounded by $\|p\|_{[-d,d]}$ as $N\to\infty$ and $D_k(0)=1$. This also proves the Taylor coefficient assertion from the word limits. [Magee and Puder, §2.1, character formula preceding Corollary 2.3 and Theorem 2.5](https://arxiv.org/pdf/1802.04862)

Put $b=c_r(k+1)^{-6}$ with a sufficiently small positive constant depending on $r$. On $[0,b]$, $1/2\le D_k\le1$. In fact $\log D_k(z)\ge-2rkz^2\sum_{j=1}^k j^2$ there. Every point of $[0,b]$ lies within $b^2$ of $0$ or some $1/N\le b$, since consecutive reciprocal integers differ by at most $b^2$ in this interval, including the distance of the first node from $b$. At these points the numerator is bounded by $\|p\|_{[-d,d]}$. For a polynomial of degree $m$ on $[0,b]$, the Markov derivative bound is $2m^2/b$ times its supremum. Applied to the numerator and a nearest node, it bounds the numerator on the whole interval by $2\|p\|_{[-d,d]}$ if $2m^2b\le1/2$. This holds by the choice of $c_r$. The same inequality iterated bounds the first three derivatives of numerator and denominator. Differentiating $D_k F_p$ and using $D_k\ge1/2$ gives $\|F_p^{(j)}\|_{[0,b]}\le C_r(k+1)^{10j}\|p\|_{[-d,d]}$ for $0\le j\le3$. These bounds apply to complex polynomials by estimating real and imaginary parts. Taylor's inequality now yields, for $N\ge b^{-1}$,

$$
\left|\mathbb E\operatorname{Tr}_{N^2}p(A_N)-N^2\mu(p)-\nu(p)\right|
\le C_r N^{-1}(k+1)^{30}\|p\|_{[-d,d]},
\qquad
|\nu(p)|\le C_r(k+1)^{20}\|p\|_{[-d,d]}.
$$

The interpolation step is the discrete Markov argument of Chen, Garza-Vargas, Tropp and van Handel. [Chen, Garza-Vargas, Tropp and van Handel, Lemmas 4.1–4.3](https://arxiv.org/pdf/2405.16026v3)

For $h$ smooth on a neighborhood of $[-d,d]$, expand $h(t)=\sum_{j\ge0}a_j T_j(t/d)$ in Chebyshev polynomials. The coefficients are Fourier coefficients of $h(d\cos\theta)$ and decay faster than any power by repeated integration by parts. The bound just proved defines $\nu(h)$ by absolute convergence. It also gives

$$
\mathbb E\operatorname{Tr}_{N^2}h(A_N)=N^2\mu(h)+\nu(h)+O_{r,h}(N^{-1}). \tag{1}
$$

To see this, apply the polynomial estimate to all modes $j\le\lfloor(c_rN)^{1/6}\rfloor-1$. Their errors sum to at most $C_rN^{-1}\sum_j |a_j|(j+1)^{30}$. On the remaining modes the trace and $N^2\mu$ are each bounded by $N^2$, and $|\nu(T_j(\cdot/d))|\le C_r(j+1)^{20}$. The coefficient decay bounds the tail by $O_{r,h}(N^{-1})$ as well.

## 3. The contribution of nonzero rotations

For $w\ne e$, let $c_0(w)$ be $1$ if the shift by zero takes $C(w)$ to $\sigma(C(w))$ and $0$ otherwise. Both $c_0(e)$ and $c_*(e)$ are zero, where $c_*=c-c_0$. Apply these two functions to coefficients of $p(a)$ to obtain functionals $\nu_0$ and $\nu_*$.

For a cyclically reduced string of length $m$ and a shift $j$ with $0<j<m$, the rotation condition has the form $s_{i+j}=\sigma(s_i)$ modulo $m$. Let $g=\gcd(m,j)$. The entries at positions $0,\ldots,g-1$ determine all others, since each is a representative of one cycle of the shift. These first $g$ letters form a reduced string, so there are at most $d q^{g-1}$ choices. As $g\le m/2$, the total number of pairs of a length-$m$ cyclically reduced string and a nonzero matching shift is at most $d m q^{m/2}$.

A reduced word of length $n$ has the form $v C(w) v^{-1}$ with $n=2|v|+m$. There are at most $d q^{|v|}$ choices of $v$ for each length, including length zero. The core count then gives

$$
\sum_{|w|=n}c_*(w)\le C_r(n+1)^2 q^{n/2}. \tag{2}
$$

Let $b_n$ be the polynomial such that $b_n(a)=\sum_{|w|=n}w$. These polynomials exist because multiplying a sphere by $a$ increases or decreases word length by one, with constant multiplicities. In particular $b_0=1$, $b_1=t$, $b_2=t^2-d$ and $b_{n+1}=t b_n-q b_{n-1}$ for $n\ge2$. The group trace shows that they are orthogonal for $\mu$, with $\|b_n\|_{L^2(\mu)}^2=dq^{n-1}$ for $n\ge1$. Thus if $p$ has degree $k$, the coefficient of $b_n$ in $p$ has absolute value at most $\|p\|_I/\|b_n\|_{L^2(\mu)}$. Since $\nu_*(b_0)=0$, (2) gives

$$
|\nu_*(p)|\le C_r(k+1)^3\|p\|_I. \tag{3}
$$

This also defines $\nu_*$ on smooth functions by the convergent Chebyshev expansion on $[-d,d]$. If $h$ vanishes on $I$, the degree-$k$ Chebyshev truncations on $[-d,d]$ have supremum on $I$ bounded by $O_{h,M}((k+1)^{-M})$ for each $M$. Applying (3) and letting $k$ increase proves $\nu_*(h)=0$.

## 4. The contribution of the zero rotation

Let $H$ be the subgroup generated by the fixed letters. The criterion $c_0(w)=1$ says that $w\ne e$ is conjugate into $H$. This is equivalent to fixing a coset under the left action on $G/H$. The free factor $H$ is malnormal by the reduced normal form in the free product of $H$ and its complementary free factor. Consequently, a nonidentity word that fixes a coset fixes exactly one.

Let $A_H$ be the adjacency operator for this action of $S$. A coset is represented by the empty word or by the unique reduced word whose last letter lies outside $H$. Left multiplication either attaches or cancels an initial letter. At the root $H$ there are $f$ letters acting as loops, counted once each in the operator. There are $d-f$ edges from the root to disjoint rooted $q$-ary trees, with no further loops. This is the $d$-regular tree with $f$ of the root branches removed and the term $f$ times the root projection added. Write $B$ for the adjacency operator of one rooted $q$-ary branch.

For a polynomial $p$, the trace difference on the coset graph satisfies

$$
\nu_0(p)=\sum_{v\in G/H}\big(\langle\delta_v,p(A_H)\delta_v\rangle-\mu(p)\big).
\tag{4}
$$

Each term is zero beyond distance $\deg p$ from the root. The equality follows on group elements because the identity contributes the subtracted constant, and a nonidentity word contributes its number of fixed cosets. Define $Z(p)$ by the same diagonal-difference sum on the graph of $B$, again subtracting $\mu(p)$ at every vertex. Its nonzero terms lie within distance $\deg p$ of its root. Decompose a rooted branch into its root and $q$ rooted branches and disconnect the root edges. The diagonal sum gives

$$
(1-q)Z(p)=p(0)-\mu(p)+\operatorname{Tr}\big(p(B)-p(0\oplus B^{\oplus q})\big). \tag{5}
$$

Now cut the $f$ root edges of the full tree that correspond to the removed branches and add the root term. Comparing diagonals on that common vertex set gives

$$
\nu_0(p)+fZ(p)=\operatorname{Tr}\big(p(A_H\oplus B^{\oplus f})-p(A_{\mathrm{reg}})\big). \tag{6}
$$

The operators compared in each trace differ by finite rank before applying $p$. Each has norm at most $d$. For two self-adjoint contractions $X,Y$ with trace-class difference,

$$
\|T_n(X)-T_n(Y)\|_1\le n^2\|X-Y\|_1.
$$

Indeed, the difference satisfies the Chebyshev recurrence with initial terms $0,X-Y$ and forcing term $2(X-Y)T_j(Y)$ at step $j\ge1$. Solving the recurrence gives the homogeneous term $U_{n-1}(X)(X-Y)$ and the sum of terms $2U_{n-1-j}(X)(X-Y)T_j(Y)$ for $1\le j<n$, where $U_j$ is the Chebyshev polynomial of the second kind. The bounds $\|U_j(X)\|\le j+1$ and $\|T_j(Y)\|\le1$ give the inequality. Applying it after division of the operators by $d$ proves that (5) and (6) hold for smooth $h$ by Chebyshev expansion, with convergence in trace norm of the differences. In particular, $\nu_0(h)$ here is the same extension as $\nu(h)-\nu_*(h)$ from Sections 2 and 3.

Both $B$ and the coset graph without its loops are compressions of $A_{\mathrm{reg}}$, so their spectra lie in $I$. If $h$ vanishes on $I$, (5) gives $Z(h)=0$ since $q>1$. Equation (6) therefore gives $\nu_0(h)=\operatorname{Tr}h(A_H)$.

To compute the spectrum of $A_H$ off $I$, let $x>2\sqrt q$ and set $s(x)=\langle\delta_{\mathrm{root}},(x-B)^{-1}\delta_{\mathrm{root}}\rangle$. Decomposition into the root and its $q$ branches gives $s(x)=(x-qs(x))^{-1}$. Since $s(x)\to0$ at infinity, it is the smaller root and ranges over $(0,1/\sqrt q)$. In the coset graph, the corresponding scalar Schur complement is $x-f-(d-f)s(x)$. Its zeros in $x>2\sqrt q$ give all the spectrum there, and each zero gives a simple eigenvalue because the branch components are determined by the value at the root. Substitution of $x=qs+1/s$ gives

$$
((f-1)s-1)(s-1)=0.
$$

The only possible root in $(0,1/\sqrt q)$ is $1/(f-1)$, which occurs precisely for $f-1>\sqrt q$ and gives $L$. There is no spectrum below $-2\sqrt q$ because the loops are a positive rank-one addition to the compression of the tree. We have proved, for all smooth $h$ vanishing on $I$,

$$
\nu(h)=\begin{cases}
0,& f-1\le\sqrt q,\\
h(L),& f-1>\sqrt q.
\end{cases} \tag{7}
$$

## 5. Spectral convergence

Suppose first $f-1\le\sqrt q$. For each $\delta>0$, take a smooth nonnegative $h$ which vanishes on $I$ and equals one at distance at least $\delta$ from $I$ within $[-d,d]$. Equations (1) and (7) bound the probability of finding any eigenvalue in the latter set by $O_{r,h}(N^{-1})$.

Suppose $f-1>\sqrt q$. Smooth tests vanishing on $I\cup\{L\}$ exclude, with probability tending to one, all eigenvalues outside any fixed neighborhood of this set. For the lower bound near $L$, note that the orbit of $e$ under $g\cdot w=gw\sigma(g)^{-1}$ is $G/H$. Indeed the stabilizer consists of fixed words, which are exactly the words on the fixed letters since $\sigma$ permutes the alphabet. Thus $A_H$ acts on an invariant subspace of $A_{\mathrm{st}}$. Approximate its eigenvector at $L$ by a unit word vector $Y\in\mathbb C[G]\subset L^2(M)$, meaning a unit vector that is a finite linear combination of words. The normalized evaluation $Y_N=Y(U)/\|Y(U)\|_{2,N}$ converges in Rayleigh quotient to $Y$ for $A_{\mathrm{st}}$. To justify this convergence, the second moment bound $\mathbb E|\operatorname{Tr}_N U(w)|^2=O_w(1)$ for $w\ne e$ follows from Magee and Puder's Corollary 1.13 applied to $w,w^{-1}$. Markov's inequality and Borel–Cantelli give almost sure convergence of all normalized word traces to the free values, with no cross-dimension independence needed. Expansion of the Rayleigh quotient in finitely many word traces then proves the assertion. By taking $Y$ with Rayleigh quotient arbitrarily close to $L$, the probability of seeing an eigenvalue above $2\sqrt q+\delta$ tends to one for $0<\delta<L-2\sqrt q$. [Magee and Puder, Corollary 1.13](https://arxiv.org/pdf/1802.04862)

For such $\delta$, a smooth $h$ taking values in $[0,1]$, vanishing on $I$ and equal to one at distance at least $\delta$ from $I$ on $[-d,d]$, has $h(L)=1$. By (1) and (7) the expected count of eigenvalues at distance at least $\delta$ from $I$ is at most $1+O_{r,h}(N^{-1})$. For an integer count $K$, $\mathbb P(K\ge2)\le\mathbb E K-\mathbb P(K\ge1)$. The preceding lower bound therefore shows that exactly one eigenvalue is outside the expanded interval with probability tending to one. The largest eigenvalue converges in probability to $L$ by the same Rayleigh bound and the smooth exclusion away from $I\cup\{L\}$.

For the almost sure upper and lower bounds on the spectral extremes, the largest and smallest eigenvalue, and the second largest when used, are Lipschitz as functions of $A_N$ with Lipschitz constant one in operator norm. As functions of the Haar tuple, their Lipschitz constants for the normalized product Hilbert–Schmidt distance are at most $4\sqrt{rN}$. Indeed each left-right multiplication difference is bounded by the sum of the operator-norm differences in its two factors. Summing over the letters and using $\|D\|\le\sqrt N\|D\|_{2,N}$ gives the stated constant. The concentration bound in Theorem 2.2(i) of Hayes, Jekel and Kunnawalkam Elayavalli gives summable tails for any fixed deviation from the mean. Boundedness transfers each bound in probability to the same bound on the limiting mean. Borel–Cantelli gives the almost sure bounds. [Hayes, Jekel and Kunnawalkam Elayavalli, Theorem 2.2(i)](https://arxiv.org/pdf/2606.02985v1)

The empirical spectral measures converge almost surely to $\mu$. In fact, the normalized trace of a word operator is a product of two normalized word traces, and the almost sure word limits above give every polynomial moment. The support of $\mu$ is all of $I$, by the spectral measure of the simple random walk on the regular tree. Thus every neighborhood of each point of $I$ eventually contains matrix eigenvalues, also after deletion of one eigenvalue. This proves the claimed Hausdorff limits. [Kesten, Theorem 3 and the preceding spectral calculation, with adjacency normalized by $d$ for the random walk](https://doi.org/10.1090/S0002-9947-1959-0109367-6)

For the standard spectrum, let $K$ denote the full matrix limiting set. For a finite word vector $Y$ and a polynomial $P$, moment convergence gives

$$
\|P(A_{\mathrm{st}})Y\|_2=\lim_N\|P(A_N)Y(U)\|_{2,N}\le\max_{t\in K}|P(t)|\,\|Y\|_2.
$$

Density and polynomial approximation of continuous functions on $[-d,d]$ imply $\operatorname{spec}(A_{\mathrm{st}})\subset K$. The invariant copy of $A_H$ contains the outlier when it exists. Since $f<d$, this graph also contains balls of arbitrarily large radius that coincide with balls in the full tree. Any approximate eigenvector in $I$ for the tree can first be approximated by a finitely supported vector, then placed inside such a ball with room for its adjacency image. This gives $I\subset\operatorname{spec}(A_H)$ and proves Theorem 1.

## 6. The estimates for trace polynomials

To match the source’s tensor convention, replace each second-leg generator by its inverse. For a letter $s$, the second factor evaluates to $(U(\sigma(s))^{-1})^{t}$, and the transpose in $\#$ makes it act by right multiplication by $U(\sigma(s))^*$, and the same identification on words follows from reversal under transpose. In the coarse evaluation of the conjecture the second-leg generator is inverted again. Thus the coarse evaluation of $P(a)$ on the subgroup $\{(g,\sigma(g)):g\in G\}$ has norm $\max_{t\in I}|P(t)|$. The regular representation of $G\times G$ restricted to that subgroup is a direct sum of its regular representations, on the right cosets with left action. If $f-1\le\sqrt q$, Theorem 1 gives this bound asymptotically on the entire matrix Hilbert space.

In the outlier case, let $Q_N$ be the rank-one top spectral projection for all sufficiently large $N$. Fix any $\gamma>0$ and choose a unit word vector $Y$ as above with free Rayleigh quotient at least $L-\gamma$. The Rayleigh quotient of $Y_N$ is at most $\lambda_1(A_N)\|Q_N Y_N\|_{2,N}^2+\lambda_2(A_N)(1-\|Q_N Y_N\|_{2,N}^2)$. Consequently

$$
\limsup_N(1-\|Q_NY_N\|_{2,N}^2)\le \frac{\gamma}{L-2\sqrt q}.
$$

For $X\perp Y_N$, the norm of $Q_N X$ is bounded by $\sqrt{1-\|Q_NY_N\|_{2,N}^2}\,\|X\|_{2,N}$. On the orthogonal complement of $Q_N$, Theorem 1 bounds the norm of $P(A_N)$ asymptotically by $\max_I|P|$. The triangle inequality now bounds the required limsup by $\max_I|P|+\|P\|_{[-d,d]}\sqrt{\gamma/(L-2\sqrt q)}$. Take $F=\{Y\}$ with $\gamma$ sufficiently small. This bound holds even without an operator-norm cutoff on $X$. Taking the infimum over $F$ and then the supremum over cutoffs gives the exact stated instance of Conjecture 1.1. The probability-one event consists of convergence of the spectra and all word traces, and works for all $P$ on the same event.

For the trace tests, $\|x\|_{2}\le1$ when $x$ is the average of two unitaries in either algebra. In the free algebra the norm bound gives a trace at most zero, attained by $w=-v$. On the matrix side the supremum is nonnegative by the same choice, and at most $(\|P(A_N)\|^2-c^2)_+$. Theorem 1 and bounded convergence give expectation tending to zero. For the swap of the two generators, $f=0$, $d=4$ and $q=3$. The identical argument using the self-adjoint quadratic form for $A_N/2-\sqrt3$ gives the last assertion of Theorem 2. It is the trace of the Hermitian part of $x^*((A_N/2)x)$ minus $\sqrt3 x^*x$. All witnesses remain two unitaries in the exact domains of Conjecture 1.2.

## References

- Charles Bordenave and Benoît Collins, *Strong asymptotic freeness for independent uniform variables on compact groups associated to nontrivial representations*, Invent. Math. 237 (2024), 221–273. [Corollary 3](https://arxiv.org/pdf/2012.08759v2)
- Charles Bordenave and Benoît Collins, *Norm of matrix-valued polynomials in random unitaries and permutations*, arXiv:2304.05714v2 (2024). [§9.3](https://arxiv.org/pdf/2304.05714v2)
- Chi-Fang Chen, Jorge Garza-Vargas, Joel A. Tropp and Ramon van Handel, *A new approach to strong convergence*, Ann. Math. 203 (2026), 555–602. [§§2 and 4](https://arxiv.org/pdf/2405.16026v3)
- Ben Hayes, David Jekel and Srivatsav Kunnawalkam Elayavalli, *Questions on the structure of random embeddings of* $L(\mathbb F_2)$, arXiv:2606.02985v1 (2026). [Conjectures 1.1 and 1.2, Theorems 1.3 and 2.2](https://arxiv.org/pdf/2606.02985v1)
- Harry Kesten, *Symmetric random walks on groups*, Trans. Amer. Math. Soc. 92 (1959), 336–354. [Theorem 3 and spectral calculation](https://doi.org/10.1090/S0002-9947-1959-0109367-6)
- Michael Magee and Doron Puder, *Matrix group integrals, surfaces, and mapping class groups I: $\mathcal U(n)$*, Invent. Math. 218 (2019), 341–411. [Corollary 1.13, §2.1 and Theorem 2.5](https://arxiv.org/pdf/1802.04862)

## Verification

The two theorems have written analytic proofs. OpenAI Codex (GPT-6, serving variant unspecified, 8 December 2026) developed and wrote the proof, checked the literature and coded the finite checks. An independent Codex session reviewed the proof and recomputed the rooted-graph checks with separate code. Codex prepared this edition and replayed the checks. Human expert review and Lean kernel verification are pending. The author takes responsibility for the content as published.

[Exact-arithmetic replay](REPLAY.md). Text and PDF are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Replay code is licensed under [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
