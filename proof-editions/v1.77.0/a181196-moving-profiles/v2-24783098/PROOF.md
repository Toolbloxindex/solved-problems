# Central row profiles and sublinear-height semicircle limits for Hardin’s tableaux

## Source and exact scope

Hardin’s 2010 array counts bijective fillings of a rectangle by the integers from $1$ to $rn$, increasing to the right, down and in both downward diagonal directions. This result describes the row lengths revealed at a given rank in a uniformly chosen filling. [OEIS A181196](https://oeis.org/A181196)

**Theorem.** For a uniformly chosen Hardin tableau of height $r$ and width $n$, let $\ell_i(k)$ count the entries at most $k$ in row $i$. Write $W_1$ for the Wasserstein distance that minimizes the expected absolute difference over couplings of two laws. All logarithms are natural.

**Central ranks at positive aspect.** Suppose $n\to\infty$ and $r/n\to\rho\in(0,1/8]$. Put $I=[9/20,11/20]$ and let $\nu_n(p)$ be the empirical probability measure of the row lengths divided by $n$ at rank $\lfloor rnp\rfloor$. Define
$$
h(u)=-u\log u-(1-u)\log(1-u),\qquad
L(u,v)=\log\frac{(u-v)^2}{(u+v)(2-u-v)}
$$
for $u,v\in[0,1]$ with $u\ne v$, with the endpoint convention $0\log0=0$. For a density $f$ let
$$
\mathcal E(f)=\int_0^1 h(u)f(u)\,du+
\frac12\int_{[0,1]^2} L(u,v)f(u)f(v)\,du\,dv.
$$
For each $p\in I$, there is a maximizer $f_p$, unique up to equality almost everywhere, of
$$
\mathcal E(f)+\log\frac{p}{1-p}\int_0^1 u f(u)\,du
\quad\text{over}\quad 0\le f\le 1,\quad \int_0^1 f(u)\,du=\rho .
$$
Then
$$
\sup_{p\in I} W_1\!\left(\nu_n(p),\frac{f_p(u)}{\rho}\,du\right)
\xrightarrow{\mathbb P}0,
\qquad
W_1\!\left(\frac{f_p(u)}{\rho}\,du,\frac{f_q(u)}{\rho}\,du\right)=|p-q|.
$$
The distance formula holds for all $p,q\in I$. The first moment of $f_p$ is $p\rho$. The largest value of the un-tilted energy with this first moment, attained by $f_p$, is
$$
\mathcal E(f_{1/2})-\rho\left[p\log(2p)+(1-p)\log(2(1-p))\right].
$$

**Interior ranks at growing sublinear height.** Suppose $r\to\infty$ and $r/n\to0$. For any fixed $\delta\in(0,1/2)$ and any deterministic sequence $p=p_n\in[\delta,1-\delta]$, the empirical probability law of
$$
\frac{\ell_i(\lfloor rnp\rfloor)-np}{2\sqrt{nrp(1-p)}}\,,\qquad 1\le i\le r,
$$
converges in probability in $W_1$ to $2\sqrt{(1-z^2)_+}\,dz/\pi$. The conclusion applies, for example, with $r$ growing more slowly than $\log n$. The convergence is uniform in the sense that for each error threshold the supremum of the failure probabilities over deterministic $p\in[\delta,1-\delta]$ tends to zero.

## Proof

### The exact cut weights

In this section fix width $n\ge2$ and write $s$ for the height. Let $T_s$ be Hardin's count and $H_s$ the count with the usual row and column comparisons. Define $R_s=4^{\binom s2}T_s/H_s$. Choose an independent rank $J\sim\mathrm{Bin}(sn,p)$, where $0<p<1$ and $q=1-p$. A cut is called strict if its row lengths are distinct. The row lengths are weakly decreasing, and any tie must be at length $0$ or $n$. Indeed, if two adjacent rows have equal length $x$ with $0<x<n$, the last included cell of the lower row requires the cell in column $x+1$ of the upper row.

Let $X$ be a strict set of lengths, listed in decreasing order down the rows, and put $j=\sum_{x\in X}x$. It is an order ideal because each lower row has every required predecessor of its included cells in the row above. Shifting row $i$ right by $i-1$ gives a straight shifted diagram. A downward-left original comparison becomes a column comparison there. Every original vertical comparison is implied by going one step right in the upper row and then down in the shifted column, since strictness ensures that upper cell exists. The downward-right comparisons follow from the ordinary row and column ones. Thus the prefix histories are counted by the shifted hook formula. Rotating the complementary suffix through $180$ degrees and reversing the labels gives the same formula on the strict lengths $n-x$ in reversed order. A zero part is omitted and gives factor one against every positive part. Any prefix and suffix histories concatenate to a full history.

Multiplying the two shifted counts gives the number of tableaux with this cut as
$$
\frac{j!(sn-j)!}{(n!)^s}\prod_{x\in X}\binom nx
\prod_{x<y\in X}\frac{(x-y)^2}{(x+y)(2n-x-y)}.
$$
This is the strict part of the reflected decomposition for the source's strips. Multiplication by the binomial probability at $j$ cancels the two rank factorials. The ordinary hook formula is
$$
H_s=(sn)!\prod_{i=0}^{s-1}\frac{i!}{(n+i)!}.
$$
In the normalization of $R_s$ the strict weight of $X$ is therefore
$$
C_s\prod_{x\in X} b_{n,p}(x)
\prod_{x<y\in X}\frac{(x-y)^2}{(x+y)(2n-x-y)},\qquad
b_{n,p}(x)=\binom nx p^x q^{n-x},\quad
C_s=4^{\binom s2}\prod_{i=0}^{s-1}\binom{n+i}{i}.
\tag{1}
$$
Denote the sum of (1) by $S_s(p)$. These formulas use the original width $n$. [Reflected decomposition, Vera López et al., Theorem 3.9](https://doi.org/10.1016/j.laa.2017.05.027)

### Relative control of non-strict cuts

For $1\le s\le n+1$, let the binomial orthogonal-polynomial ensemble on $\{0,\ldots,n\}$ assign weights proportional to $\prod_{x\in X}b_{n,p}(x)\prod_{x<y\in X}(x-y)^2$ to subsets of size $s$. Define the multiplier
$$
F(X)=\prod_{x<y\in X}\frac{n^2}{(x+y)(2n-x-y)} .
$$
Its factors are at least one because the denominator equals $n^2-(x+y-n)^2$. Let $Z_s$ be the ensemble's normalizing sum and $P_s(p)=C_s Z_s/n^{2\binom s2}$. Then $S_s(p)=P_s(p)\mathbb E_s F$.

To obtain $Z_s$, take $n$ independent Bernoulli variables of mean $p$, standardize each to have mean zero and variance one, and sum their distinct $i$-fold products. Dividing by $\sqrt{\binom ni}$ gives an orthonormal polynomial in the unstandardized sum. Its leading coefficient is $1/(i!(pq)^{i/2}\sqrt{\binom ni})$, since the degree-$i$ part comes from the binomial polynomial of degree $i$ in that sum. Hence the monic polynomial of degree $i$ has squared norm $(pq)^i i! n^{\underline i}$, where $n^{\underline i}=n(n-1)\cdots(n-i+1)$. By Cauchy–Binet, the sum of the squared Vandermonde weights is the product of those monic norms. From this product and $C_s$,
$$
\frac{P_{k+1}(p)}{P_k(p)}
=(4pq)^k(1+k/n)\prod_{j=1}^{k-1}(1-j^2/n^2),\qquad k=s-1 .
\tag{2}
$$

The expectations $\mathbb E_s F$ increase with $s$. To see this, let $V$ have columns given by the orthonormal polynomials of degrees $0$ through $s-1$ multiplied at each site by $\sqrt{b_{n,p}(x)}$. The subset probability is the square of the corresponding row determinant of $V$. Expanding $\det(V^{\mathsf T}\mathrm{diag}(1+t_x)V)$ by Cauchy–Binet and then in the variables $t_x$ shows that the inclusion probability of a set is the corresponding principal minor of $VV^{\mathsf T}$. The projections $VV^{\mathsf T}$ are nested as $s$ increases, and their compressions to that set increase in positive semidefinite order. The eigenvalue min–max formula makes each minor nondecreasing. Expanding $F$ as a product of factors $1+c_{xy}\mathbf 1_{\{x,y\}\subset X}$, with $c_{xy}\ge0$, gives the claim.

A non-strict cut requires either a full top row or an empty bottom row. Erase the specified row and renumber the other labels in order. This maps the original tableau injectively to a smaller tableau together with the $n$ positions occupied by the erased row. For a full top row these positions belong to the first $J$ labels, and for an empty bottom row all lie in the suffix. The binomial factorial-moment identity gives
$$
\mathbb E\binom{J}{n}=\binom{sn}{n}p^n,\qquad
\mathbb E\binom{sn-J}{n}=\binom{sn}{n}q^n.
$$
Counting all such positions for each of the smaller tableaux gives an upper bound. The ratio of ordinary hook counts satisfies $\binom{sn}{n}H_{s-1}/H_s=\binom{n+s-1}{s-1}$. Thus for $k=s-1$,
$$
R_s-S_s(p)\le\beta_s R_{s-1},\qquad
\beta_s=(p^n+q^n)4^k\binom{n+k}{k}.
$$
Equations (1) and (2) and monotonicity give
$$
1\le\frac{R_s}{S_s(p)}
\le1+\beta_s\frac{P_{s-1}(p)}{P_s(p)}\frac{R_{s-1}}{S_{s-1}(p)} .
\tag{3}
$$

With $t=k/n$, the coefficient in (3) before the last ratio is at most $2\exp(nG_p(t))$, where
$$
G_p(t)=\log\max(p,q)+(1+t)\log(1+t)-t\log t-t\log(pq)-t\log(1-t^2).
$$
This follows from the binomial entropy bound and the bound $(1-t^2)^k$ for the product part of (2). The function increases with $t$ and with the distance from $p=1/2$. At $p=11/20$ and $t=1/8$,
$$
\exp(8G_p(t))=\frac{93206534790699}{117440512000000}<1.
$$
The margin persists uniformly at all $s\le r$ when $r/n$ tends to a value in $(0,1/8]$ and $p\in I$. In the sublinear regime and $p\in[\delta,1-\delta]$, the supremum of $G_p(t)$ for $t\le r/n$ is at most $\log(1-\delta)+o(1)$. In either regime there is a $c>0$ for which the coefficient in (3) is at most $e^{-cn}$ for all sufficiently large $n$. Iteration from $R_1=S_1(p)=1$ gives
$$
1\le R_r/S_r(p)\le (1-e^{-cn})^{-1}.
\tag{4}
$$
In particular the probability of a non-strict binomial cut is at most $e^{-cn}$ in its respective bias interval.

### Positive-aspect variational limit

For a distinct set $X$ of size $r$ put $\mu_X=n^{-1}\sum_{x\in X}\delta_{x/n}$. Any weak limit has mass $\rho$ and density at most one by the lattice spacing. Uniform Stirling estimates give $\log\binom nx=nh(x/n)+O(\log(n+1))$, and (1) adds a bias term with limit
$$
\rho\log q+\log(p/q)\int_0^1 u f(u)\,du
$$
after dividing the log weight by $n^2$. The logarithm of the pair factor is $L$. Its bounds are $2\log|u-v|\le L(u,v)\le0$. For pairs at distance at most $\epsilon$ the absolute discrete sum divided by $n^2$ is at most
$$
\frac{2r}{n^2}\sum_{j=1}^{\lfloor n\epsilon\rfloor}\log(n/j)
\le C\epsilon(1+|\log\epsilon|),
$$
by counting at most $r$ pairs at each lattice distance and comparing with an integral. The analogous continuum estimate follows from the density cap. Away from the diagonal the kernel is continuous. These estimates give convergence of the energy along every weakly convergent sequence and continuity on the compact set of feasible densities.

Conversely, for a feasible density use one distinct site per interval $[j/n,(j+1)/n)$ on which the integer part of $n$ times its cumulative mass increases. It increases by at most one per interval. These sites give weak convergence to the prescribed density, and adding or removing $o(n)$ sites reaches the exact height. The number of subsets is at most $2^{n+1}$. Therefore at speed $n^2$ the sum $S_r(p)/C_r$ has logarithmic limit equal to the maximum of the tilted energy plus $\rho\log q$.

The functional is strictly concave. For a bounded signed density $v$ supported on $[0,1]$ let $B(v,w)$ denote the bilinear energy with kernel $\log|x-y|$ and $B(v)=B(v,v)$. Let $D_a$ reflect a density about $a$. Then the quadratic form of $L$ at $v$ equals
$$
2B(v)-B(v,D_0v)-B(v,D_1v)
=\tfrac12 B(v-D_0v)+\tfrac12 B(v-D_1v).
$$
Both differences have mass zero. For a bounded compactly supported signed density $w$ of mass zero,
$$
B(w)=-\int_0^\infty |\widehat w(t)|^2\,\frac{dt}{t}\le0,
$$
with equality only at $w=0$. One obtains the identity from
$$
\int_0^\infty e^{-\epsilon t}(1-\cos(tx))\,\frac{dt}{t}
=\tfrac12\log(1+x^2/\epsilon^2)
$$
by integrating against the signed product, using zero mass and then letting $\epsilon\downarrow0$. The logarithmic singularity is integrable for bounded densities, and the Fourier side converges by monotone convergence. Equality uses uniqueness of the Fourier transform. Since the interiors of the supports of $v$ and $D_0v$ are disjoint, the first term is strictly negative whenever $v\ne0$. Compactness now gives the unique maximizer and a strict deficit outside any weak neighborhood of it. Applied to the discrete sum, this gives exponential concentration at speed $n^2$ for fixed $p$ conditional on a strict cut. Equation (4) supplies the bound on the complementary event.

For $J\sim\mathrm{Bin}(rn,p)$ the probability of $J=\lfloor rnp\rfloor$ is bounded below by a positive constant times $1/\sqrt{rn}$ uniformly on $I$ by Stirling's formula. Since $J$ is independent of the filling, dividing the preceding error probabilities by this point mass gives convergence in probability at the fixed rank. The mean of $\nu_n(p)$ is exactly $\lfloor rnp\rfloor/(rn)$, so $\int u f_p(u)\,du=p\rho$. Finally (4) says that the limiting log partition functions at any fixed $p$ and at $1/2$ agree after dividing by the common prefactor $C_r$, since $R_r$ is independent of $p$. Consequently
$$
\mathcal E(f_p)+p\rho\log(p/q)+\rho\log q
=\mathcal E(f_{1/2})-\rho\log2 .
$$
This yields the stated entropy loss. The linear tilt is constant on the set with first moment $p\rho$, so the tilted optimizer also gives the constrained maximum.

For a single filling, coupling corresponding rows at two ranks $j,k$ moves all row lengths in the same direction. The cost for lengths divided by $n$ is $|j-k|/(rn)$, and testing the identity function gives equality. At two fixed fractions $p,p'$ the two individual convergences imply joint convergence in probability by the union bound. Thus their limiting distance is $|p-p'|$. The two distance identities and convergence on any fixed finite mesh of $I$ imply uniform convergence in probability on $I$ by the triangle inequality. For example, each intermediate time lies within the mesh spacing of a tested time in the limit and within the mesh spacing plus $1/(rn)$ in the filling. Moreover, at each central integer rank $k$ use bias $k/(rn)$ in (4) and divide by its binomial point mass. A union bound over at most $rn+1$ choices shows that all central integer cuts are strict with probability $1-O(n^3e^{-cn})$.

### Sublinear heights and the semicircle

Write $\rho_n=r/n$, $b=2\sqrt{nrpq}$, $z=(x-np)/b$ and $a=1/b$, the step of the scaled lattice. Then $ra\to0$. Each strict cut weight in (1) can be divided by common constants and written as a product of reference weights $a e^{-z^2}$ times the exponential of
$$
r\sum_i V_n(z_i)+\sum_{i<j} L_n(z_i,z_j),
$$
where
$$
V_n(z)=\frac1r\log\frac{b_{n,p}(x)}{a e^{-z^2}},\qquad
L_n(z,w)=2\log|z-w|+\log\frac{4pq}{(u+v)(2-u-v)},\quad u=x/n,\quad v=y/n.
$$
Here the pair factor in (1) is divided by $\rho_n$. Uniformly on bounded scaled intervals, $V_n(z)\to-2z^2$. Indeed, for $|u-p|\le\delta/2$, Stirling gives
$$
\log b_{n,p}(x)
=-nD(u\Vert p)-\tfrac12\log(2\pi n u(1-u))+O_\delta(n^{-1}),
\qquad
D(u\Vert p)=u\log(u/p)+(1-u)\log((1-u)/q).
$$
On bounded scaled intervals the Taylor expansion of $D$ has quadratic term $(u-p)^2/(2pq)$ and remainder $O_\delta(|u-p|^3)$. The $\log n$ term in Stirling cancels against $\log a$, leaving an error of order $\log r/r$ from the prefactor. Globally $V_n(z)\le C-cz^2$. In the stated Stirling range use $D(u\Vert p)\ge2(u-p)^2$, which follows from $D''\ge4$. Outside that range the binomial point bound $b_{n,p}(x)\le e^{-nD(u\Vert p)}$ absorbs the missing $\sqrt n$ prefactor into half of the decay, since $|u-p|>\delta/2$. The $z^2/r$ term from the reference is absorbed for large $r$.

For bounded $z,w$ the pair logarithm converges to $2\log|z-w|$ away from the diagonal, and tends to $-\infty$ if the arguments approach the diagonal. It satisfies the global upper bound
$$
L_n(z,w)\le C+2\log(1+|z|)+2\log(1+|w|).
$$
If both $u$ and $v$ are within $\delta/2$ of $p$, the pair denominator is bounded away from zero and the bound follows directly. Otherwise at least one scaled coordinate has absolute value at least a constant times $\rho_n^{-1/2}$. The original, undivided pair factor is at most one, so its divided logarithm is at most $-\log\rho_n$. The same bound follows in this case.

The relative log weight is $\sum_{i<j} K_n(z_i,z_j)$, with
$$
K_n(z,w)=L_n(z,w)+\frac r{r-1}(V_n(z)+V_n(w)).
$$
The preceding inequalities show $K_n(z,w)\le C'-c'(z^2+w^2)$. The limiting kernel is $K(z,w)=2\log|z-w|-2z^2-2w^2$. On the one-point compactification of the real line, set $K=-\infty$ on the diagonal and when an argument is infinite. For each $M>0$, the truncation $\max(K,-M)$ is continuous and is a uniform upper bound for $K_n$ up to an error tending to zero. To see uniformity, any sequence violating the bound has a subsequence of pairs tending to finite distinct points, tending to the finite diagonal, or having an argument escape to infinity. These cases contradict, respectively, compact convergence off the diagonal, diagonal divergence and quadratic confinement.

Adding the diagonal to the truncated pair sum costs at most $M/(2r)$ after division by $r^2$. Therefore for any sequence of empirical laws converging on the compactification to $\mu$, the limsup of the relative log weight divided by $r^2$ is at most the Gaussian logarithmic energy
$$
E(\mu)=\iint\log|z-w|\,d\mu(z)d\mu(w)-2\int z^2\,d\mu(z).
$$
Equivalently this is half the decreasing limit of the truncated kernel integrals. A law charging infinity has energy $-\infty$. The product reference measure has mass at most $C^r$, by comparison of the translated Gaussian lattice sum with the integral. It follows that the same upper bound by the supremum of $E$ applies to the logarithm of a partition sum over any closed collection of empirical laws. The unique maximizer of $E$ is the semicircle $\sigma(dz)=2\sqrt{(1-z^2)_+}\,dz/\pi$, by the Gaussian logarithmic equilibrium theorem. The scale follows, for example, from its Cauchy transform $2(z-\sqrt{z^2-1})$, whose real part on the support is $2z$. This gives derivative $4z$ for twice the logarithmic potential, balancing the derivative of the external field $2z^2$. [Gaussian equilibrium and uniqueness, Ben Arous and Guionnet](https://math.nyu.edu/~benarous/Publications/benarous_30.pdf)

For the matching lower bound use boxes of radius $1/(4r)$ about the $r$ midpoint quantiles of $\sigma$. Their centers have spacing at least $\pi/(2r)$ because the density is at most $2/\pi$. The boxes lie in the scaled lattice range for large $n$. Since $ra\to0$, each box has reference mass at least $c/r$. Each choice of one site per box gives a distinct configuration, with its sites in increasing order. These choices give empirical laws converging weakly to $\sigma$ uniformly over the choices. Sites chosen $j$ boxes apart are separated by at least $c'j/r$. Thus the negative logarithmic error from separations of size at most $\epsilon$ is bounded after dividing by $r^2$ by
$$
\frac{C}{r}\sum_{1\le j\le C r\epsilon}\bigl(1+\log(r/j)\bigr)
\le C'\epsilon(1+|\log\epsilon|).
$$
Together with bounded-support convergence of the one-site and off-diagonal terms this proves uniform convergence of the relative log weight divided by $r^2$ to $E(\sigma)$ on these choices. Their product reference mass is at least $(c/r)^r$, with negative log of order at most $r\log r$. This establishes the lower bound at speed $r^2$ for every growing $r=o(n)$, independently of the size of $\log n$.

The lower bound and upper semicontinuity of $E$ on the compactification now give exponential concentration around $\sigma$ in every weak neighborhood at speed $r^2$, under the strict binomial cut law. The coercive upper bound on $K_n$ also shows that $r^{-1}\sum_i z_i^2$ exceeds a sufficiently large fixed constant with probability at most $e^{-c''r^2}$, by comparing the sum over that event with the partition lower bound. The bound on second moments controls the first absolute moment outside large compact intervals and upgrades convergence to $W_1$. Equation (4) transfers convergence in probability to the full binomial cut law.

Finally use the same tableau at the random rank $J$ and the fixed rank $k=\lfloor rnp\rfloor$. Coupling corresponding rows and testing the mean give exact $W_1$ cost $|J-k|/(rb)$ at the sublinear scale, with identical centering at the two ranks. Its expectation is at most
$$
\frac{\sqrt{rnpq}+1}{rb}=\frac{1}{2r}+\frac{1}{rb}\longrightarrow0 .
$$
This proves the deterministic-rank semicircle for every permitted sequence of biases and dimensions. If the supremum of failure probabilities did not tend to zero, taking near-maximizing deterministic biases on a subsequence would contradict this result. For comparison, conditioning on the exact rank would incur a factor of order $\sqrt{rn}$, which can exceed $\exp(c r^2)$ in the height range of this theorem.

The companion finite checks reconstruct the literal cell order and check both directions of the binomial tilt, the separate deletion bounds and the exact central margin. The limits follow from the written argument. [Companion program](https://github.com/Toolbloxindex/solved-problems/blob/v1.77.0/results/a181196-moving-profiles/profile_checks.py) · [Replay output](https://github.com/Toolbloxindex/solved-problems/blob/v1.77.0/results/a181196-moving-profiles/profile-replay.txt)

## Verification

[Verification record](https://github.com/Toolbloxindex/solved-problems/blob/v1.77.0/results/a181196-moving-profiles/WrittenVerification.json) · [Independently reviewed written proof](https://github.com/Toolbloxindex/solved-problems/blob/v1.77.0/results/a181196-moving-profiles/PROOF.md)
